import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2540410 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522869) (lf 155653) (lf 155653)) (node (lf 123708011454621) (lf 136354877866086) (lf 123708011454621) (lf 123708011454621)) (lf 127008023109831) (lf 8302034753247350751392)) (node (node (lf 24740957921293) (lf 3539321) (lf 24740957921293) (lf 24740957921293)) (lf 7315267629) (lf 7449731143) (lf 9150666052579048063144)) (node (node (lf 117108525670547) (lf 105563719991326) (lf 117108525670547) (lf 117108525670547)) (lf 12148170901) (lf 121510599237829) (lf 2007251)) (node (node (lf 1286173) (lf 15772074038) (lf 1286173) (lf 1286173)) (lf 9298023808194401697948) (lf 53332555767837) (lf 141304224555201))) (node (node (node (lf 2483200005) (lf 3490121) (lf 2483200005) (lf 2483200005)) (lf 125905692598437) (lf 119310502125765) (lf 128108474179749)) (node (node (lf 96217938927759) (lf 85771570872336) (lf 96217938927759) (lf 96217938927759)) (lf 3288719375) (lf 62127843434569) (lf 139104396091565)) (node (node (lf 17044108140551) (lf 14228414548) (lf 17044108140551) (lf 17044108140551)) (lf 12282306713) (lf 122609976631495) (lf 16443547861)) (node (node (lf 8117414155484147122316) (lf 13422362691) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115691372703) (lf 139103322218709) (lf 3293443))) (node (node (node (lf 4764917767) (lf 3342685) (lf 4764917767) (lf 4764917767)) (lf 127005338427527) (lf 12175328519692063703106) (lf 1071983720075411622)) (node (node (lf 7674638256168252833928) (lf 98966247473176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 132506252353743) (lf 132507192058031)) (node (node (lf 118209782210711) (lf 14228455508) (lf 118209782210711) (lf 118209782210711)) (lf 12685107355) (lf 136903762043033) (lf 16712114393)) (node (node (lf 8191210140077751713934) (lf 131954818023496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 9445602264933595480224) (lf 53332690001951) (lf 3277079))) (node (node (node (lf 9740205138888510980100) (lf 3211631) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 483373) (lf 14027432133) (lf 136905372803303)) (node (node (lf 46730922074131) (lf 98966515908636) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607913) (lf 14430150867) (lf 141303419363565)) (node (node (lf 7969714099905612644488) (lf 125356405981236) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557187741) (lf 14967087323) (lf 139105067180221)) (node (node (lf 53328528777233) (lf 14362173526) (lf 53328528777233) (lf 53328528777233)) (lf 125908377247941) (lf 1843297) (lf 3359007)))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1335429) (lf 1335429)) (node (lf 7084274890716363292816) (lf 16108052592) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8486430125394151096454) (lf 9445746396616225063072)) (node (node (lf 95117487743109) (lf 3391869) (lf 95117487743109) (lf 95117487743109)) (lf 12685025453) (lf 14966989007) (lf 1958123)) (node (node (lf 117108257235077) (lf 123155906297886) (lf 117108257235077) (lf 117108257235077)) (lf 9002857884217955877012) (lf 121510330671253) (lf 2056371)) (node (node (lf 85837127663781805736230924) (lf 12214845494) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738356244535) (lf 68725718556701) (lf 141303419248833))) (node (node (node (lf 13221568645) (lf 3244363) (lf 13221568645) (lf 13221568645)) (lf 125906229436549) (lf 119310502109321) (lf 8707908163813707907236)) (node (node (lf 927837191354310790) (lf 109960827043856) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702695) (lf 62127843418185) (lf 139104127393965)) (node (node (lf 47832447000599) (lf 1925283) (lf 47832447000599) (lf 47832447000599)) (lf 16711688373) (lf 972895731106496662) (lf 991335)) (node (node (lf 86441664369572614550798358) (lf 15302418532) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 864796144299327662) (lf 139103322218653) (lf 3416479))) (node (node (node (lf 13355786375) (lf 3408225) (lf 13355786375) (lf 13355786375)) (lf 11342766245) (lf 1925325) (lf 57731273498697)) (node (node (lf 10403094675) (lf 116558433779736) (lf 10403094675) (lf 10403094675)) (lf 11216124826914795126800) (lf 132505178579145) (lf 1080995317913600174)) (node (node (lf 7896026202252887867526) (lf 15436415078) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12550824091) (lf 136903762026697) (lf 16980598971)) (node (node (lf 35736342749213) (lf 117661971955796) (lf 35736342749213) (lf 35736342749213)) (lf 1630403) (lf 69825364451359) (lf 3408153))) (node (node (node (lf 110512261111943) (lf 3408241) (lf 110512261111943) (lf 110512261111943)) (lf 1433773) (lf 14832738501) (lf 136904835915945)) (node (node (lf 29139004497941) (lf 109961632350236) (lf 29139004497941) (lf 29139004497941)) (lf 12282405043) (lf 14430134419) (lf 132507057856721)) (node (node (lf 10404369013426366930962) (lf 138550545711156) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100906021021) (lf 16846151899) (lf 9445872513900345131196)) (node (node (lf 53330676293657) (lf 138552827412566) (lf 53330676293657) (lf 53330676293657)) (lf 7822338331541218279556) (lf 12986944728738600452128) (lf 3162411)))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 1032299) (lf 1368227) (lf 1368227)) (lf 57729259970569) (lf 59930430971973)) (node (node (lf 112710479093893) (lf 3506557) (lf 112710479093893) (lf 112710479093893)) (lf 11611185293) (lf 16040714439) (lf 68727060930661)) (node (node (lf 117110136283269) (lf 136350046027806) (lf 117110136283269) (lf 117110136283269)) (lf 12819292327) (lf 9002984002601856041108) (lf 1126034062429536434)) (node (node (lf 103914654638229) (lf 117660629778496) (lf 103914654638229) (lf 103914654638229)) (lf 35738356211743) (lf 105181121517887267174711324) (lf 1157561459784024256))) (node (node (node (lf 11074183301) (lf 3178833) (lf 11074183301) (lf 11074183301)) (lf 8412526037914533249156) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 82209907429036952849072136) (lf 126453501706256) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12819226791) (lf 53331750363153) (lf 69826572574823)) (node (node (lf 118208171548823) (lf 1032227) (lf 118208171548823) (lf 118208171548823)) (lf 16711688361) (lf 119311441764553) (lf 1040471)) (node (node (lf 88521357615247) (lf 16644595832) (lf 88521357615247) (lf 88521357615247)) (lf 1581121) (lf 139103053652125) (lf 3178761))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (lf 15637749927) (lf 1053962173398220994) (lf 62129454227529)) (node (node (lf 12013723795) (lf 126454038577176) (lf 12013723795) (lf 12013723795)) (lf 132504104607919) (lf 132505178579089) (lf 62129856913489)) (node (node (lf 1261025489527685140) (lf 16644374648) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 35738222026805) (lf 123709622395033) (lf 208915598770268)) (node (node (lf 53328528793625) (lf 15772319828) (lf 53328528793625) (lf 53328528793625)) (lf 55530505183301) (lf 123710025195679) (lf 3522841))) (node (node (node (lf 110512261111941) (lf 3506545) (lf 110512261111941) (lf 110512261111941)) (lf 1532079) (lf 14832738445) (lf 132506789388457)) (node (node (lf 46732801155093) (lf 125354795368476) (lf 46732801155093) (lf 46732801155093)) (lf 12550824083) (lf 51132995510293) (lf 141303419314353)) (node (node (lf 120407194837147) (lf 13087719478) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472877) (lf 9224371956933029675162) (lf 9445872510601273245884)) (node (node (lf 123705863954589) (lf 136354475212896) (lf 123705863954589) (lf 123705863954589)) (lf 1630279) (lf 141302345490653) (lf 3309867)))) (node (node (node (node (lf 872488965) (lf 3293511) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 16107159664) (lf 55528894341157) (lf 55528894341157)) (lf 12101532526851584983048) (lf 1603338648727093284)) (node (node (lf 918828892453707908) (lf 3408255) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218125) (lf 16040714383) (lf 139104396091621)) (node (node (lf 7822230220957885309060) (lf 12214255651) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16711606453) (lf 119311441748167) (lf 16712114357)) (node (node (lf 6936696433977169445004) (lf 15772155968) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823350956063) (lf 139103053766869) (lf 3219847))) (node (node (node (lf 1105927) (lf 3539285) (lf 1105927) (lf 1105927)) (lf 100616656707719) (lf 8560262142083443769480) (lf 1071984270166999238)) (node (node (lf 7674566190327676371080) (lf 85772107743256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040583343) (lf 101553901350691461298487312) (lf 69826438291503)) (node (node (lf 118208171532435) (lf 12886278208) (lf 118208171532435) (lf 118208171532435)) (lf 1116998272919437464) (lf 136904298930391) (lf 712759)) (node (node (lf 8191075032088930599054) (lf 117661166649416) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1441187618913386528) (lf 1826911) (lf 3293453))) (node (node (node (lf 40133852209159) (lf 3506533) (lf 40133852209159) (lf 40133852209159)) (lf 11879653513) (lf 5436448781) (lf 132506789404901)) (node (node (lf 7748434236364146507923) (lf 10201579544) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 132506252353681) (lf 13577312605488510992432)) (node (node (lf 10805780631) (lf 105565196386356) (lf 10805780631) (lf 10805780631)) (lf 68723839311925) (lf 9150593986187708924056) (lf 1711436585126035516)) (node (node (lf 18143888220177) (lf 14228111444) (lf 18143888220177) (lf 18143888220177)) (lf 112713432342661) (lf 122610245099679) (lf 3391773))) (node (node (node (lf 110512261243017) (lf 3424633) (lf 110512261243017) (lf 110512261243017)) (lf 1053944579064430754) (lf 5436465223) (lf 136905372803273)) (node (node (lf 83418980732527781374738436) (lf 10470015004) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 169328817643540) (lf 1531274456545656852) (lf 9445818464106941382832)) (node (node (lf 837756402579759250) (lf 123157516910646) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905971869) (lf 68725718605909) (lf 141304224751841)) (node (node (lf 88521223381137) (lf 136354743648356) (lf 88521223381137) (lf 88521223381137)) (lf 113812943986823) (lf 123709890961569) (lf 3391797))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277119) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863905425) (lf 138553901154406) (lf 123705863905425) (lf 123705863905425)) (lf 118211393151111) (lf 9445746397716005191840)) (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (lf 4094009381) (lf 7449862223) (lf 893035)) (node (node (lf 117110136283283) (lf 109961766567966) (lf 117110136283283) (lf 117110136283283)) (lf 103915996995749) (lf 134705007239381) (lf 2007219)) (node (node (lf 51129237069845) (lf 131953610063926) (lf 51129237069845) (lf 51129237069845)) (lf 9298023808194401632412) (lf 53332555702301) (lf 141303956250849))) (node (node (node (lf 9463472261) (lf 3539273) (lf 9463472261) (lf 9463472261)) (lf 125906229469349) (lf 110514274869385) (lf 130307497435301)) (node (node (lf 113810124972175) (lf 86871082516496) (lf 113810124972175) (lf 113810124972175)) (lf 7449485359) (lf 62128917192783) (lf 132507057627309)) (node (node (lf 30238650343447) (lf 14362632278) (lf 30238650343447) (lf 30238650343447)) (lf 16711606441) (lf 122609976533143) (lf 16443547829)) (node (node (lf 8117414157133615890572) (lf 14228676692) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115691307167) (lf 123709890928797) (lf 3318163))) (node (node (node (lf 9597689991) (lf 3211615) (lf 9597689991) (lf 9597689991)) (lf 127005875298439) (lf 1695949) (lf 1908841)) (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (lf 35737416605713) (lf 123709085573265) (lf 131407143362735)) (node (node (lf 118209782145159) (lf 14362673238) (lf 118209782145159) (lf 118209782145159)) (lf 16845873339) (lf 123709622493385) (lf 17249018073)) (node (node (lf 1318945) (lf 136352864600136) (lf 1318945) (lf 1318945)) (lf 565315) (lf 69825498701903) (lf 3293463))) (node (node (node (lf 92918464454791) (lf 3285391) (lf 92918464454791) (lf 92918464454791)) (lf 483375) (lf 14832771277) (lf 132506789404873)) (node (node (lf 29139004465171) (lf 100066027552796) (lf 29139004465171) (lf 29139004465171)) (lf 132503030800529) (lf 14698586323) (lf 132507192107217)) (node (node (lf 32437673631771) (lf 15772057652) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472891) (lf 14832853203) (lf 141304224653533)) (node (node (lf 53330676293661) (lf 15772336214) (lf 53330676293661) (lf 53330676293661)) (lf 117111747289221) (lf 53332690051153) (lf 3522847)))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1597573) (lf 1597573)) (node (lf 8265006124671490523280) (lf 16643981419) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 8486466157489704943750) (lf 15504023779)) (node (node (lf 112709673787525) (lf 3416479) (lf 112709673787525) (lf 112709673787525)) (lf 11879686285) (lf 16040730831) (lf 1925347)) (node (node (lf 117110136316053) (lf 125354929586206) (lf 117110136316053) (lf 117110136316053)) (lf 1499191) (lf 9003002018649834406084) (lf 1859795)) (node (node (lf 88521223397525) (lf 13087801408) (lf 88521223397525) (lf 88521223397525)) (lf 35738356244511) (lf 68725718491165) (lf 1157563659344281792))) (node (node (node (lf 10000375941) (lf 3260747) (lf 10000375941) (lf 10000375941)) (lf 6641602578041397330052) (lf 119311039013001) (lf 9003056068993060733092)) (node (node (lf 1187857) (lf 117657408552976) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 62128917192781) (lf 8855504637150434525356)) (node (node (lf 84023517546408279781031942) (lf 16107462768) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16711590057) (lf 999917878962077846) (lf 991319)) (node (node (lf 86441664369572614550798350) (lf 15436636262) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 864796144299327646) (lf 139103053717709) (lf 3449251))) (node (node (node (lf 13355835527) (lf 3440993) (lf 13355835527) (lf 13355835527)) (lf 92919941079177) (lf 1695939) (lf 62129454243913)) (node (node (lf 12013707411) (lf 117657945423896) (lf 12013707411) (lf 12013707411)) (lf 97318524493969) (lf 114912724066449) (lf 1076488969238724782)) (node (node (lf 1253401) (lf 1376363) (lf 1253401) (lf 1253401)) (lf 16845856923) (lf 119311307448473) (lf 16846119099)) (node (node (lf 53328528793629) (lf 123159530176596) (lf 53328528793629) (lf 53328528793629)) (lf 1728707) (lf 69825364353055) (lf 3424537))) (node (node (node (lf 92918464454789) (lf 3441009) (lf 92918464454789) (lf 92918464454789)) (lf 1417379) (lf 15906480325) (lf 128108608430249)) (node (node (lf 46731190542357) (lf 116558702215196) (lf 46731190542357) (lf 46731190542357)) (lf 12148170899) (lf 14698569875) (lf 141303419347153)) (node (node (lf 10404369013426501148690) (lf 12080627764) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557138589) (lf 14967070875) (lf 9445872513900345000124)) (node (node (lf 53330676293649) (lf 14362329174) (lf 53330676293649) (lf 53330676293649)) (lf 8412634141899923931268) (lf 1585320401457250336) (lf 3195179)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 1925246) (lf 1466531) (lf 1466531)) (lf 57729796874249) (lf 57731139018789)) (node (node (lf 112711552966797) (lf 3539325) (lf 112711552966797) (lf 112711552966797)) (lf 15906218149) (lf 13893165199) (lf 68727060930637)) (node (node (lf 6641530511650192507012) (lf 10604232734) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282290327) (lf 9003002017000365523092) (lf 16980582645)) (node (node (lf 121506572181645) (lf 123158187999296) (lf 121506572181645) (lf 121506572181645)) (lf 69823350956087) (lf 123709890978005) (lf 3162371))) (node (node (node (lf 13221666949) (lf 3391829) (lf 13221666949) (lf 13221666949)) (lf 8412526040113556504708) (lf 7969930299079227113608) (lf 128108608413863)) (node (node (lf 114910844559503) (lf 131951059927056) (lf 114910844559503) (lf 114910844559503)) (lf 11745419407) (lf 62127843385361) (lf 69826572574799)) (node (node (lf 118207768879239) (lf 1335422) (lf 118207768879239) (lf 118207768879239)) (lf 16711688345) (lf 136903762043093) (lf 1040439)) (node (node (lf 122606352326811) (lf 1032259) (lf 122606352326811) (lf 122606352326811)) (lf 11806208975238779502624) (lf 9298167940976811344076) (lf 3293449))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653541) (lf 1679437) (lf 66527500738633)) (node (node (lf 14161207443) (lf 10201423896) (lf 14161207443) (lf 14161207443)) (lf 132503030849681) (lf 132506252353737) (lf 62129722695729)) (node (node (lf 1261025489527685128) (lf 16912810108) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 68723839311931) (lf 136904298930329) (lf 208915598770236)) (node (node (lf 35736342749201) (lf 131955623329876) (lf 35736342749201) (lf 35736342749201)) (lf 55531042054213) (lf 123710025162959) (lf 3244315))) (node (node (node (lf 92919001391241) (lf 3539313) (lf 92919001391241) (lf 92919001391241)) (lf 1925295) (lf 15906480269) (lf 136904835899593)) (node (node (lf 29139004465157) (lf 126454307012636) (lf 29139004465157) (lf 29139004465157)) (lf 6863008549520194945170) (lf 186923151433796) (lf 9445818464107210014928)) (node (node (lf 120407060603027) (lf 109963377180726) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472861) (lf 1810525) (lf 69826438225983)) (node (node (lf 88521357598865) (lf 138553498501216) (lf 88521357598865) (lf 88521357598865)) (lf 98531217821735768159698950) (lf 141302345490649) (lf 3326251)))) (node (node (node (node (lf 2483101701) (lf 3408201) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275589) (lf 138555109113976) (lf 55528894275589) (lf 55528894275589)) (lf 12101532530700077023240) (lf 13134568226422339960868)) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 132507057823949)) (node (node (lf 1237015) (lf 12215148598) (lf 1237015) (lf 1237015)) (lf 12953510057) (lf 122610110881991) (lf 16980549861)) (node (node (lf 8117288054694580748428) (lf 136352327729216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823216607263) (lf 121510733455517) (lf 3227907))) (node (node (node (lf 1543577607) (lf 3178845) (lf 1543577607) (lf 1543577607)) (lf 127005875314855) (lf 8560262142083443753096) (lf 1071984270166999206)) (node (node (lf 7674638247921714299016) (lf 86871619387416) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452239) (lf 123709085573321) (lf 69826438094895)) (node (node (lf 118209782145171) (lf 1376323) (lf 118209782145171) (lf 118209782145171)) (lf 4228341787) (lf 123709622509721) (lf 2039929)) (node (node (lf 8191210140627843104918) (lf 123158724870216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953575601) (lf 69825498701915) (lf 3457297))) (node (node (node (lf 13745036271621) (lf 3539301) (lf 13745036271621) (lf 13745036271621)) (lf 15637815465) (lf 6241755205) (lf 136904835916005)) (node (node (lf 1220629) (lf 86871887822876) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 8855446076609906966728) (lf 13577312605488510795824)) (node (node (lf 10268893321) (lf 109963242962996) (lf 10268893321) (lf 10268893321)) (lf 68723839311917) (lf 1794139) (lf 141304224768237)) (node (node (lf 35736342732825) (lf 123159664394326) (lf 35736342732825) (lf 35736342732825)) (lf 125908377215173) (lf 122609976598687) (lf 3440925))) (node (node (node (lf 6198790635083801870468) (lf 3449251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 6376005711) (lf 136905372803241)) (node (node (lf 86321931657363) (lf 11275583518) (lf 86321931657363) (lf 86321931657363)) (lf 169328347742228) (lf 119311307530437) (lf 9445818463007429755056)) (node (node (lf 981886983952629915) (lf 125356540198966) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100905906333) (lf 68725718605853) (lf 141304224751809)) (node (node (lf 123705863938201) (lf 138553766936676) (lf 123705863938201) (lf 123705863938201)) (lf 127008023060679) (lf 141302345474257) (lf 3424565))))) (node (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 123708011454617) (lf 15436071014) (lf 123708011454617) (lf 123708011454617)) (lf 127008023044231) (lf 9445746397716005126304)) (node (node (lf 9887797121270329483268) (lf 3219847) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3020201997) (lf 7449731087) (lf 909419)) (node (node (lf 86321931657349) (lf 116558836432926) (lf 86321931657349) (lf 86321931657349)) (lf 12685058213) (lf 119311307415701) (lf 2056419)) (node (node (lf 85835946946058649289785356) (lf 136351656640566) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 9298023808193998979228) (lf 68725987057693) (lf 141303956250817))) (node (node (node (lf 10000343173) (lf 3162443) (lf 10000343173) (lf 10000343173)) (lf 125905424130181) (lf 114912455614601) (lf 9003074085041039229124)) (node (node (lf 113810124955783) (lf 11275468816) (lf 113810124955783) (lf 113810124955783)) (lf 7449600047) (lf 53331750412305) (lf 139104127590605)) (node (node (lf 47830836387863) (lf 15302156388) (lf 47830836387863) (lf 47830836387863)) (lf 16711606425) (lf 999917878962176198) (lf 16443416757)) (node (node (lf 1302559) (lf 14362001475) (lf 1302559) (lf 1302559)) (lf 105015911309471) (lf 139103322218701) (lf 3326211))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (lf 6715398561535624495238) (lf 1679555) (lf 62129454243941)) (node (node (lf 1812127763) (lf 105563317338136) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 132505178595473) (lf 1080995317913796814)) (node (node (lf 6715326495144419672198) (lf 15033761888) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819325083) (lf 136904298930389) (lf 1153058410180968664)) (node (node (lf 18144022470681) (lf 138551887888456) (lf 18144022470681) (lf 18144022470681)) (lf 581699) (lf 53332689936415) (lf 3326231))) (node (node (node (lf 110510650499207) (lf 3309935) (lf 110510650499207) (lf 110510650499207)) (lf 876591) (lf 15906513101) (lf 132506789404841)) (node (node (lf 46732801122323) (lf 105563585773596) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607889) (lf 14295916691) (lf 132507192107185)) (node (node (lf 50029859676187) (lf 131953475846196) (lf 50029859676187) (lf 50029859676187)) (lf 103916399665309) (lf 16846135515) (lf 141304224653501)) (node (node (lf 35736342700049) (lf 131955757547606) (lf 35736342700049) (lf 35736342700049)) (lf 125907840311429) (lf 1585320401457348688) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 16644923512) (lf 303139) (lf 303139)) (lf 1646665) (lf 8634112179769926238370)) (node (node (lf 95118293082253) (lf 3441021) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 14027448463) (lf 2056427)) (node (node (lf 117108525670533) (lf 126454441230366) (lf 117108525670533) (lf 117108525670533)) (lf 12282388647) (lf 8117540287063797563540) (lf 1859763)) (node (node (lf 103914654638235) (lf 109964048269376) (lf 103914654638235) (lf 103914654638235)) (lf 69823350956091) (lf 105180088500219139439820828) (lf 1157563659344150720))) (node (node (node (lf 11074117765) (lf 3293515) (lf 11074117765) (lf 11074117765)) (lf 8412526040113757855906) (lf 128107132035209) (lf 9003074083391570215076)) (node (node (lf 26939175837705) (lf 123154966773776) (lf 26939175837705) (lf 26939175837705)) (lf 11879702671) (lf 53331750395921) (lf 9298240007368015970476)) (node (node (lf 118207768879251) (lf 16643981347) (lf 118207768879251) (lf 118207768879251)) (lf 16711590041) (lf 999917328870719638) (lf 991287)) (node (node (lf 86441664369572614550765582) (lf 16107724912) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 864796144299262110) (lf 121510330736797) (lf 3514795))) (node (node (node (lf 11208417415) (lf 3473761) (lf 11208417415) (lf 11208417415)) (lf 11879653543) (lf 1794255) (lf 66527500755017)) (node (node (lf 14161191059) (lf 123155503644696) (lf 14161191059) (lf 14161191059)) (lf 132503030849705) (lf 132506252353741) (lf 1974385)) (node (node (lf 18143619751945) (lf 1925288) (lf 18143619751945) (lf 18143619751945)) (lf 9224227824150620029082) (lf 136903762026649) (lf 1135045110511911098)) (node (node (lf 18144022437905) (lf 125358553464916) (lf 18144022437905) (lf 18144022437905)) (lf 1859779) (lf 105785658223678075989245982) (lf 3473689))) (node (node (node (lf 110510650499205) (lf 3457393) (lf 110510650499205) (lf 110510650499205)) (lf 1532077) (lf 13758931085) (lf 136905372803301)) (node (node (lf 29138736029701) (lf 117658213859356) (lf 29138736029701) (lf 29138736029701)) (lf 12550856883) (lf 8043744303020015894674) (lf 141303419347121)) (node (node (lf 87421711769747) (lf 105565330604086) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472885) (lf 14698569883) (lf 9445872513899808129212)) (node (node (lf 88521357631633) (lf 125359358771296) (lf 88521357631633) (lf 88521357631633)) (lf 8412670170696942895236) (lf 1585320401323032608) (lf 3244331)))) (node (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 1859747) (lf 136355548954736) (lf 1859747) (lf 1859747)) (lf 12101532530700077023300) (lf 1603340847951945796)) (node (node (lf 918828891648401540) (lf 3359103) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992653) (lf 16040845519) (lf 68727060930605)) (node (node (lf 7822230220957885309074) (lf 1376291) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 855784546461073558) (lf 9003002018649834291348) (lf 16712114405)) (node (node (lf 121508719730837) (lf 125357211287616) (lf 121508719730837) (lf 121508719730837)) (lf 35738356146207) (lf 139103322218715) (lf 3187075))) (node (node (node (lf 13221798021) (lf 3424597) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 8560226109437932765320) (lf 127008828350631)) (node (node (lf 97317584773257) (lf 136349106503696) (lf 97317584773257) (lf 97317584773257)) (lf 16040452263) (lf 62128917192721) (lf 69826572574767)) (node (node (lf 118209782161559) (lf 12080971828) (lf 118209782161559) (lf 118209782161559)) (lf 16711491737) (lf 119311441764505) (lf 843863)) (node (node (lf 122608365592719) (lf 1597566) (lf 122608365592719) (lf 122608365592719)) (lf 1441187619047702560) (lf 9298167940976811278492) (lf 3326217))) (node (node (node (lf 1122313) (lf 3391845) (lf 1122313) (lf 1122313)) (lf 11342749833) (lf 5436448837) (lf 66528037642313)) (node (node (lf 12013756563) (lf 136349643374616) (lf 12013756563) (lf 12013756563)) (lf 97318390276241) (lf 123709085524113) (lf 62129722499121)) (node (node (lf 1261025489527668744) (lf 1376382) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35738221977645) (lf 136903761928345) (lf 208915598639164)) (node (node (lf 53328528793617) (lf 136353669906516) (lf 53328528793617) (lf 53328528793617)) (lf 117111747322053) (lf 123710025162911) (lf 3277083))) (node (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (lf 1532067) (lf 8707854109071898083468) (lf 136904835899561)) (node (node (lf 46732801187861) (lf 136349911810076) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 186923151433748) (lf 9445818464107210014896)) (node (node (lf 120409073885339) (lf 116560447045686) (lf 120409073885339) (lf 120409073885339)) (lf 103915996946589) (lf 53332555817045) (lf 1720444884026638398)) (node (node (lf 123705863954577) (lf 15033417824) (lf 123705863954577) (lf 123705863954577)) (lf 118211393167559) (lf 141302345490641) (lf 3178801)))) (node (node (node (node (lf 4630585349) (lf 3424585) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 16644030584) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 12101532530700077006856) (lf 125909316706469)) (node (node (lf 87420906365063) (lf 3539327) (lf 87420906365063) (lf 87420906365063)) (lf 1433647) (lf 1712209) (lf 132507057823917)) (node (node (lf 17044108140563) (lf 12886237248) (lf 17044108140563) (lf 17044108140563)) (lf 12953510041) (lf 122610110881943) (lf 16980549845)) (node (node (lf 8117414157133615939732) (lf 138551351017536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 96114251522628260181950494) (lf 139103053766813) (lf 3252619))) (node (node (node (lf 4764803079) (lf 3277149) (lf 4764803079) (lf 4764803079)) (lf 127004935774343) (lf 647245) (lf 1044962122311188646)) (node (node (lf 7674638256168252850316) (lf 10939990040) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 132505178595529) (lf 110620845065368920025317422)) (node (node (lf 100615985488007) (lf 1597608) (lf 100615985488007) (lf 100615985488007)) (lf 12819341499) (lf 136903762043081) (lf 25233924200)) (node (node (lf 8191210140627843104910) (lf 13422649416) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 12953559201) (lf 53332690034719) (lf 3178773))) (node (node (node (lf 40133852209157) (lf 3342697) (lf 40133852209157) (lf 40133852209157)) (lf 8560081976655523119240) (lf 5167947789) (lf 128108608659657)) (node (node (lf 15944596496403) (lf 10940022812) (lf 15944596496403) (lf 15944596496403)) (lf 132503030833297) (lf 8265082710607389065360) (lf 13577312605488242360368)) (node (node (lf 14563877015) (lf 116560312827956) (lf 14563877015) (lf 14563877015)) (lf 68723839311901) (lf 6376104027) (lf 141304224768221)) (node (node (lf 53328528777241) (lf 125358687682646) (lf 53328528777241) (lf 53328528777241)) (lf 117111478853765) (lf 1008928926708908190) (lf 3490077))) (node (node (node (lf 7379454317793297612932) (lf 3473785) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3288703013) (lf 7449747535) (lf 132506789159081)) (node (node (lf 117108257235091) (lf 98966650126366) (lf 117108257235091) (lf 117108257235091)) (lf 1387141674136010772) (lf 121510330785989) (lf 2056437)) (node (node (lf 981886983818403986) (lf 126456051843126) (lf 981886983818403986) (lf 981886983818403986)) (lf 7084401006900703232156) (lf 53332555767885) (lf 141304224686305)) (node (node (lf 106113677893777) (lf 15301853284) (lf 106113677893777) (lf 106113677893777)) (lf 118210990497927) (lf 123709622460577) (lf 3473717))))) (node (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 123708011454609) (lf 16107044971) (lf 123708011454609) (lf 123708011454609)) (lf 7896134315035445444742) (lf 9445746397715736690848)) (node (node (lf 86321394720901) (lf 3375485) (lf 86321394720901) (lf 86321394720901)) (lf 11879686309) (lf 14027448519) (lf 1941739)) (node (node (lf 117108525703317) (lf 117658348077086) (lf 117108525703317) (lf 117108525703317)) (lf 12148056213) (lf 134705007206597) (lf 2056403)) (node (node (lf 85837127663781805736280084) (lf 138550679928886) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1564735) (lf 68725718556749) (lf 141303956119745))) (node (node (node (lf 11074084997) (lf 3195211) (lf 11074084997) (lf 11074084997)) (lf 125906229502117) (lf 119311039013061) (lf 9003074085041039229092)) (node (node (lf 927837190414786694) (lf 100065222246416) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449468943) (lf 53331750395977) (lf 139104127590573)) (node (node (lf 30238247673863) (lf 15436374118) (lf 30238247673863) (lf 30238247673863)) (lf 12953493673) (lf 999917878962176150) (lf 1040505)) (node (node (lf 34636696870935) (lf 14362894422) (lf 34636696870935) (lf 34636696870935)) (lf 105015642808479) (lf 123709890863261) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3375457) (lf 11208302727) (lf 11208302727)) (lf 8486285992611741450374) (lf 1794253) (lf 66527500755045)) (node (node (lf 10134659219) (lf 10201096216) (lf 10134659219) (lf 10134659219)) (lf 62126769446929) (lf 123709085556937) (lf 1080995317913796782)) (node (node (lf 7895918115861830975622) (lf 15302197348) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16845889723) (lf 123709622493337) (lf 16980599003)) (node (node (lf 18144022470673) (lf 13422805064) (lf 18144022470673) (lf 18144022470673)) (lf 1614019) (lf 69825498701855) (lf 3375385))) (node (node (node (lf 110511187370119) (lf 3342703) (lf 110511187370119) (lf 110511187370119)) (lf 10994736881380318609442) (lf 14027432077) (lf 136904835915977)) (node (node (lf 15944596496389) (lf 13087506460) (lf 15944596496389) (lf 15944596496389)) (lf 8855301943827497320616) (lf 14698602707) (lf 141303419363537)) (node (node (lf 50031738724379) (lf 136351522422836) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021045) (lf 14832853147) (lf 9445872513900345131228)) (node (node (lf 53328528744465) (lf 136353804124246) (lf 53328528744465) (lf 53328528744465)) (lf 125908377182341) (lf 1585320401457348640) (lf 3309861)))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 16913358972) (lf 1351843) (lf 1351843)) (lf 44535120437257) (lf 1876069)) (node (node (lf 112710479126669) (lf 3473789) (lf 112710479126669) (lf 112710479126669)) (lf 12684992677) (lf 14966972615) (lf 1941613)) (node (node (lf 117110136348821) (lf 131951999451166) (lf 117110136348821) (lf 117110136348821)) (lf 12282388631) (lf 9003002018649834406036) (lf 1728691)) (node (node (lf 88521223348365) (lf 116561118134336) (lf 88521223348365) (lf 88521223348365)) (lf 35738356211759) (lf 105181121531399715726917660) (lf 1157563658807279808))) (node (node (node (lf 13221601413) (lf 3342667) (lf 13221601413) (lf 13221601413)) (lf 8412490009117514285188) (lf 128107668906121) (lf 9003074085041038983332)) (node (node (lf 44533509398537) (lf 125353990062096) (lf 44533509398537) (lf 44533509398537)) (lf 16040468655) (lf 62128917192777) (lf 1957999)) (node (node (lf 100615985504407) (lf 16644333688) (lf 100615985504407) (lf 100615985504407)) (lf 12953395353) (lf 123709622509781) (lf 1040487)) (node (node (lf 88521357615255) (lf 16643981379) (lf 88521357615255) (lf 88521357615255)) (lf 864796144030826654) (lf 139103053717661) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3490145) (lf 13355901063) (lf 13355901063)) (lf 11342766217) (lf 1794243) (lf 66528037642341)) (node (node (lf 10403111059) (lf 125354526933016) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 123709085556881) (lf 62129856946257)) (node (node (lf 10330320810210796666888) (lf 16107503728) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1548349) (lf 136904298930377) (lf 2072701)) (node (node (lf 35736342749209) (lf 126458065109076) (lf 35736342749209) (lf 35736342749209)) (lf 1613893) (lf 123710025195735) (lf 3490073))) (node (node (node (lf 110511187370117) (lf 3482023) (lf 110511187370117) (lf 110511187370117)) (lf 1433763) (lf 15906611405) (lf 132506789388489)) (node (node (lf 46730922074117) (lf 123155772080156) (lf 46730922074117) (lf 46730922074117)) (lf 12282388627) (lf 1744981) (lf 132507057660081)) (node (node (lf 102815008792731) (lf 12214362166) (lf 102815008792731) (lf 102815008792731)) (lf 106115557073053) (lf 16846119067) (lf 9335178535360133824700)) (node (node (lf 106113677910173) (lf 126458870415456) (lf 106113677910173) (lf 106113677910173)) (lf 8412670172895966150788) (lf 123710025212121) (lf 3260715)))) (node (node (node (node (lf 873787397950718084) (lf 3227975) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351717) (lf 138554572243056) (lf 1351717) (lf 1351717)) (lf 12101424440460528091144) (lf 1603340847951945764)) (node (node (lf 918828892453732493) (lf 3383707) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906349229) (lf 14966972559) (lf 110016824868412175078228012)) (node (node (lf 7822230218758660702340) (lf 1376419) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12282405033) (lf 1761367) (lf 16712114389)) (node (node (lf 121508719730829) (lf 126456722931776) (lf 121508719730829) (lf 121508719730829)) (lf 69823350956079) (lf 123709890977949) (lf 3195139))) (node (node (node (lf 7231862348606289805445) (lf 3490133) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338443943) (lf 8560262138234951729288) (lf 131407143297191)) (node (node (lf 6493974569610265067656) (lf 9664708624) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226767) (lf 101553901283135817486237712) (lf 69826438291535)) (node (node (lf 100615985488019) (lf 12215189558) (lf 100615985488019) (lf 100615985488019)) (lf 864791196094234776) (lf 123709622509769) (lf 843831)) (node (node (lf 7010483411371519295630) (lf 116561655005256) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1441187619047604256) (lf 9298154428528259072156) (lf 3178765))) (node (node (node (lf 13745036271623) (lf 3457381) (lf 13745036271623) (lf 13745036271623)) (lf 15637749925) (lf 6241787981) (lf 13282196226605860044872)) (node (node (lf 14161240211) (lf 138548666662936) (lf 14161240211) (lf 14161240211)) (lf 132503030833321) (lf 132505178546321) (lf 13577312605488510992464)) (node (node (lf 84122774184073) (lf 100067638165556) (lf 84122774184073) (lf 84122774184073)) (lf 35738221977629) (lf 8265118743802991411352) (lf 1711436585126035516)) (node (node (lf 53330676293663) (lf 138552693194836) (lf 53330676293663) (lf 53330676293663)) (lf 125907840344261) (lf 123710025097375) (lf 3326235))) (node (node (node (lf 110512261177481) (lf 3408249) (lf 110512261177481) (lf 110512261177481)) (lf 1925307) (lf 1695823) (lf 128108474212521)) (node (node (lf 46732801122309) (lf 138548935098396) (lf 46732801122309) (lf 46732801122309)) (lf 169328817643556) (lf 186922681532436) (lf 8892402629997261095088)) (node (node (lf 120409073901723) (lf 117659958689846) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971885) (lf 53332555816989) (lf 141304224751857)) (node (node (lf 123708011454623) (lf 15772450916) (lf 123708011454623) (lf 123708011454623)) (lf 127007486189767) (lf 123709890961617) (lf 3211569)))) (node (node (node (node (lf 2483134469) (lf 3457353) (lf 2483134469) (lf 2483134469)) (node (lf 95119098552453) (lf 16912466044) (lf 95119098552453) (lf 95119098552453)) (lf 114912455614661) (lf 130307766132933)) (node (node (lf 113809185431687) (lf 83572547584016) (lf 113809185431687) (lf 113809185431687)) (lf 4228259887) (lf 53331750412361) (lf 139104396091597)) (node (node (lf 30238247673875) (lf 1597603) (lf 30238247673875) (lf 30238247673875)) (lf 16711688375) (lf 119311441649815) (lf 16980549813)) (node (node (lf 8117414157133615939724) (lf 12885934144) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115691405471) (lf 123709890928845) (lf 3260675))) (node (node (node (lf 1543626759) (lf 3293533) (lf 1543626759) (lf 1543626759)) (lf 127005875364007) (lf 745551) (lf 1071984270166769830)) (node (node (lf 7674638256168252850312) (lf 11275534360) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622097) (lf 114912858284177) (lf 132507192058063)) (node (node (lf 118208171532423) (lf 13423149128) (lf 118208171532423) (lf 118208171532423)) (lf 12685107379) (lf 119311441666201) (lf 17249018101)) (node (node (lf 8191210140627843072142) (lf 15772221512) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12953460897) (lf 69825498701911) (lf 3211543))) (node (node (node (lf 40133852274697) (lf 3342701) (lf 40133852274697) (lf 40133852274697)) (lf 385069) (lf 7315628109) (lf 128108608659625)) (node (node (lf 29138736029715) (lf 11275567132) (lf 29138736029715) (lf 29138736029715)) (lf 106114751733905) (lf 8855378520966094717072) (lf 13577312604388730732592)) (node (node (lf 10805780629) (lf 117659824472116) (lf 10805780629) (lf 10805780629)) (lf 68723570810909) (lf 6241869851) (lf 141304224768189)) (node (node (lf 35736342732817) (lf 126458199326806) (lf 35736342732817) (lf 35736342732817)) (lf 125907571875973) (lf 1004422578034032798) (lf 3522845))) (node (node (node (lf 15944059559941) (lf 3506553) (lf 15944059559941) (lf 15944059559941)) (lf 3288702989) (lf 6375989319) (lf 136904835670185)) (node (node (lf 99516339626131) (lf 100066161770526) (lf 99516339626131) (lf 99516339626131)) (lf 12148170917) (lf 117112149942421) (lf 2007267)) (node (node (lf 981886983952621714) (lf 12214689846) (lf 981886983952621714) (lf 981886983952621714)) (lf 9298023808194401697964) (lf 68725987057749) (lf 141304224686273)) (node (node (lf 123705863938193) (lf 131956831289446) (lf 123705863938193) (lf 123705863938193)) (lf 127007083520135) (lf 9445746397716005191888) (lf 3506485))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23d2510c3910769 0xd3c1ab876f0b5e 0x1f2c43d884a9447 0x1eac4468750944b) (w 0x28a64458854944f 0x1b7c30d8a2b90d2 0x1dc437e876c945b 0x1dc607882f88edb)) (q (w 0x2124517c88b1111 0x179c519c7511463 0x18a437f862e946b 0x18be386863a8c53) (w 0x143c34c803307d5 0x1c743a387670a16 0x3240bc4a3789c6 0xd040bf418b8316))) (q (q (w 0x5a0bfc19b0346 0x142c28780330202 0x1454380850c9473 0x1d9c383850e8a1b) (w 0xbbc1d445158e3a 0x225c44a4a3b85e2 0xc22443c887147b 0x3fc0cc4a3f84aa)) (q (w 0xfd42954a4182da 0xf742884a438ba6 0xbe2523c111148b 0x292e1ab8a4981d2) (w 0x5f617782ed02f9 0xe7e1cf83a304f1 0x2752526c10b0a1d 0x266a526ca4d065a)))) (q (q (q (w 0x7de4f8891103ee 0x1f6e3fd887b0fb5 0x267a527c88b1011 0x209a528ca1f0ef6) (w 0x225c4234a53910a 0x1d1252ac5eb112a 0x1c5c3a24a578e26 0x296e43d87fa94b3)) (q (w 0x17aa52ec8490bd1 0x297e40787ad109e 0x2124530c88b1065 0x299633b862494c7) (w 0x299e49c832112d9 0x299c18e832f126d 0x22fc18d88c4863b 0x17b218ec31d1186))) (q (q (w 0x299e41987a91092 0x18f2534c23b0c79 0x21444274a6b87f6 0x1fe2537c80f14db) (w 0x29ce1d98a71949e 0x1ea453ac7f905f5 0x29e61fd852894ef 0x149a53dc87b1069)) (q (w 0x222c4244a7d8baa 0x2a061ea850a94ff 0x14a541c3fd0a55 0x225c4034a85847a) (w 0x2a261ea850c950f 0x1db2545c4d30c11 0x1e8c3e14a8d8d32 0x1c0c38487688f47))))) (q (q (q (q (w 0x1f763d687dc8f87 0x2a3e389871d13a9 0x27624aec71d12b9 0x2572548c96b0216) (w 0x2114416495d8e3e 0x2a4e13384410fe2 0x5a54ac103002d 0xdb43b54a9787fa)) (q (w 0xd3c3b5471f8e3e 0x1e9c3f94a998ae6 0x298c27b47f384ce 0x222c43b4a638bd6) (w 0x8e40294a9b8ff2 0x2a7e3988a1c953b 0x143a550c74904f1 0x1142551c5af0e3a))) (q (q (w 0x10e2552c59b0b5a 0x1f12553c43708c2 0x222c3fc47c58f4e 0x24bc4d880169553) (w 0xc8419a89849363 0x16c434f876c9557 0x2abe42887fe955b 0x13dc17d8ab1906e)) (q (w 0x2ad61fe85289567 0x2ade3d4883309ed 0x13e244aca871129 0x214441b4a6794ce) (w 0x2ae655884f6950f 0x1db254bc3c9152d 0x21ec43c4abb8d1e 0xcd44aa4abd9016)))) (q (q (q (w 0x2b063a38570957f 0x1142561c5a50bfd 0x1fc41334ac58b3a 0x2b1e24886ca8fe3) (w 0x2b262b0846908a1 0x2b2e3038609091e 0x15c2566c7030ecd 0x298a567c4eb02e6)) (q (w 0x9c41794a638b8e 0x8441988329048a 0x25cc39989c695a3 0x2b4e27085270626) (w 0xbe452dca5b1119 0xd7c56bc75515ab 0x28e256cc0e90b0a 0x296c3aa4aa5954a))) (q (q (w 0x2a5256ec2fd15b7 0x2b644ad8a958222 0x16ac23489c50a22 0x2a94474856108a2) (w 0x8444df84e10e2e 0x92414d827895bf 0x1d7c49f8237049a 0x11b456c89c50e92)) (q (w 0x1c442b4845108d6 0x5c08180cb12b6 0x2b7c287850b0066 0x1d145698aa511d2) (w 0x101c4db84e10e2e 0x14410883c9137e 0x27aa4dfc6350c66 0x1ea440483b50726)))))) (q (q (q (q (q (w 0x25dc4c882f90ff2 0x2b4e4a1823b0662 0xd5c4f4877b1321 0x257c0748ad306be) (w 0x2b4e0ee87170e8a 0xe0c21d80270611 0xf5428685ab08c6 0x138c2728451002e)) (q (w 0x159438843838e1e 0xf5400b845105d6 0xe0c288850f07ba 0x9a41388383952a) (w 0xca41958319048a 0x278c108818115a6 0x4342864ad38e2e 0x114400b85ad07aa))) (q (q (w 0x2b7e55284e309ca 0x1144570c5ad1511 0x29c417c4ae389c6 0x2b9e19a894295cb) (w 0x25da574c23b1285 0x2b242874aeb8e66 0x15a43a64ac98a22 0x149a576c27304e2)) (q (w 0x1ccc46c4ac99592 0x2bbe45f823b1186 0xed4578ca4f1111 0x2bd611d894095e7) (w 0x2bde388875d0a1d 0x1c4257cc3db0c55 0xc8c45f4afb8e96 0x2a940878ae295fb)))) (q (q (q (w 0x91413482710706 0x2b8e56d82f68707 0xe0a57fc35f0b0a 0x844194832b0632) (w 0x230a1c1c7170a92 0x1cc446c4afd95fa 0x2c0e0e088ba9603 0x149c01980c7002d)) (q (w 0x15942b4850b0a1e 0x32c5644b0589c2 0xc3419b8ad101a2 0x1d32564c4e10e2e) (w 0x2c1e108824504e2 0x2a92584c1d71175 0x8441e4840709c2 0x15cc2854b0b80a2))) (q (q (w 0x2c3e1cc83b6961b 0x21ec40e4b1183ae 0x106c58ac84b1627 0x2c663998afc962f) (w 0x189431582930d59 0xd9c1bb82789637 0x2c7639888ca86ef 0x1d52519ca330bc9)) (q (w 0x2c862f68b1f9462 0x2c8e3d488890ea5 0x21563d488550c29 0x1054419888b1035) (w 0x5c42ce8570964b 0x2ca639988c2964f 0x189a595c6a50c49 0x1d243884b2d8d4a))))) (q (q (q (q (w 0x5c13c8b2f85e2 0x189431383e50442 0xdec13c4b318d4a 0x16c45624b3386d2) (w 0x1aa40198474958b 0x3242288279002e 0x68c0cf817102de 0x2b3a59acac51666)) (q (w 0x21c22880170e8e 0x2cd65628b35011e 0x9e400b80310535 0x68c0cf87490192) (w 0x119423380b30ede 0x2a45998b3509b6 0x2b1410882b3014e 0x6e41a283a8814f))) (q (q (w 0x1e9c3d240b3837e 0xea617580d8868b 0x1c423d2c3310f1d 0x139c3a587a785da) (w 0xbfc1868336966b 0x2ce63a38710966f 0x2cee2c080f509e9 0x1d2422886a904f1)) (q (w 0x2ccc3b6876b0e8e 0x29fc3fc4b3d958a 0x28c651885ec94ff 0x2cfe4ab873912bd) (w 0xbe25a0c331126d 0xcc44a14a7f94fe 0x25ec34889829687 0x2bce5798754968b)))) (q (q (q (w 0xbe4538ca710769 0x2d2607884f4968f 0x2d2e44687ab106a 0x11425a6c4af0bd9) (w 0x1be437a84870d46 0x2c7c2f34b4f8792 0x1be414686f2963f 0x1c5c299874496a3)) (q (w 0xaa4126824496a7 0x2d5e578875296ab 0x2baa5acc3590772 0x2552574c9eb15d2) (w 0x1ccc49b4b5b8e62 0x2d7e3988ae896bb 0x2552410c8511041 0x1ce44c44b5f96be))) (q (q (w 0x8ec5b1c73116c3 0x25d2574cae916be 0x1f425afc23b0e66 0x2d960aa87d18f5e) (w 0x2d4c4ec8b5f1281 0x17aa5afc63315d2 0x1ccc4b54b67896a 0x1ccc4ab4b6992ae)) (q (w 0x2db607588e096d7 0x22325b4c23b16d1 0x1d4427c8b6f94f6 0x189c315868f079e) (w 0xd6456d877096e3 0x1ccc5b9c99f15b7 0xcc41958b690afe 0x224454384f496eb))))))) (q (q (q (q (q (q (w 0x2de61ac8b778eaa 0x15fc1988b7512da 0xcac5b480f10476 0x3c42bf8b7896d3) (w 0x1e743cd800296eb 0x1e765a587508f37 0x18925a5c71516e1 0x2da44aa4b718e2a)) (q (w 0xf025bccb5f15de 0x2d72158c2b10552 0xd6449c8b7b863e 0x15fc0788b7915ae) (w 0x2de65778b5f16d2 0x6ea5bec56f01b1 0xc645ae4b7f82de 0x2e0e49a8b8192aa))) (q (q (w 0x2bbc5af8b6916f2 0x2da62df8aea96bf 0x25ca5bcc73913d5 0x11841f44b858e66) (w 0x2e1e31386f7006a 0x11445c4c4e715f5 0x1a1c34e869b04f2 0x2e2c5c386249717)) (q (w 0x8445ae823f061a 0xd41154b8789de 0x189c3128319050e 0x2e1c15486ed048a) (w 0x1d3c1d8878f0422 0x2582376c73f0bc2 0x2b5a5c3c95b07a6 0x2b6c49a4b8b86b2)))) (q (q (q (w 0x1bda5c7c57f171b 0x17b43a8849d0d1e 0x1ea43d58849111a 0x2e462bf8833106a) (w 0x7a45c8857f09e5 0x2e4e08d81509723 0x2e564bd83d312e5 0x9141548b910e66)) (q (w 0xf243768b8f0632 0x18dc31980510422 0x2bbc20083fb0c6a 0x17843a783b10f1e) (w 0xcac5b546ed96be 0x15fc56d86ed0476 0x127437b46ed95de 0x24fc1e98946971f))) (q (q (w 0x9e25c8cb950476 0x1e144b24b97846e 0x25864b089590d22 0xbea5ccc7851271) (w 0x1ebc4004b9b81e2 0x20d45a28a268f5f 0x1ccc4b684f50f0a 0x10525cec57f01e2)) (q (w 0x194425787a91036 0x1e143a889651112 0x256c4ac8961170e 0xfc45af8b9d0afe) (w 0xc7c49c495b95de 0x256e4ad823b12c3 0x256c4ca8331128d 0x2e6a4adc6ed07f6))))) (q (q (q (q (w 0x1d4444687ab0ff6 0x8ac01a8b710d1e 0x84418f824504d2 0x92449c8249042e) (w 0x24d25a5c0f11696 0x256c5a589590662 0x2bbc31a863300a2 0x9124adc6ed0afe)) (q (w 0x1c443a682710632 0xfa427482eb088e 0x2dc43138035002e 0x1c5402882110792) (w 0x2e76399896c9697 0x1d342238b1b0f0a 0x1d3c108824504e2 0xbac38883190e2a))) (q (q (w 0x18ac114801709d2 0x1ab25cfc7150422 0xc6412282691732 0x1a1c1958b9f08d6) (w 0x18cc02882110792 0x1bb45af874f0c6a 0x11245a54b9f92b6 0x189c01a822307d2)) (q (w 0xf244ad8b9f16e2 0xfec27786350c66 0x25525a5c7150e9e 0x2e3449c4b9f8656) (w 0x2dce2bf8b72971b 0x2e863d4883309e9 0x2e962f68ba39092 0x25541988b7312d5)))) (q (q (q (w 0x2d2e5778b4b173e 0x12bc1e98b2509f1 0x271c50c89fd0ca2 0x2e9e2578414964b) (w 0x256c5928785133d 0xfc417a80f115b6 0x2d7c2bf83fb15de 0x1fb41334b259696)) (q (w 0x2d2e2578ba48fdb 0x110241aca271069 0x1ccc4bd48299052 0x1784194878e944f) (w 0xd9413c4ba58e9e 0xcac5cc436586ea 0x2d7c376895b174a 0x1bb6578875886eb))) (q (q (w 0x2134436c86f10d9 0x256e58a8414909b 0x12bc1e986510bda 0x253c5ccc94715e3) (w 0x2ea65cf896a974b 0x10521bacb2506ea 0x2862592c3d30ca2 0x271a5d5ca1f0eee)) (q (w 0x7a44fe8bab15e2 0x1d243d34bad94a2 0xaa41268279048a 0x2d4610886f916a2) (w 0xf4c53380f11751 0x2cf41b982b0975f 0x7a40ee899f11f2 0xac650982110386)))))) (q (q (q (q (q (w 0x2ebc50c849d16a1 0x1d1428c82b115e2 0x287c50989fd0e26 0xfc41e48bad138e) (w 0x8dc4aa4bad80a2 0x284c47c8713167a 0x160410883c9143e 0x2ec655b881a975f)) (q (w 0x2eba5d9c1710ae1 0x1540aa4baf8802 0x2ede1e984f6976b 0x3c45dcc32b12d5) (w 0x20cc4aa84f71777 0x12bc592881b0f52 0x271c5d583f107a6 0x18cc5d68baf13fa))) (q (q (w 0x10041fd86350c6e 0x9e42748b2e975b 0x2cbe1128221002e 0x68447c858114cd) (w 0xcc01787110692 0x9e422883e909ce 0x1a9c35283cf1776 0x18ac3b287630eb6)) (q (w 0x255411b8b2f0c4e 0x7a450989c7095e 0x8441e48a511756 0xfec31a863300a2) (w 0x2eb450f87150802 0x12bc5334b2f89de 0x1a641e785811432 0x189c31588f901e2)))) (q (q (q (w 0xcac1248b3d12d6 0xac45098211046e 0x222c3e442b18e2a 0xac44aa488b8ff2) (w 0x2eb450f8b2f138e 0xfec31a86330792 0xa3c11542b18802 0xfa4234876d060a)) (q (w 0x2cda597cb71006a 0x28a440d4b378492 0x1a94597461b8c36 0x12d43288a2c975b) (w 0x2ec452894f058e 0xacc154802707a6 0x119413c822f128e 0x1a3c354869f08e6))) (q (q (w 0x1d2434682170422 0x118c3798ba4845f 0x8b2154c3f10ae6 0x1db4159c305051e) (w 0x11445d6822f0552 0x2cdc38887470d1a 0x8441e483b103d2 0x8be389824909de)) (q (w 0xc7c11682690489 0x24e412482110652 0x13bc1088b2f045b 0x92411642a98492) (w 0x8ac0038ad0845b 0x1c4418682ff166e 0x8b435284510e8e 0x8bc15486870526))))) (q (q (q (q (w 0x92402882110792 0x1464124893f0e26 0x18d431b86330e8a 0x1c4c577840107f6) (w 0x251c592894e845b 0x212c3d5881d127e 0x2122117c1e90bd6 0x12bc07885eb14ee)) (q (w 0x16e449f894f126a 0x7a418c83130a4e 0xfec10b82491272 0xdd41588b5d15de) (w 0x1dec3bb82490e86 0x24fa154caef045a 0x7a41f882ff9732 0xacc3b7894f0ae6))) (q (q (w 0x13a400b803516e2 0x8441e482a90e0e 0x1c4c31a863300a2 0x1dec3bb82491272) (w 0xaa657783fb045a 0xf4c328861b1649 0x253c49f8947095e 0x1c4427384510d4a)) (q (w 0xaa4343868f0eb6 0xfc41e48249166e 0x1c4c20083fb0c6a 0x8b43bb877b042e) (w 0xaa65278a74845b 0x127453386991721 0x9345a885810dea 0x2cf43a288e30a32)))) (q (q (q (w 0x1ccc4c189810eee 0xf240788b9d03d2 0x8dc38980510422 0x10041ba82b10476) (w 0x18dc31a8aef07f6 0x2e1c53342b38c66 0x12742c080eb0d32 0x9345a888e10dea)) (q (w 0x7a43a28b3d0a32 0x258c4b289590eee 0x14410883c90566 0xfec31a86370c66) (w 0x8dc3898aef0802 0x2bc2159c3310656 0x25cc471897b0b02 0x240405380b28c37))) (q (q (w 0x7740e8899911ca 0x29e2f081c303d2 0x1f34059c86f103d 0x25960788b6c903f) (w 0x9e206ac0d505e5 0x1a9c2b887110692 0x189c22887630eb6 0x1ccc4c04a2d9662)) (q (w 0x29d640f8154949f 0x2b46592881f02a1 0x255c4bd84af01e2 0x2bc60f4873312e6) (w 0x28b631386871459 0x46c5168af11739 0x28b61f883c90a4e 0x2c92578c3cf14cd)))))))) (q (q (q (q (q (q (q (w 0x2cb44bd8b911762 0x255c257845101e2 0x139c39989731302 0x8441f883c9145a) (w 0xfec31a863300a2 0x28b611b823b0802 0x7a45928b150bd5 0x25cc4b6897b095e)) (q (w 0x16e41fd83f10e66 0x23fc0f48a62965f 0x22a2531c73312da 0x298c454c4af096a) (w 0x68405489650176 0x114401985d90ad6 0xf3c1f4802f09b6 0x2cb434387650ec6))) (q (q (w 0x28b459786270c56 0x934127832b0e86 0x18d402885e10792 0x1c4c20083fb09de) (w 0xcc411b823b045a 0xac415986cd0c66 0x2bc2126caef06ea 0x186c471862b0b02)) (q (w 0x186e25789650e66 0x2e1430d8a4f1679 0xcac28d851f014e 0xacc366824d0e8a) (w 0xf2411d82370662 0x18cc028821107e2 0xac420083fb0c6a 0x8b43898aef06ea)))) (q (q (q (w 0x1ea441984f8814f 0x17b43158849079e 0x237c2c080eb05fe 0xeda126c4af03d2) (w 0x5bc47d42b39016 0x8bc13c85c7069a 0x1dbc2288b2d0d52 0x1b341f8870709ce)) (q (w 0x253459983c9158a 0x1d6c313822e85ff 0xbfc29387110b72 0xc44189830d0e86) (w 0x8441e4823f167a 0x93425786cd0802 0x18cc31a83fb0e26 0x24e45ae83f1129a))) (q (q (w 0x8b457783750562 0x17c452422d814e 0xac45bd822c845f 0x8b60538aef06ea) (w 0x554126ca250bd9 0x186e353862685ff 0x24fa419c3cf09ed 0x8b605383fb045a)) (q (w 0x118c5a782890ed9 0x253c354805116a2 0x1d1c3a4845104f2 0x1d0c18687110d1a) (w 0x1aa638982110792 0x149a516c777129d 0x18d431b86330d52 0x1d12354c23f0802))))) (q (q (q (q (w 0x1c4c28c8a2d945a 0x28b63898a2c8a33 0x28b428d851f0d51 0x239228cc6330a32) (w 0x2d72354c1e903ba 0xac4053822d0a32 0x1f22053caef06ea 0x1e4c001422d94c2)) (q (w 0x1ccc4c345198f2a 0x8ec4a942b18562 0xcc44a942b18562 0xdd405382b08f27) (w 0x20241dc40a795de 0xdd639c89868563 0x26223c9c7931339 0x8b40a8499d8e62))) (q (q (w 0x8b427a4a2d89ea 0x2b1611d895494c7 0x27aa578cb630e62 0x1cc44a14b2f8e66) (w 0x2cde39889769663 0x1f2a59ec7311321 0x2d464058b4f90f6 0x2dee1db8b6d82a2)) (q (w 0x2ba25c3c739126d 0x26744bb40a7814e 0x2d561088b5495d3 0x2de25c8cb5b1285) (w 0xc7c4bb4b998e66 0x101a5d2c7311322 0xf244e48bad8a92 0x2d765ae8954975f)))) (q (q (q (w 0xdf25d8c237047e 0x1740aa4bbb852e 0x2efe39889d8977b 0x2f064ba873313b1) (w 0x2f1611d8bc3814e 0x2f142998b2f12ed 0x18cc11d874515e2 0x14cc4a14b2f8e26)) (q (w 0x2bc45978941178b 0x1c4c3198745014e 0x29c57a8bc295e3 0xbcc13b845095eb) (w 0x11a40688599165f 0x2bde2888af70a1e 0x16ac2cc8b2f0e21 0x5c019850b0eba))) (q (q (w 0x13842938af7018e 0x8441e484010a66 0x2bde389863500a2 0x2da2569cad311d9) (w 0x149a597c5b915ee 0xc4c4a18b6989c2 0x8ec5e28bc38476 0x2cbe2dc85bf165e)) (q (w 0x2cc25e2c1ed0345 0x2f1e11d8af50a66 0x12bc328895b0bd5 0xf844a386a9129e) (w 0x2c2c228850b079e 0x1c4434687470eba 0x250c2478521137e 0xfc41e487311786)))))) (q (q (q (q (q (w 0x1ddc3bd80a70c6a 0x2bbc5788af5165e 0x1c4c5e3830d0476 0x14841fd8b308a43) (w 0x1cc456945218476 0xfec1fb8a4f15be 0x18cc02882110792 0x238a3aec7130c6a)) (q (w 0x3140c249bf8e66 0x1edc3df80850256 0x11443ca879908a6 0x99c2ec87e90fd6) (w 0xe341cb82c511fe 0x6c01d805f0732 0x5440aa83b50772 0x1fe43e5880f05fa))) (q (q (w 0x1ea43d587ad0fb2 0x17ac424884b109e 0x2bdc1ab80e9095e 0x255c4b989830802) (w 0x25dc48c897f1302 0x26fc35483c90e66 0x2e743bd8777165e 0x138457547958ef6)) (q (w 0xf243ca85af1472 0x1c4c3ae80510422 0x2bc42908af50e62 0x1ccc59b475d95de) (w 0x14843ae85330f2b 0x1fe417c452195ea 0x29fc2f5475d8f52 0x3a41ab81e9095e)))) (q (q (q (w 0x271c58588f90f33 0x27ac1fd84010a66 0x2de23d5ca130e72 0x26243d585b915ee) (w 0x25ac5d58af50e26 0x2bc43a7852114a2 0x14862908ac515de 0x1441e483f70705)) (q (w 0x11421c1c6350c66 0x144428784690b32 0xf24203853309c2 0x100459847ab8e26) (w 0x2a544a683830f56 0xcac1e4821100a2 0xe0e57a8521173e 0x2e02290cb871285))) (q (q (w 0xf9c31547ab8656 0xee45a881528f5b 0x1f2e1c98af28f7f 0x1d4a3ecc4af1641) (w 0x2a9447247f986b2 0x2a9446f49bf9332 0x26fc198824504e6 0x1c5c02882110792)) (q (w 0x26fc56c8792937f 0x1c445828b068f27 0x1e4a4dfc3311592 0x149a3c9c4e10a66) (w 0x5442f3811b0b72 0x22243d487c91092 0x238c07485850eaa 0x261c4c08359154a))))) (q (q (q (q (w 0x1e4c39981e909c2 0x1c5c02882110792 0xe0c57784010a66 0x2b7c203479395ea) (w 0x14410883c9175e 0x2b7a3d4c9e30e2e 0x8441e484070a92 0x1e52444c71700a2)) (q (w 0x23405e47938f26 0x26061c38b468f2b 0x22241fd85331615 0x28e63c989889113) (w 0x1442444c7171111 0x189c003810107d6 0x1384388824905e6 0x8441e484070a66))) (q (q (w 0x1ea254ac71700a2 0x91454a83fb0e72 0x9dc22486870d1a 0x144108888904e6) (w 0x2de2139c6350c66 0x29c13982778802 0x28e43c98af50f56 0x29c3c988f8814f)) (q (w 0xbe2053caef15b2 0x11263e78273955e 0x149c08d87a982a2 0xd5c07487990b72) (w 0x13844e2888911ee 0x2bd41fd84010a66 0xe0c5078aef03d2 0x1e6439c89e88f33)))) (q (q (q (w 0x1e4c1c180a71756 0x29e3c9899f1472 0x9de47c82771111 0x284c57a8aef15b2) (w 0x28e405383b114a2 0x161446f40a78f26 0x1e6618f80a68f27 0x24e247bc2dd0179)) (q (w 0x1e66053823b0f32 0x254a507c3e70a19 0x28e6053823b0706 0x1a344448793163d) (w 0xc3429387110b72 0x100429984e10626 0x8ec57a87170c6a 0xd6457781e9014e))) (q (q (w 0x236a3c9c7991472 0x16fc4aa4a518342 0x1c4254ac5e71286 0x2e42552c4e505de) (w 0x5b406c4aaf8802 0x29c59f4ac98202 0x1eac557823b014f 0xc8c4a94aaf8802)) (q (w 0x2b4c1ba89e895a7 0xe0c2008aaf16be 0x1d145a98bac86eb 0x24d2557c7170792) (w 0x1f2c4b54adf8646 0x25a42c281dd06ba 0x2bac4df895895d7 0x22244708adf12ae))))))) (q (q (q (q (q (q (w 0x1384299879312c6 0x18d41e48211080e 0x1c5c3d5838315de 0x18cc57a8375155e) (w 0x1eac053479380a2 0xfec0288375155e 0x29e57a86330f26 0x29c4acc3231705)) (q (w 0x26fe3ff82f892c7 0x26fc428884f1529 0xc8c1fd80e90b0a 0xd6457781e9014e) (w 0x1441ba8aaf0f32 0x258c57a86330f26 0x29c191888911be 0xc8c4a68af506ea))) (q (q (w 0x28e44b440a7814e 0x2bd41ba8aaf014e 0x18cc02883830f56 0xdd639889c6814f) (w 0x136a1c1c325014d 0x119e05f80b708ce 0x29c3c9c33516b9 0x16bc28740a78706)) (q (w 0xd7c07a8ad68707 0x1eae39889fc8f33 0xbda427c0c90371 0x1cc4476488994e2) (w 0x25a6348875092c7 0x1c4251cc5411285 0x210a1a5c34b0692 0x17362e6844114a6)))) (q (q (q (w 0x20da1bfc34106fd 0x20de27a827384e6 0xe12421c335126d 0x25ea1c0c38104da) (w 0x1d4a1c2c9dd0e72 0x3c41ac8a5395aa 0xfec5bc4a718d22 0xd6455c8770952b)) (q (w 0x3c44aa8331133e 0x287c4fe89d907a6 0x1d1438987150e2e 0x2de254aca95138e) (w 0x26245d48a950a72 0x29c55f88d913ea 0x180254acac50c66 0x189c4fe4aaf8baa))) (q (q (w 0x276255cc68f0d22 0xbe43b880e904ee 0x1e1c4cf83591426 0x29c4fa8779143e) (w 0x255411d8989152a 0x21ec446875284ef 0x2ae413b87fb8ff6 0x286431a86330492)) (q (w 0x1e1c4cf83590f06 0x29c4fa8779143e 0x1dc213bc955152a 0x27f44ec86910ff6) (w 0x286413b87150e2e 0x1e1c4cf83590f06 0x29c4fa8779143e 0x11ac3134277952a))))) (q (q (q (q (w 0x2afc46c46338c56 0x23e213bc2770c6b 0x9dc5d447fb8b46 0xd740ed83b884ef) (w 0x1e662c48798952b 0x1a441e9883509e5 0x20d6348875289e7 0x2006409880105f5)) (q (w 0x16245bb4ab99126 0x1be423286f4958b 0x10041fb855695bf 0x2bbe2c484f495d7) (w 0x2a4a578c0a1017d 0x1a020b2c16302ca 0x14dc219843709a6 0x9a413683ac8d03))) (q (q (w 0x2bde305863c95eb 0x174c2924b058cb6 0x139c2e78524960f 0x2cbe27485289617) (w 0x4ec4d84b3f8276 0xd841b7827896bb 0xdbe0758ac486c3 0x68a5afc4910d91)) (q (w 0x1ae45494b778522 0x182c31d4b818d6e 0x21ee43d886a9707 0x2e1e2d284c70c11) (w 0x181a3abcb6f0ead 0x174c3034b6f8baa 0x169c3044b9d8982 0x173c2cb8602975b)))) (q (q (q (w 0x215e4378856975f 0x20725e1c5730a19 0x5bc1a6481d90f6 0x2f262978b68978f) (w 0x18f25e5c6990ed1 0x42c2884bcd8092 0x2f46014862a979f 0xa5e9c4b30839)) (q (w 0x2040b24345868a 0x5960e381870312 0x2f5630586590c79 0x2fa5ebc0a1037d) (w 0x21ec43c4bd9813a 0x2046409881090f3 0xb9a43dc4b30dbd 0x16842874bdb850e))) (q (q (w 0x1a6c1eb862497bb 0xdc41b1827897bf 0xdc607a8aee86c7 0x1f8a577c60b0c71) (w 0x1cac54f47e39026 0xbce10982f2953f 0x1b2a346c68d0e99 0x1a2436246cb8d12)) (q (w 0x102e1e4840a8d8b 0x1022363c6890d8d 0xf3430644098792 0x101e1e484068c1b) (w 0xfba276c3cb09d9 0xf1c1f443ef878e 0xfae1e383ea87d3 0x290a1f6c3c707d9)))))) (q (q (q (q (q (w 0x844122474d8a6e 0x91e1088246848b 0x1aaa364c6890d91 0x1a1c35646ab8d0e) (w 0x8ae107822a8d0f 0x8ca118c20f0461 0x1a245634233841e 0x3561a480d48d5b)) (q (w 0x1a5a1a4c68916bd 0xf141f946898d06 0x1a5e34286bc87e7 0x2cb2106c20d0439) (w 0x1c8457c421d8e36 0x186e38d861a8d7b 0x2f3a3d6c7210f59 0xf1c5654a438e4a))) (q (q (w 0x28de2278a36958f 0x2e02511c71d1445 0x1e840014acb8d0a 0x1e5e3cb80028f43) (w 0x99a001c79f0005 0x1fac133479f8fd2 0x99e3f782668fd3 0x11023f5c8250881)) (q (w 0x20ac22047ef904e 0x209e4168440904b 0x1f82220c82f0881 0x21bc3dd47e1912e) (w 0x1f3e42887ce8f77 0x1e7a3efc8130fbd 0x220c3f5479f9106 0x1e5e44287968fd7)))) (q (q (q (w 0x1fba3f4c8850fd1 0x21d43f247ef910a 0x204e43a88168fcb 0x99a001c8630005) (w 0x218c412426790c6 0x1ece42287b2902f 0x20623dcc8450f71 0x211441f4819908a)) (q (w 0x1e8642287a0904b 0x1f5a413c845104d 0x20143da47d7900a 0x112e22580168f6b) (w 0x5a1e5c3cb002d 0xf2400b43c7878e 0xf361e680168793 0x5a222c445002d))) (q (q (w 0x24f400b444f889e 0x20ae4d48016900b 0x5a416c9a3002d 0x26d400b482f9316) (w 0x21164d68016907f 0x5a428c9a7002d 0x26ac00b486392e2 0x5e473801690df)) (q (w 0x114200ac01508a1 0x2c2284875923e 0x4600884508017 0x1832228c92910e9) (w 0x84c06a460d842a 0x84e10a83cc81ab 0x20aa1e6c9171009 0x24844164805924a))))) (q (q (q (q (w 0x20b648e882e9057 0x2112417c933107d 0x248c428483f9256 0x214648d8862908b) (w 0x5a431c92710dd 0x111c51b401791ba 0x19bc1ed843a90df 0x544d8487589a6)) (q (w 0x220e506800b0022 0x221635582970ed5 0x143c286846b0e0e 0x225e2d085150e3a) (w 0x21ea46ecabd0769 0x10e243dc2c70d22 0x271a473c4d30cfa 0x262248fc9fd07a6))) (q (q (w 0x2862494c3990722 0x27f249ec9fd0c9e 0x25ca4b8c9c70ca6 0x23824c5c97b0ca6) (w 0x1d9a470c35906ba 0x13042ff4885910a 0x269e51788349347 0x14a24d4c1e91699)) (q (w 0x3ac27c49ab8236 0x26d6257841c935b 0x160451bc0eb14cd 0x29d653a841c95f3) (w 0x554116c22d09f1 0x1dac1468aa0965b 0xb3c13c4aa18eda 0x1540604b5f85b2)))) (q (q (q (w 0x2f3e08f879a9703 0x11025f0c5b1033d 0x14a25f1c4a30956 0x16f42f34be58e0e) (w 0x1b743b985ea8b7b 0x1a0c34286d88ee7 0x17642738b2697cf 0x1f444394b278e8e)) (q (w 0x13a409c80d897d3 0x214c439877297d7 0x4ac00187c08ee7 0x2fb606d84f68f83) (w 0x15d45f7c5bb0bcd 0x16f62ba85bc97e3 0x2fce070811d02a1 0x28b25d1cba30bcd))) (q (q (w 0x2741e34a2d8246 0x2fbe2bb8bee97eb 0x10ca5fbc46d0131 0x16ac5404bf987f2) (w 0x207640e841c97f7 0x2ff62ed85d91105 0x14c45fd81410a4e 0x3743d04bff89c2)) (q (w 0x300e3978a009803 0x544164c0587f6 0x20ba416c00b0022 0x301e509800b0022) (w 0x3026043806d0181 0x2da5ecc06517b1 0x17b2605c09d011a 0x2e040aa4c0d8956))))))))) (q (q (q (q (q (q (q (q (w 0x2f3e0938bce9703 0x2a0a607c143105d 0x15fc2f64a83827e 0x304e298850e9823) (w 0x14aa55ac13f1569 0x2f644d84c158bb6 0x1c945234bd99812 0x4e409f89b0948f)) (q (w 0x2d760a18b5c982f 0x20c260cc0db02a9 0x12de25b88318fd6 0x149a60dc3fb0a49) (w 0x1d5260ec4e10a62 0x1f44440435386a6 0x30860b481aa983f 0x260a611c49f1051))) (q (q (w 0x30964c3896d0efe 0x20f407080dd0b21 0x37641488170f36 0x1852609c4e11825) (w 0x307c39e4c2788be 0x30ae3928c129853 0x144a616c3fb0c71 0x135c21a4c2f89c2)) (q (w 0x281445b866307f6 0xf1a618ca19138e 0x30ac4b94c33806a 0xa846104c2b92ea) (w 0x30d6258841c9843 0x201261bc0e109e9 0x30e600580150022 0x29e261dc3cf185d)))) (q (q (q (w 0x30aa61ec4e10a62 0x30ae4718975021e 0x30c261fc82110fd 0x83c6194c31879e) (w 0xee455e873c9867 0x31060a08314957b 0x310e08d85b90a55 0x2862416c9991059)) (q (w 0xeda172c8b705ca 0x100424d4999872a 0x176c05184c50d7e 0x311e00a83c8988b) (w 0x20a2433c8670d2d 0x18ea409c3f31026 0x2112624c6c1047e 0x278c00a800b0022))) (q (q (w 0x17ac58a841c93c7 0x312e0f68bd6962b 0x31363ba872f0d2d 0xe725ecc1ed17b1) (w 0x2d74293439d9006 0xff40a185289007 0x2c5e58b85ec989f 0xf3c3e88c19185d)) (q (w 0x30662f58b1510a6 0x2a4c430838d1899 0x202c1da47ef8fde 0x2d440aa4c4d969e) (w 0x314e51e877498a3 0x22561db88950ee9 0x31562d8859d1105 0x14aa62bc7490edd))))) (q (q (q (q (w 0x107262ccc1717fa 0x306a62dc7cd0166 0x10e260dc53109c2 0x317e3318c5d87f6) (w 0x318625e84c91105 0x143c288846907d5 0x3196003810318c7 0x1da2633c1ed0171)) (q (w 0x1b0431f47698e92 0x31ae2e38b1e98d3 0xfaa636c0111865 0x14442348c6f8016) (w 0xd745794c718a1e 0x2d5c1da4c738b0a 0x170c2dd882696af 0x170c2dd882898eb))) (q (q (w 0x284c00a8c0698ef 0x314e6298846980f 0x31e627085330a1d 0x9e24d5c3f11355) (w 0x14b216dc2db05a2 0x17aa63dc11b07e2 0x18f263ec155144a 0x261a63fc52d0e16)) (q (w 0x10142944c818afe 0xfd41fe8c469907 0x54008883e988f 0x40c1e44c859412) (w 0x32262708a46990f 0xd6c34a86ed0771 0x322e03284388ddb 0x323655383ef086d)))) (q (q (q (w 0x912647c8530bd9 0x91631e8639056a 0x10e2159cb4f0565 0x1a2c3064c918912) (w 0x10e401484308c1b 0x324e1f784308d17 0x179a64ac1030a21 0x50c2954c9794da)) (q (w 0x13a41e54c9987fa 0x327605080bc9937 0x225264fc09d016d 0x1b22650c5c70732) (w 0x17c61a4ca38916 0x105423f85ea986b 0xafc4cc447f893e 0x329e23583ea994b))) (q (q (w 0x8e05f80230179 0x17aa654c2c30771 0x9dc31d45c58b8a 0x123c29184069957) (w 0x29b443f4523809e 0x79c25885ea995b 0x32c625d8606995f 0xeba659c72f12a9)) (q (w 0x24da1d5c3ab04e2 0x64c04c43af8e6e 0x2fc145802b08e2 0x123c20541938172) (w 0x32de38b8510996b 0x2cfa65cc72712a9 0x1cac4a14cbb87f6 0x32fe3be8766997b)))))) (q (q (q (q (q (w 0x1432660ccb912a1 0x1a643b34cc38b42 0x12cc40e887a998b 0x21ee65e8950903b) (w 0x18a2562cac511bd 0x11c5e64cbd8d1e 0x331e34d86fa979b 0x33262c2835f163d)) (q (w 0x91a665ccad0bd5 0x91e02882b50c6e 0x224231bc3590ea9 0x12d436f4c97992e) (w 0x333e03383ca999b 0x3346293848f0811 0x1dd2669c4e90a52 0xd7458f4cd58d62))) (q (q (w 0x3366517875099af 0x18ea518ca310eb1 0x189a66dc639014e 0x182c5b84cdd8c16) (w 0x13842944cdf8cb6 0x338e1218b0499c3 0x336a4d6c3d31359 0x10c2672c65b0c16)) (q (w 0x142a673c53d07f6 0x14cc5b44ce989c2 0x150c1ed850a99d7 0x2f4e02f8bd299db) (w 0x1bea677c5a10ed9 0x50c6704cf189a6 0x33d61e984f899e7 0x181a67bc6450c2d)))) (q (q (q (w 0x182c3884cf989a6 0x143a67ec71519f7 0x1c5c67fc50b0066 0x340e11681509a03) (w 0x341607581dd0b02 0x542683c1af0289 0x7a40a84d0981d2 0x3ac2c084f89a17)) (q (w 0x134c29b85fe9a1b 0x4341ee850c9a1f 0xf1432a8ba69a23 0x13643024d138786) (w 0xfdc31c4d158efa 0x346624681be9a2f 0x8aa68dc0f505f1 0x30fc39e4d1d8526))) (q (q (w 0x34861ed85109a3f 0x1dba691c3fb086d 0x324a692c71d0b5e 0x14dc34f8c938d16) (w 0x2f72693ccf109a6 0x1ccc4d94d298e3a 0x130c303496f92de 0x34b63d7885a9a57)) (q (w 0x34be293848f0a51 0x1f6e17c87db030d 0x1d1253ec53914f9 0x11a42884d318cce) (w 0xd645714d338a1e 0x34d60e885e695c7 0x34de1fd8667154d 0x1d1269cc6610e89))))) (q (q (q (q (w 0x167c2864d3b8cb6 0x149402785269a7b 0x350623586aa9a7f 0xf161e183c5174d) (w 0x350e27085331a7d 0x1b226a2c3590ee1 0x18f431c8241092a 0x122427380108483)) (q (w 0x10e455385290a56 0x11e023804d0a7a 0x1d126a3c13f0a59 0x9046a4c5390f06) (w 0x14e4294852b0e02 0x906202863d009a 0x18aa6a5c6990c4d 0x1342944d4d87d2))) (q (q (w 0x185451586d69a9f 0x1c545e68c8c9457 0xffc3a286ff0e2e 0x180a646c0050cce) (w 0x3c427b4d5183e2 0xc1431343c38786 0x330c30f87449aa7 0x1a7c1f545158a2a)) (q (w 0x17c0a9461f8d32 0xe1c04d81be9aab 0x34863908d208137 0x344e68986551a3d) (w 0x14c45fdc71d17f5 0x100c2964d1f89c2 0x1c7408383829aaf 0x10ea1c1c4e10a6a)))) (q (q (q (w 0xffc21b4d59897a 0x331638d8cc49ab7 0x143a541c5d51505 0x73c1da4d5d8b46) (w 0x1bea6b0c3911abf 0xf6c2864d6385c2 0x13942874d658216 0x1da634c87689acf)) (q (w 0x34826b4c2990d0d 0x182c3154d6b89ca 0x35be2e78ac09adb 0x10e25e5c71b1795) (w 0x1c1c3b34d7180f2 0x1c7423084650a16 0x35d61fd863e9ae7 0x35de16384b30db9))) (q (q (w 0x18f26bcc2970d0d 0x199c1fd8245008e 0x295652a8774808f 0x295a6bdc60b008d) (w 0x3026bec7770cf2 0x36062688d7f811e 0x10c26c1c5b90bd5 0xfd425e866f07b6)) (q (w 0x361e0f183b49b0b 0x14ac03384890865 0x10242924d898266 0x35962a58d649b17) (w 0x149a674c3db19d1 0xc8449d4d8d89ce 0x364638586249b1f 0x1c2c3158d1d0c49))))))) (q (q (q (q (q (q (w 0x134c21d4d938e02 0x365e07e8d6a9b2b 0x36662d0871d0a15 0x8aa6cdc4470bb9) (w 0x5cc06c4d9d8522 0x363c4b74d9f89d6 0x36861ac83b49b1f 0x10ca6d1c7271365)) (q (w 0x11ac1f74da580da 0x20aa6d3c4310d16 0x2744008800b002a 0x149c2028c9a9057) (w 0x27454249d18a56 0x23c0cd4a85880a 0xabc3644c9b8b4e 0x1244024840a9b53))) (q (q (w 0x29626d5c4310876 0xd41154a598a8a 0x189c5b8828f1b5b 0x1a6454687670e0a) (w 0x182c5344daf8eee 0x2c260f48b089b63 0x315e13c8b3318ad 0x36ce07280f70689)) (q (w 0x213a6dac6550e79 0x139c6b7484f818e 0x131c0084d6f8b2a 0x2c6424db78976) (w 0xc041794a099412 0x71468443018196 0x33a63908ce8990b 0x2a02684c65f1b61)))) (q (q (q (w 0x1c2c37f8a818b3e 0x218643086969b63 0x54266bc58519ad 0x12bc58b4c4d989a) (w 0x2fc0c780ba962f 0x32262988c88831f 0x2e0a6dcc1c90769 0x89c30d4b83847e)) (q (w 0x13842988d209b77 0x36fe38586bc9b7b 0x30b2542c0631509 0x11ac1f44dc18c16) (w 0x371625885ec9b87 0x552634c23718d1 0x12442034dc783b2 0xf6c2894dc98c76))) (q (q (w 0xffc31e4dcb8e42 0xc8c48a4dcd847a 0x373e2a78744922b 0x3032545c5511515) (w 0x1ed45f14c0d8afa 0xb2c57847b580c2 0x3746244860895e3 0x18226e9c4570b21)) (q (w 0x24626eac4d30a86 0x24564988733122a 0xfa248cc57f15ad 0x133437d4dd7806a) (w 0x14bc5ee4dd98d3e 0x1cf25eec4e10e3a 0x376e17b8a9b9536 0x245449687271261))))) (q (q (q (q (w 0x5c43468710922b 0x231a496c34b01aa 0x11cc6b448c79b1e 0x31e638b8c789263) (w 0x231a541c5371505 0x14c467443c38786 0x35a62a58d9699d3 0x21d26c7c5431b61)) (q (w 0x1c8467648758a86 0x34de29e8d3699db 0x1da26b9c4631ae5 0x4fc54247698e36) (w 0x326e0ff8c9a950b 0x31a26c2c5311b09 0x16644374c698cca 0x31963928c6490df))) (q (q (w 0x3292669c00d19a5 0x1de452b41d383a6 0x2ffe38e8bfe994b 0x3282639c1e318e5) (w 0x1c546d74ca183ae 0x2be60ee8af89b2f 0x2072376c2c50dd9 0x1df4693481d8ca2)) (q (w 0x45400381189a4f 0x4662728c64822b 0x365a632c5451949 0x1dc45a4d978cda) (w 0x1a44d84daf92a2 0x31c5974db192a2 0x15d42be8440965f 0x24540738c009bbb)))) (q (q (q (w 0x300600a8c6c81cf 0x1bea636c21b05f5 0x1db216ec6a105ba 0x13543044ddf88d6) (w 0x378e2348dd69bc3 0x34b617d8d2d0c31 0x379625786911461 0x379e39587351401)) (q (w 0x20ba4fbc9f71871 0x321a61cc133025a 0x289c4fe4c878222 0x37ae39b8a049bd3) (w 0x17044f54ded9312 0x16fc4894def8b8e 0x26226f7cdef120e 0x37ce3938df18e5a))) (q (q (w 0x37d650e873113cd 0x25da6fbc7331439 0x279a6fcc72b0e5a 0x37ee6fc89850e72) (w 0x276a6fec72713e9 0x78446d4dff8e56 0x7544504e019146 0x27020eace010396)) (q (w 0x180a450c4b50962 0x14bc6cc4dd19ba2 0xd6e1ad87549c03 0x2742654c1e51951) (w 0x4c00385d50272 0x38161fd8b0a9c07 0x6e26d2c3dd1b49 0x130c0054e0783ea)))))) (q (q (q (q (q (w 0x1a9c3b34e09899e 0x1c2c2894e0b910a 0x115c2f34e0d8dfe 0x1ddc52b4e0f8bd6) (w 0x59648a816494af 0x1462565c9151595 0x24540014519922a 0x1e5e48a87968007)) (q (w 0x1e6a1a2c9150689 0x24543d0479b922a 0x1fc648a87f08f43 0x1fb23f9c9150fe5) (w 0x24543cf47ed922a 0x1fa648a87e88f3f 0x1f02133c91504cd 0x24543f747c1922a))) (q (q (w 0x2a4e48a8a928fdf 0x2f3a06ec91501b9 0x24546d94bcf922a 0x357e1cc8d5e922b) (w 0x36ce46a853513cd 0x36cc299854d1195 0x384640b883c9b67 0x6a40d5803f0689)) (q (w 0x384e079818301c6 0xfe0d4803f0355 0x374c072891502d2 0x1fac3eb883b1c26) (w 0x17ac707847d0882 0x201c3f086850bce 0x370248ac80f14da 0xb0c5494dc18cba)))) (q (q (q (w 0xc8c4a042c3896e 0x384e63c89751ba7 0x38564bb83231285 0x29b42f385731c26) (w 0x75c06d83b5101e 0x1ccc39885c70732 0xe640eb88889c27 0x199441a8a149c2f)) (q (w 0x1c7431d89f91436 0x187a70cc6ff0e42 0x97437b878d0052 0x285417186650df2) (w 0x270c65784af116a 0x30bc2878db30a62 0x13842f0823b1c32 0x15cc4a8849d13ce))) (q (q (w 0x28bc53685e70bd6 0x85c1da8809101e 0x28044c289d51c2e 0x75c1d880db1c26) (w 0x171c1cc87750d5e 0x1ccc393872f0e62 0x384e1cc81d7168e 0x230a70bc0f1168d)) (q (w 0x233a70cc323066a 0x386e672897b064a 0x386c4be832511a1 0x1fbc36886cf0c2a) (w 0x11f448a826104c6 0x17ac707857f09e2 0x28a453685bd0bce 0xed45a38809101e))))) (q (q (q (q (w 0x1cbc3ba86850d5e 0x384c70b88c70e66 0x9861cc81d70b8e 0x2354131caab12a1) (w 0x75c70982611c2e 0x98639987270732 0xed2278c6cb0ded 0xe64130889d1022)) (q (w 0xa1c37b426183ae 0x14643d846cf8526 0x1f4c61046d180c2 0x1ec63d0879b0fe2) (w 0x11023e9c4af0db9 0x4ec2934915868a 0x6cc0d14aab89d2 0x11a46ef41b38342))) (q (q (w 0x2b363848acc9843 0x377e0e681d911b5 0x384e39387291409 0x3c470dc0e911d5) (w 0xa6414b81a29c3b 0x2e5e1088b969c3f 0x4d45b44e218c7e 0x1fac41d858c96d3)) (q (w 0x9a4138837c8b1b 0x8f4202863c8fd7 0x1a5e15186969077 0x388e23784650c01) (w 0x346a04bc299012d 0x152c2864d1b86ae 0x10ca712c3dd0212 0x389e1ee850d004a)))) (q (q (q (w 0x38a6382870d0699 0x101a400c8011101 0x10146a34e2b8092 0x1a5634a8a929a8f) (w 0x32163ff87cf1909 0xfa2716c0e905f9 0x36b43124e2f8066 0x3241e44dad8c4e)) (q (w 0x3ec1e44e318066 0x4160fc8161020a 0x2c92506c7271419 0x153c2034e3387e2) (w 0x13847004e358a72 0x1c742708cfe9c03 0xd543f94e378b42 0x34fc6c54e3986a2))) (q (q (w 0x38ee0f483b69b17 0x293a6a7c0511a9d 0x2536509894d0646 0xee2527c0f10eb9) (w 0x20443b94c5198a2 0x38f602584088ee7 0x54271fc0f1176d 0x25345064e41823e)) (q (w 0x14bc300494d9426 0x284e2d18a0d8baa 0x2b2225cc8310971 0x20c627282ef026e) (w 0x17b2564c71d1825 0xf4625383d1184e 0x17402c87970fed 0x14dc55747978592)))))))) (q (q (q (q (q (q (q (w 0x304e61b87c0955f 0x3682613c4d50c01 0x15f42f64e4383d2 0x391e22b86de9c8b) (w 0x39261cb838d0fe1 0xbda507c10d141d 0x237439e4e4b84fa 0x393624e843291bb)) (q (w 0x189a727c5730bd9 0x1ebc68d4e518e36 0x120c23d86dc9ca7 0x205c41e858e8907) (w 0x395621f858e902f 0x20b62cb85a71059 0xf3272bc6d7140d 0x86417e4e598452))) (q (q (w 0x134c2184e5b86aa 0x19bc37d4e5d8cc6 0x90c31e4e5f8d32 0x11e424086d69cc3) (w 0x120604e805288f3 0x398e2c385791051 0x23a64dd85a911d1 0x26ee1c583950fd9)) (q (w 0x391a72ac43d1ca9 0x3672723c81708be 0x15747234d9d805a 0x2140c24e478906) (w 0x39963828624830b 0x8aa733c6590c49 0x182c7334e698d4e 0x9e64a682789ccf)))) (q (q (q (w 0xe7a563c94d158d 0x2534599439f929a 0xd964a683649667 0xd8258dc94d1635) (w 0x25341b14361929a 0xdde4a6837686c7 0x2a82005c94d0015 0x25345af4aa1929a)) (q (w 0x464a6801096bf 0x31c200ac94d0029 0x25346374c71929a 0xb6e4a682da98df) (w 0x11a623c94d188d 0x25346bd4047929a 0x36de4a68db69af7 0x382262bc94d18ad))) (q (q (w 0x25346004e09929a 0x38864a68e209803 0x1fc24a6c94d172d 0x544284b97871e) (w 0x12ec6034e6b8016 0x444314e6d898e 0x23e2737c00b002a 0x1a743134e7186d6)) (q (w 0xf32739c6710442 0x230a73ac00b002a 0x23f24abc95701e2 0x1d6247ec8bb01e2) (w 0x197c6b64e7786b2 0xd441aa87f09adb 0x154403c88e69cf3 0x22e407a88c08aa3))))) (q (q (q (q (w 0xb5c13c48c192ca 0x239e33e825d059a 0x674046816f04f1 0x240273dcb330346) (w 0x9e2480c1f10402 0x28121d2c3a7074a 0x1547264e7d9a12 0x5a726c1550bd6)) (q (w 0x5e00580150022 0x1be273fc4650869 0xbda740c4d30cfa 0xc52741c3550432) (w 0x4473a4e858e1a 0x39ae0088e6a9ceb 0x3a02743c58111f1 0xb86170867d1b56))) (q (q (w 0x36ae07080ef0689 0x2dfe1d28b7f04f1 0x1b2a468c72911a1 0xa0c1064e81897a) (w 0x16241af87568507 0x372431e437186e2 0x37261a4863a8eaf 0x3a2647a80eb11a9)) (q (w 0x20761e9805f1039 0x18ea745c2210c35 0x165c4414e8d8d82 0x130c26788829d1f) (w 0x37160f58dc49d23 0x220a749c4d90c11 0x18c6054e958bae 0x3a5e3be8cc49817)))) (q (q (q (w 0x37ea74cc6a704f1 0x20444394dfb8a2e 0x3a76397897c9d37 0x18ac31380331b85) (w 0x1cd439c897c9b87 0x3a7e06188508e6b 0x1a52605c2d51815 0x169c00a46938d26)) (q (w 0x3a6c1db46958b2e 0x3a8e00e84f69d43 0x2c6a62dcc5b02a5 0x169c7474ea587d2) (w 0x1a6c1eb86289d1f 0x9e44a68e8c9d4f 0x3aae38287491d53 0x102a5b1c32316c5))) (q (q (w 0x3ab621b843b090e 0x32f25b1cb63153d 0x220a65ec7f9079e 0x1c2c58d4eaf898e) (w 0x2d861918b609d63 0x2cec759cab11a35 0x3ad619189869677 0x85c5cd4eb78e72)) (q (w 0x3aee39789969d73 0xdba75ec6b31525 0x12d42f64ebf86be 0x13341f44ec183ce) (w 0x3b163cd89ba9d87 0x79402f82c718a1 0xc52763c8b518a3 0x293c3e443a7874e)))))) (q (q (q (q (q (w 0x3b2e26686089d93 0x33e2766c4c90df5 0x2aa468d4cf98a9e 0x3b4619a88d69d9f) (w 0xeda769c1710335 0x3b5e0f58ed5858e 0x3b6616a82cb04f1 0x3b6e2ca85a51105)) (q (w 0x2e5a666c2c71999 0x3a3413c4b978712 0xe9418a870d05da 0xf5c73287669dbb) (w 0x2622732c71b0d4a 0xcd446c4edf8646 0x12a625488169dc3 0x17aa771c5530c0d))) (q (q (w 0x1812426c6d7109a 0x373a772c48f090e 0x19cc6e74ee78cce 0x3ba635f863e9b9f) (w 0x3bae4bc854f12e5 0xb6a776c28f0455 0x18aa1e0c3c1178e 0x39a638d86251cd2)) (q (w 0x3bbe4fc86511429 0x3bc61ef82290c55 0x1bea026c04d0c79 0xb6c1eb8c01097a) (w 0x3bce31386250e8e 0x3bca6a5c71b1a95 0x1c6c5e587690e0a 0x8946b64ef38d32)))) (q (q (q (w 0x20c0b24d6d87be 0x18a44fc40838312 0x3bd61578b8282cb 0x8c277bcdc90c79) (w 0x1c6c4fc4ef98062 0x3bce3378ef29df7 0xbf272fc4d31cbd 0x1b041b14efd9116)) (q (w 0x1da416d4eff8dea 0x1da61fb8ee885b7 0x1bea595c3d71655 0x1afc6034ee98d3e) (w 0x3c0e35082789e03 0x1bea68bc6bf1a2d 0x189c2138f05850e 0x109e3368b711b5a))) (q (q (w 0x3c166d68f050c4d 0x3c1e6d682870c4d 0x3c263a3859d0edd 0x9e2785c3250aad) (w 0x3c3638287491892 0x2dc43138c211bad 0x1ddc3898bcb0e0a 0x6fa5e5c66d0d32)) (q (w 0x196466e4f0f874a 0x3af635a8ebc99bb 0x1b6a74cc7491d31 0x16c43b34f118d1e) (w 0x11944424f138d4a 0x1dac74c876c9e2b 0xcf41be4e999666 0x3c5678a87669e2f))))) (q (q (q (q (w 0x39a21d3c23f074d 0xb0473c4f1987d2 0x132c04784749e37 0x3c7635283d70b62) (w 0x3c7e0f58a5f0771 0x15b606b856d09d9 0x3c8617687a7069a 0x25a5fbc02f17ed)) (q (w 0x14dc702409788e6 0x2da629a8b689c0b 0x3a9a71bc52f1c6d 0x198c3b44ea78cde) (w 0x34ee38a8d3a8ed3 0x284a6ecc77d1bb1 0x1c546e74a1383e2 0x33e63c18cf89b9f))) (q (q (w 0x397a778c7231de1 0x198c68b4e5f8efa 0x3c4e38d8f129a2f 0x1a4a74cc71b1d31) (w 0x397c69346938d06 0x109e38a84269a4f 0x302a5f3cbe71c8d 0x1de47734c0b83da)) (q (w 0xb0471d4e478e26 0x2aa43098b9a9e47 0x184e3e48a6109ee 0x3c9639c8edf16b5) (w 0x1dac3b687491e05 0x1cc47924f039666 0x79402f81549e4b 0x3c967928a9e9e4f)))) (q (q (q (w 0x3a52794c7090629 0x2f5c5bf4e958ba2 0x12ec0054bd7874a 0x76c0a84f2b898e) (w 0x78c0f488b89e5b 0x3cc635a88949e5f 0x315a799c7771a71 0xb043f94f358d56)) (q (w 0xa3c6d64f37858a 0x15c279cc60b19ba 0x191c502417782ee 0x307c0a8464793fa) (w 0x540058212983f 0x1bfc3b54f3b8022 0x15243a24f3d8e0a 0x392479887f09e7f))) (q (q (w 0x3cc678d835106aa 0x109a442c7471109 0x182c79987770d32 0x3d0e26186009e83) (w 0x3d162cc85ab1ce9 0x3d1e08084e51545 0x5427a4c5731699 0x4942f58a25944a)) (q (w 0xc42864f4b8b82 0x3d3e1f387ad1e9b 0x24445c38e950c05 0x266c4f8878103ee) (w 0x73426a88b483ef 0x16842a181f70c12 0x70c4cd89f10f02 0x7de6148154839b))))))) (q (q (q (q (q (q (w 0x2e1e1da8f1b076d 0x150c6f04c299c92 0x175c05181be9bc3 0x16542d2882a9e37) (w 0x182c32e86bc9ea3 0xe76133839c9ea7 0x3d562cc85ab1105 0x220a155c2ab04f1)) (q (w 0x2fee383874717f6 0x5a7abc399168d 0x5e2d785990b56 0x1eb27acc2c51c91) (w 0x23aa7adc60b044a 0x29a27aec5a10b52 0xee2534c2130792 0xfaa7acc3b51eb2))) (q (q (w 0x97c73c4f5f88c2 0x26c2614cc291eb2 0x9f41dc4f598202 0x3cfa13ec35505fa) (w 0x13942854f618cce 0x3d9678188e29ec7 0x3452480c90111c9 0x7fc68a4f6783ea)) (q (w 0x4400a83c69a2b 0x3da61f383e108a2 0x31bc00a83cb0a25 0x31be22880110016) (w 0x38ea7b5c1e911b9 0x12bc6654f6d9c92 0x214c2f54ccb9b6a 0xeec3ca839e9edf)))) (q (q (q (w 0x7946aa4f7183fa 0x3dd619189549ee7 0x26a27bbc33112a9 0x18e27bccdb5195a) (w 0x1906382864104a2 0x231c28c87bd01f1 0x1ef6251882681f3 0x308a73dc1ed1cf5)) (q (w 0x2fbe70785eb17de 0x2eea611c2c71149 0xc543b5876705da 0x27405c4bbb9e52) (w 0xf2c1e38d989ef7 0x44005801508a2 0x18246e8886f099a 0x1df42a385a11516))) (q (q (w 0x219e3f988668a8f 0xc52545c3eb1b31 0x1c6c66e4f7d85de 0x19bc6c88d2099bb) (w 0x364638e869907b6 0x16647bfc4e30a15 0x7c1064f818e3a 0x3ce632c8f38803f)) (q (w 0x17c4e14f838d32 0xd5c4714f85916a 0x44c2894f8792da 0x5400580110796) (w 0x1c743528f6908a2 0x3e2e33c8f3e9f13 0x2dc277ecefd02a9 0x11246854f8d8a02))))) (q (q (q (q (w 0x33127c7c35701d2 0x1afc2808f690e8e 0x3ccc34c8ce519be 0x540894f918e3a) (w 0x81610285469f27 0x1334637800b1f25 0x37543048dd110de 0x168438e8373077a)) (q (w 0x1c1c2854205840a 0x1c7467f8a8a8a8f 0x19ac6b84a8b8b42 0x374606381129ae3) (w 0x2a346cb87051aa5 0x354e3368699198a 0x1a7c6cbc7071515 0x1c741028cef0ed6))) (q (q (w 0xef430442058b42 0x3e4e3b58f151bab 0x142c6b98dd51841 0x8147c987071516) (w 0x365a102c5a10e3a 0x168438e8f151ae6 0x168438e85149843 0x11441e545158a8a)) (q (w 0x129c2c185ec9ae7 0xb4e16982789b2f 0x37561ed854b0a15 0x151e38e85470ed5) (w 0x2e5a7c9c54b1a41 0x3e561dc83b5058a 0x18b2708ce110b21 0x15dc5f14f978e16)))) (q (q (q (w 0x1dd25f1c5eb0bce 0x1dfc6b1439b8736 0x39f673e89889ac7 0x152c03c86770875) (w 0x1a1472b4f9987b6 0x32b439e4e578d06 0x209c73c8f94995b 0x3e761ab88dc9f37)) (q (w 0x3e7e33b83db0869 0x1af27d0c09d105d 0x19544e34fa38cee 0x260c32a89729f4b) (w 0x119423086249f4f 0x392c1dc4fa989b6 0x3e967d28a189c97 0x271a7d5c00b0795))) (q (q (w 0x44a7d6ca050c9a 0x4246c94faf8192 0x10ec02484309f63 0x2a4654888d89f67) (w 0x2a6dcc3571b71 0x3e727dac4bd0992 0x7fc6134f9d83b6 0x3ede12a843a984f)) (q (w 0x37327dcc4930379 0x1e826e6c70b0cd6 0x1dba073c0e7177a 0x1e7c3fa4bbd88d6) (w 0x1fba7dec2c91f77 0x19ac31e47ef893e 0x12bc72b4fbf87f6 0xc8c4a54a07940e)))))) (q (q (q (q (q (w 0x395e1ac8b569297 0x149243cc8790e79 0x282a7e0c4e10a5e 0x25fc50887271296) (w 0x2bbe35f8aee9297 0x395e0e783991cad 0x5427c8c7771f21 0x199c31c4fc381e2)) (q (w 0x3f1e39889c89f8b 0x110c26486cb0d9d 0x15ec07c4fc984d2 0x231c3cd88291cc6) (w 0x17442c9860081f3 0x14347d8850a8af7 0x3d0e2eb8f429cc7 0x34662eb8d190c01))) (q (q (w 0x143c26f80c917e9 0x138c30081bb037e 0xf6c68c8f690ba2 0x1e4a5fac3e707c2) (w 0x176c2044793864a 0x379268cc5270a52 0x6340bc4fb18b0a 0x3f2e0d780cf0682)) (q (w 0xa64149818b006d 0x107c21283c904da 0x1c6c2928d3f0d56 0x6bc7e5876b0eda) (w 0x21bc26f4299819e 0x3c5220fc447089a 0x1d1c20f84d319da 0xa646c6441f8b2a)))) (q (q (q (w 0x3f362738d6f10df 0x2a3c20fc4e3083d 0x6bc6c64fcf93aa 0x180c79289e71ade) (w 0x1ba452b4fd18b2a 0x3a6c36d4fd389be 0x134c6e78f149d37 0x11347e98fd58e26)) (q (w 0x16543898767088e 0x17fc7e88fd38e8e 0x3f462ca860303ea 0x27aa20fc71d083d) (w 0x1cac6c68fd78e4e 0x165430181af1fa2 0x6bc6b78fd6835f 0x27aa0d7cfd10e56))) (q (q (w 0x3f46393818d1ade 0xb1c32788790dbd 0x9ac43789dd13ca 0x1c6c34786ab0ae2) (w 0x3f443b5876d0e02 0x180c3a384470412 0x134c79281af093a 0xec42ca85ff09aa)) (q (w 0xa6413a817884d7 0x35bc13ac527019e 0x6bc3a3844709ce 0x180c0fd85ff09a6) (w 0xc844a141fb8b2a 0x7ec792872d12ee 0x3c947eb41fb84d6 0x134c13a860284d7))))) (q (q (q (q (w 0xa6429342758bfe 0x35bc13a8201123a 0x111c0fd826b09ce 0x134c0d786030e8e) (w 0x22c20fdc5950bfe 0x38142ff84d50e52 0x17fc26a81fb1156 0x37ca0fdcf250b2a)) (q (w 0x277a13acd8d026a 0x9d47eb42998e52 0x84413c42759e4a 0x514204863b1892) (w 0x1b8c6c685251a7e 0x3cf43b686a10dd2 0x139c6b78175031a 0x6bc2ff8603089a))) (q (q (w 0x5d62ca8747159e 0x6bc301820904d6 0x17fc26c827503f6 0xc6c45f486f8b2a) (w 0x363469f80cf028a 0x6bc46584e71ade 0x21e613a886f1e4a 0x1b8c458c3130c75)) (q (w 0x51479e876d0dd2 0x363469f80cf1f96 0x11342738d6f1b16 0x165430181af0bfe) (w 0x194c1e98a749b17 0x22ac4ee89b900be 0x80446088791b16 0x3a5c26c886f0e3e)))) (q (q (q (w 0x127430181c30e8e 0x9d479285950bfe 0x9f44dd465383f6 0xc5c4af471f9f3a) (w 0x17402c879b0e3e 0x1f443d7815517e6 0x37e444089431022 0x23b432a8db501d6)) (q (w 0x26944f089e51372 0x3c944c889071196 0x9b438d86aa81d7 0x3f2c0bc876b0eda) (w 0x3ac6b78d8d019e 0x194c26f820703fe 0x111c22681fb04ea 0x180c0e185ff0e8e))) (q (q (w 0x1aaa075c1af0b2a 0x1db4136871b1b16 0x33c7e581790ed6 0x180c3a384471b1a) (w 0x7ee6b781af0b2a 0x7ec0ff817509bd 0x17fc3018447089a 0x13647e941758b2a)) (q (w 0x21cc4088d5e83f7 0x27ac32586b10dae 0x81c69d899113be 0x7ec26f86ab13ca) (w 0x1d9c1a7868f052e 0x232c4dc87130ed6 0x11340ba89e7120e 0x12743018747088e)))))))))) (q (q (q (q (q (q (w 0x3c940d785950bfe 0x3f344f341fb81d6 0x7ec2698fd5125e 0x17fc3018747088e) (w 0x7ee0758f250b2a 0x261213acae713cd 0x5646c644df8e66 0x3c9407581fb04ea)) (q (w 0x2a3a075c5950c06 0x27647e5876b0e4e 0x5d4101841f1b1a 0x180c2ff87471ade) (w 0x27220bac0eb0b2a 0x194e20f81fb8e56 0x16542ff86030406 0x62a101c17501d6))) (q (q (w 0x34a44af857106ce 0x16543a3872b09c6 0x21be39389d88e3f 0x1d1c4ae876b0e3e) (w 0x5d42ca8603035e 0x3ebc2b8471f81d6 0x1c742718d2919fe 0x7fc38f82f503f6)) (q (w 0x17fc3a382030ca6 0x5d407585950c06 0x15c41a0818a82eb 0x16543a384e31a52) (w 0x3c5433a89408317 0x1d9c2ff87450dd2 0x2a3c3b5818b13aa 0x1654301874702ea)))) (q (q (q (w 0xdf20bac0eb035e 0x13541de8209149a 0x16542238e0b0ed6 0x25d20c5c4d30e8e) (w 0x1cac39689c91556 0xd040c681790316 0x107c0d786030ae2 0x17fc0ba80eb09aa)) (q (w 0x62e3a385950ed6 0x373c4e4872b1f9d 0x1d1c78a818b09ce 0x5d426984d5083e) (w 0x62e07585950bfe 0x107c0c5886f151d 0x17fc075817509aa 0x31ec20d40eb8b2a))) (q (q (w 0x21fc3e8882102a6 0x1c9c4cf41759102 0x346c5588bb68317 0x6be3938932831b) (w 0x267c4898a211311 0x80e18d895083f7 0xfd42924341863e 0x38dc0898d28877b)) (q (w 0x287220fc4e10a5e 0x1c9c4e346539806 0x1c7e393896a8dd3 0x36b243cc72711b1) (w 0xef24aec6270522 0xf2a1dec5d30a6e 0xef464c8aab0d16 0x174c29b84bb07ea))))) (q (q (q (q (w 0x277e18d8cb892bf 0x174c65843418682 0x311c72e49e58a6e 0x2c5048e6f078e) (w 0x282629b8011002a 0x39d2510c70b0a49 0xf1c7004a4d899e 0x20ac008801508a2)) (q (w 0x34aa53ac4cf1c12 0x1ccc4284ae78ba6 0x3ae2e780ea98f7 0x3bc0aa801d09f1) (w 0x212453088530fa2 0xf6c33b8628803b 0x50c09d83c69963 0x29261af8a489a57))) (q (q (w 0x27ba6b7c729132d 0xa412e4d8b8e52 0x18e26fcc2250c56 0x142a704c60b0cb6) (w 0x19947554e0b8b3e 0x7860f08cc89cdf 0x12de15f82c1096d 0x13a4177813b01b1)) (q (w 0xf241e585249d2f 0x3c5619a83cc9d57 0x1a227cec78d0df5 0x982344c7f310be) (w 0x196c315485f86ae 0x3f2e1ac82609f5f 0x18f27e6c35905f1 0xfec7e7c211042a)))) (q (q (q (w 0x1e0c69c49239246 0x18ac68e8b709fa3 0x3c5268ec66d0e2a 0x3c5600780090026) (w 0x22f27e9c6690799 0x337278ac92f1e2a 0x1cb44284cdd8d32 0x84400787569fab)) (q (w 0xc847ea4757842a 0x3c0048013122e 0x3f6e1c88b469fb3 0x3c527eec4a71525) (w 0x13d245ec8bd1fb2 0x1c0453e40e581ca 0x83c33786bc9e2b 0x10242964fd9842a))) (q (q (w 0x3f8624384089fbf 0x18ce10a820f0c65 0x360a7f1c73710c5 0x3a843e94d8394da) (w 0x3a8663a8e488fa7 0x1cdc42883230799 0x3f9e39788629fcb 0x1d4a60fcc1f0e79)) (q (w 0x2aa46364ab99572 0x196c6e48b049fd3 0x8443668ef69b93 0x180a108c26f042a) (w 0x3f4c108426f88c6 0x84600780090026 0x3c00480131fc5 0x245c108832310a2)))))) (q (q (q (q (w 0x846009800f0012 0x6446778ca70a8d 0x225c61081130c12 0x1cdc42845478b42) (w 0x173c2c986029843 0xb1c0f283b89fa7 0x3f567ea89b09fc7 0x1142772cee5080d)) (q (w 0x151a7f5c59f0b26 0x6bc4d84fed8a5e 0x4c004800f0422 0x8460a08bd6835f) (w 0x20ba5ebc7271361 0xe9c5994fef8e4e 0xf327f8cacd0eda 0x19a45344ff3862e))) (q (q (w 0x20bc0d783cd1fce 0x26c2534c82f18f6 0x1e82534ca691fde 0x1b22070c0e101de) (w 0x31ee31e8639056a 0x142a7f3c533196d 0x1c942854ff58a5e 0x2f0e06d8bc29fef)) (q (w 0x3fe633987151635 0x2dda7fdc5490a15 0x2dde70f862d051e 0x34fa7fec5d31a7d) (w 0x3c43d44fff8b9e 0x8ac01384348f53 0x2c6c312829308ca 0x1c142348bbca003)))) (q (q (w 0x4242884bbd8dfe 0x11e401e8812a007 0x15d42578b25136a 0x3dea23cc3d30afa) (w 0xfdc649481380ca 0x133c6034b258cce 0x15fc50f4f7b8986 0x151428a8896a00b)) (q (w 0x225e79289ea8a2b 0x150446c50078a66 0x276479280f113d6 0x2872803c96b200e) (w 0x39c44cf4bb99772 0x2bba738c1e903ba 0x2f1447c50098802 0xbc5916e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1139532216055480348),(14,13023815693936053395461),(15,1315106069726666765),(17,7674638256168252850309),(31,86441664369572614550798343),(35,75264155684704446714396840),(38,8560329705973257265287),(65,3166850113202627106908418604445470220431294481),(75,130302598054029),(77,8191075032088661450767),(83,1121523314164293729),(89,3481929),(106,100067639189659),(110,168797668150216573936684183442075429158916),(112,14942245541958624911366),(114,1531274456545533971),(115,8215069157966257656968425051930630),(117,9445872500154771898583),(124,20771337599837721755763337266649415684),(130,4381493223491685054086858595696774),(138,954862087519273109),(140,8412688192242479177875),(178,74962108724252676436459620),(186,62644372528673860516952405679890702344),(187,75566055071195379099197599),(190,981885336094474395),(191,544759509646406076895413289100),(194,386605299501656585157741767432309592686596),(197,12885893184),(198,30528513220560427768061972),(199,62870636581021727692275848),(201,66800826099900788803485832),(215,1335409),(217,67405731857672160349945996),(230,5132063712366074191956375471661081),(233,1441187618040832017),(234,711654512695975969),(240,4612122919271846354961),(251,4464580457792821952520),(253,96721149938636640500547616),(257,136352395354232),(258,5192923325111779756711258466295988),(262,1315106069726666756),(264,4503227301542266204636248473313425),(265,124804368744580),(270,9335097462319832735908),(277,810742502202318980),(278,1265562078530797588),(279,756683907134595081),(280,1026919682362613892),(281,1026919682631049348),(288,75264192600716641195188359),(290,70126220951332925597876358),(291,131404995559591),(294,1265564827779727392),(304,4685909879624235917343),(305,136349710483510),(307,1806001728584532012),(309,1753209),(311,77379554490087315038904480),(313,187470759501844),(314,117658012811350),(315,1121523314164293758),(316,102266259734690),(318,96725429056282854917668884),(321,1315106070867517444),(332,126458199482454),(340,176475173322772),(341,860289795288826018),(344,1873533183140954144),(345,1265547233580154912),(353,1248986025796747394734326425294449235749904430),(361,8892168410377017901201),(365,633901773564567400001813487778),(366,77380587593332631719485585),(368,348489191385925354324619846342153684394153),(370,869292043318198288),(377,837769598330101906),(383,29319845686869884097691656),(384,102266796662933),(398,4295409688),(416,1581239),(418,1842008532686258180),(420,131957435981998),(421,1099002567986733211),(425,1711436584052072507),(429,1711436584052072493),(432,869298643609600157),(433,1139516821281816738),(434,851279847053607069),(439,562996686692261913),(440,563009332753899549),(442,13422485576),(443,1139514621721690274),(447,9298023808193998979227),(448,1135012671898681500),(449,1139528917520195737),(450,125358688354404),(461,14093884489946221633567),(462,311992928758686608703401328670),(463,869299742987010207),(466,860288145685758111),(467,8523220018653901873302),(468,7748447747163028619411),(469,105565935550622),(471,12215189607),(478,1013428127752904905),(480,348490686990447881973653780134568473649309),(481,186922681524277),(482,12101573076292473528387),(483,887298196832829572),(484,896305396087570564),(485,950348591616016516),(486,92368775725188),(488,881519697280694527320983674912),(500,954875284611965060),(501,1026932878649892996),(502,1026937276696404100),(503,1026937276964839556),(505,12027736550504854511622),(515,963883583378350214),(516,1035941177416278150),(517,1035945575865442438),(527,626465669888815059372287918226),(531,42540346781867051207394663002489127080),(544,15053020595190753755202),(546,923326993851793540),(548,154485410668564),(549,932334193106534532),(551,986377388634980484),(552,119860593524899),(563,4868332964281059952614886513688712),(572,275400254543043811059959277212338185418049960224038978),(575,871608923411475773052359835680),(576,59847953106111429574983815),(577,13577312602189103489072),(596,168798831488399070400004514319924462108700),(603,17614096561584327188257083269163917359),(604,2271892347914856037619194541916176),(623,136351656697976),(630,981902380739747986),(632,596758434119235748101247860910),(633,4612194980716792684617),(646,990910679573102740),(650,77380587629365827926139028),(652,1751936540138848260),(656,14362788008),(657,122608969900183),(675,2854839791048708571917013173866690975930400900),(680,8892344063958369771673),(694,117661972979867),(701,68010158000121807321170079),(710,2150173130585465956269840052797468),(734,12986944727088862855199),(738,12986944721041146249247),(742,2555846082063747991168796903096350),(774,15436906723),(777,84930913099093473694523412),(781,9335097462319832473764),(783,9335137999112780685444),(788,1062977070777794724),(791,1071984270166614182),(793,1099005867796832419),(794,16711139352),(795,1711436584052072501),(800,1130534363857469609),(803,1035953267077488745),(809,16644882552),(832,41210733388109899868707539066578862216),(835,1135039063399170220),(836,307042076882518952194490089516),(837,8560262142083443769477),(838,138555311210682),(841,309519165997544756919495245870),(842,1013431426018943123),(843,13503521126143398363185),(852,864776896871931929),(853,1080994217999302828),(854,131407076188334),(862,8560320698775009566884),(866,131957436235982),(867,131957436235950),(868,131957436039342),(869,131407076245678),(871,8892402627796626940069),(872,21763099804354644795244548),(884,13422764104),(886,4612194975767178092576),(911,12080586804),(922,15436529751),(934,1013428127551529110),(939,1044962121505898659),(942,229252201357332),(948,1085494517682479270),(950,1153060608667254972),(952,1387155418501259289),(953,6510967953698156456450646360850464),(969,2039961),(970,62870636653085369849487502),(971,18610672720312785016853349397329739785),(972,68725181423645),(973,1787965337157812228),(974,4612172457770383482905),(975,1751958533056086060),(976,1823994134176776196),(977,3318039),(978,9482761497898112516265),(979,9224471039422762541239),(980,3136216737647471829014),(981,15301640279),(982,8560320698775009263749),(983,3547445),(984,1753254225954763819422961832527388271059811970501207703556),(985,3318025),(986,153825244086824920865449173164300229984260),(988,3318029),(989,3481873),(990,1002765587886708778216215642178),(991,19647258394216945212899336),(992,212945636025492529259076435972),(993,1153060608666992819),(994,3350807),(997,38388006873149807557795872),(999,3514649),(1000,3547417),(1001,2292184663456931848695686485114912),(1003,3350811),(1004,37783101264017566357487648),(1005,27807507699133690547486740),(1006,3514653),(1007,3547421),(1008,3383583),(1009,3547423),(1010,3252517),(1012,1769972931565568044),(1013,864795044384989340),(1014,1783483730447679532),(1015,285857938153959657355948328153388717142769378552823852),(1016,1819512527466643500),(1017,1842030525603495980),(1020,1711436585125814325),(1021,1013431426488451100),(1024,207261498900500),(1025,614085362838499057492575682680),(1026,1026900988382969956),(1032,3547457),(1033,62871558931741709610090631),(1035,2515281263158786803703400460992540),(1036,3318087),(1038,309519165702374330993159118865),(1039,2695449),(1040,3514697),(1042,3318109),(1043,14942340130748496445506),(1044,14610298737421724516418),(1045,981901280825409620),(1046,8302030241949530955840),(1047,80273342496894),(1048,959367336615452819),(1049,186930197864468),(1050,1711436585461653564),(1051,414377898989232148),(1053,8560329705974398263431),(1055,1080944183911415920),(1057,136901412724790),(1058,963850593599782998),(1062,279807698323500492044639010848),(1063,8191075032088595030158),(1064,819735405523927094),(1066,1878060425221546052),(1067,3481957),(1071,4685909879623765975069),(1072,14462751817976295047214),(1073,1035908187637710950),(1075,277332120402588641210264829996),(1078,3481969),(1079,14228070484),(1082,8892362091552025682056),(1084,10201538584),(1085,16644751528),(1089,1117012568181407864),(1090,633901773675297423283573186764),(1091,3137917),(1092,2398355985748044578848),(1093,2531609),(1098,38387453479834795660148768),(1099,1753214),(1104,1080973868241920017),(1108,900799097895395409),(1112,8781695141208057634967),(1118,1335320),(1120,810733705034899477),(1123,548888),(1128,126454038732824),(1134,4464580475937247166496),(1136,810733703222796349),(1139,596747854320938922644857962632),(1140,9335047906772287815708),(1147,72845455256526777146785932),(1150,6641539518845151330325),(1152,8301899612812734611484),(1162,262470492037476332790507159556),(1164,4612122914324513988628),(1167,1026930674659663941),(1169,1044962120633180246),(1172,100059920719903),(1174,5111771403171449472900463378800795),(1176,138554573168781),(1182,1080989263351193705),(1189,876598),(1190,1040433780048076967),(1195,6715425574331791884309),(1196,16711606324),(1197,13023869734385554604100),(1198,604186074354943536044874989709),(1199,70125999540869394259697826),(1200,136901479956544),(1201,117658214195228),(1202,810733700538114069),(1204,1711436585461653596),(1207,1491011),(1208,1026930674659958889),(1216,7046949003121733664788),(1221,8412616117600708796470),(1228,11806208967541325561887),(1230,12214526006),(1233,77380144799411771899838671),(1235,1878069771674361916),(1236,106389641527147772022104089),(1237,972895731105456151),(1238,102762421323924269040902169),(1240,1116972980930379896),(1242,99136086640987943144554504),(1245,14610298723676822274079),(1247,235299515310100),(1256,69823657410009289765077124),(1263,12953510009),(1265,981902380337037398),(1266,9445746393866841956512),(1275,1026940575633997924),(1283,13577884560991651110985),(1284,4564081967666118052877509807964262),(1286,68010194889106355112902815),(1287,8449599696438547423365),(1289,8302003224201131188381),(1296,1022439175701061830),(1297,5132068674705623946038599567777845),(1298,1589788262325731348),(1299,125356540420196),(1300,3416421),(1301,34156213174255431426113604),(1302,27808430045344575414018068),(1303,3416445),(1304,37782916796576829731733536),(1305,4612172460519766851664),(1306,4612172460519766851616),(1307,240188176051521727687804821529),(1308,1121515615502409814),(1309,864796143829500051),(1310,3383679),(1311,73751411787513494880026761),(1312,56826191963905616159858828),(1313,7969952822025031950489),(1314,73752444949314405024301189),(1315,7969952822025367494789),(1316,1387177408263856153),(1317,1387144422915022873),(1318,8302016732800855900305),(1319,1878047777884643353),(1320,544750442628953971534915158044),(1321,563009331076177940),(1322,38387453493361538668937248),(1323,1139547611097530584),(1324,1153058409375604949),(1325,3121461),(1326,15348127970173423058976),(1327,1445708813008764960),(1328,3416405),(1329,154487558414356),(1330,73753182891143743537709225),(1331,29319845709414273399390228),(1332,80273342496881),(1333,8560329705974398525606),(1334,3514721),(1335,2892097),(1336,37783101282028116039344153),(1337,11400380605617169367072),(1338,626465669999504546960073957460),(1339,229251731456020),(1340,8523368657784919367830),(1341,3449173),(1342,9187491976835109216406),(1343,194067829268500),(1344,73752777004220180550230217),(1345,1013428127148531847),(1346,8523364128893101547655),(1347,3514709),(1348,8117540287063462060180),(1349,626466576952128180762808254664),(1350,9445872508951536042172),(1351,139104663568468),(1352,671105619348324376),(1353,262470492037476332793191841836),(1354,11806479192864883712025),(1355,7933005284632488460420),(1356,9445872513900343959613),(1357,20737630312),(1358,59848580340445931772117127),(1359,2031703),(1360,633901773675207329297907171490),(1361,9335025395928627650708),(1362,9224471039422963835027),(1363,8560262140434176327816),(1364,3416373),(1365,999917878961954963),(1366,9445872508949925167261),(1367,68010194889103605864071327),(1368,2793781),(1369,382843355278901268),(1370,7969961829224622055559),(1371,229253879201812),(1372,4612172440176049815572),(1373,1153060607593250925),(1374,4464580475937112850464),(1375,16711360638),(1376,9335052421375286984858),(1377,77380587521269540660576461),(1378,6198808639033460621332),(1379,77379554463061318557016224),(1380,9335043411426850447508),(1381,314470321470415540720478142508),(1382,1153060608667254963),(1383,9224371956933029240979),(1384,18777394174305893411925937044559413268),(1385,138555176706172),(1386,209460992057364),(1387,563000534983155732),(1388,563003283292266521),(1389,4612100396326712680473),(1390,4612100382582011887636),(1391,9445818464106941358256),(1392,7969952819276588228756),(1393,563000535318700068),(1394,176475643224084),(1395,77379554463065167384281233),(1396,14362787894),(1397,69823731201487537983512728),(1398,138555311251631),(1399,8892375605650516467910),(1400,62870599741582824055120008),(1401,4612100385331395133472),(1402,105565935476894),(1403,1044962122512515238),(1404,3579051200253008257049),(1405,9003029041896664555698),(1406,136899398647832),(1407,563003283292323869),(1408,10201260056),(1409,549702807101422341259813699608),(1410,1121523316177813670),(1411,8302007728900404797638),(1412,711652310518341665),(1413,1013430327178879174),(1414,9002984002601856041053),(1415,11806488200064138477599),(1416,11806488217657465503775),(1417,3449161),(1418,257520848090832965900827885576),(1419,279805884528888644087987830792),(1420,136899399245848),(1421,623995533130310267332200071364),(1422,117657945759768),(1423,4612122919274463854624),(1424,4612122918174146920480),(1425,229256563884092),(1426,5050891988524157447601058555199689),(1427,1139531116677685405),(1428,100065759715352),(1429,76473561146694288360972489),(1430,27808430103891370167140360),(1431,972895730300788883),(1432,14362673279),(1433,1139514621251829917),(1434,9003029041897000100023),(1435,117659959025718),(1436,9335151503865624019122),(1437,436895897461628957),(1438,117660630114368),(1439,972895730301067411),(1440,136902151159862),(1441,136903560536150),(1442,8855464076159572877366),(1443,2398355985748044546068),(1444,1531274456545533977),(1445,34155733486841473699938324),(1446,12987016787981905764384),(1447,3449113),(1448,2629913),(1449,1153058409375523029),(1450,100067437764742),(1451,4612172442925433061408),(1452,4612172442924828983328),(1453,1376343),(1454,9150553435095270719608),(1455,869296994543485073),(1456,136900540088407),(1457,1384535),(1458,1950076232515354632),(1459,12987016787982039646225),(1460,999917329071923353),(1461,100067638763572),(1462,1445673074249875476),(1463,77379554463065167451390111),(1464,9187541525778134745284),(1465,58033088484012060632850457),(1466,4612122914324849532953),(1467,4949474988141426546028659145416852),(1468,14362329143),(1469,19647332181193240051105812),(1470,75868175800576053846638739),(1471,4503148070659668846165739286274198),(1472,5679589725277450111145773069705236),(1473,8781695141208258961583),(1474,109963377631304),(1475,1000352269977598010409617891360),(1476,9003029041897000100018),(1477,563000535318700052),(1478,58035080926042198874169369),(1479,8892402629997260832849),(1480,1753256),(1481,1261090910939324436),(1482,8412616117598292582454),(1483,14905446628856175190060),(1484,1753143),(1485,1387155418031357977),(1486,77380144799408473029337248),(1487,16711590014),(1488,229254349103124),(1489,3579091739247865233428),(1490,1121513963482775606),(1491,99136086640987943144570948),(1492,16711139380),(1493,1157562001888608368),(1494,77379554463061318959366301),(1495,77379554476576516559077533),(1496,15503581351),(1497,75566055071195379098968221),(1498,1261083214357930004),(1499,1531279404348022804),(1500,92917189247028),(1501,348491185511860379494719260180405955035286),(1502,1139535514053419196),(1503,14227791956),(1504,14228570196),(1505,972894630654484501),(1506,544750442665820433685583986704),(1507,75564874335441879278280861),(1508,1013431976379195542),(1509,76473745654667421163258044),(1510,1044962122310688903),(1511,14647012062339038109700),(1512,73753035317191151377784965),(1513,99136086640974748669124625),(1514,1085494519158849702),(1515,1116972980930379903),(1516,5030552625516973389041000359534712),(1517,8855301943827497287845),(1518,1139534415213011092),(1519,73753367372096930460573897),(1520,76472122102460217629556876),(1521,8276094662233603991441753449431069),(1522,1130522268155822230),(1523,61147003104702867452716371966354128924),(1524,3023129),(1525,7932901679850289528979),(1526,186926976639044),(1527,65803925514002631188525785215066701853),(1528,12987079838376621940768),(1529,10330559504839942021139),(1530,22290576370456130277009228559400138798400957309078),(1531,108313439338637),(1532,65289669037080275546341511),(1533,626473529124141192270933729400),(1534,9150589481488032718968),(1535,626472621212277855036726567032),(1536,981897982156251301),(1537,136354877923448),(1538,9150553444994096554104),(1539,119860593524862),(1540,62871559003799854209179781),(1541,6383334645262242160775),(1542,12987016787981436035104),(1543,7932924193449842868350),(1544,12987070831176964505632),(1545,462799306878925532512718438117670727499780),(1546,7969961827575153287318),(1547,9150553421901131186296),(1548,2720990398430949246601245379840721467725783048),(1549,1040453574143418569),(1550,999917329072070806),(1551,4464580457792821968916),(1552,819735405523927143),(1553,756683909819277361),(1554,9482446177196128600118),(1555,68010268698602296885616785),(1556,1000352270494138392211066626080),(1557,544758603763801647820906610716),(1558,8781695141208057897161),(1559,9003002018100078477460),(1560,532355325019664381411561349136),(1561,108312969494662),(1562,99135754568056224505602065),(1563,1531274456545304595),(1564,968358042658701438),(1565,9003002018100078084165),(1566,1040449725718405270),(1567,3088713),(1568,7932955736241568268447),(1569,972895730300346391),(1570,8892371093253319286929),(1571,65894390187793823386845316),(1572,8892375605650314944687),(1573,67102393539577285327372433),(1574,19647332235236435579551764),(1575,7969961829224622252167),(1576,34154847921514998585786385),(1577,1589840494832894014),(1578,9335169515514481582200),(1579,626471413061253001856599474333),(1580,614083549412826601206813065336),(1581,257515709381282286892631638024),(1582,70126220906306276918108296),(1583,72846304000439192561197192),(1584,9150670547930928717944),(1585,604183655912936430039030988932),(1586,1139547610493493461),(1587,62870009391721022342922376),(1588,1085494517078286505),(1589,38388006895682649101434911),(1590,1387164214124249093),(1591,4949472510447885535449209307201684),(1592,4949472509843348838667799039115412),(1593,563003284097843229),(1594,122408425186410819356295234),(1595,119688342092277903713206338),(1596,1121517267924459668),(1597,8855482117502896029894),(1598,29319919473846178935898120),(1599,70126220933327874010955926),(1600,9297978721614351212598),(1601,8523368657784918950023),(1602,11400326545377130127382),(1603,7859209291242790887558),(1604,968391031363379333),(1605,70125667467947571359654023),(1606,9445854489054595850375),(1607,1945608371512672288),(1608,70125925758396699048984712),(1609,574473094970082798742581878982),(1610,73752444949314404689027219),(1611,1715924790651093024),(1612,8191327264457543311495),(1613,8301958157414907936913),(1614,62870636662092569238446220),(1615,53198639737299335484866695),(1616,4685968444011913281567),(1617,131957436063918),(1618,1139547610493493464),(1619,1067478469435760772),(1620,11806208974138261053457),(1621,75264413966151874183225470),(1622,23690420328),(1623,12986944728737324933137),(1624,8707894644217054830756),(1625,1376359),(1626,1035950524204638342),(1627,9187451443338951557268),(1628,1376377),(1629,8523368657784315240595),(1630,940904556003774102237438550069),(1631,76473782561672966145056988),(1632,2031784),(1633,9335065929974743072916),(1634,9445872513900143747292),(1635,77380144830940816776732848),(1636,4612122919271846379549),(1637,4464621025928227135520),(1638,111225344855152483302383633),(1639,63778253305456582278062212),(1640,569517707998579934010404946054),(1641,8486475169636828758163),(1642,14093884491596093440062),(1643,4612122919272651685917),(1644,229256563884124),(1645,9187550532977523703905),(1646,1139543212379906212),(1647,1121526065091354820),(1648,972895731307823254),(1649,9187519006128649724039),(1650,1121527164602982497),(1651,75264192600710592740270276),(1652,1031445275377049801),(1653,1121518367436087446),(1654,8449622216635707965641),(1655,9445872506202488479932),(1656,77380144848956865694474416),(1657,7969961830873688367239),(1658,12544240884268099248148),(1659,13134590746619634556964),(1660,9187564039927510933664),(1661,9224471042172816867506),(1662,9224493560170953719986),(1663,9003002018649834406021),(1664,9187469459386929922181),(1665,27808430103891370167156756),(1666,3579051193653321211926),(1667,55012065342198877185523846),(1668,1040457421293019305),(1669,10330613566177009647636),(1670,12544222866020157857817),(1671,77380144799411771899830473),(1672,8117540287063193264261),(1673,544997683828957251),(1674,76473450434700800018325649),(1675,1085494518957596873),(1676,569517707998579934007720591494),(1677,1387155418836803613),(1678,616566985794377865346520776836),(1679,1139528917520589001),(1680,8449581680390569533588),(1681,70126220906306276448305288),(1682,9335178530960543547549),(1683,5132046386948807711423298992128176),(1684,9335065929974743187604),(1685,7932987261437885997188),(1686,3837377668280903565332),(1687,972895731106570390),(1688,9445854496202428186825),(1689,9002984002601856114836),(1690,12986944728738600050713),(1691,9187518998432538239112),(1692,9445854496203099398360),(1693,1153058409308528856),(1694,8302007727800557535380),(1695,999917878962176135),(1696,1080994217999245484),(1697,1121518367436087431),(1698,11363757346092111798297),(1699,8523395679382683246727),(1700,9187577559523157352663),(1701,9335137996365948010660),(1702,4949482416688578056024804088381572),(1703,972895731106242695),(1704,77379554490089514531545245),(1705,633901773859782885566607753384),(1706,10330505461644010897425),(1707,8191322758109539254407),(1708,72846340893922941463986312),(1709,70126220906298579530875015),(1710,73752777004220180549836948),(1711,11806488200064943775769),(1712,11806208974138932191257),(1713,76473450484245892672528553),(1714,8449599694788474871961),(1715,9003002018649833898131),(1716,1031441426146336915),(1717,8449581680389965119635),(1718,9003051565391755419781),(1719,126456723087424),(1720,69823436013043914066174105),(1721,65894242622850078675615876),(1722,8781695141207319584934),(1723,111225344864159680946511889),(1724,1135039063399170237),(1725,75264155698215245596508328),(1726,1139547611097399497),(1727,62871706577752443885592712),(1728,72845344589573134576918664),(1729,1932166842198655008),(1730,8892362086054467592393),(1731,11806353092076257116189),(1732,534855084371945943980223701127),(1733,126458870571104),(1734,999919528296767638),(1735,1022440824767094985),(1736,76473450452711899523522708),(1737,70126147096801536703266948),(1738,72846340934460285912645768),(1739,12986944719391476154397),(1740,9335065929974743187652),(1741,1008928925903593630),(1742,98967322140813),(1743,8080475631340185878675),(1744,11806479192865823432736),(1745,991299),(1746,65289853509024612403519621),(1747,586853704731496090487578239174),(1748,131957436039345),(1749,15089819494548301324294),(1750,604186074354943536044875022504),(1751,1117003217701371920),(1752,9150490364358582894712),(1753,977398225181523992),(1754,206716307120201),(1755,1013429776953188487),(1756,11806208975238309601309),(1757,9335097462319832539309),(1758,1031442526463664276),(1759,8560320691628049768612),(1760,1071983720276877513),(1761,604184865318429938479321612437),(1762,12986944727637813633041),(1763,10330307299411780313096),(1764,75264487748623469882228902),(1765,8449599694789079015572),(1766,1040447525889581191),(1767,1153058409174278345),(1768,6641530511650326749316),(1769,136903426236500),(1770,73752924596187168736092313),(1771,954875284611965093),(1772,9335137996365679403184),(1773,544992733543440420),(1774,123314344747336099095494722),(1775,711654505246302225),(1776,77379554481078465979482257),(1777,995412079304810661),(1778,309519165702428384634585186336),(1779,16644882519),(1780,15302312036),(1781,15436070967),(1782,15436529790),(1783,117658348167263),(1784,12214845561),(1785,1491065),(1786,16644751480),(1787,16643981367),(1788,604184865318429918686031954053),(1789,16644489303),(1790,15033376864),(1791,123159664599136),(1792,1139534415213011140),(1793,8523409190731656716435),(1794,1040455223679312073),(1795,68010268423848631332905102),(1796,1121527164602982598),(1797,73752777004220180550230212),(1798,1022438075987951764),(1799,1585320401457225760),(1800,2515281262251981731506388558430236),(1801,1884281),(1802,136903559659574),(1803,25692072022796618007052313),(1804,136900539498520),(1805,7822122094977765023765),(1806,954848886466486293),(1807,8744747577974843482260),(1808,71939646596761015184359593),(1809,8744770122914773704864),(1810,990909029500002437),(1811,66498890031625530464845957),(1812,1022421581635739802),(1813,963883583378350217),(1814,11363464594522200317977),(1815,954875284611965077),(1816,7342691439533838475398),(1817,99139259521503217662427209),(1818,9187491977934352736390),(1819,1139534415213011077),(1820,15089914069593136472110),(1821,11806353092076257017881),(1822,1035941177416278159),(1823,12544240880419003080729),(1824,10330424396850718212115),(1825,96718677692073663508422681),(1826,12986944723789992796192),(1827,1139547610426384585),(1828,14905541226988472623148),(1829,96725429056286703745343520),(1830,479164099986032014745596246456036520828948),(1831,1585388571379499040),(1832,9335115478367811158180),(1833,1950105372258115613),(1834,12839492374438441771036),(1835,38388006945207401125765145),(1836,8449424029661579591814),(1837,11363649248705133256724),(1838,72846304040972138493558980),(1839,9335137994716411928752),(1840,8560329705973257527431),(1841,40546159957511018193840255936633307289),(1842,77380587552798586611278025),(1843,9003096605238333579460),(1844,626467786025566774630070681732),(1845,981897982156128310),(1846,1013429776953188478),(1847,76473819441644812828483746),(1848,6973684480670506950681),(1849,9003096601389706879145),(1850,119860593524904),(1851,14020088505352482988085),(1852,14905446628856040955950),(1853,626464157218677831915835392145),(1854,8449500591402383097910),(1855,71637415024765417651994760),(1856,8892407130296810021038),(1857,1387164214929825837),(1858,1022421581300023446),(1859,702630817612669013),(1860,9150287705672744869909),(1861,9335097462319832473769),(1862,8892375605650314879142),(1863,9150598491985956544632),(1864,9150598490336890331256),(1865,77380144799410672119316625),(1866,9150598493085333971064),(1867,968374535534575763),(1868,77380587539282836839481501),(1869,11843318662559812943920),(1870,126456052047926),(1871,819728808319303699),(1872,2576128492272046993798201755557932),(1873,1531270603892400133),(1874,41875631369449486008200261808541991044),(1875,1085493418036633764),(1876,596757225156504618829234905250),(1877,67103352950414751847989380),(1878,574473699433001609407595872390),(1879,74961702832839809687953528),(1880,623995533130310267331193438404),(1881,1535774206540029981),(1882,1135044006637436982),(1883,1135044006637437015),(1884,1387199400644091929),(1885,126456723136576),(1886,2576145827664243249198766473297964),(1887,562996686222499865),(1888,12987016787981905371153),(1889,72846082621492610465308804),(1890,2150098845719631791801134055735300),(1891,5030394144708872336056133819244564),(1892,1265558228562255897),(1893,77380144799410672119685280),(1894,77380144848956864352297136),(1895,1878047778220187677),(1896,1135044006637436952),(1897,66499000473372251483439244),(1898,11806425149670294814737),(1899,11806425167262682431505),(1900,837766848812695697),(1901,9335169517714511872120),(1902,4888635188480499354405059534512278),(1903,136900540088374),(1904,136900540088344),(1905,77380439947316950446899353),(1906,633893310308999296356407574662),(1907,9445854496202428260553),(1908,77380587593332631719747760),(1909,9187455929888497270838),(1910,851279296895164548),(1911,9150666049822886010953),(1912,8560320698774204096645),(1913,633901773564567404400195633314),(1914,8560329707621518287023),(1915,8855482117502895767718),(1916,1026919682362613909),(1917,1139547061609234532),(1918,18135842811238431282331656),(1919,42540427911505465924779328036943560866),(1920,8892407130847169839230),(1921,633901773675301922482066571421),(1922,42540245369819033059736523455644205224),(1923,604186074354943536044875063464),(1924,9335151509363181977757),(1925,75263897389754469116870839),(1926,626473528865958842727098843298),(1927,549700692145365843807275499662),(1928,13577871053491706396720),(1929,9445872513899338244253),(1930,9187582054325550309526),(1931,7084410015749225414812),(1932,42041541452770861791971978035911262340),(1933,68009715161141307633746065),(1934,9335083938325132976273),(1935,29319919473864323226796049),(1936,5071206583964293841118646878298295),(1937,96718234970215894479134745),(1938,87),(1939,10330505479785952739345),(1940,1130507972356915350),(1941,1013429776953188485),(1942,10330469431197724491796),(1943,702645111263600673),(1944,8194407950801318875095517702299680),(1945,9335174031760842088664),(1946,42041784868921391234353129650459525277),(1947,15089945617330784911409),(1948,604187585659801015770146046120),(1949,124809201172684),(1950,1153060608063275196),(1951,9445854496202495271113),(1952,5132066197616804104228883494502568),(1953,68010194893606652984156305),(1954,1139532216055480488),(1955,1139529467276009619),(1956,12987503185538090344480),(1957,29319661219429147404869652),(1958,8117540287062857785477),(1959,70126147164368727669645445),(1960,9335065932723455115348),(1961,1040457422299799716),(1962,9335169515514951745656),(1963,38385793119739175386734612),(1964,74961259836229473207877752),(1965,8560329707623531487365),(1966,1139534415614607388),(1967,1026935627428962436),(1968,9445854496202428162249),(1969,9003002018649834291347),(1970,42540427918934616874823583374862893084),(1971,76473450434700800018342033),(1972,1031444175731146949),(1973,36573843402994766265679897),(1974,8194885799887723414043628885344281),(1975,1945608371646890016),(1976,515041394060900506934109675662),(1977,10330505479785952755729),(1978,16711606398),(1979,16711688318),(1980,36574175444402937182822425),(1981,1013429776952729726),(1982,855784545655636115),(1983,9003002020299303198916),(1984,1139531116745236676),(1985,626471413245770012427306827944),(1986,9150485859658302169097),(1987,7084369465202650300469),(1988,42041642864817066882996140408101372056),(1989,9445854496203099250889),(1990,616565474747797338796618096853),(1991,3578961113414436593686),(1992,76473745654668521815842913),(1993,8449568167941815607444),(1994,1000352269977598010409483690016),(1995,9003074083390563582116),(1996,8449568166842304110745),(1997,3568273057008844520987282489614878585668354080),(1998,5111781311226195035393528786583728),(1999,69218862422772157221511304),(2000,5866722220709424169086),(2001,8449626716386238996644),(2002,1080973870188404841),(2003,8855337975369738035254),(2004,4949502224636011730346007116497096),(2005,65894242622850079749456006),(2006,1035937873914699881),(2007,75264635322576059558822052),(2008,309519165702428374188352077853),(2009,8560262142083443753095),(2010,1085487370991116421),(2011,70125667467947571225632933),(2012,67103020836979225140650138),(2013,1373656164356964396),(2014,33853833920188962826453008),(2015,8523413693780588830886),(2016,1013431976379195590),(2017,10330559516384881221654),(2018,9187550532427432140998),(2019,117661972291668),(2020,72846340956972236735357093),(2021,4686035998006323879967),(2022,1387177409069359124),(2023,127558852591779),(2024,9187577559523090243800),(2025,77379554476576516559511712),(2026,1116992772945002628),(2027,14362288214),(2028,1085493418573504675),(2029,19647258425753687946420244),(2030,17614238560735380225243086713983975468),(2031,569519521387309359252768997510),(2032,1035942826683719814),(2033,11806425149670160539665),(2034,1121476580557750375),(2035,9187446939739324186772),(2036,1878056573507633157),(2037,1013431426489106595),(2038,2854839791048708571916710942411787318636724356),(2039,80273342496889),(2040,42540427899124553931712959405897261206),(2041,824258247410106500),(2042,73752777022235678772707524),(2043,8117540287063797563573),(2044,623997044287571273169042481348),(2045,75264635273027666491023556),(2046,8302007728900404797575),(2047,8302021240249378291847),(2048,2810226050486519311394213848618445100086001829),(2049,73752444949314404688797829),(2050,1134976381840236629),(2051,1121515616307494933),(2052,8892375605650516533455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2540410,get4 s2540410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2540410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c25dccbb912a9 0x8c2805c0350c42 0x40362858cff07b6 0x402c3398ef90a19) (w 0x3d3601a8f4c9df3 0x3be4805c3db1b25 0x3d341188717201a 0x30424680b68463)) (q (w 0x19b434d8624891b 0x402e8058d209df3 0x58405b80fd1f41 0x17646c641f383e6) (w 0x40361ac88889f43 0x2de2807cabf1439 0x95e76f825716a6 0x255476fc331133d))) (q (q (w 0x2de2809ca1d2023 0x28364fa85a3141a 0x40564178fff16f1 0x3dec271850f0202) (w 0x3d341918989141a 0x23e445b85450b46 0x7a40ed81e513ea 0x405280bc7170386)) (q (w 0x142c2878bf5018e 0x24cc2fd8f7b09c6 0x7d43c185450e2e 0x11c47b14bf593ea) (w 0x27404c8bf7105e 0x2fd405f80c1141a 0x7d42a287170466 0x20d44fe447193ea)))) (q (q (q (w 0x3f8c45b84710442 0x1ebc1c388091126 0x262417b88891552 0x85c191825504a6) (w 0x286446c901705ea 0x1de450f83590f06 0x39da238c25713ea 0x15cc3d786911126)) (q (w 0x8947a682f713fa 0x286450f835908e2 0x27d42a287830ef2 0x3f9a238c257042e) (w 0xc444b888989c2 0x28364ec8a1d006a 0x1b541e78b0d0bd9 0x215c3228cf70c32))) (q (q (w 0x18663ff8a6d0ffa 0x23e467585b917c5 0xe247a381390fe6 0xc8c5428989105e) (w 0x26cc5088619140a 0xb043ff8a6d0e2e 0x27ac2708533058a 0x3f8c45b8a0d1e4a)) (q (w 0x405c10b83b9076a 0x1e3c554880911b2 0x11c42f083b10d9a 0x255480782572026) (w 0x18664ec8a1d1772 0x302c4e38f27116d 0x36c119882f156a 0x138463c8f4d1e8e))))) (q (q (q (q (w 0x23e444b85af0a66 0x1b343c7861906ae 0x236412b83b105ea 0x403c80984710bc2) (w 0x27f44ec8a1d12aa 0x18663ff87cf1772 0x20ba36acb6113d5 0x271a3fec139027e)) (q (w 0x33ac53c85b9195e 0x1fa43fb82c90ffa 0x14cc508823304f6 0xc47f34a0d89c2) (w 0x17aa586c4e1006a 0x14a42dc86ad171e 0x2834134829319d6 0xe2458682330ffa))) (q (q (w 0x14cc27083231312 0x286433d82f50daa 0x390c1dc829f057a 0x202430c8bab06b2) (w 0x405c3ff8aa914da 0x404c23888d904ae 0x28745dc8955201e 0x36c17d447193b2)) (q (w 0x23e48038aa28c33 0xd641ab80db143e 0x85c17a82f705f6 0x287c69288f88d5b) (w 0x1c1c17b835906ae 0x8cc149828f0d5a 0x1432356c2f5042e 0x287c47c90070b5e)))) (q (q (q (w 0xbdc17d835906ae 0x1ab401a803105ea 0x2ee4809821708e2 0x2de2238c9d9143a) (w 0x176c60346ad8ffa 0x31e46758d330ac2 0x1b5638b853309c2 0x44c21d8cdf19a5)) (q (w 0x142c2d6846308de 0x176c2ec8c071ed2 0x138467586d504aa 0x1ab439c89eb0a66) (w 0x19d480782f50e2e 0x11c411283231312 0x28744ec8bb912aa 0x27f43228d2c88e3))) (q (q (w 0xf3c63c80db19d2 0x1c5c29984e10a16 0x5444d584148ceb 0x214c42587d11626) (w 0x271c32584af0bd6 0xf3c63c80db0cea 0x1c5c29984e10a16 0x1ab613486c88ceb)) (q (w 0x2c1431f8233092a 0x19d45028669080a 0x20bc6a18d4f0b72 0x14cc2708b0d1e8e) (w 0x2eac4fa8b6113d6 0xbd410b87790eee 0x23640e785af0e9e 0x255450e8edf04ae)))))) (q (q (q (q (q (w 0x403212bc913201e 0x73c19186759252 0x95c50f8331133e 0x23644aa8a1d042e) (w 0x7ea12bc913201e 0xbf455488090646 0x85c198899f06ae 0x244c46c81c501d2)) (q (w 0x403c238825711f2 0x276450e8bb912aa 0xbec0918c8483f7 0xef4603425781d2) (w 0x14c42708a810b26 0x30f4063882e88e3 0xc46f98e13189e 0x1b5627085311b7a))) (q (q (w 0x3eb4305883b12a9 0x320c70949ab8c86 0x3da47058c06941b 0x1c8427085d30b9e) (w 0x2554112882e96c3 0xd1c18a49ab9356 0xbbc552823b04f2 0x8846f8813b1892)) (q (w 0x3e944d5860b12aa 0x190c39089331f5a 0x2ee61118954971f 0x276439e86d5171d) (w 0x310c0a846d583f6 0x2a425c7c1dd1c9a 0x36f406d821705f6 0xff45c74a9193b2)))) (q (q (q (w 0x43c08188f9105e 0x11c44fa861912d6 0x1f443d78a6d1522 0x85c36a888110fe) (w 0x33a41ed85310e42 0x27646de803101b6 0x25ac40086d488e3 0x186606d82171772)) (q (w 0xd461c8b610a4d 0x1c8430c85350a22 0x37b2400c9d909c2 0x179c2dc8b6913a2) (w 0x70c36a887f14da 0x143c2b9893302c2 0x14d428880351872 0x276430c872109c2))) (q (q (w 0x2552400c80113ea 0x3da2400c80104aa 0x27442948561091e 0x12542924a9189c2) (w 0x332c50c4b618c72 0x2ee66958df2971f 0xd40fd8be39266 0x1c8430c84e10a22)) (q (w 0xb8c4aa4bf593b2 0x1bcc172878c97ef 0x14aa172c6cd0dee 0xb92605c491092a) (w 0x384a172c8b7098a 0x143c01a8bf51522 0x1c8427089330a22 0x2fd60fd861913b2))))) (q (q (q (q (w 0x129c2ad80c31229 0x20bc02c805d093e 0x101420c84151802 0x284429683f10802) (w 0x384c01a83cf1366 0x2fd429789f507c2 0x11c44e3880111b2 0x24560fd89d909c2)) (q (w 0xdcc4b58e2d11f1 0x25aa1b9c34f06da 0xc0e388830305ee 0xaf424e86fb0ebe) (w 0x7a455e8b8f0bd6 0x85c1a78373133e 0x1bdc36782d286e7 0x176c48981d1171e))) (q (q (w 0x1d1c7b484950912 0x29b41b9876f0e92 0x1b54440887f0f5e 0x271c39084e11266) (w 0x7ec40088d908e2 0x188c30e852f13ea 0x2fd42dc89d90a02 0xb9624a82e485a7)) (q (w 0x1bec0ce81fd0f19 0x17ac2c2849d11f2 0x176448981d10bce 0x2fdc1728c010ad6) (w 0x287c2dc88b713ea 0xc9c18d892c86e7 0x244c4cf8955033a 0x7740e881e911f2)))) (q (q (q (w 0x1cec1b98b8f0386 0xf3c61a86230c3a 0x25aa0cec9f50b72 0x26d40a68e7105fa) (w 0x5361a78a19171e 0xb9460085690605 0x29b40ce834f029a 0x1b54440887f0f5e)) (q (w 0x22dc48a85b905a6 0x138439d8217186a 0x186423889c70e42 0x27d40fd880111b2) (w 0xf8430e83cf0a5e 0x2fd44ec85010c46 0x3c041788b88829b 0x6765ea8639129a))) (q (q (w 0x2b3c0b9870901b1 0x67428d84011802 0x25ac17d80e911f2 0x26ac4aa82230442) (w 0x20840a68fad1f4a 0x1b54440887f0f5e 0x85c30e83e10a02 0x1864238872109c2)) (q (w 0x2fd40fd880111b2 0x336443b414d93b2 0x1a3c34c8a1f0daa 0x18643908c2f0ae6) (w 0x384a0cec9d9029a 0x534390819d1cce 0x6fa0cec9d903f6 0x14b405184871ee2))))))) (q (q (q (q (q (q (w 0x244c2d6859b180e 0x74445b85b911f2 0x3b042f281c303ba 0x21fc4cf8a6d0bda) (w 0x28646da84af1ef2 0x5346178573033a 0x186439084e11266 0x200446c8471138e)) (q (w 0x2fd429789f503f6 0x8844aa414d93b2 0x176c05181bf073e 0x267c2d6859b180e) (w 0x7a447c8913116e 0x70c0ee81d103ce 0x27d440088d91266 0x18846178bf50a5e))) (q (q (w 0x18644ec8721029a 0x19c45a68a18833b 0x1b5443f8a6d12aa 0x14bc4fa8471138e) (w 0x1884617857317ea 0x18644ec8721029a 0x4ec607414d833a 0xb4e39481fa833b)) (q (w 0x147c0fd872d1cf9 0x5361698bf5029a 0x2552026c04d0489 0x166c005414d829a) (w 0x100458342d38b5a 0xc0e05d88b685cb 0x149a1b9c74d1801 0xc52238c4e10b9e)))) (q (q (q (w 0x267c1d686750476 0x5ec0d181c30402 0x244c417840901b2 0xa4460083d5141a) (w 0x1754134826d051e 0x149c4b58233091e 0x1c0c39285070a52 0x34a450f8035042e)) (q (w 0x318a06cc47109c2 0x11c406c8d3306e6 0x384a06cc03509c2 0x7ca0bdc4e114f2) (w 0x77445b88d900e6 0x6cc47c8cc903c2 0x16e42ee8287051e 0x149c4b58233143e))) (q (q (w 0x141c221844708da 0x318c1f587250e3a 0x138406c89f502f6 0xd44998bb9006a) (w 0x292c61a8bc481b3 0x220443f87af1042 0x8cc4cf828f0e7a 0xf3c18b831b12d6)) (q (w 0xc6c1d6417b806a 0x20bc17781b3862a 0x14b4134826d080a 0x8ec18b85dd0466) (w 0x1cb44c48e1302f6 0x110c223846d17c6 0x271c4b883eb13ea 0x14c4297850111b2))))) (q (q (q (q (w 0xd427080d90a6a 0x262411d81b281b3 0x23e4134826d04ae 0x32c4b5823311b2) (w 0x20bc64380fd0202 0x85c4998529080a 0x364282803509c2 0x5344aa8e131226)) (q (w 0x20ba0bdc9d903f6 0x138446c80fd141a 0x27640a680d90a0a 0x6ce0fd8955006a) (w 0x33243328d63143d 0x27d423081dd171e 0x380c4e383eb0b72 0x24cc7098c3d13a2))) (q (q (w 0xe1c1ab8f6a83e7 0x8ec0f98315133e 0x404065898911f2 0x27d4417896b0e5a) (w 0x329c2ea8405190e 0x30f44e8852912e2 0x24cc0bd81b31c26 0x364282803509c2)) (q (w 0x27640fd814d12aa 0x7ec49980351772 0x15840638e0c81b3 0x92c603882f1f7e) (w 0x12f42648027008a 0xfec60d8431086e 0x24f43238531187a 0x37ca0bdc64312e2)))) (q (q (q (w 0x1c9464a41b3967e 0x92e1fd8e1283e7 0x23e44fa8aff143d 0x301c080859f0b56) (w 0x25ac2008561105e 0xc5c2948527141a 0x142c0188df3033a 0x384c27082170a22)) (q (w 0xbec5e1896884af 0x216c42b87af111e 0x25ac50f86910c2e 0x286412b87250e3a) (w 0x167c7654257842e 0x6746978c068523 0x144428580310b56 0xdce270871d1f02))) (q (q (w 0x11bc23182871f39 0x158460382330b3e 0x6742938d2f062e 0x1384288850b0062) (w 0x376a119c3730cca 0x8cc392896b06b2 0x95c39d8217133e 0xdcc50f89fd02f6)) (q (w 0x3646f98e130636 0x27640fd814d12aa 0x16bc38e85128467 0x36c1ac88f9143e) (w 0x1ebc17d82f71496 0xc6c4cf873d1102 0x138410b831712d6 0x8cc29a88d91be6)))))) (q (q (q (q (q (w 0x5344aa80d902f6 0x66206cc9d903f6 0x7ca0a6c0c7019e 0xe247dd417b89ca) (w 0x150c30041f38592 0x36439589ea8467 0xdfc0d140d983f6 0x77c1dc41fb8336)) (q (w 0x334c2a3425786ba 0x1de45a9867b0cd2 0xa1e71b8339066e 0x1f2102c7810409) (w 0x2a405d8315049e 0x8241448af5001a 0x6441be841f0fd6 0x1db45668ac70e92))) (q (q (w 0x34a42d0871d0ece 0x11842218e37194e 0x14a47008a8b08da 0x81414385270baa) (w 0x1284254407d89c2 0xa1e2e78d8c840b 0xce638a860b1f5d 0x400a1b9c3fb1cb9)) (q (w 0x166c287437f87ba 0x3484385862a8713 0x107e2a483db0ce6 0x214a119c5a30465) (w 0x14f46be44719ca6 0x12a63898efa8943 0x141e3058cab1c11 0x151e01880cb0791)))) (q (q (q (w 0x185e221844d0b69 0x25ac49a832316d5 0x311c1fa800a8c33 0x110c2458b248c3b) (w 0x34f2310cfc518f6 0xe64579462387c2 0x19d638b8f7e8c8f 0x1b3e3a28541066d)) (q (w 0x3c9a36ac4d11dd1 0x316a126c4b1049a 0x176c0a247258236 0x20062e38a548ebf) (w 0x274409f81391d55 0x216e002811290af 0xcda447cdd118c5 0x374219bc1310282))) (q (q (w 0x1f428a8fed0202 0x1f629c87791c6e 0x2f2228ac1cf161d 0xb4436549158282) (w 0x15fc279492d8de6 0x24d62028cf289e7 0x3e2a2b6c56d0695 0x1c5c7b049698e2e)) (q (w 0x24b649686fa92d7 0x382431d80511dc9 0x26ae6e7865b0c16 0x18e431d805116a9) (w 0xb441b182da936b 0xb6e25285e485a3 0x32c29385690e21 0x34438849d1818e))))) (q (q (q (q (w 0x143c28885651522 0x182c39084e113a2 0x283634d8e6681a3 0x1e6a545c1410a59) (w 0x17b2548c05d00b2 0x89442b4acd995a 0x1c7c30c8966960f 0x1fa434988608c33)) (q (w 0xa9c1a9875106b6 0x6b43ba872f090a 0x211c3f18a2f147a 0xe642f488531092) (w 0x138429242a78b8e 0x29bc7f143538a66 0x1b843b5435b9d82 0xe643ba46938ede))) (q (q (w 0x1dfc168471f8b8e 0x171c0e885ea85a3 0x197415a863c8ea3 0x1b1436483fb0c16) (w 0x1be0378cce856b 0x11d2362c4431b35 0x4022048c3d90122 0xf41f948618cb2)) (q (w 0x84201ec415083a 0x127c2f2421183da 0xfe47cf43f38b86 0x404289441580d2) (w 0x107639083db09ca 0x179627080490a51 0x350c67580c70791 0x171c69a496786a6)))) (q (q (q (w 0x2c3e2cd8bb294df 0x15c242dc00d10b5 0x3b4a5aac50b1c62 0x79c6aa4b6b8b36) (w 0x2ece63b8bee971f 0x2ee639083e7185d 0x31e25e1c7171ff5 0x13842998d0112ce)) (q (w 0x2f260ff8600978b 0x2a22e2c49f0b89 0x36cc28742b7856e 0x1b5c591886897ab) (w 0x1b22591c6910ca2 0xe4c1db4be38572 0xf746958c3c97df 0x182c32f8e8a97eb))) (q (q (w 0xbc23683e897ef 0x310e5308bb6981f 0xce2623ced112a5 0x93c12a863d0846) (w 0xaaa211c60b0ce6 0x204a144c33d0512 0x2a7c7eb42ab8996 0x232c07488ec8997)) (q (w 0x2a7e0f18cd69027 0x22e1f1808b08e9 0x321608e81211d89 0x1e6e08e81210f35) (w 0xe2e1ca838b0f3d 0x1e7e0ff85a31bc1 0x2bea643c3ff1cc1 0x2f8c31d4afb89d6)))))))) (q (q (q (q (q (q (q (w 0xea264acf210622 0xae418a43a98626 0x32525c1c23f1706 0xcf400a840717be) (w 0x182c31e83150922 0x1c1c006872305d2 0x13ac06984e909ca 0x1a1c68b8014992b)) (q (w 0x189c23583e91957 0x3c841b383050c56 0x9b400387230c16 0x13ac27484e50e0e) (w 0xc4464a863a860b 0x101a182c60b060a 0xd2409d801517be 0x18f431d83150922))) (q (q (w 0x1c441a3874b001a 0x1c8c30582e9060a 0x11ac655434784e2 0xc1c6e1862b0c4e) (w 0x1d2c1a383a90206 0xc14388834b0e92 0x1c8c174860b04da 0xd1e226868c860b)) (q (w 0xd1c3648dc110f5 0x40c0668dc30e22 0xa5c34e83090632 0x9e41138dbb0c4e) (w 0xba4305823b047e 0xd1e18280130e46 0xc1c313869d17c5 0x31c5c1831504f2)))) (q (q (q (w 0xc14009872305d2 0xd1c31d863d0922 0xa5c18443478c16 0xea639182270c4e) (w 0xc6409d84cb1be9 0xd1c1d482791706 0xba43058013060a 0x6bc66e892a860b)) (q (w 0xc5c5c84347841e 0x370c64383c68997 0x89c1d4862b0066 0xc1439182e90c16) (w 0x24ac7ec8756844f 0x1eb41e343a9835e 0x29a441f44eb8c56 0x13ac1118e58907f))) (q (q (w 0x13ae391860b060a 0xc1427580091fe5 0x2f7e2028e6089d7 0x2c1b386bf0d0d) (w 0x30cc1f283090c4e 0x1c8c30583c70066 0xd9c72c862a86cf 0x8fc11382791712)) (q (w 0x18f468486391f9e 0x13ac182872305d2 0xd9e30584cb17be 0x8fc74687610d0d) (w 0x2e2427382790e22 0x370c1f283090016 0xf24114862b0c4e 0xc1439182e9044e))))) (q (q (q (q (w 0xfec3058bdf09d6 0x89e26583670802 0x2410786331a99 0x13ac1b383fb044e) (w 0x1c8c30584cb17be 0xba60d7892a844f 0x3302182c4e71671 0x89c1b3c65f0cb6)) (q (w 0x1a3422686c8844f 0xdd61ba89b88997 0x2ea275c1cf11b5 0x1892319c0a30986) (w 0x1e6446f47239ed2 0x1c8a3b0c94112a6 0x2a6c17c47238e42 0x2ce607889409537))) (q (q (w 0x1444285859b10b5 0x11b466f4c9589c6 0x9c43464cab88e6 0x167c73a4cad8692) (w 0x1c2c65b4ccf8b26 0x1b9c03d802519b6 0x198c218843709ae 0x198c21b4cd38a92)) (q (w 0x335e1e483c7107e 0x371a66cc20715cd 0x378c66e4cf381d2 0x141a67bc6991cce) (w 0x19bc72845078cb6 0x24ac10a820f0d32 0x1c8467d41af835e 0x164c2cf8882842b)))) (q (q (q (w 0x33ee0b781bc9257 0x3cca684cfd905d1 0x16847a84d178e26 0x197e32f8f5a9a53) (w 0x151a48ac5d51229 0x1c6c5954547841e 0x34b638b8f3e9657 0x345269ac1f51e35)) (q (w 0x1c846ea4d158b52 0x2a062a18a809a7b 0x3ffa577c65915dd 0x1c5477c4d4389ce) (w 0xdce29b83729a9b 0x2c3a20fc717083d 0x1dfc7794b0f89c6 0x355638d8f828eff))) (q (q (w 0x29d26a9c7151aa5 0x1a0c3444a758986 0x8c62a482308d07 0x219a344c40116c1) (w 0x1c4c7a046858d0a 0x2d863058dc890cf 0x2c92504c4511411 0x7447a54b258886)) (q (w 0x35f63908e629ac7 0x932132c265096d 0x71c041424d83ce 0x71e13282c28107) (w 0x2ada132c1d7054d 0x40454442a781e2 0x2e415680a88587 0x19344be42ad8182)))))) (q (q (q (q (q (w 0x387c0fd44b792e6 0xf5c506464d9262 0x2ade1778d9e941b 0x3a4a6cdc00b107d) (w 0x49c6d54d9f8f06 0x3912093c15502a6 0x3746854dbb894e 0x49c02e8059179e)) (q (w 0x15fc0f488290882 0x390206ec57d0aea 0x17402c83451b56 0x4ec7ef4345824e) (w 0xf7c3154dc7801a 0x19745354dc98cba 0x23c1554a6b8c16 0xd84046819e8557))) (q (q (w 0x33ba1d1c3a3073e 0x4046b34cef8efa 0x19b63368d489acf 0x9be2ea826f16dd) (w 0x25f25b7c72f1311 0x2a443f64dcf8e5a 0x126c15c86c69bab 0x100e09f8403037e)) (q (w 0x180224dc16d1c0d 0x1f22363c4c30ba6 0x38343154ddb854e 0x3786390822507ce) (w 0x2f12692cb331a49 0x19e46a44de38baa 0x254c3998eb49be3 0x2fba704ca1f1c0f)))) (q (q (q (w 0x324a5f7c1e5058e 0x31ea705c43108d2 0x2b1c6ca4e1f880e 0x1c22384ec9b2b) (w 0x19cc3858d931ff2 0x38c62d18d109c5b 0x39060b885970ae1 0x33b6271859319d9)) (q (w 0x912722c72b1435 0x8840fd4e4d880e 0x193466f8627181e 0x254a728c60b0e2a) (w 0x4002722ce451d6e 0x1c843058f5307b6 0xf5c73f86249ca7 0x39863948a029cb3))) (q (q (w 0x14a2731c5d510ad 0x161c25c4e718e16 0xffc64544b98af2 0x161e3338ce68af3) (w 0x13d2645c3e30a19 0x7c45d640e181c2 0x19b638a866c975b 0x318a673c0710875)) (q (w 0x41273ec4e112ce 0x36fa03ac3fd00ea 0x1af2082cbc30462 0x8c63858d93004e) (w 0x36fe0f1835d1f61 0x2c6a47bc08d11ed 0x36aa73fc62508de 0x2a440aa81530242))))) (q (q (q (q (w 0x17145f984411052 0x1dba2dec5bd1b76 0x197472945c58e06 0x394e23f80dc9b57) (w 0x2a322dec1d10b79 0x28846164e939aaa 0x1d2c7398ea89443 0x38f2755c60b0dfa)) (q (w 0x114430e4e3d8926 0x3ad624389e288a3 0xc9c30c4eb788ca 0xb8626982e0864f) (w 0x29ce1ab8a7305f1 0x421b6c36d0c31 0x3f4a762cd431ffa 0x14dc5104ecb8a5e))) (q (q (w 0x1df45614a2187f6 0x3b4639989fc9587 0x27da769c3a51bd1 0x27da774c5d10bae) (w 0x2772779c5db0bb2 0x1cc44ee47ab8f56 0x3bce77987aa9df3 0x1cac4fc4efb811e)) (q (w 0x65c5e34f0193ba 0x20143a58acf05e2 0x28404e89f704f2 0x23c04689250146) (w 0x1eaa0cbcefb010e 0x6fc0b68805027e 0x21c0f68197037a 0x24940468ed31df6)))) (q (q (q (w 0x201610b829a832f 0x2dd44ca83a11bd1 0x1a544fd89ed0743 0x186407d88cf0b3a) (w 0x2f1e08089cd01fe 0x1c9c4ee8a7d13f1 0x26545ba89ed0e62 0x2b041d189fd13f6)) (q (w 0x7b449289f7178e 0x3340da80a302da 0x3ec4678101139a 0xfb24eec0ff0c32) (w 0x9e414b84750852 0x1804144833d0182 0xcf634a84cf033e 0x2f821d0c3a10c31))) (q (q (w 0x27b41d089fb1666 0x273446789dd067a 0x249408080fb01fe 0x28c0b6819703da) (w 0x3be20dac1b50142 0xd844fe8a3b17d6 0x249405081b50332 0x6d60b6819703da)) (q (w 0x2f4231848913ed 0x6640cd82890ac2 0x3bcc0dc433d924a 0xe844fd43ed83da) (w 0xfb42d385b113da 0x7a463e43a1939a 0x27b42678ee887db 0x2f402a849d07da))))))) (q (q (q (q (q (q (w 0xe8c1448995016e 0x3fc46783a1033e 0xcf406d810101f6 0x24940da81b90b72) (w 0x3fe0b6819703da 0x6d609b81390709 0xc9478040ff81fe 0x233c768897b1d2e)) (q (w 0x27b42d689cd16ea 0x6542b0869513ee 0xd9430c80a30376 0x6dc0508b3313f6) (w 0x65649281ed02da 0x2dd44f685d50f55 0x40407d89cd119e 0x18644fd81950336))) (q (q (w 0x6dc05083651666 0x7b449281b50376 0x65607f816d032e 0x66c2b0846313ed) (w 0x6dc05e80c70912 0xd8405082cf037a 0x7b44928195132a 0x65607f816d032e)) (q (w 0x1c9c4fc831f144d 0x27b45ba899513fa 0x1a542d888cf13f6 0x3ec05189f7139a) (w 0x6dc2b086190202 0x67c52081990376 0x5b407f8195029a 0x11d207dc19703da)))) (q (q (q (w 0x33ea07fc4d10d3e 0x5365af82d9073e 0x10da0cacda3135d 0x320c41f419797ea) (w 0x6de0998c82836b 0x27a20ddc331129d 0xca430c41bd9c8a 0x1bfc18f82448513)) (q (w 0x199c6468ee707f6 0xb3e2a787870662 0xb6638a86730e89 0xcf60868101107d) (w 0x24621b0c10d1489 0xcc4290436581e2 0x1bf41e04385863e 0xae4740439f8e06))) (q (q (w 0xae61dd86f50df6 0x15fc07881d11459 0xae4347879c8743 0xd943b0834f073e) (w 0x254c2bf83a111f6 0x11c48b89371282 0x12845a987450dfe 0xcc418f83850a7a)) (q (w 0x6ec3c282890cf2 0xae6198893e808f 0x33ca1b2c6e51e0d 0x24fa1c2ca491116) (w 0x22fa023c331008e 0xccc023839f8662 0x39ac237892c808f 0x19e43c289e5059e))))) (q (q (q (q (w 0x2e9467c856109a6 0x25e477584d30c12 0xc7c7bb87850762 0x3ddc39981bb008e) (w 0x171c5d140478572 0xe8e2508b90859f 0xe8447d81ef0ec1 0xdc21d0c9531282)) (q (w 0x80467888df0d1e 0x1e141df83a1128a 0x24dc4a989410cf2 0xc7c02382b90746) (w 0x1e145a98b90808f 0xcc415c80470cf2 0xa24023c333073e 0xae639789fe8513))) (q (q (w 0x39020ddc2890375 0x1c9c50c43338ba2 0xe7e2cf8a8886e3 0x20fa1d0c3f90861) (w 0x1a2a1d1c1430276 0x386a1ddc66307f6 0xa621dfc61912ca 0xfdc72e42998e56)) (q (w 0x181c2b086088783 0x2cfc143861c87db 0x248a1fcc5370276 0x150c1cf44298cc6) (w 0x12863908c2e873f 0x14862bf858511d5 0x187429645d1963e 0x1b9619589368cf3)))) (q (q (q (w 0x370c3cc864d11c5 0x17ec2038bc512ea 0x30463d85f509aa 0x3f8c45381f50c66) (w 0x8f412788931022 0x395c5b087f911fe 0x34ec48d89890f1e 0x24c44c182691c32)) (q (w 0x189c146868f1ce6 0x261c1ac87150442 0x186432d860b1d16 0x17ee198896d0656) (w 0xce431383e10d0d 0x18ce32d860b0e2a 0x8545768bc5166d 0x164c271850f0602))) (q (q (w 0xd24138891b0e2a 0x2c14305865b0c76 0xcc469d878f0492 0x296c17e43019312) (w 0x1a3c06d864d8ff2 0xc0473587230c46 0x34ec4c3878f06b2 0xcc44b6832b0c32)) (q (w 0x18ec5828491042e 0xc06305865b0492 0x39ac391846f1f11 0x20ec53480d11e8e) (w 0x12441808f2512ee 0x182c1248b050c76 0xcac19a891b0cb6 0x1c42068c65f1306)))))) (q (q (q (q (q (w 0x138463c8a690196 0x1d8c79289771076 0x34431386330eb6 0x196c30587150cbe) (w 0x3464c185fb1a76 0xad42748c910a49 0xfa4534842307f6 0xc0632d860b1076)) (q (w 0xc147358d071815 0x238c0d081a301aa 0xbc4b984af15f2 0xc0400380331ada) (w 0x1d8c4bc883b19b6 0x1a1c3bc8ae90eca 0xce431383cf08d6 0x34ec32d860b0e2a))) (q (q (w 0x260c2fd8e19066a 0xce19580d112ea 0xbec5608d830ffd 0x1d8c735871101aa) (w 0xc0630c86a50eb6 0x17c73c8c7518f9 0x114c05d88a718a2 0xc045b883e9181e)) (q (w 0x25cc7d484e9095e 0x20ec7df81e914d2 0x1c543bc8ae912f2 0x386469d897f12de) (w 0x26244c1833112da 0x3444ba833512ae 0x89410b832b0c32 0xa74248825304aa)))) (q (q (q (w 0x18ec58283490576 0x182c32d80330492 0x1cc473189768603 0x2aa44048d5f11fe) (w 0x261c3c7835905fa 0xcc10b82250602 0x2624068897512ae 0x386419a8d3b1236)) (q (w 0xcc44b6832b0c32 0x21442028b368067 0x138c582871105e2 0x1c8c32f82491d56) (w 0x1b8435f89750c4e 0x261c4bc8cdb16ea 0x1ddc3c18ea91312 0x18644b685fb0066))) (q (q (w 0x1c5419583311c32 0x34ec48d865b0c16 0x34611586328067 0x328c36484990f29) (w 0xcc49b42f184d2 0xc062998ae88067 0xbcc18245fb8066 0x2bac1a48e6b04e2)) (q (w 0x3c640038005048a 0x36b2122cae90c16 0x110c35286c904d2 0x3a4a122c60b048a) (w 0xcc4194824519ee 0x336c2f087150ef6 0x2ba42a0865b0c16 0x3312122c0330bf6))))) (q (q (q (q (w 0xca65fb8e6f19ee 0x238c19c83cf15f1 0x1b0c31e8e990492 0x182c66d891b0802) (w 0x150446189750cb6 0x2c12319c03315d2 0x3544a68ac10a36 0x39ac18284e7067e)) (q (w 0x1c543b587670d4a 0x3565fb80330c16 0x2ec1a78c51114d 0x87435282550eda) (w 0x36a473582bb1956 0x3ea406a87470d92 0x182c66d85e10c66 0x1504461896d12ae))) (q (q (w 0x260c25789750066 0x2ba432d86cf0652 0x1c5448d85fb048a 0x15cc5a540d592e6) (w 0x1b3c194898301aa 0x7a448d865b0e2a 0x230c122896d12ae 0x25d40198ae90a82)) (q (w 0xcc3a189730bf6 0x33dc6a940d58dca 0xcfe29e8ae8848b 0x25e42fdc53915d1) (w 0xcc19f80d50c67 0x197e01a8ec281ab 0xca361c04f037d 0x2dd44b646338c66)))) (q (q (q (w 0xcac1988e190c32 0x25d431980d5130e 0x18ce74d83b881ab 0x24dc019830101a9) (w 0x219c38a82448067 0xd443b840d59f22 0xc0629e8cba848b 0x241454f850114a1)) (q (w 0x31c09b80cf1bde 0x2df455246cf8276 0xfa4600850509f6 0x30cc2308fcb0d9e) (w 0x3ce44ae80d9006a 0x1afc31384270df6 0x89c19183650c32 0x1c5432d860b19b6))) (q (q (w 0x1bd657d80148d9f 0xf7c0058b890aad 0x9e437a83c707ce 0x1c54367869d0d36) (w 0x336c35f8c490bc2 0x2dd40a5865b0c16 0x258a367c2270c32 0x3ce44ae80d90342)) (q (w 0x2d5c639868f0c4e 0x13ec7b482150ade 0x155c1c385050a02 0x2f7c671804f062a) (w 0x1c543678243190e 0xc8c1ac86bf0bc2 0x52c32d860b19b6 0x89c30c81e916ea))))))))) (q (q (q (q (q (q (q (q (w 0x138c7e342438e86 0x9e45c4874b0e22 0x353434e80d90016 0x90c66f83391a3a) (w 0xc8c35f8c490e2a 0x2dd432d860b19b6 0x241a121c2270c32 0x2bfc05b88ed03da)) (q (w 0x2f3402587311f96 0x36423084dd17be 0x1bec4ae8c33042e 0x1a745b88627084e) (w 0xbb41868279160a 0x17843a1824305de 0xc8c1b286bf1892 0x1c5432d860b19b6))) (q (q (w 0x90e113861916ea 0x90c49085330751 0x89c30c865b16ea 0x374c2a688be8487) (w 0xea61928b0086cb 0x2b4c1918243117d 0xc8c12183a91472 0x2f7c58e424395a6)) (q (w 0x232445c88311866 0x22ec571857f0b0a 0x89c30c88d91f96 0xea63058627042e) (w 0x33f429385690d19 0x34ac61982ef09d2 0x364398894317be 0xd413683a916ea)))) (q (q (q (w 0x2dc43138dad041e 0xc8c1928d3b0dc2 0x186438a8ad30486 0x196c3058cdb044e) (w 0x90e1f38940806b 0x34ea1d4cb751281 0xec42f080350f1e 0xf9c277836487cf)) (q (w 0xc8c1f385e11e16 0x1c542658aa486cb 0x34413682690c16 0xd246714427844e) (w 0x3441348427107e 0xc8c1b2814b0aae 0x182c66d85e1044e 0x3461f380350cb6))) (q (q (w 0x39da1b2c6871b59 0xa5c0d08521192e 0x1742213c68f1262 0x189c4ae828f0342) (w 0x37bc5848365084e 0x125424c83110382 0x108436485b30c7a 0x38b40668b8307ae)) (q (w 0x182c66d80d301ae 0xd6417785550cb6 0xc8c1f38549037a 0x186438a85e1006a) (w 0x110c1b240d3844e 0x1a34656826d18f6 0x336c11380d30e22 0xc8c177865b0c16))))) (q (q (q (q (w 0x2c6a069c715006a 0x11342238c7b0842 0x344643883f01a6 0xd432d860b0e2a) (w 0x110c36440d187ce 0x20fc1778b831d4a 0x14f42998bdf0746 0x182c66d871501a2)) (q (w 0x3461f380350cb6 0x34e50b8b7513a5 0x308c4a981e916b1 0xaec05d88bf01a6) (w 0x150429986c91b52 0x3ea465583e719b6 0x196c2f087150886 0x337c34780350c16))) (q (q (w 0xf9419c8225004e 0x387c113861901a2 0xd432d860b0886 0x1b22069c0d1000a) (w 0x196c3058cdb0932 0x68624584da81af 0x336c0d080d70175 0x35e2f0865b0c16)) (q (w 0x22fc4a98b750485 0x182c0698b1b0646 0x34401a87150cb6 0xd619282270c32) (w 0x1864069cb75117d 0x35b429e81bd1282 0x34401a85550a92 0xd6113871507ce)))) (q (q (q (w 0x2e44068c53d1a45 0x1c541ef8dc9004e 0x2e420d0c60b0cb6 0x321c0d0883f0602) (w 0x686191860b0cb6 0x18cc1a78e4f0ed5 0x90e36d887114da 0x70c7978b7f1611)) (q (w 0x35c61188a90486 0x36740138bdb01af 0x337c19c868f0d4e 0xec466d86af0e2a) (w 0xc8c1138f19068e 0x90e305865b006a 0x186c34782e701ad 0x30cc014802f0c4e))) (q (q (w 0x1d0c38384e90486 0x302c24a852d1e32 0x31ec11f83130886 0x336c35787150c7a) (w 0xc8c01a83470762 0x196c3058bdf044e 0x70c0df8b0881af 0x2c9c2b38bba8487)) (q (w 0xe64400428f8382 0x24fa173c95511f6 0x90c14782e7095e 0x90e1d887430a36) (w 0x28f44aa871f11f5 0x24fc25785eb108e 0x36347d085b91612 0x2c182830f0486)))))) (q (q (q (q (q (w 0xaec6d686a51e32 0x91c1a48be304d2 0x1abc38a80d70802 0xd432d860b19b6) (w 0xc8c5c882270646 0xc8c4a740d78342 0x90e1898c0a8343 0x35e01980d70341)) (q (w 0x35a0d0c3231721 0x20fa06bc033064a 0x1d6c3b18aa51e9e 0x1a2436482691b5a) (w 0x14cc5a98bdf09c2 0x196c11383230e2a 0x336c06b81a10c16 0xcc01a865b0c16))) (q (q (w 0x1ddc19180d481af 0xcc113803501ae 0xc8c6aa8bca806b 0x13a467e40d5844e) (w 0x182c5ef8c3305de 0xc8c49c40d78cb6 0xcc18f8035048f 0xa3e1898528806b)) (q (w 0x2ae2173c5391289 0x24e44a0835901e2 0xc7c1928e09117e 0x2c3410b868f0c32) (w 0x89c66f82930456 0x14e407543018672 0x2c4a283478ef2 0x337c149822b0d4a)))) (q (q (q (w 0xc042008339044e 0x31ec17382428527 0x182c149863d0c72 0x9a41b242438cb6) (w 0x100400583050692 0x1c541878313160a 0xe8c113865b0c16 0x182c1d183e51162)) (q (w 0x1e3a149c2430cb6 0x2a180c305050e 0x1de44a2430f87ca 0x1c446d6826d0d1a) (w 0x20fc1f484e908d6 0xc341808f69061e 0xc7c38a8bdf1a76 0x30b41498243044e))) (q (q (w 0x196c31c84010c76 0x2f92180c2e70c16 0x36b406b82690692 0x196c30587150c4e) (w 0x9a41a440d7844e 0x25143bc836518f6 0x34ec60580d708d6 0x90c149830105ce)) (q (w 0x89c32d860b0e2a 0x35e5c88033006a 0x354c4338f8d01a9 0x182c3bb86991a2e) (w 0x251206ac2270cb6 0x395c4f542438a8a 0x1932149cb5b1196 0xd64149890511fa))))) (q (q (q (q (w 0x2bba149c9390c32 0x7ec41685ef1f72 0x1e64472890102de 0xb9e0d28619131e) (w 0x33ec005849315dd 0x1d2c79043018b2e 0xc041c085b7061b 0x89c30585f90bde)) (q (w 0xd64460864c8603 0x7c40fd43658c32 0xf941b2894087cb 0xa4c1d282e70602) (w 0x9e44a285530a72 0x83c10b8d9d0062 0x34746a6868f0d3a 0x89c38a8cdf0672))) (q (q (w 0x182c32d8c49063e 0x83e12180d51c12 0xa4e313865f1e09 0x17dc2fe86e31355) (w 0xc32173c7830a72 0x125431e800b0622 0x18144d58ee50702 0x196c305871503f6)) (q (w 0x27220fdc005044e 0x8bc1ba4301977e 0x3c43ae87c902aa 0xe040ff8301117e) (w 0x8be0e18619069e 0x1be415e8b591679 0x1d2c18786bf0a0e 0xc3611386190cb6)))) (q (q (q (w 0xc442268e351609 0xc3467e834d09da 0x3540fd81c3045e 0x38bc3478c0f0aa6) (w 0xfa4002800705da 0x9e42b682e70d36 0x89c3c182930d3a 0x196c2a787571892)) (q (w 0x7ee38a860b0a72 0x8be3a5856319f9 0x16dc3d383430331 0x7ec2fc822f09da) (w 0xfa417680070ada 0x1a7434d82791c5e 0x1e0c60787570526 0x89c38a854f0a72))) (q (q (w 0x354305865b1892 0xc7c121820f128a 0x251206ac0d51c12 0x1c5406b80d51fa2) (w 0xcc19180350066 0xd65b68e3a8067 0x379206ac651162d 0x186206bc35903d2)) (q (w 0x31d461441998656 0x7ec621880883f7 0xf4c2578a670afa 0x310c424420f83d2) (w 0x7a4257820f0bd6 0x18644ab8989041f 0xcc44b6897f12de 0xcac019897b1186))))))) (q (q (q (q (q (q (w 0x25dc2998975044f 0xcfc4b983351e4a 0x17ec191898312f2 0x1ef42f5422f8646) (w 0x214c6148c0d17e2 0x5443e787d1101e 0x29e4292811b0b72 0x186431081e90e16)) (q (w 0xcac1fd8e1912ae 0xcc57483351312 0x260c4bf896f0cd2 0xcc44bc896d045e) (w 0x89a121c4ef0646 0x260c1218973066a 0x2122113c32312f2 0x142c2f583cf10aa))) (q (q (w 0x1c5c5e284e10b72 0x38ac0258c668487 0x1abc31f88ff114e 0x118411e8d6318a2) (w 0x29a406d8b230886 0x33fc28783eb08da 0x359c257840d0a16 0x25dc4bd8dbf11c6)) (q (w 0x336c3578b228527 0x15cc12182930e16 0x261c348835901ae 0xcc44b681e905d2) (w 0x8bc38b832b0c32 0x89c4ba83351186 0xcc4bd86510cd2 0xc8c4bc8983095e)))) (q (q (q (w 0x2a1474f87a081af 0x17440888a71852 0x1b14429805f00b2 0xf3c1f585eb162a) (w 0x2f142858cff0b72 0x18640f4897f12de 0x230c20687170656 0xcc4bd8651066a)) (q (w 0x13844c48979095e 0xa4e3e88b928487 0x238c4298d2f01d2 0x16bc2cc89a91cd6) (w 0x138412185730b56 0xba406b8f2512ee 0xcd446181e91306 0x1864198896d12f2))) (q (q (w 0xc8c11389750656 0x2a8c47140d7845e 0x229a121c0db01d2 0x127425a843900ee) (w 0x23fc357871e85cf 0x29a411e8ab50c7e 0x15cc5648cff165e 0x1f4451e88530bd2)) (q (w 0x306c2dc84e10f8e 0x3502173c3fb05ce 0x8f4784863f0d5a 0x2cbc1308a69069e) (w 0x176456488ff1ba2 0xf742448e6b0b32 0x53c02a80d10872 0x306c08d824305ce))))) (q (q (q (q (w 0x30f41fd84e11a3e 0xcc792898912ee 0xcd446181e91306 0xcc44b689790cd2) (w 0x25d438b832b0c32 0x35c4b9822f044e 0x1c5c3a2878f0646 0x8bc334822712ea)) (q (w 0xfba06bc3230662 0xbc23683c909ca 0x135421c843b0182 0x13da017cdcd00ee) (w 0x25d4113c957172a 0x90e398897709c2 0x2bc421c83491369 0x90c03b84d5005e))) (q (q (w 0x29ec7f188a703ea 0x224c44688ff1022 0x1a441ac87f91cae 0x1de44c48619130e) (w 0x1d1419a832b1c32 0x19a417487010e16 0x8bc4c1803312f6 0x35c191833112da)) (q (w 0x1a546b383ee805f 0x302406083c908da 0x2fb44ba424389aa 0xccc7358d8f1936) (w 0x3b644da816f0e0a 0xfdc2bc81f50486 0x135421c843b079e 0x15ec735424380ee)))) (q (q (q (w 0x238c1b789751502 0xd24563873f0486 0x2bc421c843b07ee 0x229c0fa807709aa) (w 0x23fc4088a7b1fc6 0x20d472b8893111a 0xbc117866905d2 0x260c019897b0d22)) (q (w 0x25b4195861906b2 0x35c72389870662 0x386419189890646 0x2ebc2678e6a8487) (w 0x25dc0ff82e50c12 0x1e645b1857311c6 0x25d440e88a715b6 0x1c5c389873f1c12))) (q (q (w 0x186470c803312f6 0x357447142e78656 0x25d417c8a4901b6 0x22343d78a7b044e) (w 0x1a441ac87f91126 0xb9c3a28779130e 0xcac19a8e190c32 0x35c017824312e6)) (q (w 0x260c117833112da 0xcc334832312f6 0x34446b38a68805f 0x89e267860881af) (w 0x24da117c13f1905 0xb9e18c8243805e 0xbc1218325117d 0xc3656a883485db)))))) (q (q (q (q (q (w 0x2edc54388910ea5 0xc461ac830c861f 0xc3a1a6c02f1271 0x31e45c8430f8d22) (w 0x25042d1831101b6 0x90c4b0894714e2 0x25641768033005e 0xc344a343118486)) (q (w 0xcc46f835f01d2 0x186418882ed005e 0x293430442e785ce 0x3c9c45281ff15ce) (w 0xd1c1e982a70f92 0x24fc2d480f10a72 0x237c4a089391722 0x1de47238341128e))) (q (q (w 0xbc01988bf0c32 0xb9c7048243064a 0x39d2186c2430632 0x46c0fa826f1a6a) (w 0xed479688fb070e 0x20243e488a51abe 0x25540ed8a4f18a2 0xefc4a08939127e)) (q (w 0x14e445f86190302 0x9bc1ab893884df 0xc6430c8b91068e 0xd04192802f061a) (w 0x38243bc8e470486 0xc9403e426f85ce 0x3c944a183191c8e 0xcc1738e0904de)))) (q (q (q (w 0xbc4a7802f0486 0x6d61d181b480fb 0x9be2d78f471a02 0x2e42173c02f129d) (w 0x16bc63c430d805e 0x14f41fd86208623 0x214c3a843478cce 0x1a2c47d87d1093a)) (q (w 0x46c1d181411f86 0x199c29e83fb14f2 0x24ec0f4820f127e 0x24fa1b2c70b12aa) (w 0xd944aa8347041e 0xcc49d89471282 0xc6430c82e7005e 0xbb4186894b0486))) (q (q (w 0x90c18f834c841f 0xbc59c820e869b 0xd3412183190c32 0x14cc137420f85da) (w 0x3df41e6426f89c2 0x3d145a38d01070e 0x14a46978c83014e 0x3a442f88fb066e)) (q (w 0xbc46f895506ae 0x138429983190c32 0xc34107826f0d52 0x24e4121831f05da) (w 0x83e121831f005e 0x40449f8dbf11bd 0x340428581b517ea 0x14cc38b82e918f2))))) (q (q (q (q (w 0x3d2449f426f89c2 0x22444b5826f14da 0x2dd434887531282 0x24e44a981e906b2) (w 0xbb4107878f128e 0xc6418f8619061a 0x1f4121802f0066 0x29c294420f85ce)) (q (w 0x171c52f8b108487 0x271c2798a1e84df 0xba624e868a85cf 0xbc03e820f1289) (w 0x25e41918944805f 0xccc5d6800a80fb 0xeec37e8701028e 0x134c2a78ee70ed2))) (q (q (w 0x51e00280070f06 0x1c641968d490291 0x522107c005000e 0x198469c8d4902ba) (w 0x57600280070f06 0x572176c4d31b29 0x19843898d490342 0x19846a48b3082bb)) (q (w 0x2b12186c02f0646 0x38240028407028e 0x1e0c52c894102ba 0x73c62641478cc2) (w 0x50447d8399066f 0x18ec31e86bf028e 0x3c41ac830d0dfe 0xc4c45f89391282)))) (q (q (q (w 0x2964192831f0646 0x1e0c18c86190236 0xbc0ae8e090cc2 0x15cc6a888e2828f) (w 0x25b41ac8ad70f32 0x255c29c85d50662 0xcd430c8149028a 0x51c49b8975041e)) (q (w 0x1e0c52c815d1c12 0x14003802f0cc2 0x3dd20a4c989028f 0x26220a3c149028e) (w 0x57659b81499eea 0xd6447f8929066d 0x2d04428896d0272 0x90430c89571c12))) (q (q (w 0x352437f87190e26 0x51c08d88c302ba 0x19843c18a5912ea 0x3b8a0aec07d005e) (w 0x4b472685230982 0x13402783c905da 0x56c0ac8fd10dfe 0x246c0ae83350aa6)) (q (w 0x51c01787830cc2 0x230456b412d80fa 0x1a5459e88e10602 0x17fc1e685730c32) (w 0xc7c19287830632 0x13c20384d30646 0x56e398884482b3 0xe643e8814f1175)))))))) (q (q (q (q (q (w 0x1fe45ab88c11126 0x2cf4470868f0602 0x1ec05a81ff19e2 0xfbc0e1843b00aa) (w 0x4dc2ef844707da 0x101c269815902b6 0x1e0c18c86190236 0x13c191831f064a)) (q (w 0x2d409d83cc816b 0x18ec704804f0d7e 0x1bfc38987410c7a 0x5240a38a590066) (w 0xc8c01786610f06 0x2cc40a440b58626 0x198405a8d490646 0x2d603e812d005e))) (q (q (w 0x23ec096c1cf1ead 0x25041ac80f112aa 0x1c047048a7d1272 0x6846a4853914ae) (w 0xc6430c8a59016a 0xbc330807d0f06 0x35220a3c323063e 0x51c45f41499e2a)) (q (w 0x4b20a3c323064a 0x52470488ff06b2 0x255c574853914ae 0x52c5a0896d0c32) (w 0x26243c18a5912ea 0x1f40178661016a 0x1f60a386e5028e 0x1f405ac8431185)))) (q (q (q (w 0x2a7c471407d828e 0x318c42885b90202 0x1384117891b10ae 0xb8c035825c828f) (w 0x12c41a988a7014e 0x15cc58f8b210b72 0x23fc0a38cff161a 0x14cc27089891f96)) (q (w 0x25d438b899d12ee 0xcac30c835916ea 0x2d45a0896d03d2 0xbc330840d126e) (w 0x3ed20a3c03300fa 0x5263458cff0ac2 0x56625e84c91cd5 0x39ac3b4824f126d))) (q (q (w 0x5642c38c5f07aa 0x25dc4b9802f0a7a 0x31cc615861882b7 0x176447f89291f96) (w 0x13bc60d815b0ac2 0x1b340dd896d00fa 0x51c4b989771312 0x46c132415b805e)) (q (w 0x324c53c88ff093a 0x156c22384e70bb2 0x15fc1fd897f12de 0x4e4428415d92ea) (w 0x2f344284139808a 0x4e4294870b09d2 0x317c1dd8b250bba 0x1984019815d02b2))))) (q (q (q (q (w 0x6ec4b6807d0bc2 0x14f44c483fb0d9a 0xbc0a3897312ee 0x93c62f413982b6) (w 0x139c0268fbf02b2 0x4e429585250e16 0x19844bb853d07f6 0x26740a38973005e)) (q (w 0x98454c8ba2809b 0x9f472441398b8e 0x202441387af076a 0x3b3c1f98dbb1072) (w 0x3e1c2388d0d0b02 0x4e447f8b2711c6 0x7a44bf896f1312 0x1c4c3a3855b12da))) (q (q (w 0x25ec5a083d31186 0x24dc19589570c32 0x1f419f89730eee 0x14cc4ba85410066) (w 0x261c68b899d12ee 0x9320a3c02f009a 0x39bc45387670ae6 0x56648d82d705c6)) (q (w 0x229c24e805f18f9 0x1a7c0ac86d50df6 0x4e447f415b83d2 0x39ac35f85db0c82) (w 0x7a42dc851b02b6 0x15cc7b241399312 0x14b408d8d031a0a 0x100466d8c690e16)))) (q (w 0x7a41e9891b0d7e 0x18644ab81470272 0x2d044b689370656 0x1504461803312f6) (w 0x26744bb853312ea 0x1ddc68b833f12e6 0x1f402689870e26 0x9cc02f0cc2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1139532216055480348),(14,13023815693936053395461),(15,1315106069726666765),(17,7674638256168252850309),(23,136905305677878),(25,136904701681718),(26,240180014953544966570481205268),(30,6653437518339196800118881595760708),(31,86441664369572614550798343),(35,9187564022327941857333),(38,1121523313023098934),(55,7785431311701242953865),(58,4381532849361518494536726897410193),(62,136904700592182),(65,386578382959305066761281567924922548912145),(69,71334740884036637108084869),(72,71334740861516989435453573),(75,130302598054029),(77,8191075032088661450767),(83,1121523314164293729),(89,3481929),(90,136901411913752),(104,75264192600710592270467208),(105,50780492797016118481395765),(106,279804977834523933116106801160),(107,604181238061297195829993455729),(108,11073994836),(110,381133865190019243308366335306573420093465),(112,122416283436329225825755142),(114,1531274456545533971),(115,8215069157966257656968425051930630),(117,9445872500154771898583),(124,20771337599837721755763337266649415684),(125,68914638489795267929342052),(127,76473450412173454421926028),(130,5050894464706615051717605921816744),(138,954862087519273109),(140,8412688192242479177875),(147,1012719580079057849254460727304),(150,38385793119739175319576596),(156,1121523314701287478),(163,1121523315506593846),(164,40546342506625997988951071781161582725),(166,4503172830366779974592985813885070),(172,1569464773213351017156991754596184767899637676369982464020),(178,74962108724252676436459620),(186,62644372528673860516952405679890702344),(187,75566055071195379099197599),(189,972894630655205523),(190,981885336094474395),(191,544759509646406076895413289100),(194,386605299501656585157741767432309592686596),(197,12885893184),(198,30528513220560427768061972),(199,62870636581021727692275848),(201,66800826099900788803485832),(202,2031683),(203,38552297649236088443385209427043041416),(204,16711491636),(206,968374535333118078),(215,139103590490275),(217,972895730300772473),(218,594281042293027106009832898692),(219,8523368657784918974599),(222,16913186940),(227,152464114477142015958780081212701322723377),(230,5132063712366074191956375471661081),(233,1441187618040832017),(234,711654512695975969),(240,4612122919271846354961),(249,2271892338544684694316302878474256),(251,4464580457792821952520),(253,435582533445409076593525453312685498605600),(257,136352395354232),(258,20605326109423714648438051064108302364),(262,1315106069726666756),(264,549710363957796167558068674705),(265,124804368744580),(266,9224412494277075681458),(270,9335097462319832735908),(275,77379554481080115515359377),(277,810742502202318980),(278,1265562078530797588),(279,8523368657784919023751),(280,4706086068968265568331064403099785),(281,68010268667072701447536797),(289,616563963000163950956943425633),(290,11363577191111498047513),(291,136902084059200),(293,118210990497913),(294,29319845655362828647956497),(299,11806479192864883712017),(304,4685909879624235917343),(305,136349710483510),(307,1806001728584532012),(309,1753209),(311,38386973801438483488964639),(313,187470759501844),(314,117658012811350),(315,1121523314164293758),(316,102266259734690),(318,96725429056282854917668884),(321,1315106070867517444),(323,1013430327178879126),(324,1121528811319328840),(327,7969961829224420925607),(328,77380144799408472895103136),(329,1950141653927010324),(332,15436791929),(339,1878047778421514265),(340,176475173322772),(341,61964864567030738534408327),(342,515045321926098099812703469702),(344,1873533183140954144),(345,1265547233580154912),(346,8855513641600037798089),(347,927846537203146886),(348,131956831412336),(353,66498890031623881197068435),(359,38386973855492673059938324),(360,9335137994714264248482),(361,995412629462950021),(364,1153058409174204617),(365,12986944728738600443921),(366,77380587593332631719485585),(368,42540184495352216104079567238062416041),(370,8523409190731657134287),(371,76169705900866804061577301),(372,8560262138234951213137),(376,72544367513273636559757457),(377,837769598330101906),(383,29319845686869884097691656),(385,62870636513462784875282448),(386,9335151503865624060082),(391,37783101282028116576272404),(392,9335174015816043831444),(398,4295409688),(403,12953395252),(404,42540427918934617280863643072231448738),(409,9224385467181551575197),(412,1121523316177797284),(414,1080981019094589574),(415,1121515617717239862),(416,1581239),(418,1012719580079089380500709834777),(419,616566683636718961678343635145),(420,131957435981998),(421,1099002567986733211),(425,1121518367436087494),(429,34155733486830477711187985),(432,73752444949314405024374917),(433,1139516821281816738),(435,15638257893),(438,139101174472756),(440,16107118704),(441,8892371098751414640836),(443,1139514621721690274),(447,73752444949314405024342149),(449,1139528917520195737),(450,4611924725152235003912),(452,73752555643291296035217556),(453,14352044306644888551455),(461,14093884489946221633567),(462,311992928758686608703401328670),(463,1013427027905683604),(464,70125667467950870096281735),(465,1080982120351064196),(466,860288145685758111),(467,8523220018653901873302),(468,64079267108587396766539801),(469,105565935550622),(471,12215189607),(478,1013428127752904905),(480,72846304040972138896236740),(481,186922681524277),(482,12101573076292473528387),(483,887298196832829572),(484,896305396087570564),(485,950348591616016516),(488,881519697280694527320983674912),(500,954875284611965060),(501,1026932878649892996),(508,68010010372119423368839315),(513,39881505377466680951602715807198593159),(516,1035941177416278150),(517,1035945575865442438),(522,69218862422775455957721223),(526,8449599694788474675347),(527,9187509990133503131796),(529,9187519006128850935945),(532,1085494517279514710),(544,15053020595190753755202),(546,923326993851793540),(548,154485410668564),(549,932334193106534532),(551,986377388634980484),(552,8043748803320638677191),(563,4868332964281059952614886513688712),(572,275400254543043811059959277212338185418049960224038978),(575,871608923411475773052359835680),(576,59847953106111429574983815),(577,13577312602189103489072),(582,7637744768020833730696),(589,557140118928181498678174949518),(592,8449599695888791928980),(596,139104663568484),(603,8486403093895547002934),(604,20771459326487225480858085001590751248),(623,136351656697976),(629,5829873724570430832665),(632,596758434119235748101247860910),(643,1121527164602982526),(646,990910679573102740),(650,11806488200064138469401),(652,1751936540138848260),(657,122608969900183),(675,896314743211597958),(680,8892344063958369771673),(707,9187518998432739565764),(710,2150173130585465956269840052797468),(734,7140101458947501073167453675315225),(738,9335178530961013309619),(742,2555846082063747991168796903096350),(754,7969961830870466764935),(774,15436906723),(777,84930913099093473694523412),(779,1135030266232430748),(780,1474612),(782,8043748802220925706402),(783,9335137999112780685444),(785,8449622214436684669076),(788,1062977070777794724),(791,1071984270166614182),(793,279807698323392388059114111008),(794,16711139352),(795,1711436584052072501),(803,38388006873149807557607455),(809,16644882552),(822,1121528813736173783),(826,9187469461036398715076),(828,549711271832923659125763883158),(832,41210733388109899868707539066578862216),(833,37480722248663321169739820),(834,33854018585804027250196524),(835,1135039063399170220),(837,8560262142083443769477),(841,76473782561672966346342588),(843,13503521126143398363185),(853,1080994217999302828),(862,8560320698775009566884),(865,67102725648525156399825031),(866,123160269267102),(867,68010194893611054184792209),(868,131957436039342),(869,131407076245678),(872,21763099804354644795244548),(874,77380587593332631518183569),(884,13422764104),(886,4612194975767178092576),(911,14093884489946423107615),(913,71335183677961896652873934),(914,373889326887302675329947213832),(922,15436529751),(934,1013428127551529110),(936,12987079838375883300889),(942,229252201357332),(943,552186244921855674144104005766),(950,1153060608667254972),(952,1387155418501259289),(953,6510967953698156456450646360850464),(959,76473450452703651844030626),(969,2039961),(970,62870636653085369849487502),(971,18610672720312785016853349397329739785),(972,68725181423645),(973,14647012049144898576388),(975,9445746392766927315089),(976,1823994134176776196),(977,3318039),(978,9482761497898112516265),(980,3136216737647471829014),(982,8560320698775009263749),(983,3547445),(984,1753254225954763819422961832527388271059811970501207703556),(985,3318025),(986,153825244086824920865449173164300229984260),(988,3318029),(989,3481873),(991,19647258394216945212899336),(992,212945636025492529259076435972),(993,1153060608666992819),(994,3350807),(997,38388006873149807557795872),(999,3514649),(1000,3547417),(1001,2292184663456931848695686485114912),(1003,3350811),(1004,37783101264017566357487648),(1005,27807507699133690547486740),(1006,3514653),(1007,3547421),(1008,3383583),(1009,3547423),(1010,3252517),(1012,1769972931565568044),(1013,864795044384989340),(1014,1783483730447679532),(1015,285857938153959657355948328153388717142769378552823852),(1016,1819512527466643500),(1017,1842030525603495980),(1020,1711436585125814325),(1021,1013431426488451100),(1022,968361341193584766),(1025,614085362838499057492575682680),(1026,8707709976289488240677),(1032,3547457),(1033,7895909108658213396501),(1035,2515281263158786803703400460992540),(1036,3318087),(1039,2695449),(1040,3514697),(1042,3318109),(1043,14942340130748496445506),(1044,14610298737421724516418),(1045,981901280825409620),(1047,80273342496894),(1048,959367336615452819),(1049,186930197864468),(1050,1711436585461653564),(1051,414377898989232148),(1053,8560329705974398263431),(1055,131951194325124),(1058,963850593599782998),(1062,279807698323500492044639010848),(1063,8191075032088595030158),(1069,810733705035423879),(1071,4685909879623765975069),(1072,1085494519158989007),(1073,1035908187637710950),(1078,3481969),(1079,14228070484),(1082,8892362091552025682056),(1084,10201538584),(1085,16644751528),(1089,1117012568181407864),(1090,633901773675297423283573186764),(1091,3137917),(1092,1121514519011033236),(1095,332153477494243710764112797055557597061252),(1098,38387453479834795660148768),(1099,1753214),(1104,1080973868241920017),(1108,900799097895395409),(1118,1335320),(1123,548888),(1128,126454038732824),(1134,4464580475937247166496),(1139,596747854320938922644857962632),(1140,9335047906772287815708),(1147,72845455256526777952116878),(1162,1013428127954034847),(1167,1026930674659663941),(1173,9150598491986426708088),(1176,138554573168781),(1178,8523368657785120546951),(1182,1080989263351193705),(1189,876598),(1195,6715425574331791884309),(1197,13023869734385554604100),(1199,70125999540869394259697826),(1203,75263823593770421912248452),(1204,1153058409979486409),(1205,1153058409308397769),(1207,1491011),(1208,1026930674659958889),(1216,7046949003121733664788),(1221,8412616117600708796470),(1228,11806208967541325561887),(1230,12214526006),(1233,77380144799411771899838671),(1235,1878069771674361916),(1236,106389641527147772022104089),(1238,102762421323924269040902169),(1240,1116972980930379896),(1245,14610298723676822274079),(1247,235299515310100),(1256,604183051560720600715033223315),(1263,12953510009),(1265,981902380337037398),(1266,9445746393866841956512),(1283,13577884560991651110985),(1284,557138912068617926376648736870),(1286,9003096602489420095689),(1287,8449599696438547423365),(1289,8302003224201131188381),(1296,71939646596775861007605961),(1297,5132068674705623946038599567777845),(1298,1589788262325731348),(1300,3416421),(1301,34156213174255431426113604),(1303,3416445),(1304,37782916796576829731733536),(1305,4612172460519766851664),(1306,4612172460519766851616),(1307,240188176051521727687804821529),(1310,3383679),(1311,73751411787513494880026761),(1313,7969952822025031950489),(1315,7969952822025367494789),(1316,1387177408263856153),(1317,1387144422915022873),(1319,1878047777884643353),(1321,563009331076177940),(1322,38387453493361538668937248),(1326,15348127970173423058976),(1328,3416405),(1329,154487558414356),(1330,73753182891143743537709225),(1331,29319845709414273399390228),(1333,1040457422434017446),(1334,3514721),(1335,12987079838376688607257),(1337,19647332203720034750799892),(1338,76472860107361394892087380),(1339,229251731456020),(1340,8523368657784919367830),(1343,194067829268500),(1345,1013428127148531847),(1347,3514709),(1349,8191322758108935544991),(1350,9445872508951536042172),(1351,139104663568468),(1352,14647043593583743614985),(1353,262470492037476332793191841836),(1354,11806479192864883712025),(1355,7933005284632488460420),(1357,544992733543440404),(1358,59848580340445931772117127),(1359,563003286044024861),(1360,633901773675207329297907171490),(1361,9335025395928627650708),(1362,9224471039422963835027),(1363,8560262140434176327816),(1364,3416373),(1365,999917878961954963),(1366,9445872508949925167261),(1367,68010194889103605864071327),(1368,2793781),(1369,382843355278901268),(1370,7969961829224622055559),(1371,8080498149338322731155),(1373,1153060607593250925),(1374,4464580475937112850464),(1375,16711360638),(1376,9335052421375286984858),(1377,76473450434700799750308045),(1380,9335043411426850447508),(1381,314470321470415540720478142508),(1382,4464580493531446640672),(1383,9224371956933029240979),(1384,18777394174305893411925937044559413268),(1385,138555176706172),(1386,209460992057364),(1387,563000534983155732),(1388,563003283292266521),(1389,4612100396326712680473),(1390,4612100382582011887636),(1391,9445818464106941358256),(1392,7969952819276588228756),(1394,176475643224084),(1395,77379554463065167384281233),(1401,4612100385331395133472),(1402,105565935476894),(1403,1044962122512515238),(1404,3579051200253008257049),(1406,136899398647832),(1409,549702807101422341259813699608),(1410,1121523316177813670),(1411,4685803662084881522516320259948703),(1412,711652310518341665),(1413,1013430327178879174),(1415,9224371956382870790301),(1416,11806488217657465503775),(1417,3449161),(1419,279805884528888644087987830792),(1420,136899399245848),(1421,623995533130310267332200071364),(1423,4612122919274463854624),(1424,4612122918174146920480),(1427,1139531116677685405),(1428,100065759715352),(1429,9335097462319832735945),(1430,27808430103891370167140360),(1431,972895730300788883),(1433,1139514621251829917),(1434,9003029041897000100023),(1437,436895897461628957),(1439,972895730301067411),(1440,136902151159862),(1441,136903560536150),(1442,8855464076159572877366),(1443,2398355985748044546068),(1444,1531274456545533977),(1446,12987016787981905764384),(1447,3449113),(1448,2629913),(1449,1153058409375523029),(1450,2787925302296982284059550938786404027631575174),(1451,4612172442925433061408),(1452,4612172442924828983328),(1454,9150553435095270719608),(1458,1950076232515354632),(1459,12987016787982039646225),(1460,999917329071923353),(1461,66196547657539709675143308),(1463,12214657078),(1464,9187541525778134745284),(1465,58033088484012060632850457),(1466,4612122914324849532953),(1467,4949474988141426546028659145416852),(1468,14362329143),(1469,19647332181193240051105812),(1472,5679589725277450111145773069705236),(1473,70126220964835477874401430),(1474,109963377631304),(1475,1000352269977598010409617891360),(1477,563000535318700052),(1478,58035080926042198874169369),(1479,10330613570575056158737),(1480,1753256),(1483,14905446628856175190060),(1484,1753143),(1485,1387155418031357977),(1486,77380144799408473029337248),(1487,16711590014),(1488,229254349103124),(1489,3579091739247865233428),(1491,99136086640987943144570948),(1492,16711139380),(1493,1157562001888608368),(1495,77379554476576516559077533),(1496,15503581351),(1497,65803925514002631188444720421774032925),(1498,1261083214357930004),(1499,1531279404348022804),(1500,8449599695888791535749),(1501,348491185511860379494719260180405955035286),(1502,1139535514053419196),(1504,14228570196),(1505,9187469457737461080260),(1506,9187478468785342161058),(1508,68010268698602297355378833),(1511,14647012062339038109700),(1512,73753035317191151377784965),(1513,99136086640974748669124625),(1514,604181237950603191449312477208),(1515,1116972980930379903),(1516,5030552625516973389041000359534712),(1518,1139534415213011092),(1519,8560329705974398378119),(1521,131957436039359),(1523,61147003104702867452716371966354128924),(1524,3023129),(1525,7932901679850289528979),(1527,96718751551107551914565649),(1528,12987079838376621940768),(1529,10330559504839942021139),(1530,69823399142073764716929186),(1532,65289669037080275546341511),(1533,626473529124141192270933729400),(1534,9150589481488032718968),(1535,626472621212277855036726567032),(1537,136354877923448),(1538,9150553444994096554104),(1539,119860593524862),(1542,12987016787981436035104),(1543,116561655931021),(1544,12987070831176964505632),(1545,462799306878925532512718438117670727499780),(1546,7969961827575153287318),(1547,9150553421901131186296),(1548,2720990398430949246601245379840721467725783048),(1549,1040453574143418569),(1550,999917329072070806),(1551,4464580457792821968916),(1552,819735405523927143),(1554,9482446177196128600118),(1555,68010268698602296885616785),(1556,1000352270494138392211066626080),(1558,8781695141208057897161),(1559,9003002018100078477460),(1560,532355325019664381411561349136),(1562,99135754568056224505602065),(1563,1531274456545304595),(1564,968358042658701438),(1565,9003002018100078084165),(1566,1040449725718405270),(1567,3088713),(1568,7932955736241568268447),(1570,8892371093253319286929),(1571,138555176222744),(1572,8892375605650314944687),(1573,67102393539577285327372433),(1575,7969961829224622252167),(1576,34154847921514998585786385),(1577,1589840494832894014),(1578,9335169515514481582200),(1579,626471413061253001856599474333),(1580,614083549412826601206813065336),(1581,257515709381282286892631638024),(1582,70126220906306276918108296),(1584,9150670547930928717944),(1585,604183655912936430039030988932),(1586,1139547610493493461),(1589,38388006895682649101434911),(1590,1387164214124249093),(1591,4949472510447885535449209307201684),(1592,4949472509843348838667799039115412),(1593,563003284097843229),(1594,122408425186410819356295234),(1595,119688342092277903713206338),(1596,1121517267924459668),(1597,8855482117502896029894),(1598,29319919473846178935898120),(1599,70126220933327874010955926),(1600,9297978721614351212598),(1601,8523368657784918950023),(1602,2150098845719631791801134525636612),(1604,968391031363379333),(1605,8117540287063461625989),(1607,1945608371512672288),(1610,604180935829842289425464361095),(1612,8191327264457543311495),(1614,62870636662092569238446220),(1615,53198639737299335484866695),(1616,4685968444011913281567),(1617,131957436063918),(1618,1139547610493493464),(1619,1067478469435760772),(1620,11806208974138261053457),(1623,12986944728737324933137),(1624,8707894644217054830756),(1625,1376359),(1626,1035950524204638342),(1627,9187451443338951557268),(1628,1376377),(1630,940904556003774102237438550069),(1631,76473782561672966145056988),(1632,2031784),(1633,9335065929974743072916),(1634,9445872513900143747292),(1635,77380144830940816776732848),(1636,4612122919271846379549),(1637,4464621025928227135520),(1638,111225344855152483302383633),(1639,1013431426489106600),(1640,569517707998579934010404946054),(1641,2865984719296317465459196090040519308830883937),(1642,14093884491596093440062),(1643,571993587560425658023180025988),(1644,77379554463065167384551569),(1645,9187550532977523703905),(1646,1139543212379906212),(1647,1121526065091354820),(1648,972895731307823254),(1650,1121527164602982497),(1651,70125667467947571225632901),(1652,1031445275377049801),(1653,1121518367436087446),(1654,1031448024424554697),(1655,9335137998564702724284),(1658,12544240884268099248148),(1659,626471413245770012429454573768),(1663,9003002018649834406021),(1664,9187469459386929922181),(1665,27808430103891370167156756),(1668,125908377215139),(1669,10330613566177009647636),(1670,12544222866020157857817),(1671,77380144799411771899830473),(1672,8117540287063193264261),(1673,544997683828957251),(1674,9335137992517186986129),(1675,1139547611097522392),(1676,569517707998579934007720591494),(1677,1387155418836803613),(1678,616566985794377865346520776836),(1679,1139528917520589001),(1680,8449581680390569533588),(1682,76473782525628771802038429),(1683,5132046386948807711423298992128176),(1684,1139534415615606868),(1685,7932987261437885997188),(1686,1153058409375506633),(1687,972895731106570390),(1688,9445854496202428186825),(1689,9002984002601856114836),(1690,8301967182756440096913),(1691,9187518998432538239112),(1692,9445854496203099398360),(1693,1153058409308528856),(1694,8449599694789079015577),(1695,999917878962176135),(1697,1013430327178879111),(1698,11363757346092111798297),(1699,8523395679382683246727),(1701,9335137996365948010660),(1703,972895731106242695),(1707,8191322758109539254407),(1708,72846340893922941463986312),(1709,70126220906298579530875015),(1711,11806488200064943775769),(1712,11806208974138932191257),(1714,8449599694788474871961),(1715,9003002018649833971859),(1716,1031441426146336915),(1717,8449581680389965119635),(1719,126456723087424),(1720,69823436013043914066174105),(1721,65894242622850078675615876),(1722,8781695141207319584934),(1723,111225344864159680946511889),(1724,1135039063399170237),(1725,75264155698215245596508328),(1726,4706086071084070274140598082797721),(1727,62871706577752443885592712),(1728,72845344589573134576918664),(1730,8892362086054467592393),(1731,11806353092076257116189),(1732,534855084371945943980223701127),(1733,126458870571104),(1734,999919528296767638),(1736,76473450452711899523522708),(1737,70126147096801536703266948),(1739,12986944719391476154397),(1740,9335065929974743187652),(1741,8855419053362740609158),(1742,98967322140813),(1743,75264524615085071063580817),(1744,11806479192865823432736),(1745,991299),(1746,65289853509024612403519621),(1747,586853704731496090487578239174),(1748,131957436039345),(1749,5111761501162993580274487555162280),(1751,1117003217701371920),(1752,9150490364358582894712),(1753,977398225181523992),(1754,206716307120201),(1755,1013429776953188487),(1756,11806208975238309601309),(1757,12986944723789791436832),(1758,1031442526463664276),(1760,1071983720276877513),(1761,604184865318429938479321612437),(1762,12986944727637813633041),(1763,569519521387309359252769267859),(1765,8449599694789079015572),(1767,126456051998822),(1768,6641530511650326749316),(1769,136903426236500),(1770,2150116177182228783602249391816713),(1771,954875284611965093),(1772,9335137996365679403184),(1773,1265558229099126809),(1774,123314344747336099095494722),(1775,711654505246302225),(1776,70126147137343278460076165),(1777,75263934296753965240696991),(1779,16644882519),(1781,15436070967),(1782,15436529790),(1784,9187577559522687508681),(1785,1491065),(1786,16644751480),(1787,16643981367),(1788,604184865318429918686031954053),(1789,16644489303),(1790,15033376864),(1791,123159664599136),(1792,1139534415213011140),(1793,8523409190731656716435),(1794,1040455223679312073),(1795,138555176247420),(1796,16913473660),(1797,574473095154568256077478568134),(1798,1022438075987951764),(1799,1585320401457225760),(1800,2515281262251981731506388558430236),(1801,1884281),(1802,136903559659574),(1803,25692072022796618007052313),(1806,954848886466486293),(1808,71939646596761015184359593),(1809,8744770122914773704864),(1810,990909029500002437),(1811,66498890031625530464845957),(1812,1022421581635739802),(1816,8302007727800288780421),(1817,99139259521503217662427209),(1819,1139534415213011077),(1820,15089914069593136472110),(1821,11806353092076257017881),(1822,126457260597391),(1823,12544240880419003080729),(1825,96718677692073663508422681),(1827,1139547610426384585),(1828,14905541226988472623148),(1829,96725429056286703745343520),(1832,1544941851038667772241983729060698915061015881085256704148),(1833,2157999185855599049440930674868546255255698690229544419353),(1834,12839492374438441771036),(1835,38388006945207401125765145),(1836,604184865318429934631098302600),(1837,11363649248705133256724),(1839,9335137994716411928752),(1840,138553901154425),(1842,77380587552798586611278025),(1843,9003096605238333579460),(1844,626467786025566774630070681732),(1845,981897982156128310),(1846,1013429776953188478),(1848,1022435877098930326),(1849,9003096601389706879145),(1851,14020088505352482988085),(1852,14905446628856040955950),(1853,626464157218677831915835392145),(1854,41377170841316558818798286027558764676),(1855,623995533130310267332200210628),(1857,1387164214929825837),(1858,1022421581300023446),(1859,702630817612669013),(1860,9150287705672744869909),(1862,8892375605650314879142),(1863,9150598491985956544632),(1864,9150598490336890331256),(1866,9150598493085333971064),(1868,77380587539282836839481501),(1870,126456052047926),(1872,2576128492272046993798201755557932),(1873,1531270603892400133),(1875,1085493418036633764),(1878,574473699433001609407595872390),(1879,74961702832839809687953528),(1880,623995533130310267331193438404),(1881,1535774206540029981),(1882,8043744301370278731862),(1883,8744738593318865789014),(1884,1387199400644091929),(1885,126456723136576),(1886,2576145827664243249198766473297964),(1887,562996686222499865),(1888,12987016787981905371153),(1890,8302007728900404772999),(1891,5030394144708872336056133819244564),(1892,1265558228562255897),(1893,9445746396066402181280),(1894,77380144848956864352297136),(1898,11806425149670294814737),(1899,11806425167262682431505),(1901,9335169517714511872120),(1902,4888635188480499354405059534512278),(1903,136900540088384),(1904,136900540088344),(1910,851279296895164548),(1911,9150666049822886010953),(1912,8560320698774204096645),(1914,8560329707621518287023),(1915,8855482117502895767718),(1918,18135842811238431282331656),(1919,42540427911505465924779328036943560866),(1921,633901773675301922482066571421),(1924,9335151509363181977757),(1926,626473528865958842727098843298),(1927,549700692145365843807275499662),(1928,13577871053491706396720),(1929,9445872513899338244253),(1931,7084410015749225414812),(1934,9335083938325132976273),(1935,29319919473864323226796049),(1937,96718234970215894479134745),(1938,87),(1939,10330505479785952739345),(1940,1130507972356915350),(1941,1013429776953188485),(1942,10330469431197724491796),(1944,8194407950801318875095517702299680),(1946,42041784868921391234353129650459525277),(1947,15089945617330784911409),(1949,124809201172684),(1950,1153060608063275196),(1953,68010194893606652984156305),(1955,1139529467276009619),(1959,70126147164368727669645445),(1961,1040457422299799716),(1962,9335169515514951745656),(1964,74961259836229473207877752),(1966,1139534415614607388),(1967,1026935627428962436),(1970,42540427918934616874823583374862893084),(1971,76473450434700800018342033),(1972,1031444175731146949),(1974,8194885799887723414043628885344281),(1975,1945608371646890016),(1977,10330505479785952755729),(1979,16711688318),(1980,36574175444402937182822425),(1984,1139531116745236676),(1986,9150485859658302169097),(1991,3578961113414436593686),(1993,8449568167941815607444),(1994,1000352269977598010409483690016),(1995,9003074083390563582116),(1996,8449568166842304110745),(1997,3568273057008844520987282489614878585668354080),(2000,986407080079646870),(2001,8449626716386238996644),(2002,1080973870188404841),(2003,8855337975369738035254),(2005,65894242622850079749456006),(2006,1035937873914699881),(2009,8560262142083443753095),(2010,1085487370991116421),(2011,70125667467947571225632933),(2014,33853833920188962826453008),(2016,1013431976379195590),(2017,10330559516384881221654),(2019,117661972291668),(2020,72846340956972236735357093),(2021,4686035998006323879967),(2022,1387177409069359124),(2024,9187577559523090243800),(2026,1116992772945002628),(2029,19647258425753687946420244),(2030,17614238560735380225243086713983975468),(2032,1035942826683719814),(2033,11806425149670160539665),(2034,1121476580557750375),(2036,1878056573507633157),(2037,1013431426489106595),(2039,80273342496889),(2040,42540427899124553931712959405897261206),(2042,73752777022235678772707524),(2043,8117540287063797563573),(2050,1134976381840236629),(2053,4706086069875033720009534223843460),(2056,16711139392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2540410 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118c3608af91ec9 0x56437d8adf093a 0x51c09c8e6b0d3e 0x25b449b832b12ae) (w 0x25d446183d31682 0x26744bb85330a82 0x1ddc68b833f12e6 0x25ec02689870e26)) (q (w 0xbc33080331236 0x4e6191804d80fa 0x29c14741479722 0x1dd2053c04d00fa) (w 0x15fc4aa8755110e 0xc542dc83871ba6 0x22ea0acc3590a4e 0x15fc4aa8b7518d6))) (q (q (w 0x24120adcb0906b2 0x5040ad89d91f96 0x1d04053893902b2 0xc6430c8325063e) (w 0x1c0c3808139009a 0x1bfc66d86af0e2e 0x51c017866100fa 0x56609c871312a6)) (q (w 0x2e8c46f85731e05 0x7a407885c710be 0x3c0c46f415b922e 0x57648b85730b02) (w 0x16e468d821111bd 0x1ebc42482dd0bce 0x20e453088a5093a 0x57467a824d14ce)))) (q (q (q (w 0x7a4078815b11f6 0x3cf20adc91707a6 0x9845d1834f0ae6 0x147c1d388fb0b8e) (w 0x1b0411f870d0c7e 0x3c44aa815b1892 0x1f445f894703d2 0xc7c09c8d391272)) (q (w 0xc6430c8159064a 0xcc0178661009a 0x34e429989531282 0x24fc01781590272) (w 0x2e420a3c1470272 0x34e409c81470a7a 0x250a0a3c02f02b2 0xea449c415b8272))) (q (q (w 0x4e403e815b0a66 0x51c0ac831f1a72 0xbc02683190c32 0x1341928139117e) (w 0x4e44aa41478e62 0x18fa0a3c14702b3 0x1320aec6bf0802 0xbc0a38785048e)) (q (w 0x6ee1ec85868343 0x2e32107c3250099 0x1e1402688bf0632 0x1f42bf802f028e) (w 0xf2211fc20f0272 0x2a7c46f8831021a 0x33ac2948c710b72 0x3f2c47d81411f42))))) (q (q (q (q (w 0x29c49a861902ba 0x1c5c29984e10632 0x198401989171282 0x684026807d005e) (w 0x2b4c09c8943047e 0xbc0a38777009a 0xc6402640338e62 0x1cc419288ca814f)) (q (w 0x4e60de8fc716ea 0x68410780d300f9 0xbc0a3877712a6 0x29c30c804d0646) (w 0x1b9c0dd83ca81a7 0x176c66d8bdf1056 0x29e47d0852b0e16 0x275c7e589050282))) (q (q (w 0xfec2148b3f01a6 0x198409c85170a7a 0x51c3bb804d00fa 0x186401981a1005e) (w 0x2fd466940a7814e 0x145c1fd89350852 0x1524192814700fa 0x56c026802f0646)) (q (w 0x5643988033014e 0x27ac019c739005f 0x10e43738ca2809b 0x3c41ac830e80fb) (w 0x370c2ea8b06814f 0x7fc6b08e511226 0x22dc38a860b1012 0x27f42b988f91552)))) (q (q (q (w 0x2b6c3cc82f918a2 0x32947048359014e 0x267c55f88d901e2 0x13bc49985390662) (w 0xbc17a89c7009a 0x34e36689550cd2 0xb9c4fe87a51a75 0x3b7a09cc9f50d9a)) (q (w 0x4e42a088d916ea 0x27d44aa804d143e 0x29b4729413981a6 0x21ac43887d11626) (w 0x7a4185896f10e6 0x56662888b6828f 0x5541c7811f1ba9 0x20443e883b71a16))) (q (q (w 0x18cc439835106aa 0x12bc185896f0db6 0x3c9c181415b83d2 0x11841a487cf0576) (w 0x2e6c1f48b050ffe 0x894129824904aa 0x337c3138c0f042e 0x19a44e384ef0c16)) (q (w 0x255419a88d901e2 0x299c0a386dc8343 0x6844fe891f0ca2 0x271c2578a110d5e) (w 0x7a4078802f0d9a 0x34c4fa833511b2 0x1c4c4aa8331133e 0x293c15841bb8272)))))) (q (q (q (q (q (w 0x299c2b9876f069e 0x339466d891f0e0a 0x271c25786690376 0xcd446c81e901e2) (w 0x267c06989f50e26 0x4e64aa81390662 0x194453381470dbd 0x1abc67289fd123e)) (q (w 0x7a409c868f02b6 0xcd44cf88d901e2 0x34c4fa84af0662 0x25544e38a11005e) (w 0x2164410847881a7 0x19445338615028e 0x18c467289fd123e 0x145c508830b12de))) (q (q (w 0x271c257802f009a 0x1b5a09cc1e901e2 0xf4c3288a67028e 0x1b220a3c1e9095e) (w 0x244c2dc8be31896 0x16f42f5811b08ee 0x1f3c5368d0b01ba 0x7a4508830b12de)) (q (w 0xfa206ec58111f2 0xce410e82771bf2 0x2e6c23b821718f6 0x37440787ff1f36) (w 0xc2c4b7857d0aea 0x1b344aa866909de 0xb1c45b82c1057a 0x1c4c0f484af01a6)))) (q (q (q (w 0x27f43058b75143e 0x3c409c86af028e 0x56e0178a11138e 0xf3c3d78eb90671) (w 0x56c4d48a6710a6 0x4e4357814713fa 0x271c257802f1422 0x247a09cc1e901e2)) (q (w 0x316a0a3c3cf19be 0x31b45e7825d00aa 0x1b2434187ed046e 0xbe423b821706a2) (w 0x203c3ff8f9b1736 0x2844185896f01ba 0x15d42be8b750d9a 0x12bc0f480f114ce))) (q (q (w 0x388440d8e3281bb 0xd3c1b4837b149e 0x336c4fe87050ede 0x15cc47c80dd19ca) (w 0x1b4c0a38a6715f2 0x287c38981390d1e 0x19a40788b7503d2 0xb0401782bd12aa)) (q (w 0x34c16388b7058a 0x255477089c7095e 0x244c2ea8e2281bb 0xbc40d08d610d0e) (w 0x1c54283880903fe 0x1e644fe8aa911f2 0xcd446c80a70ee2 0x14e46528e0906b2))))) (q (q (q (q (w 0xb1c45b80dd13ea 0x19a401789c7009a 0x34c15e86cd12aa 0x301a069c9551dbe) (w 0x22dc4898b27188a 0x2cb4681805f0246 0x3cf411b8e8c81bb 0x2ab406e85731e06)) (q (w 0x24cc1a7835711f2 0x2c9c60340dd81e2 0xb8c36a891308ee 0x22dc0918ddd11f2) (w 0x342c1a28cf51a1a 0x1ffc3e48a871e4e 0x247c06e8771149e 0x2eac389832913fa))) (q (q (w 0x3c45ba81e9143e 0x2844499830b12de 0x267c334804d09de 0x25540698a190662) (w 0x2554770802f138e 0x367c0ff88f881bb 0x13e445b85730b12 0x1ffc3e48a871e4e)) (q (w 0x3c41ac8771149e 0x236468b8e09133e 0xcd429c8331123e 0x286406e89f50cda) (w 0x271c026895501a6 0x2dcc5d540d39752 0x1dba023c6cd008e 0xd3c2b9849d1b4e)))) (q (q (q (w 0x214c3b885e70bd6 0x3f0c3e487d11552 0x14940f4811b0b72 0x1c2c4cf878f14f2) (w 0xd1c39f83310e0a 0x199c20684ef008e 0xcac30c85e107f6 0x11e02680d30a7a)) (q (w 0x267c3898b75143d 0x186402383311a62 0x134069853d0656 0x48c0a740479dc2) (w 0x380c0f287cf1226 0x3c441788b70ffe 0x15403480770ee2 0x1a2c21c835911b2))) (q (q (w 0x39b44cf8a1f1ae2 0x27d470283311c8e 0xbc1958619008e 0x34c1fd853d0cce) (w 0x1f2023c955009a 0x35ec5358423046e 0xfec023850705b2 0x13406986670a7a)) (q (w 0x36a2023c02f0616 0x38a412e863f11ce 0x335c1a7823d1076 0x31e406d8b2f168e) (w 0x2c242b0856b0722 0x301c4fa83ab1226 0xf7424485f50ffa 0xc2c0688d370872))))))) (q (q (q (q (q (q (w 0x267c19a896b1266 0x186401786670662 0x306c06c85490656 0xfec02389d9187a) (w 0x34cc2b08c0680fb 0x18fc59784950a1e 0x1a4038824f105e 0x306c27083fb00fa)) (q (w 0x27642a486670e2e 0x1f60178b79008e 0x34617581030611 0x97203ec07d12a9) (w 0x4a415e89eb0486 0x5441dc80550236 0x2aa43e7880902aa 0x3641ac82f90ffe))) (q (q (w 0x7a41958619005e 0x11c334833511b2 0x39e45cb8f2281a7 0x9f408f87a11f2a) (w 0x20443e887af02a2 0x31f4429805d00b2 0x27ac5e285b90bd6 0x34c5d58f25095e)) (q (w 0x1d1430c88d903d2 0x2554334832b066a 0x25bc06d850509fe 0x2844499802f0616) (w 0x271c02389d90e2e 0x3764fa899f00fa 0x374081cc790099 0x2de206ec04713b2)))) (q (q (q (w 0x20246b089131bc6 0x287c1ac82f91552 0x19a419a8c6511b2 0x276449980db12aa) (w 0x2e7c30c80dd008e 0x2764081802f133e 0x34e206ecf77008e 0xb9463841038f0a)) (q (w 0xcd43af411f8b26 0x1004697895506a6 0x47c3c7859918e2 0x1c017830b1eee) (w 0x142438b8c63000a 0x37428084fd00fa 0x1fea08fc04713b2 0x287c4cf878f06ba))) (q (q (w 0x47e08f88968247 0x267c09180bb02b1 0xcd4198824f11b2 0x1b24582849912aa) (w 0x9a41468ca30692 0x189c3b189310d0e 0x47c305865b0a0e 0x1f44e3871701b2)) (q (w 0x374234804713b2 0x19a44aa411f9432 0x47c09cc7450247 0x276406e85010e2e) (w 0x34c4aa411f808e 0x40c4fa8bab133e 0x47c3668fd11a72 0x37427e85010e2e))))) (q (q (q (q (w 0x189a069c04713b2 0x36430585070dc2 0x198402389d90e2e 0x37141c781f2823f) (w 0x29b472183b91d06 0x224c44888110f5e 0x18640f483590c6e 0x255419a832b11b2)) (q (w 0x2eac4cf811f13fa 0x3f4469c810313ea 0x1c5c508802f0d9a 0x14042b9807d138e) (w 0x40e02389d901ba 0xcd447c80e911b1 0x1d3c3c789550b46 0x23e40748634823f))) (q (q (w 0x37408f8a1f0b5e 0x40c069804713b2 0x140409c8f771752 0x11c4ec871701ba) (w 0x1384299850a81a7 0x320c41740dd8e2e 0x40e07e81091872 0xcc4f5812316a5)) (q (w 0x40a019c04713b2 0x48c31f410389c2 0x101411785dd092a 0x17c42b084e11a9e) (w 0x14cc069803301ba 0x2922084c04713b2 0x287c429811f8f5e 0x301c0ee85ab0bce)))) (q (q (q (w 0x40430c8d2f11f2 0x4244178119018e 0x16e42b085f113ea 0x1f438b89331cfa) (w 0x138401980d90672 0x40c46c80dd0ae6 0x276429980d31112 0xd7c53f407d808e)) (q (w 0x16ac0ee8a1f0bce 0x15842f88c0713ea 0x13846978ceb0b72 0x4042084c5730a66) (w 0x23e4084811b1f1e 0x1f40888619021a 0x36c299810311b2 0xcc06980dd1112))) (q (q (w 0x301a019c04713b2 0x27d417285930b3e 0x138429980dd0066 0x134069804713b2) (w 0x2c1698c8a8067 0x1361638f1e808f 0xbe01787330065 0x3052019c3551d79)) (q (w 0x138c1c4407d8262 0x40e0eb826e81a7 0x3842084c5b102fd 0x23b208cc5eb0aba) (w 0x3cac34541238b5e 0x12ec6db8faa8273 0x2c6b94147898e 0x2e4145809882b3)))))) (q (q (q (q (q (w 0x446cd4099817e 0x7fc113415b802a 0x2ebc573815a8343 0x2f220ddc1ff0342) (w 0x1acc52a41bd899e 0x83e45088b283e7 0x26e20acc01102b1 0x38ea113c5490a66)) (q (w 0x14f44e4422f9022 0x179a113c227136e 0x15840ad423798a6 0x90635d8a54847f) (w 0xd445a34243893e 0x16642d5815a848f 0x29d46948608849b 0x56a127c20719b2))) (q (q (w 0x1f247934253898e 0xd7c529426581e2 0x2dbc4be426f81d2 0xa2e017832304ef) (w 0x37aa146c72f11f1 0x1ccc145828f805e 0xbc75d428b8516 0xb662d18d668563)) (q (w 0xae216ec73312f9 0xe4c5a342b9805e 0x19143588a2a85cb 0x260c4be897b168a) (w 0xf5c7db8ea685cf 0x1480542ed8992 0x32dc037832d1d5a 0xf6c3398555005e)))) (q (q (q (w 0x169c0d042f19ad2 0xc062d78d108343 0x166438e8b550a1d 0x17640bb43038e8e) (w 0xdac30c417789ce 0xc367b4850a8613 0xef2187c31f075d 0x111c442431389c2)) (q (w 0xbc18789488633 0xc662cc8318861f 0xb0a192ca250bd9 0x3302161c5ad0a62) (w 0xfd403e4329861e 0xcae3318d7480fb 0x4e2196c3f51b11 0x1247f041399c0a))) (q (q (w 0x38f40468795016e 0xf8c5b58c6e816f 0xb4c0438c2f1772 0xf6c6be433183da) (w 0x43c30c43378a96 0xce62668ac2821f 0x186219fc4af12b5 0x3a413e42eb85d6)) (q (w 0xc1c12e434583b6 0xd2633b8950868f 0x1862179c2f505e5 0xbd4089410b8216) (w 0x45e17a81168227 0x1862088c1110c31 0x28fc30c4307860e 0xc5e18b8618869b))))) (q (q (q (q (w 0x18621a9c2f506f9 0x8a430c42238446 0x8ae17a822a8453 0x18621aec3790c31) (w 0xddc30c43659486 0xdbe523861886d7 0x364a1bacd650c31 0x322430c437785ea)) (q (w 0x45617a811486f3 0x39a21bec2f50fd5 0x3bc430c438185ea 0xe9e17a8bba8713) (w 0x34721d4c2f51e2d 0xbd46e843ab85ea 0xeee7fb8618875f 0x18621dfc2f51dd9))) (q (q (w 0xbd46ce417b82f6 0xf6617a888e879b 0x216a1f2c2f51929 0xbd46d543e785ea) (w 0x41617a810487d3 0x1862118c2f50461 0xbd480540d181a2 0xbd617a833687db)) (q (w 0x273a19bc3470c31 0x21121a3c9d5005e 0x56a09bc13d026e 0x26c209ec59b0b5a) (w 0x2c6a1f7c0651b4a 0xfde38583f38692 0x94a203c0ab1b5d 0x14dc62e42538976)))) (q (q (q (w 0x2ebc75786088843 0x108e4f285371d1e 0x14bc27087210619 0x109e4988f96861b) (w 0x8a408880370a22 0xeda088c17b1362 0x266a04dc0b10136 0x34447ac40b186da)) (q (w 0x10a61ee8ce68453 0x131c71383fb1add 0x13841ea8bc31336 0x92c59744698a6e) (w 0x266c48e8469088a 0xf545e1839f189e 0x300a234c4e10a6e 0x13841ea8bc31c26))) (q (q (w 0xe7c29b8b2f07f6 0x11ac7098a1c88d7 0xfec27083d51786 0x11ae1cf8537165e) (w 0x94a18dc31b12a9 0x11c629b8e271616 0xc7c4ef8c050635 0x389c26984708637)) (q (w 0x313c4ef89b10636 0xc6e18f853709c2 0xc7e009846b07f1 0x4b446a431b8636) (w 0x389a1fcca1d1222 0x131c393882f0496 0x14dc2708c4f063e 0x11d43478e568497)))))))) (q (q (q (q (q (q (q (w 0x26c4712802b11aa 0x92c50e8a1b1222 0xe7c2348bc30776 0x24542638d1f07aa) (w 0xc6c29b84e1189e 0x1bc43c5424b863e 0x180421d82090176 0x1e2c30144698bfe)) (q (w 0x11a426984d50412 0xac0bc82710152 0x14342e78571004a 0xf7471b800b0dfa) (w 0x34047188e2519fe 0xef429b8c4f122a 0x92c18f831b09c2 0x2a638b8df08057))) (q (q (w 0xac41f882f17ae 0xc7c29b84e1189e 0x2824366815a8057 0x2f143968a0082f3) (w 0x38144be85cf124e 0xac6e7424b8056 0xc4c12581788637 0x2f0c18d8a0082f3)) (q (w 0x92e270817907aa 0x31c2198045107d 0xdcc61e83fb08e2 0x131c1ea839f0496) (w 0x28720bcc53702f2 0x5e4394824b8e5e 0xc6e27083d51786 0x389407e88bd0791)))) (q (q (q (w 0x301450e431f8296 0x114429443738e52 0xef47628145050e 0xac27081458a6e) (w 0xa1c00a439f8636 0xc6c29b80c70e9a 0xac1bc8c2087ab 0xdca1bcca8302f2)) (q (w 0x3f041bc81131a02 0x14dc1ea839f0baa 0x1a021b9c17909c2 0x33842a880a902ae) (w 0x3b1418f883f078e 0x18c467484e10a6e 0x22f407e8e250636 0x284a054c1790296))) (q (q (w 0x3b140a2883f09a6 0x2a41b98d110202 0xc6c01584e10a6e 0x31e40158fd48153) (w 0x2a4762850d07ba 0xae29b831b09c2 0x173c6c680cf0ae1 0x1bf41de802b002a)) (q (w 0x14dc18d80a90a1e 0xef400a402b89c2 0xac2cf859309c2 0x13841de815a8153) (w 0x33e015859f0b26 0xf1c218867d199d 0x447f5800b0792 0x2a406784d30626))))) (q (q (q (q (w 0x14dc01585930b3e 0x16542d2861c8057 0x38dc30f8e008153 0x3da2067c02b19de) (w 0x14bc7008d2f050e 0x62c4cd414589c2 0x80c4c24157805e 0x14a42f9852c82f3)) (q (w 0x2e7476d86088317 0x1a6c33786248407 0xb404a431387ae 0xd5c09189e8805b) (w 0x2b5473b409586b2 0x2d0c4c880950247 0x142c2b9876313d2 0x18a438587450d1e))) (q (q (w 0x1c5c20682270d7a 0x2564e483db0ce6 0x10dc1f284631d69 0xcd412a8ead0876) (w 0xf6c113c943005e 0xc6e06d80951392 0x10ec21b8eb716e1 0x19d45e182550e16)) (q (w 0x36c04a831b020a 0x143204ac9c907b6 0xf6c04a841f044e 0x6644a140959392) (w 0x88c3144095812a 0x3ed421d41058cee 0x41c7c941998cde 0x10ec339887a844f)))) (q (q (q (w 0x35a40378f9907b6 0xc6e684854b09c2 0x16d218fc29912a1 0x19cc4a8437388c6) (w 0x51c1b982f506f3 0x34246b484e30636 0x31842328686828f 0x3e8c19a8a650442)) (q (w 0x138c38583db0e42 0xbc44a8439f8636 0x13846848147020e 0x121c0054147873e) (w 0x121c1f48298873f 0x138c2318159097a 0x51c270831b1ad2 0xf1e1af875c877b))) (q (q (w 0xef417a865d0531 0x5620a3c14709c2 0x299421b8465090e 0x152c1ed87210cee) (w 0x342403784e30e16 0xe7a17ac31b1ad2 0x1c2c21b83771656 0x19cc270887a873f)) (q (w 0x152c1ed8147073e 0x138c684831b00de 0xc7a0a3c2f51ad2 0x56424384370cba) (w 0xdd4085846305e2 0x1bc18d82f5028e 0xf6c68484e309c2 0x56a037c54b1ad2)))))) (q (q (q (q (q (w 0x33b42cf8db717f2 0x20fc0338d3d07b6 0x152c037837f1ad2 0x19746ad410b8e42) (w 0x9342b08372828f 0xff4196852b0866 0x4ce033854b0266 0x42c03381470532)) (q (w 0x152c1bf8d69107e 0x1bc1138d3d0e42 0xcd432942f187b6 0x35a441f8067028e) (w 0x1bc390854b06fe 0x297217ac2f107b6 0x24441e381cb0b82 0x72e4f888f51436))) (q (q (w 0x36c0af81b90f26 0x56c2b0856704ea 0x121c027804b049a 0x4cc2b98d2106ca) (w 0xdfc6b4883f0216 0xf6c11387210a96 0x34f4231849d05e2 0xde421b410b80de)) (q (w 0x20fc17880670216 0x1c842a5837f1ad2 0x42e17a83db00de 0xbd408583790875) (w 0x35a441f806705e2 0x152c390837f07b6 0x19c1e4410b80de 0xeaa099c43b0862)))) (q (q (q (w 0x26c4109843700f2 0xd946b48d090792 0x152c037837f07b6 0x57e085866f0e42) (w 0x31cc0e583870381 0x286c4a8832f1336 0x9d43c989f111ea 0x16641fe804f0096)) (q (w 0x4421b85610ace 0x89c1b2815f00ce 0x12742b98d2101b6 0x12f42698d3d08c6) (w 0x1bc1bf866f0266 0xf6c6b4854b0e42 0xa62025c10b1a12 0x42c337843707fa))) (q (q (w 0xf6c2a58067028e 0x1e41c0404b8096 0x113c10984370b6a 0x118c269804b0792) (w 0xdfc085866f0266 0x1bc1b282271a7a 0x1c846848d690a96 0x1a64391404b87b6)) (q (w 0x232a027c5b51e76 0x19e47689e915b2 0x782037c7210e21 0x286c47a88b50b7e) (w 0x135c3758969143a 0x1e412a8cb080f3 0x13bc04a89e680f3 0x1f2c4bc40958e42))))) (q (q (q (q (w 0xd7c0ec899313ea 0x22b446682890646 0x1e44f889f311de 0x1b34025840d012a) (w 0xa6426b84d30cde 0x32c295806f0c16 0x94089807b075e 0x15842cc85651a42)) (q (w 0x135c25e804f09c6 0x10dc218846309a6 0x15cc337804b07b6 0x34842a3821480df) (w 0x28342da84e30aca 0x1e630b840b1ea6 0x2342085c72911e5 0x13a099c04b15b2))) (q (q (w 0x19bc1ed8d1f1f02 0x4cc73081479b0a 0x42e2f083fb0216 0x19c34c8e670531) (w 0xf6c390872b0216 0x37fa033c06f0096 0x1c8403c410b8b42 0x1e6033810b00de)) (q (w 0xe1c64281c1120d 0x4ce4d289e1076a 0x26440afc78905c1 0x624040807f0266) (w 0x32406381d9029e 0x1dc1e488ab1ad6 0x1f7440489430852 0x124c4df875d0f9e)))) (q (q (q (w 0x278c1af83c1091e 0x342440988ed13d2 0x134c337804b07b6 0x1fe43a805519da) (w 0x81c690802500f5 0x32d40af86070462 0x134c337804b07b6 0x1fa040c78910ea)) (q (w 0x19c08585730e56 0x1fe03780790b3e 0x1c401282311a41 0xe1c581413387b6) (w 0x77c15f83b50106 0x22fc03b889f04ae 0x26fc3ae87dd1012 0x124c1af8081118a))) (q (q (w 0x36c23b83c1091e 0x231c46b88d31172 0x35ac06480c7002a 0x167c09983c900fe) (w 0x42c03c887519da 0x19bc02583db1a12 0x1de033806f0ae6 0xac03783fb1b15)) (q (w 0x23d2033c06700ee 0x2d4c46a8a1b04de 0x10ec314868f0dd6 0x12c1ed80250062) (w 0x23d203bcdbd0cde 0x235450d89f115b2 0x12c684807712ce 0x8aa03bc02b1b7a))))))) (q (q (q (q (q (q (w 0x3a9c3378fc905da 0xdcc753843b004e 0x51c03b85610b6a 0x19bc1ed802b07f6) (w 0x37d203bc06700de 0x25a2033c07700ce 0x1ddc37940798f06 0x124403c86170d32)) (q (w 0xbc756840b084a 0xf6c037807700ce 0x21d42da40678cde 0xfb438580690626) (w 0xf9c1f28d211b22 0xf6c3908067000a 0x44a033c66f0096 0x143438584e51e9e))) (q (q (w 0xf6c39080670a16 0x42033c66f0096 0xf2c18980691ab2 0x359c38584e306ee) (w 0x1c84684850b141e 0x1be033866f07b6 0xddc1e584bd0829 0xf6c68484e502b2)) (q (w 0x12f41d040778cde 0x95403d40798022 0x10dc21886bd09ae 0x348408083c90426) (w 0x1e40258d0900ee 0x19c03785ad0b36 0x66203bc3db0cde 0x1bc2cd80770266)))) (q (q (q (w 0x19e33783db00ce 0x56403c83890895 0x2b8469080d30e16 0x19bc3908d09021e) (w 0x1be1ed806702f6 0x10c41dd84d3009d 0xf24222844b0796 0x19c0bd866f1a12)) (q (w 0x3eca027c06f07b6 0xdba03bc0790992 0x13a03cc3890e16 0x19c03c83db00ee) (w 0xc1c314404f8cde 0x19c3378d2100ef 0x1ee02784e307b6 0x27c450e85bf1465))) (q (q (w 0x1a3c65c80951436 0x15cc7c08ced00f6 0x113c69f8fb3093a 0x5ec684866f00f2) (w 0xf6c03383bb0ac2 0x1da03dc04f09c6 0xcda03bc7450dd6 0x14403d81050dde)) (q (w 0x113c7d980770092 0x34840bd8d0900f2 0x19bc033804f09c6 0x31f2028c72107b6) (w 0x75445640778b7e 0x1ee0e181b91bbe 0x5543e88c8f1289 0x10c24e88bf00f6))))) (q (q (q (q (w 0x10dc02a8069008a 0x33b4037804b00a2 0x15842b98d2101b6 0x135c27183bb0ace) (w 0x1e4027844f1f66 0x19bc033817b1a12 0x138c0ac404f87b6 0x14c4135405189ca)) (q (w 0xc9c4a84067809e 0x1e62988df480df 0x13e027854900ce 0x3d0c0ad8f1d0f15) (w 0x150c67685a30f3e 0x27c447a88b51222 0x7a40ed81e5039e 0x12c46a804f1336))) (q (q (w 0xd247d940678386 0x1c8471882d91362 0x33b4129854307b6 0x1ba03dc04f13e2) (w 0x102a037c04b0226 0x147a78e270cba 0x3d0c38584e500de 0xf6c390850b0a1a)) (q (w 0x94c01585430386 0x19c02789f119da 0x76445a81c51222 0x12c46a807b11ea) (w 0x34841e6842680df 0x4440c980b905be 0x1c84002806d0046 0xec40e681c307b6)))) (q (q (q (w 0x33b4129854300ce 0x1bc49580a3009e 0x24440ec88b513e2 0x235403d88f5038a) (w 0x213c6b540238096 0x8c04c8065107e 0x167c4958e950146 0x76448888b500de)) (q (w 0x94c03d88f5038a 0x13c4f8854319da 0x8e0e1804b11aa 0x10ca032c1011ad5) (w 0x2f640a6848f07de 0x142036c4bf0146 0x4f428580d70556 0x1c84684806500da))) (q (q (w 0x70c0278a1507b6 0x24440f388b500ce 0x8c0ee88f503a2 0x8e03c804b11aa) (w 0x2c6c033c60b1bcd 0x1946de842f13ce 0x16bc1ed87210202 0x19c1f9406d809e)) (q (w 0xf6c3908dbd13ce 0x36c2033c04f0b5e 0x1b4033806f821a 0x107403740678886) (w 0xb435e406d80ce 0x38340bf842f16ee 0x19c20e806d0a1a 0x110c20383db0e42)))))) (q (q (q (q (q (w 0x404037402d889a 0x340028db080cf 0x1e6038895080db 0x20c44c2812902a5) (w 0x214c3e880791362 0x27c403cc4b50bd6 0x13c50a85b90bae 0x154011804b11aa)) (q (w 0x1ee6de89e7116a 0x285450e85bf00f1 0x22d402a8023009e 0x12c46a8dbd13ce) (w 0x1b403d823313e2 0xb6033802d080e 0x143469085af1d61 0x19c016842b085a))) (q (q (w 0x13c1ed87210886 0x1a41df8308805b 0x9c23989b10346 0x10bc02886bd0c4a) (w 0x1c842868dcb1c1a 0xb409e841d07b6 0x4f420e806f009e 0x36ba016c04f005a)) (q (w 0x16bc50d835906b6 0x14646a899b0ae6 0x14420e806f1c19 0x12c1ed854313e2) (w 0x36c2028c04f142a 0x1c2c028806506c2 0x16bc1f940518e42 0x13c1ed87210b5a)))) (q (q (q (w 0x283c6d8406d80a2 0x2c6a032c06500da 0x36c420e85ad0b5e 0x19421786bd004e) (w 0x13c1ed872100a2 0x4146bc834c804f 0x254402783db0e42 0xbac2d685af00a3)) (q (w 0x196013810f083a 0x16bc58d870d00a1 0x13c1ed87210b5a 0x1b62178027021e) (w 0x1b470683891b61 0x43c1ed842f00ca 0x1c3c0284065804e 0x14346908ae10b5e))) (q (q (w 0xf6c013810f00ca 0x214c3e88152804f 0x279c09285c10bd6 0x8c02588d51b7a) (w 0x285425a891100aa 0x27c40fe88b5009e 0x9c01681ef0402 0x1dc50e402780ce)) (q (w 0x1540118daf096a 0x285401388f501d2 0xb602588d5009e 0x26141a781290f7d) (w 0xc5c1638db101a2 0x25446d780710446 0x23540278a150e42 0x266c02a80230096))))) (q (q (q (q (w 0xc9c1944051805a 0x8fa016c02d00a2 0x32c42378c1d1a5e 0x14c42708ce9009e) (w 0x25446d880c704aa 0xb44f38dbd004a 0x960128db0805b 0x188c66183f71a41)) (q (w 0x150c1ed8721004a 0x9601689f1009e 0x12c46a80550709 0x23d42728d991436) (w 0xf6c012817b004e 0x36bc01689f10a86 0x182c32e8e7e804b 0xd2421b40279402))) (q (q (w 0x94c1a4843a805b 0xf6c4f8854319da 0x9a025c025009e 0xf6c3908a1d0e5e) (w 0x16fc51a4027809e 0x2542028ca1b143a 0x107441f810d1bc2 0xffc028858511ea)) (q (w 0x2c6c3128e590d1e 0xf6c390860b0cba 0x286c02780250046 0x12c0138ce913ce) (w 0x9c67489e71bce 0x3d541fa802c8047 0x941ed8ce90a62 0x1632011cdf50046)))) (q (q (q (w 0x1fe2012c5c90b96 0x9e1ac83b90502 0x30d2016c13f1aad 0x2952025c73d187e) (w 0x1460f4804f895e 0xd72032c35105f1 0x3c9a033c34f0ee2 0x1ebc6a2406d81e2)) (q (w 0x20cc312406f9102 0x350c204407781e2 0x1df468740799616 0x1fe5f48d7680f7) (w 0x14b2040c35705c9 0x361a041c4e90276 0x1ebc03340958726 0x266257820480cf))) (q (q (w 0x2522063c0f718d9 0x326660802f1966 0x2874068c28b061d 0x220a069c7330e5a) (w 0x4bc6fd40d78b9e 0x190c41d80c881ef 0x42e0868330820b 0x3de09880f713cd)) (q (w 0x322087c7ef0bd5 0x39cc06441118442 0x322092c60b0e42 0xc5c06441298ce2) (w 0x4ce29b8c26825f 0x2faa09ec23b0191 0x32044ba414782da 0x224c65e84f6829b))))))))) (q (q (q (q (q (q (q (q (w 0xbe43ff87af150e 0x3220a7c35901e2 0xc8c064407380e6 0x57e5cc8e1482b3) (w 0x2eca0bdc0410f81 0x5446cb805d179e 0x5fe3e78a6d02aa 0x64e095800100c1)) (q (w 0x6660af826b13cd 0x3220d1c6650191 0x170c16d41b98cfa 0x72e7da8432838b) (w 0x83a0e6c23d0191 0x1cbc1a341d19152 0x76601189f883ab 0x3220f0c72f11e5))) (q (q (w 0x16143ac41ef8cfe 0x1b0419541fd86be 0x347c181861c8403 0x1daa102c3fd09c2) (w 0x2852103cf5517f6 0x2802027ca1d009e 0x22ea107c64b0caa 0x22e2109c1db0392)) (q (w 0x56a109c21309d6 0x73c46642158802 0x322110cb091212 0x22b2111c09d153a) (w 0x2332113c89f03d2 0x2352115c1e503d6 0x322118c911039e 0x76c46a42338472)))) (q (q (q (w 0x1c9c4c4423991ea 0x42622381088477 0x32211ec25d0191 0x3084431423f8cf6) (w 0x3fbc497802f0646 0x5c289424d8192 0x5e38e80db01d2 0xa9a12bc40f0bd5)) (q (w 0x134c129425d87a6 0x4e009824c84a7 0x5da03ec53f00f9 0x50409b41778e96) (w 0x89e1158226826f 0x11a0d7c1af0efd 0x1c07d4047821a 0x3ee38e8318800f))) (q (q (w 0x33da0dec5a70379 0x13a46e3422b8e36 0x9be0158d26849b 0x1d2066c0cd13a1) (w 0x3ac12740758a7e 0x9d62bf84b8849f 0x100a026c4b50099 0x7a401a40a5814a)) (q (w 0x3be0778ea2806b 0x322140c2d50191 0x87c064428985ae 0xa2e33b80c8843f) (w 0x32214cc66b0191 0x96406442a785c6 0xaae16680c884b3 0x322165c2cb0191))))) (q (q (q (q (w 0x1ac064425b84b6 0x18e03180c880d7 0x322034c0690191 0x94406442cd8642) (w 0x8d611a80c884a3 0x322112c2250191 0x924064407180e2 0x32612a80c88493)) (q (w 0x95629b82530861 0x218a16ac13d0c79 0x3fbc4d8802f1fca 0x242c00388ae85af) (w 0x7a455e400791e2 0xb6e00d82fa85b3 0xb7e09e81a30479 0x44411e42e1854e))) (q (q (w 0x1ac06042e38512 0x49a175c0890502 0x1bda093c38f0566 0x117451b42b38252) (w 0xd3c2be818908b2 0x1fc413f83b885db 0xdac1b6829d1336 0x24bc50581670ee2)) (q (w 0x643d087af1022 0x1f7c0c380c50312 0xec47a8581069e 0x19c744815102aa) (w 0x266a0b3c7d10296 0x1dc419d836d076a 0x1f543d7881102d6 0x3140c480190006)))) (q (q (q (w 0x16041a787df030e 0x5440aa803b11ea 0x1f440a580671d12 0xecc4cd400382ce) (w 0x21414e80ad06c6 0x24bc505834f0fe2 0xbf405840858032 0x21413f82850766)) (q (w 0xc0d3816305da 0x31428c87a10f6e 0x16040c481870032 0x3a240aa81510076) (w 0x1ebc3ef806711ea 0xd3c0a588110fa2 0x17ac2e18ddc8007 0xaac13c40198bda))) (q (q (w 0xd641fc40678512 0x174c06b40859436 0x2a8c6278228815b 0x2c627085af0a62) (w 0x3f0c090811d0f61 0x2c44ea80c717e2 0x29b45888733130a 0x20443e887e30f5e)) (q (w 0x26bc505889d1136 0xd447e58a1b0732 0x217c47a826106aa 0xf8c086851281af) (w 0x2754547816389c2 0x18a20b3c44318aa 0x3fd20b5c69b07c2 0xb2c64e41a789c2)))))) (q (q (q (q (q (w 0x30402180bc8453 0x9fe1b386268087 0x265a010c0210419 0x37c17d428582ae) (w 0xb4e1698d108557 0x3382176c2bd0479 0x8943d642f199a2 0x65a17ac3670c16)) (q (w 0xb5a0cbc29907f6 0xbf61888f47021a 0x1792178c4e105e1 0xd9c57b4045808a) (w 0x18c64f4303827a 0x240078012860f 0x2a340d7822a8013 0xb4432c86991dfe))) (q (q (w 0x68c5d88e8c801f 0x6be0dc8ecc8027 0x2c008801505ad 0x462d285950017) (w 0x18946a58dd91bad 0x33141a1870500ce 0x1c6c34c8009151a 0x174c4d140158252)) (q (w 0x3b2c148800a85a3 0xa6a148c52f173a 0xc26088808d0502 0x1c6c35381110c4d) (w 0xc463d08b86861f 0x281c4de4313990a 0xc6679b8440862f 0x2e6043806b0171)))) (q (q (q (w 0x2fc047809f02b5 0x130c0ad40438086 0x3212021c043099e 0x228a04fc2c500ba) (w 0x2a18dc1ff03e2 0x1f442de431f8146 0xc8643f8a6d1102 0x16f2191c3410475)) (q (w 0xd044c34327862e 0x39e406387a08653 0x1b440e987ec818f 0x3bc5f981210f36) (w 0x3c413e82450786 0xcb61298aae83a7 0x136a184c6a70611 0x304246829b08ca))) (q (q (w 0x2a9c0ad432f811a 0x23414080c08663 0x4fc24040c183da 0x73620281cd00c6) (w 0xbdc17c88350041 0x9c46e89bb0fca 0x204432a8359039e 0x21dc51788810f5e)) (q (w 0x17c3cb40219b6a 0x18c035883e85ef 0x307c08e8312866b 0x22043d7881104fa) (w 0x48402e83138e7a 0x22043e88c1f02aa 0x23c18343378e7a 0x42e085800b05ae))))) (q (q (q (q (w 0x2b64471434383da 0x1b0c204434992f2 0x404617434d9c7a 0x10145d382d7079e) (w 0x13841d1852d07e2 0x29b408c8acc86b7 0x2ea08cc73d10fe 0x2ee20d8c2eb0362)) (q (w 0x2dc545435d821a 0xd867b484a0816f 0x3c9c7b980ed0f35 0x26ec1c587f50592) (w 0x1f4451783b9004e 0x220443b83951022 0x73c1ac873d11ba 0xd8e2dc8cc8804f))) (q (q (w 0x5a21b2c129198d 0x5a60d681ab018a 0x27620d6c2cd1be5 0x6b443c436b9d0e) (w 0x11dc593815a86db 0x15d448985cd143e 0x332c1938c0d1822 0x26cc4ec84af169a)) (q (w 0x22043e885171432 0x21b418b887f14da 0xaaa193c73d10fa 0x38fc3f28a910506) (w 0xc9a141c0ef18ee 0xc8a155c36d0e4e 0x7ec63b898d179e 0xc8e4e089c71342)))) (q (q (q (w 0xc8c5b387b50bd5 0x2fc40fb80ef0076 0x27040788fc3181a 0x20444db89a1138e) (w 0x21dc53088810fa2 0x21b418b887f14da 0x2d32191c73d10fa 0xc9e3938a1906d6)) (q (w 0x21fc53683230556 0xc3a155c36d0e7a 0x38f462b83670c16 0x119c38d86a50142) (w 0x22dc15e891f03da 0x17c295848308fe 0x244c2e68a1f00aa 0xc8460881f70236))) (q (q (w 0x145c4ec80f11f86 0x156415584530886 0x1f442f0873b0296 0x21b418b88211102) (w 0x16e468984af10fa 0x29b45a6855d0ae6 0xdb4665873d10fe 0x1ba41b887270012)) (q (w 0x21fc53683268557 0xaae37482ab0e7a 0x287a05fc31f017d 0x127c0058c11164e) (w 0x173412b431788ee 0xc5c27a857509ee 0xa9c48981ed1b02 0x145c50888b70642))))))) (q (q (q (q (q (q (w 0x3c443b8a610786 0x15443f8a6d1b76 0x3c40fb872700be 0x360405f42578e7a) (w 0x95c43740bf83da 0x2fa12bc2ab06da 0x95c37442ab854e 0x1c9c1b584f484af)) (q (w 0x387439e887714c2 0x95e437825706da 0x360405f84c50015 0x1ccc4a54317854e) (w 0xc8640c803c863f 0x267c191c3411311 0x95c1b681e90e4e 0xb3446c42578e5a))) (q (q (w 0x315a193c7271312 0x1c6c34c830f0026 0x12dc4c3860b0456 0x24321898b1f4e) (w 0x1a641878c5686db 0x182c624822b0e36 0x3eb47d28971143e 0xdb439380090c86)) (q (w 0xc9e193825716ea 0xdb63938341133d 0xc9e193836f9be6 0xdce3938b3b11f1) (w 0x25b44c38c25001d 0xdcc18e400f8012 0x1954007431d864e 0x262c7d384b70692)))) (q (q (q (w 0xdcc18e836d12e6 0x1cb412b85e1064e 0x176c108400f90de 0x1a943538b2702b6) (w 0x247f842578012 0x23dc2ed8f0e863b 0x7b40a084c50146 0xe6c54943278012)) (q (w 0x16c400543499596 0x56416688d486db 0xdd653685bc86e7 0xdde405880f169e) (w 0x28721bcc1591429 0xe064c4837f82b2 0x1462e186b300a1 0x7ca1c2c6b31099))) (q (q (w 0x95c45a41f38b86 0x28044fc8f27063a 0x202c358825d169e 0xc6461487d31012) (w 0x252c0288247104e 0xec43c889af0616 0x5040f480f10bc2 0xc2dc8f6e8713)) (q (w 0x1c0c387876b0a4e 0x280409e8c411e52 0x5041c483870e5e 0x1564488879103d2) (w 0x5641668373135e 0x13bc2f083b10ae6 0xc2c1c0857d0aea 0xf121c4c4af081a))))) (q (q (q (q (w 0xd4442583191626 0x40c0eb85eb03e6 0xe242e3839904c2 0x252c2be8575095e) (w 0x28520f9c30b0702 0xc2c1c081f30572 0xe060ac89c283e7 0x1ebc53081d31f85)) (q (w 0x214c42488110fa2 0x7a407885eb18fa 0x2254251831883a7 0x91c5a3803314aa) (w 0x1ac418e8a008067 0x21b436f86dd0d1e 0x178c0fd8319101a 0x24440a080330b86))) (q (q (w 0x91c0ac89af0f22 0x15d42f083b10ae6 0xdfc185894b0afa 0xe1218ec1e901e2) (w 0x30a43b688270d1e 0x17ac42988110006 0x27e21c2c9af03d2 0x2aa45fe8e5b1e3a)) (q (w 0x30a413d88090422 0x12d44138a93116a 0x26bc185894b0946 0xc643b943898012) (w 0xe241c285c303f6 0x5644d787911222 0xc741c683970702 0x15d42f083b10ae6)))) (q (q (q (w 0x7cc185894b0afa 0x7ce0f480f106fe 0xe640198159135d 0x3c40f481f30b8e) (w 0xc2c4a5857d0aea 0x7ce1bc837306fe 0x2d639980b51309 0x2854017873713fd)) (q (w 0x2984077431d9306 0xd40938809179e 0x20a418c8a93170e 0x15f42ba8ddd104e) (w 0x385c1aa80f1048e 0xa3c50e412783d2 0x3a72147c1f31312 0x170c0194379805e))) (q (q (w 0x3c42be8575024e 0xc7c093c39303d2 0x261218fc96f06f2 0x25bc18f8a0b024e) (w 0xc740f9828f016a 0x1ebc13e40b583e6 0x7b418b41279022 0x55445381f380aa)) (q (w 0x37aa147c4491e4e 0xbc0ac82770e66 0x90e2e1824284ef 0x24440398b27062d) (w 0x70c0f581d7116a 0xc7e6fb8984863b 0x7cc45a437984ee 0x620f9cf2702aa)))))) (q (q (q (q (q (w 0x9f454987f3093e 0x1f44554880f10a6 0x2c9c0f987c90f9e 0x282c1c683991222) (w 0x8ba00cc0f1135e 0x17ac02f88530592 0x31d424f87f718fa 0xd5473c8a930fd2)) (q (w 0x1b3400c82471c2e 0x6607889af1416 0x298405982830835 0x1f243e683f11552) (w 0x24440a081f30a56 0x15f42dc85c70bc6 0x2ce07889af1416 0x24c5548eb90535))) (q (q (w 0x7cc76e87c90512 0x57444180f10282 0x8be00481a3027a 0x227444d87d106e9) (w 0xa0e1db86970eea 0x1a7c117891106ee 0x68c09e815d1106 0x1b34059872f1402)) (q (w 0xe5c70b829d1666 0x21941bc8a1d0032 0x9dc50589af104e 0x242ba857d016a) (w 0xddc39782828167 0x2cc59389110b8e 0x282c366882710ca 0x287400c8397135e)))) (q (q (q (w 0x15d42be80b504ee 0x156400c83970486 0x287427785e10296 0x15f405a82771386) (w 0x1f8c0b440b38aea 0xd2444a889d0542 0x29520b4c25f0d72 0x8be2e1849f0d6e)) (q (w 0x315a121c7090b89 0x27e425486990612 0x2cc1b9425f8012 0xc7446a40b386f2) (w 0x2fc45a428383d2 0x32a415e80bf9b5e 0x38e43ae88090772 0x15f42ba8ddd1526))) (q (q (w 0x318407889af1416 0x22d40608edc8537 0x2804252813d1b5e 0x6e4429872f0bd6) (w 0xb5a150c0090b86 0xd26119831d8186 0xec62087a30256 0x5547e182431c92)) (q (w 0xa843e88003024e 0x11dc441869f0122 0x5045938c610536 0xe341cc83971222) (w 0x26bc5058517070e 0xdcc0788a1d0616 0x15cc13b82830166 0x2d1a1bac379016a))))) (q (q (q (q (w 0x29521bfcddd1c72 0xb2437b84a50d5e 0x1a7c40883b7057a 0x2c9c63088830542) (w 0x6e414186cd0282 0xa8650e85c308ee 0x11f425282c91941 0x1fdc150891103a6)) (q (w 0x170c5a383550fd2 0x26bc50586cd06fe 0xdd4123840d143a 0xa0c059837301e2) (w 0xa861bc80b504ee 0x318415e82bf017d 0x2a5c34f8090817f 0x13dc1e784350c3a))) (q (q (w 0x15401d812b0186 0x202c5308b4f02aa 0x2fc71d80351012 0x145c0d28b2718c2) (w 0x2407881b90506 0x4f4357832a806b 0x5a40e38a011942 0xd448885c703a6)) (q (w 0x15cc6ee87d70f8a 0x1b342be85750302 0x287418589af1416 0x3c41418247081a) (w 0x2c9c05f403586e6 0x97c05fc0d71222 0x1dd444a84a5116a 0xd42e186bb14aa)))) (q (q (q (w 0xdd4150829d1666 0x287414180b306e6 0x2d42b9827706f2 0x5646f640b38012) (w 0x641b940b5805e 0x2874141857d0aea 0xdcc18f4019863e 0x315c382830e81af)) (q (w 0x27e425486990ede 0x29da0b4c0091666 0x1a843e48093100a 0x3b740f988830512) (w 0x4f40ae8141164e 0x2d92049c00901e2 0x1c7c52a889d0826 0x171c1bb85150546))) (q (q (w 0x35c07880931222 0xe5c14189af1416 0x2804599831f143a 0x6414e81690c92) (w 0x2405985730c86 0x12941aa8fbc8033 0x1adc52a8b47112a 0x24e123837f0b86)) (q (w 0x31846d782ab1169 0x1f041a48c4081af 0x1f440018fc30486 0x31f4429805700b6) (w 0x24406b84a50bd6 0x11dc2e188830d3e 0x24445938c610536 0x145c1c3838d0732)))))))) (q (q (q (q (q (w 0xc2c2b98283135e 0xc7c1b980f1143a 0x2172001c0191386 0x24c32b8b471c72) (w 0x1b344d78a0b0006 0x3c450e80b30506 0xe00c831f06e6 0x1aec3ba80bf1129)) (q (w 0xe5c01a81690b86 0xdcc50e8003053a 0xa0c00c89c3063e 0xe05986430ae6) (w 0x220c0a08f291e25 0x24443998b27130a 0xec43c8804f0b8e 0x3c4c44140198bc2))) (q (q (w 0x24440a08b271e52 0x641c98399130a 0x18ec20086af17c6 0x1e4474c8bb10c7a) (w 0x17841d88573143a 0x83c777860b0c86 0xc50a80b31386 0x1e4474c40198012)) (q (w 0x1cc23340358012 0xabc15d88b511aa 0x70c0f581e90802 0x2ec400c863d0c76) (w 0x3bbc107860b006a 0x17841d885731386 0xc50a80b30c86 0x2ccc55d86da8033)))) (q (q (q (w 0x203414e86b510da 0x178c0fd837f0632 0x15cc01982470b86 0xce004857d0aea) (w 0x2ff433c870f0629 0x2c9c74c8e65046a 0xb52048c0090282 0x28041fd813d1d0a)) (q (w 0x50404889f90c8a 0xcc1c383991222 0x1ccc4c2837301e2 0xec42b98a1d0f22) (w 0x282c05986430bc2 0x640018a15135e 0x2c9c03e83308067 0x244407b80750a7e))) (q (q (w 0x75c6d788b511aa 0x6401981eb03d2 0x2405986430006 0x1c94296400384ee) (w 0x220c62284011f0a 0x664e18b2717fa 0x39240a0827b1db9 0x282c13083b51222)) (q (w 0x392412040338012 0x4f401983551c72 0x1cbc50081a30067 0x20942f588531022) (w 0x16442e1849f1082 0x1d64d78a0b1c22 0x20c415383270685 0x3e142588c1880fb))))) (q (q (q (q (w 0x3ca2048c9c3116a 0x2d743a486c1075a 0x13440b38a230dee 0x4f40ae88830d3e) (w 0x9843978a010346 0x244153807d1222 0x7a4547855b0b76 0xe0c46a83b1143a)) (q (w 0xa8c342409393aa 0x40c52a835506a2 0x24442e3839904c2 0x92c50080190167) (w 0x10f4229845b094e 0x37dc4c2809300ea 0x13840c0874f1386 0x1b341c188d503d2))) (q (q (w 0x15cc00189d5143a 0x3c2437582068033 0x10e41a78c61097a 0x36c454b898505ca) (w 0x6e40588d6701b6 0x28742988ac90602 0x38e472540758012 0x204411783971c92)) (q (w 0x170c2f588530f5e 0xcc5004093893e 0x17ac42988110126 0x170c24f8841104a) (w 0x1ccc7088591130a 0x2ca019c9af1416 0x4f40ae8883164e 0x37dc4c2824b1402)))) (q (q (q (w 0x1b3421e8453094e 0x6432189c3143a 0xe0c46a81e900ea 0x15cc0018a8f13aa) (w 0x3c3457a8f288127 0xec40d282611446 0x3492059c009143a 0xb5c13481050e0a)) (q (w 0x2cc48888311dba 0x220c34f816716ba 0x92c500813d02ba 0xcc2ad8733130a) (w 0x270c00c86430126 0x1d3c2b98a1d00ea 0x23540f48a8f0302 0x2400189d50706))) (w 0x33 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,5131981991395531406129043448799285),(3,8412377381734373883920),(4,163),(5,14631420108),(7,7933054824775393484853),(8,139103322218702),(9,132506655146159),(10,633901773564567417596147302600),(11,626462042926857258339456458773),(12,42041866001031754586023740451842433077),(14,13023815693936053395461),(15,1315106069726666765),(16,2535600816102031307675343092178969),(17,1117018615965098104),(18,21103644606216729521894477578664927260),(19,170161290305797828916345393786474832584729),(21,123709488275657),(22,8191322758109539328135),(23,2040039),(26,5132063720527356960465789694361757),(30,6653437518339196800118881595760708),(31,86441664369572614550798343),(33,4868335443787030466444542472159367),(34,972895731307323527),(35,8043753310768690602117),(37,36573843402999164714557457),(38,4169401061503622676497),(39,5030631829196304556706807041998880),(40,314470925711914877905315282969),(49,9731907719),(50,1387144423317872660),(51,132503634845858),(52,13490004103),(53,9731907717),(54,84627943648315083336130577),(55,13909408028264029921305),(56,13490004101),(57,10268844169),(59,6896623451315922887678103935950873),(60,69521536649081426923864264),(61,76473450434700800018800841),(62,40546342471961258926582168741997682833),(63,84931208287541496396652561),(64,38385793097221177249865748),(65,999917328065290387),(66,623996739030503505968629194772),(69,71334740884036637108084869),(72,22655996369027426181641414845862739802230368763929),(74,96718751479049958212427805),(75,130302598054029),(76,2515298597341651348065471051612188),(77,3568489495869432145972232978303389259463270408),(79,153825243599987664419887988331581316194313),(82,4868347824397788202099940894433415),(83,309519165702374330993159348249),(84,76472860120872193237770402),(86,9150598493086072537208),(88,626472621212277855036726550648),(90,2039934),(91,2564887904300109642599874577517408548455424145),(92,7674566196924947480709),(96,7674624744820420255880),(99,419245490366274176847365094384573421338630),(100,1351817),(102,73752813911220776453972115),(103,9335137992516717682876),(104,2040001),(105,1581111),(106,279804977834523933116106801160),(107,614091105309866124841919119376),(108,11073994836),(110,1121517267924459716),(112,122416283436329225825755142),(114,1531274456545533971),(115,8215069157966257656968425051930630),(117,9445872500154771898583),(119,1531270604227944453),(124,20771337599837721755763337266649415684),(125,9445872508401713111253),(127,76473450412173454421926028),(132,626459623230327427493937692812),(133,2720987676172014131664438552542878140195815569),(135,2341916595716082732560086597214793787911407724474088652832),(136,15369347237),(137,5756068780064155664437),(138,954848893111279669),(139,7822104116319625445429),(140,1382810916588868923926203911319784345466830876),(143,1950127361685168153),(145,37782916774043986845671444),(146,1085494519158972589),(147,15975173130948329078804),(148,16175145189),(150,38385793119739175319576596),(151,1499188),(153,68010268698601747129802897),(155,824246153117728854),(156,574474001996506921287833665669),(158,15503646887),(162,9335083949321189236886),(163,7932901679850490855571),(164,40546342506625997988951071781161582725),(166,9298113876332685008950),(167,574473395282684437937206501401),(171,15503720512),(172,2039991),(173,131956026753228),(174,8892375605649576943782),(175,16711860310),(177,73752592532275843491405957),(178,74962108724252676436459620),(179,626472621212241802047096029268),(181,8892375604549931081892),(186,62644372528673860516952405679890702344),(187,990912328974688415),(188,136352394838070),(189,212947147625596995554257289220),(190,981885336094474395),(191,583945645280939089262663028902021004730388),(194,386605299501656585157741767432309592686596),(197,9482639882014462361750),(198,30528513220560427768061972),(199,62870636581021727692275848),(201,46196027622608640038621168621785784326),(202,2031683),(203,571993588077164205907767476360),(204,1753174),(206,968374535333118078),(208,9445746394416463192209),(209,16175145191),(211,9003024538847128756420),(214,1253497),(215,9445818463005617758384),(216,4219177004745284363123610434470021),(217,972895730300772473),(218,594281042293027106009832898692),(219,8523368657784918974599),(220,16175145161),(221,633897843965317322347839201425),(222,8302034751047588880529),(226,12987079838376689000465),(227,152464114477142015958780081212701322723377),(229,596752993362621062023832731781),(230,1040449722094067847),(232,1080973871396167761),(234,116556756353108),(236,1117009819066105956),(240,126454307217436),(247,16712016073),(251,4464580457792821952520),(253,435582533445409076593525453312685498605600),(254,14020088505352818434077),(256,8892371093252916764838),(257,42540427928838137373727211241558245496),(258,626464763231352861892042875042),(262,1315106069726666756),(263,1117019159009239113),(264,549710363957796167558068674705),(265,711654513232584737),(266,8855477606755704864967),(270,9335097462319832735908),(271,11611185285),(272,1008893188150665249),(273,59848580295409935699738759),(274,15369281669),(275,1008889889078911009),(276,7674633752569565028492),(277,76473450461726246140805320),(278,1265562078530797588),(280,9150296712871999447073),(281,12282290311),(282,12282355879),(283,38387453493361539474243616),(284,9150287705672744706081),(285,12214804534),(286,1044931881714614408),(287,16712081641),(289,1139540462862303411),(290,11363577191111498047513),(291,2398355985198288732180),(292,1368229),(294,69521425950597087592112275),(295,633901772974213054942915207252),(296,1908903),(297,123709689569481),(298,70125999554384591188443332),(299,5132043912580033989117679601164433),(300,1450121),(301,1908913),(302,15385039467770274029593),(304,4685909879624235917343),(305,136349710483510),(306,125731421515212475276140561),(307,1806001728584532012),(309,1753209),(311,626470506219336878835113705648),(313,187470759501844),(314,2535578531065224425210870703341584),(315,249),(316,102266259734690),(318,96725429056282854917668884),(319,9003074084491283415204),(320,11879686289),(322,12885737536),(323,1013430327178879126),(324,16174686381),(325,15638241481),(326,10469826588),(327,22016299441275349752743923456697752360564008624148),(328,9445818456958974992544),(329,1950141653927010324),(332,15638257865),(339,16174686353),(340,176475173322772),(342,515045321926098099812703469702),(344,136902083600448),(345,8892402629997059768496),(346,8855513641600037798089),(347,927846537203146886),(348,136905304825968),(353,7933059331129169125523),(357,11879702673),(358,1499289),(359,38386973855492673059938324),(360,77380144799410672119767247),(361,7969952819826344042629),(362,1044962122311188663),(363,9798992004),(364,36573843402994766131363865),(365,1387137823630499845),(366,126456052047974),(367,8892371075659052908680),(368,8892371075658247446664),(369,8892375604547246407816),(370,38385793119740276307656724),(371,4868347826209959081576364662882358),(372,8560262138234951213137),(373,936843840987472005),(374,1044926384022028337),(376,69521204589672051367919750),(377,837769598262722613),(378,127008962683013),(379,2271810634803806764752606127603721),(382,76473745542069733964357766),(383,29319845686869884097691656),(385,127008962560183),(386,9335151503865624060082),(387,6493974577307047788679),(388,9335083928977405091985),(390,69219305198682468769243342),(391,1139538264443338925),(392,435580207154340540889419202633322809311236),(393,11053866268715675176345957795883066567569577132036),(395,72845824132860907231518856),(397,1013398437380734992),(398,8993669139),(399,16644489336),(400,8215188009580532564283919541280836),(401,12953042998),(402,29319845686869884097708052),(403,72845713664078841734471825),(404,138551418126390),(405,8892402627247341117606),(406,68010194902618253036880031),(407,326708294684930341953505692676495208751240),(409,9224385467181551575197),(410,131951194415241),(411,1349348909755331459756506900521918566605463572),(412,9335137992517187469517),(414,1080981019094589574),(415,106691873013579375486484548),(416,1581239),(418,96725429056282854917644313),(419,116556286443604),(421,1099002567986733211),(422,569519521055222926080761659551),(425,7084401006900166230069),(429,2010816754017695255447190666511030392892940270282220511305),(430,8449599695888791609477),(432,69219120722232883017269396),(433,8227810860157752311837),(434,9445818459157528420528),(435,15638257893),(437,954848891366023261),(438,1139532216391024797),(439,991296),(440,16107118704),(446,864795044049289269),(449,1139528917520195737),(462,311992928758686608703401328670),(466,860288145685758111),(467,348491185511860379494719260172708702502965),(468,7084410015748688412725),(471,5756068781163868618805),(488,881519697280694527320983674912),(492,332153477494243710764112688966967449649205),(499,702645114753835061),(501,1026932878649892996),(508,614066017663774060303509528596),(516,1035941177416278150),(528,70126220946838673564442760),(529,633900261816934025358023565432),(582,7637744768020833730696),(589,557140118928181498678174949518),(623,136351656697976),(632,596758434119235748101247860910),(650,11806488200064138469401),(657,122608969900183),(774,15436906723),(777,84930913099093473694523412),(782,8043748802220925706402),(788,1062977070777794724),(791,1071984270166614182),(795,1711436584052072501),(803,38388006873149807557607455),(809,16644882552),(841,76473782561672966346342588),(853,1080994217999302828),(866,123160269267102),(867,68010194893611054184792209),(869,131407076245678),(884,13422764104),(886,4612194975767178092576),(913,71335183677961896652873934),(922,15436529751),(934,1013428127551529110),(936,12987079838375883300889),(942,229252201357332),(969,2039961),(972,68725181423645),(973,14647012049144898576388),(976,1823994134176776196),(977,3318039),(980,3136216737647471829014),(983,3547445),(985,3318025),(988,3318029),(989,3481873),(992,212945636025492529259076435972),(993,1153060608666992819),(999,3514649),(1000,3547417),(1004,37783101264017566357487648),(1005,27807507699133690547486740),(1006,3514653),(1007,3547421),(1008,3383583),(1009,3547423),(1010,3252517),(1012,1769972931565568044),(1014,1783483730447679532),(1016,1819512527466643500),(1025,614085362838499057492575682680),(1032,3547457),(1035,2515281263158786803703400460992540),(1036,3318087),(1039,2695449),(1040,3514697),(1042,3318109),(1043,14942340130748496445506),(1048,959367336615452819),(1051,414377898989232148),(1071,4685909879623765975069),(1072,1085494519158989007),(1078,3481969),(1084,10201538584),(1089,1117012568181407864),(1098,38387453479834795660148768),(1099,1753214),(1140,9335047906772287815708),(1162,1013428127954034847),(1167,1026930674659663941),(1178,8523368657785120546951),(1182,1080989263351193705),(1189,876598),(1199,70125999540869394259697826),(1208,1026930674659958889),(1216,7046949003121733664788),(1228,11806208967541325561887),(1235,1878069771674361916),(1236,106389641527147772022104089),(1238,102762421323924269040902169),(1247,235299515310100),(1287,8449599696438547423365),(1296,71939646596775861007605961),(1300,3416421),(1303,3416445),(1304,37782916796576829731733536),(1310,3383679),(1317,1387144422915022873),(1319,1878047777884643353),(1322,38387453493361538668937248),(1328,3416405),(1329,154487558414356),(1334,3514721),(1335,12987079838376688607257),(1337,19647332203720034750799892),(1347,3514709),(1349,8191322758108935544991),(1351,139104663568468),(1354,11806479192864883712025),(1357,544992733543440404),(1360,633901773675207329297907171490),(1362,9224471039422963835027),(1364,3416373),(1365,999917878961954963),(1366,9445872508949925167261),(1367,68010194889103605864071327),(1368,2793781),(1369,382843355278901268),(1370,7969961829224622055559),(1371,8080498149338322731155),(1376,9335052421375286984858),(1380,9335043411426850447508),(1383,9224371956933029240979),(1384,18777394174305893411925937044559413268),(1386,209460992057364),(1387,563000534983155732),(1388,563003283292266521),(1389,4612100396326712680473),(1390,4612100382582011887636),(1391,9445818464106941358256),(1394,176475643224084),(1401,4612100385331395133472),(1402,105565935476894),(1406,136899398647832),(1413,1013430327178879174),(1415,9224371956382870790301),(1417,3449161),(1419,279805884528888644087987830792),(1420,136899399245848),(1423,4612122919274463854624),(1424,4612122918174146920480),(1427,1139531116677685405),(1428,100065759715352),(1429,9335097462319832735945),(1430,27808430103891370167140360),(1431,972895730300788883),(1433,1139514621251829917),(1434,9003029041897000100023),(1443,2398355985748044546068),(1444,1531274456545533977),(1447,3449113),(1448,2629913),(1449,1153058409375523029),(1451,4612172442925433061408),(1452,4612172442924828983328),(1454,9150553435095270719608),(1460,999917329071923353),(1466,4612122914324849532953),(1469,19647332181193240051105812),(1472,5679589725277450111145773069705236),(1473,70126220964835477874401430),(1474,109963377631304),(1475,1000352269977598010409617891360),(1477,563000535318700052),(1479,10330613570575056158737),(1485,1387155418031357977),(1488,229254349103124),(1489,3579091739247865233428),(1493,1157562001888608368),(1496,15503581351),(1498,1261083214357930004),(1499,1531279404348022804),(1502,1139535514053419196),(1504,14228570196),(1506,9187478468785342161058),(1512,73753035317191151377784965),(1513,99136086640974748669124625),(1514,604181237950603191449312477208),(1518,1139534415213011092),(1519,8560329705974398378119),(1523,61147003104702867452716371966354128924),(1527,96718751551107551914565649),(1528,12987079838376621940768),(1529,10330559504839942021139),(1534,9150589481488032718968),(1535,626472621212277855036726567032),(1537,136354877923448),(1538,9150553444994096554104),(1542,12987016787981436035104),(1545,462799306878925532512718438117670727499780),(1547,9150553421901131186296),(1549,1040453574143418569),(1550,999917329072070806),(1555,68010268698602296885616785),(1556,1000352270494138392211066626080),(1558,8781695141208057897161),(1559,9003002018100078477460),(1560,532355325019664381411561349136),(1563,1531274456545304595),(1565,9003002018100078084165),(1566,1040449725718405270),(1568,7932955736241568268447),(1571,138555176222744),(1575,7969961829224622252167),(1576,34154847921514998585786385),(1578,9335169515514481582200),(1579,626471413061253001856599474333),(1580,614083549412826601206813065336),(1594,122408425186410819356295234),(1596,1121517267924459668),(1597,8855482117502896029894),(1598,29319919473846178935898120),(1599,70126220933327874010955926),(1612,8191327264457543311495),(1619,1067478469435760772),(1620,11806208974138261053457),(1623,12986944728737324933137),(1631,76473782561672966145056988),(1637,4464621025928227135520),(1638,111225344855152483302383633),(1642,14093884491596093440062),(1646,1139543212379906212),(1648,972895731307823254),(1652,1031445275377049801),(1663,9003002018649834406021),(1664,9187469459386929922181),(1665,27808430103891370167156756),(1672,8117540287063193264261),(1674,9335137992517186986129),(1676,569517707998579934007720591494),(1677,1387155418836803613),(1679,1139528917520589001),(1682,76473782525628771802038429),(1685,7932987261437885997188),(1686,1153058409375506633),(1687,972895731106570390),(1690,8301967182756440096913),(1695,999917878962176135),(1699,8523395679382683246727),(1703,972895731106242695),(1711,11806488200064943775769),(1715,9003002018649833971859),(1727,62871706577752443885592712),(1728,72845344589573134576918664),(1731,11806353092076257116189),(1739,12986944719391476154397),(1744,11806479192865823432736),(1745,991299),(1751,1117003217701371920),(1753,977398225181523992),(1754,206716307120201),(1756,11806208975238309601309),(1760,1071983720276877513),(1761,604184865318429938479321612437),(1762,12986944727637813633041),(1770,2150116177182228783602249391816713),(1772,9335137996365679403184),(1773,1265558229099126809),(1785,1491065),(1786,16644751480),(1787,16643981367),(1790,15033376864),(1792,1139534415213011140),(1794,1040455223679312073),(1795,138555176247420),(1796,16913473660),(1797,574473095154568256077478568134),(1799,1585320401457225760),(1800,2515281262251981731506388558430236),(1801,1884281),(1803,25692072022796618007052313),(1819,1139534415213011077),(1821,11806353092076257017881),(1822,126457260597391),(1823,12544240880419003080729),(1825,96718677692073663508422681),(1828,14905541226988472623148),(1834,12839492374438441771036),(1835,38388006945207401125765145),(1837,11363649248705133256724),(1839,9335137994716411928752),(1848,1022435877098930326),(1851,14020088505352482988085),(1852,14905446628856040955950),(1853,626464157218677831915835392145),(1864,9150598490336890331256),(1872,2576128492272046993798201755557932),(1881,1535774206540029981),(1887,562996686222499865),(1888,12987016787981905371153),(1890,8302007728900404772999),(1891,5030394144708872336056133819244564),(1892,1265558228562255897),(1898,11806425149670294814737),(1899,11806425167262682431505),(1901,9335169517714511872120),(1902,4888635188480499354405059534512278),(1911,9150666049822886010953),(1914,8560329707621518287023),(1915,8855482117502895767718),(1918,18135842811238431282331656),(1927,549700692145365843807275499662),(1928,13577871053491706396720),(1938,87),(1940,1130507972356915350),(1942,10330469431197724491796),(1944,8194407950801318875095517702299680),(1946,42041784868921391234353129650459525277),(1955,1139529467276009619),(1966,1139534415614607388),(1967,1026935627428962436),(1971,76473450434700800018342033),(1972,1031444175731146949),(1974,8194885799887723414043628885344281),(1980,36574175444402937182822425),(1986,9150485859658302169097),(2000,986407080079646870),(2002,1080973870188404841),(2017,10330559516384881221654),(2021,4686035998006323879967),(2022,1387177409069359124),(2029,19647258425753687946420244),(2030,17614238560735380225243086713983975468),(2032,1035942826683719814),(2033,11806425149670160539665),(2036,1878056573507633157),(2050,1134976381840236629),(2056,16711139392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2540410 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc0d4811d0f41 0xc8473c4033970e 0x212c35a82611626 0x2ff4707804f1222) (w 0x12bc50585170b72 0xf2027c453142a 0x3cc442588191626 0x7a42e382610ea2)) (q (w 0x8545454075895e 0x1d44888b270127 0x3844229845b009e 0x282c0c0851700a2) (w 0x270c0f484e1135e 0x235450a8c030c62 0x13e3a789d50706 0xb5c2e181cd0121))) (q (q (w 0x15cc22981671c22 0x282c54781810e9e 0x27541c188d5135e 0x1445fe809280a3) (w 0xe644888b271062 0x300c6fb8985009e 0xe0c46a81e909c2 0x287400c800313aa)) (q (w 0x14c24b85dc809f 0x10140e6806306b6 0x30bc19e810d0286 0x261401e813d079e) (w 0x2c4c61487331032 0x214c4258a011022 0x16ec2f580910e5e 0x12bc027843f0ab6)))) (q (q (q (w 0x17842b985171386 0x23540f48a0b151e 0x285400189d50706 0x137a027ca1d0032) (w 0x146c56040518162 0xb5c287836102e6 0x18f42008405067a 0xbd430580351762)) (q (w 0x13c3218eef041e 0x285450e80511386 0x15cc4ea84e10032 0xc54785e10762) (w 0x5645a98bc08033 0x640018777047e 0xc0ea89d8806b 0x14615c8a18809f))) (q (q (w 0x14e257833f0bd5 0xfc4429829319c1 0x14e25780530bd6 0x16e42998159170a) (w 0x7a41c18b19079e 0x3cd203ac3831632 0xc14179826d04e2 0x183421c848902b6)) (q (w 0x33a40ac81ef07fa 0x14405a80751a3e 0xbf46b380db008a 0x2f1406e853318f2) (w 0xd40178a8f009e 0x242b980030032 0x1d60ac8bc0809f 0x19144e38ce913f9))))) (q (q (q (q (w 0xb72049ca050c96 0x3492059cb850c96 0xbcc13682710d56 0x12240ad8747060a) (w 0x33a41fe860d0872 0x14404980b31a3e 0xbf46b38159008a 0x190c03a8bc50a66)) (q (w 0x640178035009e 0x242b98003151e 0x2540bf880e8007 0x944278401983c6) (w 0x2d1c1c38f29046a 0x1a4a01ac60d154a 0xacc38286cb06fa 0x88a027c1290e46))) (q (q (w 0x13c01a405180c6 0xd647a83570762 0x13e09e89811881 0x14416b82ef006a) (w 0x1a7c26882a70116 0x176c28d851d0122 0x78c2dc8bfd0bb2 0x644c2885f1222)) (q (w 0x270c28b8db301d2 0x282c4d78357143a 0x8d418a403591ea 0x9ec0be834b04f2) (w 0x2d1c1c38e490382 0x3a40f183570c1a 0x217c48889850282 0x11dc413844d11ea)))) (q (q (q (w 0x1460048a0b135e 0xa9c144820b1e1d 0x1a6415940758012 0x10247f0849100a2) (w 0x24444c28a8b1c7a 0xd32028c8f510be 0x2d1c05d83870416 0xec47af83eb08da)) (q (w 0x24440f183570bc2 0x38f447a80e910be 0x5dc1a9876e812b 0x1a641b082e30e8e) (w 0x12461780950252 0x141f3802d0466 0x178471e807500a2 0x644c28a8b0282))) (q (q (w 0xd5c1d889c301d2 0x24442708a0b135e 0xb647a8a1d10be 0xe1c16b82ef1881) (w 0x2445a384d10116 0x31d47248b468093 0xa5403581b080a3 0x18bc12182d70dce)) (q (w 0xe9c6208ac105de 0x2d1c02483871106 0xa2435080510122 0x351c2008edd04f6) (w 0x2a2c01681a3027a 0x644c280350282 0x145c6d9853501d2 0x78c1ab89af1416)))))) (q (q (q (q (q (w 0x217c48883b109c2 0x244e188f5143a 0xd5c1728262806b 0x22e06d81e300eb) (w 0x2ff409e869f0091 0x261455582f10b72 0x23541f381130032 0x143c60b80db0116)) (q (w 0x282c4e1803519fe 0x13840f18357135e 0x23d450e885f1222 0x2ff41028c58806b) (w 0x14c468f8cff0093 0x287442f8911006a 0xd600484e111ea 0x612048c7af1495))) (q (q (w 0x54407387b9018a 0x1f443ef81271852 0x214c02c805d1022 0x31440f185eb18fa) (w 0x256257835701d2 0x270c04a8ae503f5 0x145c6d9853101d2 0x78c1ab89af1416)) (q (w 0x6dc60140b393aa 0x2d627080fd05ae 0x642dc88031309 0x26bc50589c3012a) (w 0x187462c409586ae 0x2540118d1f01f6 0x143c06d80b511aa 0x1e4448880b319fe)))) (q (q (q (w 0xd450a8a1d10be 0x2a3c47a85e10762 0xd600489d509c2 0x4f416a870d1881) (w 0x19245a38a01070e 0x92462040b38c86 0x1c8c088870d074a 0x1a7c05989f902d6)) (q (w 0x2ff428d85d90bb6 0x2429889c30c86 0x22741cb810e8167 0x1440488b4710a6) (w 0xb409e8edd04f6 0x644c281410166 0x14c429a80e91386 0x26bc50585171b66))) (q (q (w 0x1b3432181e306ae 0x23d450e885f1222 0x13c68c402d8012 0x282c4e18019130a) (w 0x13840f18357135e 0x122027c85f1222 0xf9c065804f1a3e 0x36c04588d50226)) (q (w 0xb467f850f182e 0x23d450e885f1222 0xe9a016c00909c2 0x261460b83a5027a) (w 0x1e4442f80191222 0xbd4305830f143a 0x3a44e1820f1dde 0xec428b8db30a62))))) (q (q (q (q (w 0xd5c4d78a0b0bc2 0x2450a864311ea 0x19140ec89c28093 0xb5a027ca01041e) (w 0x14627080fd036e 0xebc61e80951439 0x36c027805111aa 0x28540248cff0a1e)) (q (w 0x27542708035005a 0x16042c18577151e 0xb6001857311ea 0xdac017858103c1) (w 0xb4001836b03aa 0x2c30680cc806b 0xbc46978d1f19d2 0x13841d783e70226))) (q (q (w 0x14cc63c8d010f26 0xbc389803509c2 0xe2b98003005a 0x11c381814705ad) (w 0x6dc2878d2f1f42 0x23546d981070262 0x30ba016c4e10a2e 0x31f418a80db0e06)) (q (w 0x134452a8f85070e 0x1bec357849d08c2 0x16e45fe86a315be 0x184420d40358282) (w 0x2d5c4058b13082e 0x12c462083871c86 0x1ac61788b50e06 0x87c16f80550052)))) (q (q (q (w 0x351c1f882d7021a 0xa244fc80350a5a 0x20c40a08edd024a 0x7a43998985027a) (w 0x270c60181a3005a 0x3f2c48884e106b2 0x20c416b402d8012 0x34443998985189e)) (q (w 0x1e34488802d0a62 0xec42b98a1d1f96 0x13842c288f50bc2 0xc50d857f13aa) (w 0xe440eb8da0806b 0xb3409889851222 0x22d403981f902c2 0x269c4048869199a))) (q (q (w 0x1c844fc8eef0d22 0x23546d9810717aa 0x285427083590a2e 0x1260b18882808f) (w 0xd64028c2611439 0x22d40e682d680e7 0x16e45fe804d02c6 0x100402482d6809b)) (q (w 0x1345458d47161e 0x13847948c410e06 0x12609e81411062 0x1c84305811104fd) (w 0x2d5c347869113f2 0x240248387074a 0x287439989851806 0x11c0f480731222))))))) (q (q (q (q (q (q (w 0x28544ea83591386 0x305c61e8652808f 0x14c468880511222 0x275447a8035008e) (w 0x286c2bf858506b2 0x271a01ac0030ae6 0xbc50c809300a6 0xf3c5e285b90a66)) (q (w 0x2463c80db01ba 0x11e63c810715fa 0x2434481864b00a5 0x3f6c024c8bb121e) (w 0x8841ac8533005e 0x3f2c024404d8bc2 0x1784110804d008e 0x2f142dc8533005e))) (q (q (w 0x41c06d80dd079e 0x2362023c00918f2 0x16e44e38a1900a6 0x12417282e68093) (w 0x5640c781d1044e 0x3d7c71e864304b6 0x1e3c7b48ce116a6 0x11c2ed85d9027e)) (q (w 0x1784083833d008a 0x34045e283b1005e 0x3741e7853309c2 0x241ac8c7901b6) (w 0x11c14688f2808f 0x1e3c6964047805e 0x1614023404983de 0xec42f085730092)))) (q (q (q (w 0x311c0f48052808f 0x27145018a170c96 0xf3c06d8049008e 0x3742998c790b72) (w 0xbc2f08573178a 0x532023c0090762 0xd1c024c1590e6e 0xc01a80470afe)) (q (w 0x11e01a80031c12 0x1146a782ed0771 0x7a455482d71012 0x36446c8fcd0202) (w 0x340406d879311f2 0x8fc270853318f2 0x1614024804586b2 0x1141a3857f0ae6))) (q (q (w 0xd402380030ae6 0xa3a022c5850afe 0x238c4b988ff0bb2 0x56406d81e905ca) (w 0x31e40ac87931652 0x247e58359178a 0xd42b9804503aa 0x1362c2857f008e)) (q (w 0x23fc0808ab505ad 0x1ccc270853d11c6 0x138463c8d0102b2 0x1147e581d50a7a) (w 0x15cc2bf8585009a 0x1245014045806a 0x1b345d58b53005e 0x11c0228e07047e))))) (q (q (q (q (w 0x1b2001c003006a 0xdec184403580fe 0xb5c018832e808b 0x67c183816d066a) (w 0xdec13481ed1cf6 0xc6004808d0502 0x842023c6a50015 0x7b427385d9016e)) (q (w 0x133c00540498012 0x3c4096404d8986 0x14e1cc8e1680a3 0x33c3be81910521) (w 0x6d426f407397ba 0x138471b8f4700e6 0x9dc4f889d50a5e 0x9dc50e8c030006))) (q (q (w 0x1abc012877480ff 0x36c28786ff0c76 0x117c4038b47147a 0x8c41cc8e571abe) (w 0x15cc48a813d1222 0xd6446a89af1416 0x27c44ea84e10a5e 0x68c26f800304ee)) (q (w 0x286c0c0872f1402 0x3b12012c27700fe 0x359c0d382d707c2 0x1a444fc8721141e) (w 0x22d40f282c716b2 0x9450a878b0376 0x138446a83b10ae6 0xc4f889d50a5e)))) (q (q (q (w 0x287413b807f1436 0x974132402584ee 0xd940d789f91386 0x6841b488b500ce) (w 0x220c556869f099a 0x243be80eb05a2 0x36041188bb480ff 0x7fc15385d5015a)) (q (w 0x3c403688b51a2a 0xf4c6ed808b91aa 0x14dc4e1801513f2 0x13bc46a877d00fe) (w 0x26c0a089848127 0x1f3c3dd880f17de 0xb1c03680958f9a 0x270c45a8f8503ca))) (q (q (w 0x180424e82531d22 0x26e2ea81f1164e 0x227415e87d11701 0x23c2dc8cd5112a) (w 0x1e474888830c02 0xd445a81ff0d8e 0x3c431886b10c96 0x148c5c140799386)) (q (w 0x182c1218ef718f6 0x2ce09e86a506ce 0x86c40887e30065 0xf4c5db8ab31072) (w 0x163c2af80b313f2 0x114c1a78f31104a 0x16e42e980ad168e 0x282c00189f10ae6)))))) (q (q (q (q (q (w 0x28543a780f1135e 0x1ccc4c289c30732 0x2f4411e403384ee 0x3bdc16b8ef5044a) (w 0x1c6c1b3860b17be 0x46c56840b3827a 0x1274585828707e2 0x7fc0de86010016)) (q (w 0x1b440f8bd2816b 0x7fc36380b4816f 0x3bbc1e980b7116a 0xcc55580b313f2) (w 0x1ccc4c280791402 0x8c407881811386 0x285404d89110732 0x27c446a80250126))) (q (q (w 0x1e613b85730006 0x36bc45a81ff1afd 0x225412982bd058e 0x2d62dc85cf015a) (w 0x205c22b845f0db5 0x20342ae85cb10da 0x22d41638515112a 0x27c42b980b50266)) (q (w 0xe640c089af1416 0x2ec45998bbc816f 0x18fc12a8c2d015a 0xfec70282991442) (w 0x2dc35786b11402 0x26c488823100f2 0x24c50a874f11aa 0x15cc00189f1004a)))) (q (q (q (w 0xb5a03cc00904ee 0x2b605c8c170936 0x2960ff80a3014a 0x5bc08b82eb04f1) (w 0x2ccc73d819f02da 0x294005808f0452 0x240ff8b271d22 0x10c04382d6814b)) (q (w 0x2f9a021c1ff091a 0x145444a880d10da 0xcd402140878732 0x2de13b8c028087) (w 0x2b60f885d50159 0x5bc19a80c104f1 0x2c047819f02da 0x2b405080a31666))) (q (q (w 0x2c9c0f881cd1d22 0x12cc04a40a18012 0x3e140f282c700da 0x17540f880a1116a) (w 0x62a04ac9c3142a 0x1aac08d8c570e02 0xaf4165828116f6 0x100404180430166)) (q (w 0x7fc74886051106 0x1408b40438012 0x110c19a8109055a 0xadc05e4005811e) (w 0xbbc156831504b2 0x23c002800d0276 0x235474880430886 0x160ff813d0462))))) (q (q (q (q (w 0x3fa43e8879b02a1 0x395401e88231036 0x1fa43f6883d102a 0x26416282c104ce) (w 0x2aa40638a4e801b 0x202435a8121023a 0x3428a808716f6 0x2cc4fc8eef07a6)) (q (w 0x145c2ad8747159e 0x270c3a789af1416 0x91c0c080330c62 0x261450a80f10732) (w 0x25411889110e66 0x24c03c8537016e 0x15cc00189f111aa 0x1452006c277004a))) (q (q (w 0x22d4163806d16a2 0xcc4c2800d000a 0x244411883990e66 0x14dc4e180b7012a) (w 0x15cc0498a1500f2 0x13bc0c0800313e2 0x9dc46a802501e2 0x362698aae800b)) (q (w 0x1b2019c06305ad 0x270c1ac88b51d92 0x1dd423d8274807b 0x293c40d8899082e) (w 0xf4c0b2404386b2 0x1bdc3578043079e 0x31040cf8387052e 0xb5c1f882ef02da)))) (q (q (q (w 0x23463f80c900aa 0x84409e80c105d6 0x17544d78a0b0282 0xa9c26c80ab1386) (w 0xf405b81cd0346 0xc4f881f1001a 0x1450d86cd0ae6 0x2413b88d5004a)) (q (w 0x3c41fc827709be 0x286c012835911aa 0x370a006c277000a 0x1c140cd804906ce) (w 0xa0404681110dfa 0x844273833302e2 0x1ccc45a89851d22 0x270c0538c5113f2))) (q (q (w 0x17540f884230c0a 0x13bc00189f10ae6 0xd6446a802501e2 0x343c58a151436) (w 0x241d88277000a 0x24441188052801b 0x1450d8359001a 0x1613b88d5004a)) (q (w 0xee40a8809f02a9 0x3640487c9076a 0x1613b80051439 0x98a012cb6909bd) (w 0x1401eca1d0e66 0x2bd41d4400584ee 0x12609689108087 0x3a41ab85d5143a)))))))) (q (q (q (q (q (q (q (w 0x2612029c8f511aa 0x162439989d5122a 0x1447a800313e2 0xb44005406384ee) (w 0x1e63be833901d6 0x286c50e80630109 0x23d446a80e900f2 0xc4f8800500a6)) (q (w 0x142031c57304ee 0x3d9c4888a1d06ae 0x293c3e4806d116a 0x27544e185891436) (w 0xd5c031852f0a6e 0x1402988f511aa 0x15cc13b800313e2 0x2454040898480c7))) (q (q (w 0x23d446a80e90472 0x3a4476389c28107 0x270a042c601065a 0x202c5a7806d180a) (w 0x2140fa88b51fc6 0x26140a0852b050e 0xd5c04189d505ca 0x23d446a80e90472)) (q (w 0xd5c024808380a6 0x1447a88d501d2 0x28542b9800313e2 0x872042c27700c6) (w 0x139c620888304a2 0x2a2c112870f0e16 0x27471e824d05ae 0x2d1c1c381bf1a6a)))) (q (q (q (w 0x26140a089f103ea 0x2e0c77b408785ca 0x2cc1b3860b05de 0x14dc4fc8087027a) (w 0x27c417289850282 0x632043c8f506ae 0x21c024408d81d2 0x314450d88b5011a)) (q (w 0x14dc4ea89c30b12 0x8e41ab80850a5e 0x14c47a88d501d2 0x285400189f1000a) (w 0x9dc50e827700c6 0x18e09a84de8093 0xe640e48357168d 0x2752042c5d51222))) (q (q (w 0x21e06d80f517ba 0x180445a82871d21 0x18c03a81c303be 0x23d42b98087010a) (w 0x27c4024853b000a 0x3e2031c00304ee 0x6ac01f8775090a 0x60c40387e1147a)) (q (w 0x2d1c6dc80e301e6 0x175448881c90732 0x282c00189f10b72 0x162c024814b06ae) (w 0x1447a80631436 0x2754024802504ee 0x23d40318a1b0b12 0x9dc50e8277000a))))) (q (q (q (q (w 0xc06882b08007 0x960019010800b 0x9201fd00513b1 0xd0426f4005800a) (w 0xe00280031336 0xb5a012c86d1e21 0x2adc30e404985ea 0x140018a1c80c7)) (q (w 0x1606981788007 0x1d62e785d30619 0x137a042cd3f0679 0x144cd4087922a) (w 0x24e143832c811b 0x7f204cc7d91385 0x8c4fc869115aa 0x3a40ee80030132))) (q (q (w 0xbfa04cca1b06be 0x270c45a8f850962 0x11341fa81ca813b 0x27e169807107ba) (w 0x20607480811439 0xa7c19d80c51ba9 0x61c1dc832502aa 0xd5c0748d87068a)) (q (w 0x2ccc55040a183d2 0x8442ed810b0596 0x16bc38e8b270062 0x286a018c00903da) (w 0x47448880310c6e 0x30a43c887a10186 0x20440f489af1416 0x26a44248a2f10a6)))) (q (q (q (w 0x266c4f88a151386 0xec02e8a1d0006 0x7a404e832502aa 0x1ebc3ef80a111ea) (w 0x26a442988110fa2 0x266c4e18a15095e 0xc50589af13e2 0x27e4024804e8063)) (q (w 0x244406a8b171062 0x1640a981210082 0x30a450e40398072 0x3b406f80390f42) (w 0x23d44c281e90062 0x1f443d787df0142 0x12bc4d488531022 0x27c44cd89c3142a))) (q (q (w 0xc60018a0b135e 0x29840188b4913a9 0xc4e189a91092 0xc64f8899b142a) (w 0xe646a8bff0131 0xe4488885f1439 0x9cc5a44039942a 0xd5c074803913aa)) (q (w 0x287201cc8d50006 0x204453685e703f6 0x28c444988910956 0x27e41ac86911cee) (w 0xc05880231436 0x28540f489af1416 0x179a011c9f11336 0x214c6148c0d18ea)))))) (q (q (q (q (q (w 0x1063e787d1101e 0x18453088491d81 0x1e8c0958001186e 0x304a000c03b0f66) (w 0x30a44048a6101de 0x5547e1803b0002 0xb3c07881e90082 0x304a000c0f103d2)) (q (w 0x76424801d14c2 0x8c4ea80011439 0xc4206803911ea 0x145c50a8df7130a) (w 0x266c4d78a0b0006 0x64f888d5000a 0x26bc50580191439 0x23d4074899b06ae))) (q (q (w 0x365c750401991aa 0x214c1a28d870bce 0x1f3c3e88aa9101e 0x8e1ab81e90f92) (w 0x1743e080c50fb5 0x8c79681550076 0x3a41ab81e910be 0x282c0018517143a)) (q (w 0x266c47a8019135e 0x270c4f888d5000a 0x1c74593807c8033 0xa8c08e82f68047) (w 0x1f441db815102aa 0xd5411b88531022 0x9841cc85c714de 0x170c7ee403183d2)))) (q (q (q (w 0xe5c1c681270b76 0x2bcc4498b1f1642 0x8c50d83590eaa 0xc04e80311222) (w 0x1b340f489af1416 0x5ec20b40399386 0x212c3e88b13171e 0x3e146e284b110a6)) (q (w 0x145c0d28023116a 0x1064c289c3135e 0xbdc3f6879b02a5 0x20443e885150546) (w 0xd541a8823710a6 0x9841cc85c714de 0x30ec020404983d2 0x1f2020c5af0e3a))) (q (q (w 0xb445a859b0a06 0x2c842dc84b10a4e 0x286c3c68359163e 0x12448881410082) (w 0xe406d80ed01be 0x7a44d78a0b0006 0x270c36689f11336 0x28742708df7130a)) (q (w 0x2cb41e780fe805b 0x31544418055011e 0x3e840f68327062e 0x287401889110282) (w 0x3c45ba809d1436 0xc01689d50ab2 0x27c44cd81e9135e 0x37dc4c289c30d9a))))) (q (q (q (q (w 0x235400280010032 0x266c0f480808033 0x30741b18a1a805b 0x217c488814117fe) (w 0x26144cd81e9143a 0x20dc4ea402d805a 0x266c1ab8003005a 0xb0c031402d81d2)) (q (w 0x2d7416b85290202 0x27c3998985189e 0x23d42708531143a 0x3db2018c009005a) (w 0x71422a8c75038e 0x13e42f385ed17e2 0x203c429827d048a 0x1f3c3e88aa914c2))) (q (q (w 0xe607881e90f92 0x20440938c751ed9 0x17b441c84ad015e 0x1f0400e8c370bce) (w 0x3f0c0aa805700b6 0x69459380d70072 0x26bc50580030a2e 0x3c420686cd03d2)) (q (w 0x763998b751436 0x287400e82cf1221 0xc01889d501e2 0xb447a899b03d2) (w 0x27c446a80010032 0x10040234001800a 0x1d34143800a800b 0x2413c40198a6e)))) (q (q (q (w 0xb60048b32803b 0xe92018c0090c39 0x2476e40398012 0x11e004895e8083) (w 0x842024c0091a55 0x24054404f8012 0x16e004819680af 0x512004c00900cd)) (q (w 0x1865ee8e37075e 0x30a417c8ab101c1 0x16450e8ba11012 0x27545d087c902aa) (w 0x26bc505800300c2 0x8e450a89c30002 0x23d41ab88d501d2 0x7c56e4061811a))) (q (q (w 0xb0419d87ed0fca 0x61c0c48a95076a 0x1d7437687dd1012 0x183c0308a1b137e) (w 0x8e450a8a0b0006 0x23d41ab88d501d2 0x14c293401f811a 0x13842978e3707b2)) (q (w 0x23400089d5151e 0x18413989ac80c3 0x235407489c30006 0x27e404688f506ae) (w 0x286c348812280c7 0xd5c00f89f900c6 0x23400188f501d2 0x21200fca1511aa))))))) (q (q (q (q (q (q (w 0x13842978bdd00ea 0x18e00085a913aa 0x244402285d5009d 0x2e84628800d116a) (w 0x44d78a0b0006 0x3646a80f1011a 0x29435880351169 0x175404a8a01041e)) (q (w 0x7c2d489c311aa 0x285404684ef0002 0x30a410682a8806b 0x16402e87a10fce) (w 0xd54078815517e6 0x3401a891114c6 0x282c0018733130a 0x183c50a808d135e))) (q (q (w 0x7c03188d501e2 0x287401a82311386 0x3600f808d00c6 0x1ccc4c281b50ca5) (w 0x13842978e371e8e 0x17418840458002 0x2cb44088121023a 0x8c441c83991a06)) (q (w 0xf4c01a84f91222 0xc02289d501e2 0x235404689af1416 0x27e400f8a151386) (w 0x2752006ca1d001a 0x36c56b403595b6 0xd6400187210a1e 0x168c29784e1011a)))) (q (q (q (w 0x1e2c0dd40458002 0x224c4088fe3116a 0x1144fc86911cee 0xd6401a852f0b46) (w 0x285400f800d1436 0x2341d880010006 0x1d403c400d91aa 0x22d200fc52f0b42)) (q (w 0x130403686fb054e 0x545278edb0f92 0x1df434c801f13aa 0x270c46a808d0002) (w 0x2442031c00d0252 0x1ccc3238985122a 0xd5c11c80010006 0x19e50e808d11ea))) (q (q (w 0xc0318a1b006a 0x23447a835711aa 0x270c75989ac80c7 0x19c50d407591aa) (w 0x27e403a89d500c2 0x23400188f500c6 0x1cc3be801480c3 0x11401a40638b52)) (q (w 0x400180631436 0x18400688d5011a 0xf4c116808a808b 0xc03989d501e2) (w 0x18e046800111aa 0x20446af80871221 0xc50e87551126 0x2341ac88d50002))))) (q (q (q (q (w 0x27e40318a1b006a 0xc0068061008a 0x364e188d5011a 0x10ec31484d5012d) (w 0x1c41ef8225006e 0x1c2c40140358516 0x2d7400c80531656 0x40068537011a)) (q (w 0x45429b828b006a 0x66000800d0056 0x20c0a0874d1db5 0x14dc46a80511222) (w 0x4006802b13aa 0x285404688f506ae 0x29ca01aca1d063e 0x6415e89850726))) (q (q (w 0xac4ea80f11cbe 0x23411c88f511aa 0x40068035143a 0x3764018826e8033) (w 0xc629b877d01d6 0x175403d80571c15 0x6401882a70412 0x1df426981b90406)) (q (w 0xac04683b1006a 0x66000800d0a6e 0x23d400c8ebf1435 0x2354000802b13aa) (w 0x12740124019801a 0xedc21d8629101a 0xb1c03883df044a 0x326455588b505ae)))) (q (q (q (w 0x280435880b5184e 0x137c02382b51b82 0x24441cc82310516 0xac4ea8a150136) (w 0x16a450e853711aa 0x23400680010032 0x3414c8c02804b 0x1b7460282e88063)) (q (w 0x4e201ac6b10c8a 0x21b401a8a0107f6 0xb5c16383b7101a 0x309c64c8aab116a) (w 0x4f431f40358a6e 0x1abc3588a0107f6 0x137c0188035016a 0x8c41cc802513f2))) (q (q (w 0x16a450e809b1222 0x275429b88d5011a 0x64000800d0056 0x1e2c2114025942a) (w 0x20247f188b503fe 0x9450d83590eba 0x3c404683b1142a 0x4006802b13aa)) (q (w 0x1fa012c01911aa 0x14dc04688d50b52 0x4006802b13aa 0x286a00cc0250032) (w 0x23400180191716 0x3401589d501e2 0x9dc01e88d50002 0x25f448a890c8003)))))) (q (q (q (q (q (w 0x46fa400393de 0x6609e8040801b 0x123401b83e309b5 0xa041758089043e) (w 0x439a815e804b 0x32000c00d005e 0xb5a000c00102b2 0xca006c07100d2)) (q (w 0x1cb4000402f80d6 0x32bc2dc81748063 0xd639380008067 0xde01a80310645) (w 0xf4400584770231 0xd740b189fd01f6 0x3c277871d06b6 0x284450f8f2513d6))) (q (q (w 0x21dc51484af1366 0x1cf443f8a6d1042 0x23e42b9840d1f4a 0x28640008ccb0b72) (w 0xb5c19e80248017 0x20c40f6804f066a 0x244c45b84e11a8e 0x8401f8fe313d6)) (q (w 0x2c3a783590e56 0x292c66588f90b72 0x1e444cf81e91ef2 0x220440887af006e) (w 0x281450889890e7a 0x1cec01a8fa51432 0x1ca40008031081a 0x21e40008dfd0002)))) (q (q (q (w 0x1cac000400b8002 0xd0412788a6804b 0xf629784ef0f02 0xc3e084050639) (w 0x54419b805900ba 0x2f7471b80db02aa 0x22043e886550bc2 0xb5a001c0011b6a)) (q (w 0x2f7471b8003165e 0x37cc7098a1f126a 0xdc14287270e5a 0x2f4a001c52f0002) (w 0xca4700803d079e 0x2f7419e8212807b 0xf448a893502ae 0x1cb46f98e13143e))) (q (q (w 0x2c29780030e4e 0x36d443f88210caa 0x95c31640038002 0x247c489871b0c16) (w 0x23e445b8217079e 0x1b45cd84f7066e 0xd040ab80f11a36 0x37cc7098a1f13b2)) (q (w 0x1f4432a840d0e4e 0x21dc53088810f5e 0xf600180011b6a 0x1da01fc36f0001) (w 0x182c1b38303000a 0x1643b8a610e36 0x22bc027804d0181 0x1062ea8b27000a))))) (q (q (q (q (w 0x1445780070669 0x244c71f8b270082 0x384c50f89d911f2 0x73c0f287271be6) (w 0xc01e803f03b6 0x36d443b8a610016 0x439d81950002 0x2842001c00104d6)) (q (w 0xe001894b0e66 0x46da811f1101 0x238c48a88da800b 0x180c2ea88a2800f) (w 0x1c18d85a30376 0x3f8c2978021000a 0x36d4440881106b2 0xa143c580310002))) (q (q (w 0x1d3c000873b006e 0xa12002c00104d6 0x2764396806f0646 0x2c0018005006a) (w 0x2842001c0011b6a 0x400180058e4e 0x439580010e52 0x2362001c00106e2)) (q (w 0xe0018007806a 0x380471b80490289 0x79c25880328017 0x272c00789c88043) (w 0x79c0aa40338002 0x3c4f5403780be 0x262201ec00113ea 0xe9a020c0350062)))) (q (q (q (w 0x38dc38e83d90086 0x2c03980cf0b42 0x14bc001840d0efa 0xb82005c91509c2) (w 0xdc0aa88b700aa 0xfc43628c7e806f 0xa420c819d07d6 0x22dc01182e100aa)) (q (w 0xdc00b83cf0096 0x337404881e911f2 0x287c4fa80d9133e 0x10341a084e102ba) (w 0x21fc41088810fa2 0x4f40d180010e7a 0x281401e89eb09de 0x9744fe4017881a))) (q (q (w 0x2c008801513b2 0x287c1a0815d0efa 0x28140d1813d13d6 0x10340208035002e) (w 0x439e88770006 0x1bec3a480088017 0x7c6538f5f197e 0x1df470085a11c6e)) (q (w 0x190c20681990e3a 0x1df411580148013 0x25c406c8cdc8023 0x225c00789f4802b) (w 0x103450f801509de 0x444b8400f8002 0x28140078a1f0012 0x2c393840d0002))))))))) (q (q (q (q (q (q (w 0x439580010006 0xbd409b80188013 0x82005c1a3024a 0x3e43f8a6d00be) (w 0x3c16f802f116d 0x64418873d0512 0x50447c80d912e2 0x27ac0d1840d09c2)) (q (w 0xcc01889890016 0x28142068ad916ea 0x53a005c9f50002 0x25c454d400f8222) (w 0x276400c80f1001e 0xc44c489150282 0xd64206800b13d6 0x2e0008a050346))) (q (q (w 0x18ac00e8b351ed1 0x276406c81250e42 0x182c00988610346 0x3bf42088ab2801f) (w 0x3c078814f042e 0x9c39689711312 0x73c4f589b31422 0x10340d1800b1226)) (q (w 0xd640008a050d9a 0xd40048003007e 0x439480010e56 0x7da001c00110f2) (w 0x22043e881510076 0x16bc56440098e7a 0x27ac47c89c713b2 0x7dc00481928017)))) (q (q (q (w 0x1cf444087d102a2 0x20441ce8ed7001f 0x1e8c3d9873d1102 0xc4a008c1e90fe2) (w 0x24008801385b6 0x1ebc03281e903ee 0x46000873d1102 0x20441ce8ed5001d)) (q (w 0x1e8c3d9873d1102 0x7dc00480130fe2 0x1cf444087af00ca 0xcb2007c0010062) (w 0x23e44fa8b270b52 0x244c009c897138e 0x4400781c3039e 0xd450f80310122))) (q (q (w 0x3e000873d1102 0x3c06d80f10015 0x220401a8a1f0122 0x1f0a007c0010e7a) (w 0x4f418a868f0f22 0xd3c4c4811b0db2 0x1cb40a88387054a 0x17840f48e3b05b2)) (q (w 0x1f4440886cd0e76 0x1cf443e886d1102 0x4616083b10002 0x18f47ae83fb13b5) (w 0x23a43e0829901ca 0xbec3b7801b0ae6 0x1b64381870d0d1e 0xe1c1528f29062a))))) (q (q (q (q (w 0xee41db811b069e 0x20440a881f70012 0x21dc53087af0fa2 0x244160887d10da) (w 0x439e8881027a 0x240e180128013 0x24450f80111226 0x1cf444080311312)) (q (w 0x73c4cc40098002 0x3c4074800a8023 0x287c008800901b6 0x3c1608035140a) (w 0x1cf44408811007e 0xdb2004c0010006 0x23e401686930b3a 0x80419587050dfe))) (q (q (w 0x4f416a8a4b02ba 0x271c1fd80311312 0x68c39e88810f5e 0x28644f58001140a) (w 0xc01f8035143e 0x1600080050012 0x672004cda30001 0x30f460d85310292)) (q (w 0x3c4309400b87f6 0xd3c2b98692801f 0x7a417c8ba30023 0x441da401381e2) (w 0x2aa4543880909ea 0x16e41c380130ffe 0x3f0c08d8c7f062a 0x2c4ec80f1001e)))) (q (q (q (w 0x1c1437f870d0e16 0xb5431f893d13fa 0xc44c4813d0606 0x14321803f03d2) (w 0x271c1fd8a1f0012 0x401a8a050006 0x10840d9800c8017 0x27d429b8e0504a6)) (q (w 0x28144e383fb0016 0x143218001006a 0x27aa002c0030012 0x1cac0028009806a) (w 0x384c00040058002 0xc37480008017 0x3e01c8c40801b 0x14c402d80710339))) (q (q (w 0x30c45594011987a 0x1cf4404864f1952 0x3bf44408aa900aa 0x276407881271cb6) (w 0xd5448981cf0022 0x1c3410c899f001e 0xc0c16a89fd0682 0xc401a8989027a)) (q (w 0x9ec006829907f6 0xc002800b0002 0x147928008800b 0x5040f88092800b) (w 0xac4ec40098a6e 0x12005c9c713ea 0x2762002c0010e52 0xc44c489eb0022)))))) (q (q (q (w 0x28144e3803f16ea 0x1cac01a80050006 0x3600087290002 0xc01a800b13d5) (w 0x2e0788025001a 0x271c007c02b13d5 0x9401a89f50006 0x1e644ec4011801a)) (q (w 0x4601a80050022 0xfec08d8e7105a9 0x73c70987a90532 0x15cc4c480091226) (w 0x27ac5c5872d0a6e 0x4447c800f13b2 0x2c01a89c713ea 0x3401f8359004a))) (q (q (w 0x1c00280010006 0x4bc000c001035a 0x163968df68007 0x2612001c0030476) (w 0x40018005025e 0x4ee 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h44 h58 h59 h64 h92 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2540410 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z819,Z4151,Z819,Z819⟩,Z1808,Z2483⟩,⟨⟨Z261,Z3864,Z261,Z261⟩,(R u21 Z1080 21),(R u37 Z1970 37),Z2695⟩,⟨⟨Z492,Z3966,Z492,Z492⟩,(R u92 Z1317 92),Z2154,(R u121 Z2933 121)⟩,⟨⟨Z671,Z4060,Z671,Z671⟩,Z1549,Z2342,Z3306⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3658,(R u1 Z43 1),(R u1 Z43 1)⟩,Z922,Z1846,Z2583⟩,⟨⟨Z334,Z3896,Z334,Z334⟩,(R u21 Z1132 21),Z2017,Z2794⟩,⟨⟨Z517,Z3996,Z517,Z517⟩,(R u92 Z1428 92),Z2207,(R u121 Z2980 121)⟩,⟨⟨Z722,Z4079,Z722,Z722⟩,Z1585,Z2367,Z3325⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3749,(R u1 Z103 1),(R u1 Z103 1)⟩,Z981,(R u37 (R Z1888 u5 5) 37),(R Z2646 u123 123)⟩,⟨⟨Z405,Z3923,Z405,Z405⟩,Z1191,Z2045,Z2839⟩,⟨⟨Z557,(R Z4023 u20 20),Z557,Z557⟩,(R u85 Z1481 85),Z2259,(R u92 Z3094 92)⟩,⟨⟨Z776,Z4110,Z776,Z776⟩,Z1656,Z2389,Z3427⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3820,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u21 Z1046 21),(R u101 Z1932 101),Z2678⟩,⟨⟨Z463,Z3944,Z463,Z463⟩,Z1226,(R u121 Z2093 121),Z2887⟩,⟨⟨Z613,Z4042,Z613,Z613⟩,Z1529,(R u101 Z2304 101),Z3193⟩,⟨⟨Z792,Z4127,Z792,Z792⟩,Z1755,Z2435,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z824,Z4155,Z824,Z824⟩,Z1814,Z2487⟩,⟨⟨Z285,Z3874,Z285,Z285⟩,(R u85 Z1104 85),(R u101 Z1986 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z500,Z3972,Z500,Z500⟩,Z1339,Z2161,(R u121 Z2941 121)⟩,⟨⟨Z697,(R Z4064 u127 127),Z697,Z697⟩,Z1554,Z2348,Z3310⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R u65 Z65 65),(R u65 Z65 65)⟩,Z929,Z1859,Z2590⟩,⟨⟨(R Z352 u69 69),Z3906,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1156 85),Z2023,Z2799⟩,⟨⟨Z522,Z4008,Z522,Z522⟩,(R u92 Z1433 92),(R Z2220 u123 123),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z747,Z4088,Z747,Z747⟩,(R Z1601 u127 127),Z2371,Z3331⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u92 Z1017 92),(R u101 Z1892 101),Z2650⟩,⟨⟨(R u65 Z437 65),Z3929,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1205 u20 20),Z2049,(R Z2856 u127 127)⟩,⟨⟨Z562,(R Z4027 u20 20),Z562,Z562⟩,(R u85 Z1490 85),Z2263,(R u121 Z3138 121)⟩,⟨⟨Z780,Z4114,Z780,Z780⟩,(R u101 (R u65 Z1698 65) 101),Z2398,Z3433⟩⟩,⟨⟨⟨Z177,Z3827,Z177,Z177⟩,(R u85 Z1060 85),(R u101 Z1936 101),Z2682⟩,⟨⟨Z471,Z3949,Z471,Z471⟩,(R u121 Z1265 121),(R u121 Z2106 121),Z2897⟩,⟨⟨(R Z643 u5 5),Z4048,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1536,(R u101 Z2316 101),Z3206⟩,⟨⟨Z796,Z4131,Z796,Z796⟩,Z1760,(R Z2459 u64 64),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4160 u127 127),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1834,Z2553⟩,⟨⟨Z291,Z3878,Z291,Z291⟩,(R u85 Z1108 85),(R u101 Z1996 101),Z2764⟩,⟨⟨Z505,Z3978,Z505,Z505⟩,(R u92 Z1372 92),Z2167,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z709,Z4069,Z709,Z709⟩,Z1559,Z2354,(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R u65 Z69 65),(R u65 Z69 65)⟩,Z933,Z1865,Z2594⟩,⟨⟨Z378,Z3911,Z378,Z378⟩,(R u85 Z1166 85),Z2029,Z2811⟩,⟨⟨Z545,(R Z4015 u127 127),Z545,Z545⟩,(R u92 Z1438 92),Z2251,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z752,Z4098,Z752,Z752⟩,Z1606,Z2375,Z3351⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1024 92),(R u101 (R Z1904 u69 69) 101),Z2659⟩,⟨⟨(R u65 Z446 65),Z3933,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1217,Z2053,Z2865⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4031 u20 20),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1501,Z2267,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z784,Z4119,Z784,Z784⟩,Z1724,Z2412,Z3439⟩⟩,⟨⟨⟨Z183,Z3831,Z183,Z183⟩,(R u85 Z1066 85),(R u101 Z1940 101),Z2686⟩,⟨⟨Z475,Z3953,Z475,Z475⟩,(R u121 Z1280 121),Z2135,Z2903⟩,⟨⟨Z648,Z4052,Z648,Z648⟩,Z1541,Z2325,Z3210⟩,⟨⟨Z807,Z4138,Z807,Z807⟩,Z1765,Z2464,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3649,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z901,(R Z4164 u127 127),Z901,Z901⟩,(R Z1842 u44 44),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R Z298 u69 69),Z3882,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1112 85),(R u101 Z2000 101),Z2790⟩,⟨⟨Z511,Z3985,Z511,Z511⟩,(R u92 Z1424 92),Z2198,(R u121 Z2976 121)⟩,⟨⟨Z718,Z4074,Z718,Z718⟩,Z1563,Z2361,Z3320⟩⟩,⟨⟨⟨Z88,Z3715,Z88,Z88⟩,Z970,Z1869,(R Z2641 u123 123)⟩,⟨⟨Z401,Z3918,Z401,Z401⟩,(R u85 Z1170 85),Z2035,Z2824⟩,⟨⟨Z551,(R Z4019 u20 20),Z551,Z551⟩,(R u92 Z1443 92),Z2255,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z772,Z4104,Z772,Z772⟩,(R (R Z1632 u28 28) u64 64),Z2382,Z3378⟩⟩,⟨⟨⟨Z150,Z3782,Z150,Z150⟩,(R u92 Z1032 92),(R u37 Z1909 37),Z2674⟩,⟨⟨Z455,(R Z3939 u127 127),Z455,Z455⟩,Z1222,Z2057,(R Z2881 u64 64)⟩,⟨⟨(R u92 Z597 92),Z4035,(R u92 Z597 92),(R u92 Z597 92)⟩,Z1513,Z2275,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z788,(R Z4123 u127 127),Z788,Z788⟩,Z1751,Z2421,Z3452⟩⟩,⟨⟨⟨Z187,Z3860,Z187,Z187⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1959 37),Z2690⟩,⟨⟨Z481,(R Z3960 u127 127),Z481,Z481⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R Z2143 u44 44) u58 58),Z2910⟩,⟨⟨(R Z665 u69 69),Z4056,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1545,Z2335,Z3302⟩,⟨⟨Z814,Z4145,Z814,Z814⟩,Z1798,Z2474,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3610,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z821,Z4152,Z821,Z821⟩,Z1809,Z2484⟩,⟨⟨Z262,Z3866,Z262,Z262⟩,(R u21 Z1081 21),(R u37 Z1972 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z495,Z3969,Z495,Z495⟩,Z1319,Z2155,(R u121 Z2934 121)⟩,⟨⟨Z678,Z4061,Z678,Z678⟩,Z1550,Z2344,Z3307⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3660,(R u65 Z62 65),(R u65 Z62 65)⟩,Z924,Z1848,Z2586⟩,⟨⟨Z335,Z3897,Z335,Z335⟩,(R u21 Z1133 21),Z2019,Z2795⟩,⟨⟨Z518,Z3998,Z518,Z518⟩,(R u92 Z1429 92),Z2214,(R u121 Z2981 121)⟩,⟨⟨Z723,Z4082,Z723,Z723⟩,Z1587,Z2368,Z3326⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3752,(R u65 Z115 65),(R u65 Z115 65)⟩,Z982,(R u101 Z1889 101),Z2647⟩,⟨⟨Z406,Z3924,Z406,Z406⟩,Z1196,Z2046,Z2851⟩,⟨⟨Z558,(R Z4024 u20 20),Z558,Z558⟩,(R u85 Z1482 85),Z2260,(R u92 Z3097 92)⟩,⟨⟨Z777,Z4111,Z777,Z777⟩,(R u37 (R u1 Z1666 1) 37),Z2390,Z3428⟩⟩,⟨⟨⟨Z173,Z3823,Z173,Z173⟩,(R u21 Z1050 21),(R u101 Z1933 101),Z2679⟩,⟨⟨Z465,Z3945,Z465,Z465⟩,Z1227,(R u121 Z2096 121),Z2888⟩,⟨⟨Z621,Z4045,Z621,Z621⟩,Z1530,(R u101 Z2307 101),Z3198⟩,⟨⟨Z793,Z4128,Z793,Z793⟩,Z1756,Z2437,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z829,Z4156,Z829,Z829⟩,Z1817,(R u121 Z2516 121)⟩,⟨⟨Z286,Z3875,Z286,Z286⟩,(R u85 Z1105 85),(R u101 Z1987 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z501,Z3973,Z501,Z501⟩,Z1341,Z2164,(R u121 Z2942 121)⟩,⟨⟨Z698,Z4066,Z698,Z698⟩,Z1556,Z2349,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3666,(R u65 Z66 65),(R u65 Z66 65)⟩,Z930,Z1862,Z2591⟩,⟨⟨Z353,Z3908,Z353,Z353⟩,(R u85 Z1157 85),Z2025,Z2802⟩,⟨⟨Z538,Z4010,Z538,Z538⟩,(R u92 Z1435 92),(R Z2221 u123 123),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z748,Z4090,Z748,Z748⟩,(R Z1602 u127 127),Z2372,Z3333⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1018,(R u101 Z1894 101),Z2653⟩,⟨⟨(R u65 Z440 65),Z3930,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1214,Z2050,(R Z2858 u127 127)⟩,⟨⟨Z565,(R Z4028 u20 20),Z565,Z565⟩,(R u85 Z1493 85),Z2264,(R u121 Z3150 121)⟩,⟨⟨Z781,Z4115,Z781,Z781⟩,(R u101 (R u65 Z1703 65) 101),Z2402,Z3434⟩⟩,⟨⟨⟨Z179,Z3828,Z179,Z179⟩,(R u85 Z1061 85),(R u101 Z1937 101),Z2683⟩,⟨⟨Z472,Z3950,Z472,Z472⟩,(R u121 Z1271 121),(R u121 Z2109 121),Z2899⟩,⟨⟨(R Z644 u5 5),(R Z4049 u127 127),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1538,(R u101 Z2317 101),Z3207⟩,⟨⟨Z797,(R Z4132 u127 127),Z797,Z797⟩,Z1761,(R (R Z2460 u44 44) u64 64),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z4161 u127 127),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1837,Z2557⟩,⟨⟨Z293,Z3879,Z293,Z293⟩,(R u85 Z1109 85),(R u101 Z1997 101),Z2767⟩,⟨⟨Z506,(R Z3980 u127 127),Z506,Z506⟩,(R u92 Z1375 92),Z2168,(R u121 Z2973 121)⟩,⟨⟨Z715,Z4070,Z715,Z715⟩,Z1560,Z2356,Z3317⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R u65 Z70 65),(R u65 Z70 65)⟩,Z934,Z1866,Z2630⟩,⟨⟨Z389,Z3914,Z389,Z389⟩,(R u85 Z1167 85),Z2030,Z2814⟩,⟨⟨Z547,(R Z4016 u127 127),Z547,Z547⟩,(R u92 Z1439 92),Z2252,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z754,(R Z4101 u127 127),Z754,Z754⟩,(R Z1627 u28 28),Z2376,Z3357⟩⟩,⟨⟨⟨Z139,Z3764,Z139,Z139⟩,(R u92 Z1026 92),Z1905,Z2661⟩,⟨⟨(R u65 Z447 65),Z3934,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1218,Z2054,Z2872⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4032 u20 20),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1504,Z2268,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z785,Z4120,Z785,Z785⟩,Z1726,Z2413,Z3445⟩⟩,⟨⟨⟨Z184,Z3832,Z184,Z184⟩,(R u85 Z1068 85),(R u101 Z1941 101),Z2687⟩,⟨⟨Z476,Z3954,Z476,Z476⟩,Z1282,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2906⟩,⟨⟨Z651,Z4053,Z651,Z651⟩,Z1542,Z2329,Z3231⟩,⟨⟨Z808,Z4139,Z808,Z808⟩,Z1791,Z2467,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3653,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z903,Z4165,Z903,Z903⟩,(R Z1843 u44 44),(R Z2567 u58 58)⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,Z1128,Z2009,Z2791⟩,⟨⟨Z512,Z3986,Z512,Z512⟩,(R u92 Z1425 92),Z2201,(R u121 Z2977 121)⟩,⟨⟨Z719,Z4076,Z719,Z719⟩,Z1573,Z2362,Z3321⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3742,(R u1 Z90 1),(R u1 Z90 1)⟩,Z971,Z1870,(R Z2642 u123 123)⟩,⟨⟨Z402,Z3919,Z402,Z402⟩,(R u85 Z1171 85),Z2042,Z2826⟩,⟨⟨Z554,(R Z4020 u20 20),Z554,Z554⟩,(R u21 Z1461 21),Z2256,Z3052⟩,⟨⟨Z773,Z4105,Z773,Z773⟩,(R u92 Z1637 92),Z2385,Z3395⟩⟩,⟨⟨⟨Z152,Z3783,Z152,Z152⟩,(R u92 Z1033 92),(R u37 Z1910 37),Z2675⟩,⟨⟨Z459,Z3940,Z459,Z459⟩,Z1223,Z2058,(R Z2883 u64 64)⟩,⟨⟨(R u92 Z599 92),Z4038,(R u92 Z599 92),(R u92 Z599 92)⟩,Z1515,Z2276,Z3186⟩,⟨⟨Z789,Z4124,Z789,Z789⟩,Z1752,Z2426,Z3454⟩⟩,⟨⟨⟨Z188,Z3861,Z188,Z188⟩,Z1076,(R u37 Z1960 37),Z2691⟩,⟨⟨Z486,(R Z3963 u20 20),Z486,Z486⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2145,Z2911⟩,⟨⟨(R Z668 u69 69),Z4057,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1546,Z2339,Z3303⟩,⟨⟨Z816,Z4146,Z816,Z816⟩,Z1799,Z2475,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z822,(R Z4153 u127 127),Z822,Z822⟩,Z1811,Z2485⟩,⟨⟨(R Z270 u5 5),Z3868,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1082 21),(R u37 Z1974 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z496,Z3970,Z496,Z496⟩,(R u92 Z1325 92),Z2158,(R u121 Z2939 121)⟩,⟨⟨Z692,Z4062,Z692,Z692⟩,Z1552,Z2345,Z3308⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R u65 Z63 65),(R u65 Z63 65)⟩,Z925,Z1851,Z2588⟩,⟨⟨Z344,(R Z3900 u20 20),Z344,Z344⟩,(R u21 Z1144 21),Z2020,Z2796⟩,⟨⟨Z519,Z4002,Z519,Z519⟩,(R u92 Z1430 92),(R Z2217 u123 123),(R u121 Z2982 121)⟩,⟨⟨Z724,Z4083,Z724,Z724⟩,Z1591,Z2369,Z3327⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,Z983,(R u101 Z1890 101),Z2648⟩,⟨⟨(R u1 Z417 1),Z3925,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1197,Z2047,(R Z2853 u127 127)⟩,⟨⟨Z559,(R Z4025 u20 20),Z559,Z559⟩,(R u85 Z1487 85),Z2261,(R Z3099 u123 123)⟩,⟨⟨Z778,Z4112,Z778,Z778⟩,(R u37 (R u1 Z1672 1) 37),Z2391,Z3430⟩⟩,⟨⟨⟨Z174,Z3824,Z174,Z174⟩,(R u21 Z1052 21),(R u101 Z1934 101),Z2680⟩,⟨⟨Z469,Z3946,Z469,Z469⟩,Z1228,(R u121 Z2100 121),Z2889⟩,⟨⟨Z622,Z4046,Z622,Z622⟩,Z1532,(R u101 Z2310 101),Z3199⟩,⟨⟨Z794,Z4129,Z794,Z794⟩,Z1757,(R (R Z2456 u44 44) u64 64),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4157,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1818,Z2537⟩,⟨⟨Z287,Z3876,Z287,Z287⟩,(R u85 Z1106 85),(R u101 Z1988 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z503,Z3974,Z503,Z503⟩,(R u92 Z1369 92),Z2165,(R u121 Z2943 121)⟩,⟨⟨Z700,Z4067,Z700,Z700⟩,Z1557,Z2351,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,(R u65 Z67 65),(R u65 Z67 65)⟩,Z931,Z1863,Z2592⟩,⟨⟨Z365,Z3909,Z365,Z365⟩,(R u85 Z1158 85),Z2026,Z2803⟩,⟨⟨Z542,Z4011,Z542,Z542⟩,(R u92 Z1436 92),(R Z2222 u123 123),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z749,Z4096,Z749,Z749⟩,(R Z1603 u127 127),Z2373,Z3337⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1020 92),(R u101 Z1895 101),Z2655⟩,⟨⟨(R u65 Z441 65),Z3931,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1215,Z2051,Z2859⟩,⟨⟨Z576,(R Z4029 u20 20),Z576,Z576⟩,Z1496,Z2265,(R Z3155 u127 127)⟩,⟨⟨Z782,Z4116,Z782,Z782⟩,(R u101 (R u65 Z1704 65) 101),Z2408,Z3436⟩⟩,⟨⟨⟨Z180,Z3829,Z180,Z180⟩,(R u85 Z1062 85),(R u101 Z1938 101),Z2684⟩,⟨⟨Z473,Z3951,Z473,Z473⟩,(R u121 Z1274 121),Z2112,Z2900⟩,⟨⟨Z645,Z4050,Z645,Z645⟩,Z1539,(R u101 Z2320 101),Z3208⟩,⟨⟨Z805,Z4133,Z805,Z805⟩,Z1762,(R (R Z2461 u44 44) u64 64),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4162,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1839 u44 44),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R Z296 u69 69),Z3880,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1110 85),(R u101 Z1998 101),Z2768⟩,⟨⟨Z508,(R Z3981 u20 20),Z508,Z508⟩,(R Z1393 u123 123),Z2169,(R u121 Z2974 121)⟩,⟨⟨Z716,Z4071,Z716,Z716⟩,Z1561,Z2358,Z3318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R u65 Z71 65),(R u65 Z71 65)⟩,Z967,Z1867,Z2636⟩,⟨⟨Z396,Z3915,Z396,Z396⟩,(R u85 Z1168 85),Z2031,Z2815⟩,⟨⟨Z548,(R Z4017 u20 20),Z548,Z548⟩,(R u92 Z1440 92),Z2253,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z770,(R Z4102 u127 127),Z770,Z770⟩,(R (R Z1629 u28 28) u64 64),Z2379,Z3359⟩⟩,⟨⟨⟨Z141,Z3776,Z141,Z141⟩,(R u92 Z1029 92),(R u37 Z1906 37),Z2664⟩,⟨⟨(R u65 Z449 65),Z3937,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1220,Z2055,Z2875⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z4033 u20 20) u127 127),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1511,Z2269,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z786,Z4121,Z786,Z786⟩,Z1749,Z2415,Z3446⟩⟩,⟨⟨⟨Z185,Z3854,Z185,Z185⟩,(R u85 Z1069 85),Z1957,Z2688⟩,⟨⟨Z478,Z3958,Z478,Z478⟩,Z1288,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2907⟩,⟨⟨Z654,Z4054,Z654,Z654⟩,Z1543,Z2330,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z812,(R Z4140 u127 127),Z812,Z812⟩,Z1796,Z2469,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3654,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z906 u20 20),(R Z4166 u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,(R Z1844 u44 44),Z2577⟩,⟨⟨Z331,Z3886,Z331,Z331⟩,Z1129,Z2011,Z2792⟩,⟨⟨Z513,Z3988,Z513,Z513⟩,(R u92 Z1426 92),Z2203,(R u121 Z2978 121)⟩,⟨⟨Z720,Z4077,Z720,Z720⟩,Z1579,Z2365,Z3322⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,(R u1 Z92 1),(R u1 Z92 1)⟩,Z972,(R u37 Z1873 37),(R Z2644 u123 123)⟩,⟨⟨Z403,Z3921,Z403,Z403⟩,Z1182,Z2043,Z2829⟩,⟨⟨Z555,(R Z4021 u20 20),Z555,Z555⟩,(R u85 Z1475 85),Z2257,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z774,Z4108,Z774,Z774⟩,(R u92 Z1644 92),Z2386,Z3412⟩⟩,⟨⟨⟨Z156,Z3800,Z156,Z156⟩,Z1038,(R u37 Z1912 37),Z2676⟩,⟨⟨Z460,Z3942,Z460,Z460⟩,Z1224,Z2059,(R Z2884 u64 64)⟩,⟨⟨(R u92 Z601 92),Z4039,(R u92 Z601 92),(R u92 Z601 92)⟩,Z1516,(R u37 Z2278 37),Z3187⟩,⟨⟨Z790,Z4125,Z790,Z790⟩,Z1753,(R Z2432 u127 127),Z3456⟩⟩,⟨⟨⟨Z191,Z3862,Z191,Z191⟩,(R u21 Z1077 21),(R u37 Z1961 37),Z2692⟩,⟨⟨Z489,Z3964,Z489,Z489⟩,(R (R Z1314 u28 28) u58 58),Z2148,(R u121 Z2931 121)⟩,⟨⟨(R Z669 u69 69),Z4058,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1547,Z2340,Z3304⟩,⟨⟨Z817,(R Z4147 u127 127),Z817,Z817⟩,Z1800,Z2479,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z823,Z4154,Z823,Z823⟩,Z1813,Z2486⟩,⟨⟨Z284,Z3873,Z284,Z284⟩,(R u85 Z1103 85),(R u101 Z1985 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z498,Z3971,Z498,Z498⟩,(R u92 Z1328 92),Z2160,(R u121 Z2940 121)⟩,⟨⟨Z694,Z4063,Z694,Z694⟩,Z1553,Z2346,Z3309⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R u65 Z64 65),(R u65 Z64 65)⟩,Z927,Z1855,Z2589⟩,⟨⟨(R Z349 u69 69),Z3902,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1145 21),Z2022,Z2797⟩,⟨⟨Z520,Z4004,Z520,Z520⟩,(R u92 Z1431 92),(R Z2219 u123 123),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z736,Z4084,Z736,Z736⟩,Z1596,Z2370,Z3328⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R u65 Z117 65),(R u65 Z117 65)⟩,Z985,(R u101 Z1891 101),Z2649⟩,⟨⟨(R u65 Z434 65),Z3926,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1202,Z2048,(R Z2854 u127 127)⟩,⟨⟨Z560,(R Z4026 u20 20),Z560,Z560⟩,(R u85 Z1488 85),Z2262,(R u121 Z3137 121)⟩,⟨⟨Z779,(R Z4113 u127 127),Z779,Z779⟩,(R u101 (R u65 Z1692 65) 101),Z2392,Z3432⟩⟩,⟨⟨⟨Z176,Z3825,Z176,Z176⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1935 101),Z2681⟩,⟨⟨Z470,Z3948,Z470,Z470⟩,Z1230,(R u121 Z2102 121),Z2893⟩,⟨⟨Z628,Z4047,Z628,Z628⟩,Z1533,(R u101 Z2311 101),Z3205⟩,⟨⟨Z795,Z4130,Z795,Z795⟩,Z1758,(R (R Z2458 u44 44) u64 64),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4159,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1831,Z2541⟩,⟨⟨Z288,Z3877,Z288,Z288⟩,(R u85 Z1107 85),(R u101 Z1995 101),Z2753⟩,⟨⟨Z504,Z3977,Z504,Z504⟩,(R u92 Z1370 92),Z2166,(R u121 Z2944 121)⟩,⟨⟨Z708,Z4068,Z708,Z708⟩,Z1558,Z2353,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R u65 Z68 65),(R u65 Z68 65)⟩,Z932,Z1864,Z2593⟩,⟨⟨Z372,Z3910,Z372,Z372⟩,(R u85 Z1159 85),Z2028,Z2806⟩,⟨⟨Z544,Z4012,Z544,Z544⟩,(R u92 Z1437 92),Z2250,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z751,Z4097,Z751,Z751⟩,(R Z1604 u127 127),Z2374,Z3339⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1023 92),(R u101 Z1898 101),Z2658⟩,⟨⟨(R u65 Z443 65),Z3932,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,Z2052,Z2862⟩,⟨⟨(R Z586 u28 28),(R Z4030 u20 20),(R Z586 u28 28),(R Z586 u28 28)⟩,Z1500,Z2266,Z3158⟩,⟨⟨Z783,Z4117,Z783,Z783⟩,Z1712,Z2409,Z3437⟩⟩,⟨⟨⟨Z182,Z3830,Z182,Z182⟩,(R u85 Z1065 85),(R u101 Z1939 101),Z2685⟩,⟨⟨Z474,Z3952,Z474,Z474⟩,(R u121 Z1277 121),Z2117,Z2901⟩,⟨⟨Z647,Z4051,Z647,Z647⟩,Z1540,(R u101 Z2322 101),Z3209⟩,⟨⟨Z806,Z4134,Z806,Z806⟩,Z1763,Z2462,Z3522⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3645,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z883,Z4163,Z883,Z883⟩,(R Z1840 u44 44),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R Z297 u69 69),Z3881,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1999 101),Z2778⟩,⟨⟨Z509,(R Z3982 u20 20),Z509,Z509⟩,(R u92 Z1422 92),Z2170,(R u121 Z2975 121)⟩,⟨⟨Z717,Z4072,Z717,Z717⟩,Z1562,Z2359,Z3319⟩⟩,⟨⟨⟨Z87,Z3713,Z87,Z87⟩,Z969,Z1868,Z2639⟩,⟨⟨Z400,(R Z3917 u127 127),Z400,Z400⟩,(R u85 Z1169 85),Z2034,Z2823⟩,⟨⟨Z550,(R Z4018 u20 20),Z550,Z550⟩,(R u92 Z1441 92),Z2254,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z771,Z4103,Z771,Z771⟩,(R (R Z1631 u28 28) u64 64),Z2380,Z3372⟩⟩,⟨⟨⟨Z146,Z3780,Z146,Z146⟩,(R u92 Z1030 92),(R u37 Z1907 37),(R Z2672 u20 20)⟩,⟨⟨(R u65 Z450 65),Z3938,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1221,Z2056,(R Z2880 u64 64)⟩,⟨⟨Z593,Z4034,Z593,Z593⟩,Z1512,Z2271,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z787,Z4122,Z787,Z787⟩,Z1750,Z2417,Z3449⟩⟩,⟨⟨⟨Z186,Z3859,Z186,Z186⟩,(R u85 Z1073 85),Z1958,Z2689⟩,⟨⟨Z479,Z3959,Z479,Z479⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2908⟩,⟨⟨Z660,Z4055,Z660,Z660⟩,Z1544,Z2333,Z3301⟩,⟨⟨Z813,Z4143,Z813,Z813⟩,Z1797,Z2472,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3656,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z921,(R Z4167 u127 127),Z921,Z921⟩,Z1845,Z2579⟩,⟨⟨Z333,Z3895,Z333,Z333⟩,(R u21 Z1131 21),Z2016,Z2793⟩,⟨⟨Z515,Z3992,Z515,Z515⟩,(R u92 Z1427 92),Z2205,(R u121 Z2979 121)⟩,⟨⟨Z721,(R Z4078 u127 127),Z721,Z721⟩,Z1582,Z2366,Z3323⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3747,(R u1 Z99 1),(R u1 Z99 1)⟩,Z980,(R u37 Z1879 37),(R Z2645 u123 123)⟩,⟨⟨Z404,(R Z3922 u20 20),Z404,Z404⟩,Z1190,Z2044,Z2838⟩,⟨⟨Z556,(R Z4022 u20 20),Z556,Z556⟩,(R u85 Z1478 85),Z2258,(R u92 Z3091 92)⟩,⟨⟨Z775,Z4109,Z775,Z775⟩,(R u92 Z1649 92),Z2388,Z3424⟩⟩,⟨⟨⟨Z159,Z3817,Z159,Z159⟩,(R u21 Z1044 21),(R u37 Z1913 37),Z2677⟩,⟨⟨Z462,(R Z3943 u20 20),Z462,Z462⟩,Z1225,Z2060,(R Z2885 u64 64)⟩,⟨⟨(R u92 Z603 92),Z4040,(R u92 Z603 92),(R u92 Z603 92)⟩,Z1519,(R u37 Z2285 37),Z3188⟩,⟨⟨Z791,Z4126,Z791,Z791⟩,Z1754,(R Z2434 u127 127),Z3458⟩⟩,⟨⟨⟨Z258,Z3863,Z258,Z258⟩,(R u21 Z1079 21),(R u37 Z1969 37),Z2693⟩,⟨⟨Z491,Z3965,Z491,Z491⟩,(R u92 Z1316 92),Z2152,(R u121 Z2932 121)⟩,⟨⟨(R Z670 u69 69),Z4059,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1548,Z2341,Z3305⟩,⟨⟨Z818,Z4150,Z818,Z818⟩,Z1801,Z2482,Z3569⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
