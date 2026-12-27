import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2695979 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131953610063926) (lf 57349) (lf 57349)) (lf 62125695688745) (lf 761925) (lf 8121131109)) (node (lf 1187857) (lf 16711590057) (lf 6510338079) (lf 141304224686273)) (node (lf 8117414155484147122316) (lf 864796144299327646) (lf 9076870068535266164902) (lf 3506487)) (node (lf 127004935774343) (lf 6241755205) (lf 1135039063399170220) (lf 3391859))) (node (node (node (lf 13221568645) (lf 123159664394326) (lf 13221568645) (lf 13221568645)) (lf 97318390276241) (lf 1108003719927611542) (lf 16712130791)) (node (lf 1220629) (lf 35738222026805) (lf 1843297) (lf 3326211)) (node (lf 8191210140077751713934) (lf 6778626117) (lf 66527500738601) (lf 3342663)) (node (lf 11342766217) (lf 7449731143) (lf 131957436039342) (lf 3441021))) (node (node (lf 11208351879) (lf 12550856883) (lf 16846135515) (lf 8255135803)) (node (lf 118208171532435) (lf 95509714830349899919622172) (lf 194620404039779) (lf 3359007)) (node (lf 123705863938193) (lf 118211393167559) (lf 136905372803301) (lf 3318163)) (node (lf 7315365933) (lf 62127843418129) (lf 8892402629997261095088) (lf 1294366))) (node (node (lf 900812293645844612) (lf 1396146124410372118) (lf 68725987057693) (lf 9445872513900345000124)) (node (lf 120407194820755) (lf 35738356211759) (lf 9003074085041039229092) (lf 3244331)) (node (lf 125906229502117) (lf 114912455614601) (lf 68727060930637) (lf 3539303)) (node (lf 4228243471) (lf 132506252353737) (lf 2007267) (lf 109961632350236)))) (node (node (node (node (lf 1204357) (lf 117660629778496) (lf 1204357) (lf 1204357)) (lf 26941055115281) (lf 6241689621) (lf 1024117)) (node (lf 7674638256168252850316) (lf 136352328220840) (lf 6376054815) (lf 141303956119745)) (node (lf 52229017165847) (lf 35738221944865) (lf 66527500755045) (lf 3277117)) (node (lf 127005875298439) (lf 14027432133) (lf 62129856897103) (lf 3375481))) (node (node (node (lf 13221798021) (lf 126459138850916) (lf 13221798021) (lf 13221798021)) (lf 132504104607913) (lf 712777) (lf 16577781943)) (node (lf 99516339626131) (lf 68723570860061) (lf 6510321697) (lf 3547567)) (node (lf 35736342749201) (lf 112713432342661) (lf 108807751488355205487820872) (lf 3195211)) (node (lf 8560081976655523119240) (lf 16040730831) (lf 13577312605488510992464) (lf 3359103))) (node (node (lf 13356032135) (lf 11363464594523139899412) (lf 14698569883) (lf 138555311210682)) (node (lf 118209782145159) (lf 139100906021045) (lf 59930430972003) (lf 3260709)) (node (lf 1351717) (lf 127007083520135) (lf 136904835899561) (lf 3309923)) (node (lf 15906250925) (lf 101553901283135817486237712) (lf 1007733) (lf 1572928))) (node (node (lf 42333143965709) (lf 12282388631) (lf 139103322218715) (lf 8255299679)) (node (lf 981886983818403986) (lf 4362592303) (lf 9003074085041038983332) (lf 3457327)) (node (lf 1368103) (lf 1044949476249747592) (lf 13429734148748914294828) (lf 3309933)) (node (lf 11879702695) (lf 8855378520966094717072) (lf 2023651) (lf 131951865233436)))) (node (node (node (node (lf 1409359877) (lf 131954281152576) (lf 1409359877) (lf 1409359877)) (lf 62126769446953) (lf 6376054807) (lf 958517)) (node (lf 1812111379) (lf 12685107355) (lf 123710025195679) (lf 3162371)) (node (lf 88521357615255) (lf 11806208975238779502624) (lf 62129454243913) (lf 3440961)) (node (lf 1384489) (lf 15906480325) (lf 7449927759) (lf 3473785))) (node (node (node (lf 1543626759) (lf 136354877866086) (lf 1543626759) (lf 1543626759)) (lf 3691421747) (lf 991305) (lf 17249018089)) (node (lf 1237015) (lf 35738221912093) (lf 1153045214564942032) (lf 3211543)) (node (lf 53330676293649) (lf 112163609419908) (lf 128108608659657) (lf 3342673)) (node (lf 1532077) (lf 16040845519) (lf 13577312604388730732592) (lf 3473791))) (node (node (lf 40134926016521) (lf 93091568025196665124454420) (lf 6510321755) (lf 14020088513050675216444)) (node (lf 50029859676187) (lf 139101174472861) (lf 107598678076773038304280612) (lf 3309863)) (node (lf 55528894308389) (lf 127008023044231) (lf 132506789159081) (lf 3424613)) (node (lf 15906349229) (lf 132506252353743) (lf 1007699) (lf 1867876))) (node (node (lf 112710479093893) (lf 12953510069) (lf 123709890863261) (lf 210014909087806)) (node (lf 85837127663781805736280084) (lf 4228309039) (lf 13208364209916567371814) (lf 3424565)) (node (lf 56628540153895) (lf 1695949) (lf 132507057823949) (lf 3342703)) (node (lf 16040452263) (lf 679955) (lf 2056403) (lf 125355600674856)))) (node (node (node (node (lf 4630683653) (lf 125357748158536) (lf 4630683653) (lf 4630683653)) (lf 97318524493969) (lf 122609976533143) (lf 16980549861)) (node (lf 10403111059) (lf 12550824091) (lf 122610245099679) (lf 3252619)) (node (lf 122608365592719) (lf 106115557105825) (lf 66528037642341) (lf 3547567)) (node (lf 10920940888539839889416) (lf 8707854109071898083468) (lf 132507192058031) (lf 3219847))) (node (node (lf 10134560903) (lf 3691405331) (lf 6376087635) (lf 8389615707)) (node (lf 47832447049751) (lf 68723570810925) (lf 1153045214564843680) (lf 3277083)) (node (lf 106113677910173) (lf 56630687948871) (lf 132506789404841) (lf 3490135)) (node (lf 4094042157) (lf 62128917192783) (lf 141303419363537) (lf 105562780467216))) (node (node (lf 110510650499205) (lf 9002857884217955877012) (lf 6510321741) (lf 141304224522429)) (node (lf 102815008792731) (lf 139100905906333) (lf 130307766132933) (lf 3457321)) (node (lf 10773348923201055662084) (lf 1646665) (lf 1941613) (lf 3408231)) (node (lf 4228259887) (lf 132505178579145) (lf 679987) (lf 2064508))) (node (node (lf 113810124972175) (lf 16711688375) (lf 1826911) (lf 141304224751857)) (node (lf 103914654638235) (lf 106115691372719) (lf 9076870068535266394310) (lf 3359031)) (node (lf 10846928735012546469894) (lf 1679437) (lf 132507057627309) (lf 3457393)) (node (lf 8781505959783715618958) (lf 119861130453138) (lf 1728691) (lf 109963377180726))))) (node (node (node (node (node (lf 155653) (lf 136351656640566) (lf 155653) (lf 155653)) (lf 35737416622097) (lf 761877) (lf 991349)) (node (lf 97317584773257) (lf 16711688361) (lf 6376087639) (lf 141304224555201)) (node (lf 8117414157133615890572) (lf 864796144030826654) (lf 9076870067985174806694) (lf 3522871)) (node (lf 100617059360903) (lf 7315497029) (lf 1135037413527748780) (lf 3424627))) (node (node (node (lf 11074117765) (lf 126458199326806) (lf 11074117765) (lf 11074117765)) (lf 132503030833321) (lf 1108007568553853078) (lf 16712130775)) (node (lf 3556941843) (lf 35738222026781) (lf 6510338141) (lf 3350935)) (node (lf 1318945) (lf 6778560517) (lf 57731139051561) (lf 3424585)) (node (lf 11879653541) (lf 7449862223) (lf 131407076245678) (lf 3473789))) (node (node (lf 13355835527) (lf 12282388627) (lf 14967070931) (lf 16980599003)) (node (lf 118209782145171) (lf 95509714816837451367415836) (lf 15504023779) (lf 3211553)) (node (lf 123708011454621) (lf 127007486189767) (lf 132506789388489) (lf 3375457)) (node (lf 11879686309) (lf 62128917192777) (lf 9445818464107209818288) (lf 1376296))) (node (node (lf 900812294115631238) (lf 1396149973036613654) (lf 8389369933) (lf 9445872513899808129212)) (node (lf 120409073901723) (lf 35738356211743) (lf 8707908163813707907236) (lf 3260715)) (node (lf 125906229436549) (lf 1044949476249747652) (lf 68727060930605) (lf 3260777)) (node (lf 7449600047) (lf 123709085524113) (lf 2007251) (lf 117658213859356)))) (node (node (node (node (lf 1204359) (lf 123158187999296) (lf 1204359) (lf 1204359)) (lf 62125695672361) (lf 12544308438262308438036) (lf 8389566517)) (node (lf 7674638256168252850312) (lf 4228358203) (lf 6375989279) (lf 141303419248833)) (node (lf 86441664369572614550798358) (lf 11806208975238779502624) (lf 57731273498697) (lf 3350935)) (node (lf 819750800968704134) (lf 14832771277) (lf 62129856897071) (lf 3408249))) (node (node (node (lf 7231862348606289805445) (lf 131956697071716) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030800529) (lf 991319) (lf 16577650871)) (node (lf 99516339626117) (lf 35738221977645) (lf 53332555735073) (lf 3383707)) (node (lf 53330676293663) (lf 125907571875973) (lf 108807751488355205487591464) (lf 3244363)) (node (lf 385069) (lf 14966972615) (lf 13577312605488510992432) (lf 3383707))) (node (node (lf 1122313) (lf 11363716799950764785700) (lf 16846119067) (lf 2072701)) (node (lf 819742003734659206) (lf 139100906021021) (lf 59930430971941) (lf 3309861)) (node (lf 29140078370853) (lf 127008023109831) (lf 128108474212521) (lf 3342691)) (node (lf 12684992677) (lf 123709085573321) (lf 958563) (lf 1638472))) (node (node (lf 95118293082253) (lf 12819292327) (lf 123709890977949) (lf 8255299647)) (node (lf 981886983952621714) (lf 4362592287) (lf 1892455) (lf 3211569)) (node (lf 30239724216359) (lf 1044949476249731208) (lf 13429788193594314162220) (lf 3342701)) (node (lf 11879702671) (lf 1728595) (lf 2023635) (lf 100066161770526)))) (node (node (node (node (lf 2483101701) (lf 136352327729216) (lf 2483101701) (lf 2483101701)) (lf 62125695639569) (lf 5839052823) (lf 16980582645)) (node (lf 10134659219) (lf 16845873339) (lf 123710025162959) (lf 3187075)) (node (lf 88521357615247) (lf 1441187619047604256) (lf 62129454243881) (lf 3473729)) (node (lf 26940786663461) (lf 13758931085) (lf 7449927727) (lf 3506553))) (node (node (node (lf 2617434119) (lf 138553901154406) (lf 2617434119) (lf 2617434119)) (lf 3959857203) (lf 1549304248956272712) (lf 1153058410315284712)) (node (lf 30238650327059) (lf 68723839311917) (lf 1013431976714698912) (lf 3227927)) (node (lf 10625612834976808796176) (lf 125358017388676) (lf 128108608659625) (lf 3391829)) (node (lf 1532079) (lf 16040714383) (lf 132507192107241) (lf 3506559))) (node (node (lf 9740205138888510980100) (lf 11363716799950764670996) (lf 8389369947) (lf 114852565098911132447113276)) (node (lf 10404224882845128286226) (lf 103915996946589) (lf 107598382910851810972958756) (lf 3375401)) (node (lf 55528088969221) (lf 963883583378350214) (lf 136904835670185) (lf 3457381)) (node (lf 15906218125) (lf 123709085573265) (lf 1007667) (lf 1884262))) (node (node (lf 918828892453707908) (lf 12282405033) (lf 139103322218653) (lf 210014908956734)) (node (lf 85837127663781805736230924) (lf 4228309023) (lf 13208337187768711561254) (lf 3473717)) (node (lf 56627600613383) (lf 1794253) (lf 132507057823917) (lf 3375473)) (node (lf 12819226767) (lf 14698602707) (lf 2056371) (lf 126455112319016)))) (node (node (node (node (lf 4630814725) (lf 126457259802696) (lf 4630814725) (lf 4630814725)) (lf 132503030849705) (lf 1108007568553951430) (lf 16980549813)) (node (lf 14161207443) (lf 16845856923) (lf 122609976598687) (lf 3260675)) (node (lf 8191075032088930599054) (lf 12953460897) (lf 62129454227529) (lf 3227973)) (node (lf 10920940892388331929608) (lf 1695823) (lf 132507191861423) (lf 3375485))) (node (node (lf 11208302727) (lf 12282405043) (lf 104576584825608357357961242) (lf 8389615675)) (node (lf 47832446984199) (lf 68723570810909) (lf 1153045214430625952) (lf 3293467)) (node (lf 123705863954589) (lf 56630687883271) (lf 136904835915977) (lf 3211609)) (node (lf 7315267629) (lf 62127843418185) (lf 132507057856721) (lf 117657408552976))) (node (node (lf 110512261111941) (lf 1499191) (lf 8389402717) (lf 139104127525053)) (node (lf 120407194837147) (lf 7084401006900703232156) (lf 130307766132901) (lf 3522857)) (node (lf 125906229469349) (lf 99135754491495030974873608) (lf 68727060930661) (lf 3424615)) (node (lf 7449485359) (lf 114912724066449) (lf 13651140117477859147826) (lf 92369446043676))) (node (node (lf 113811198713999) (lf 16711606441) (lf 6510338139) (lf 141304224751841)) (node (lf 6936696433977169445004) (lf 106115691372703) (lf 9076870068535266394278) (lf 3408183)) (node (lf 10847144907794660253702) (lf 5436448837) (lf 139104127590605) (lf 3482023)) (node (lf 1450033) (lf 761939) (lf 9224480056518695862450) (lf 117659958689846))))) (node (node (node (node (node (lf 141838207991812) (lf 138550679928886) (lf 141838207991812) (lf 141838207991812)) (lf 62126769446959) (lf 565269) (lf 8121131061)) (node (lf 6493974569610265067656) (lf 105565331554472) (lf 6376087583) (lf 141303956250849)) (node (lf 1302559) (lf 1581121) (lf 1908841) (lf 3522875)) (node (lf 127005875364007) (lf 5167947789) (lf 1957999) (lf 3539315))) (node (node (node (lf 13221601413) (lf 131955757547606) (lf 13221601413) (lf 13221601413)) (lf 132504104607917) (lf 9076798001593970114710) (lf 16712130743)) (node (lf 3557007381) (lf 68723839311931) (lf 53332690051105) (lf 3416479)) (node (lf 18144022470673) (lf 11953940561512800755716) (lf 66528037642281) (lf 3490121)) (node (lf 11342749833) (lf 14027448519) (lf 1974385) (lf 3506557))) (node (node (lf 11208417415) (lf 1482805) (lf 16846151899) (lf 16980598971)) (node (lf 118208171532423) (lf 139101174472891) (lf 15436906723) (lf 3293473)) (node (lf 123708011454609) (lf 127008023060679) (lf 132506789388457) (lf 3490145)) (node (lf 12685025453) (lf 62127843385361) (lf 9445818464106941382832) (lf 1474612))) (node (node (lf 900812294115631236) (lf 11437260579116744491030) (lf 8389369885) (lf 9335178535360133824700)) (node (lf 837756402579759250) (lf 4362592311) (lf 9003056068993060733092) (lf 3309867)) (node (lf 810742502202318980) (lf 936859236700815496) (lf 68726792429645) (lf 3309929)) (node (lf 7449468943) (lf 132505178546321) (lf 2007219) (lf 125354795368476)))) (node (node (node (node (lf 9798992004) (lf 125357211287616) (lf 9798992004) (lf 9798992004)) (lf 62126769446957) (lf 1761367) (lf 958565)) (node (lf 7674638256168252833928) (lf 94905178124558541550665754) (lf 105784551419033653416149022) (lf 1157563659344281792)) (node (lf 86441664369572614550798350) (lf 1441187619047702576) (lf 57731273498665) (lf 3375425)) (node (lf 1035923583082487942) (lf 15906513101) (lf 7584211023) (lf 3424633))) (node (node (node (lf 1543577607) (lf 136354743648356) (lf 1543577607) (lf 1543577607)) (lf 7084346957107568115856) (lf 794697) (lf 2039929)) (node (lf 98966516703378) (lf 35738221977629) (lf 12986944728738600452128) (lf 3178761)) (node (lf 35736342732817) (lf 125907840311429) (lf 132506789404901) (lf 3293515)) (node (lf 163831125229612) (lf 16040714439) (lf 13577312605488510795824) (lf 3408255))) (node (node (lf 40134925950983) (lf 11363716799950764785684) (lf 9224371956933029675162) (lf 14020088513050675347548)) (node (lf 963857191810515078) (lf 139101174472885) (lf 57731139018789) (lf 3211559)) (node (lf 55528357437477) (lf 118211393151111) (lf 136905372803273) (lf 3375461)) (node (lf 11611185293) (lf 132505178595529) (lf 958515) (lf 1753174))) (node (node (lf 112710479126669) (lf 12282290327) (lf 139103053766813) (lf 8255168575)) (node (lf 1286173) (lf 4228341815) (lf 61029808136231) (lf 3375413)) (node (lf 56628003282983) (lf 745551) (lf 13429788191944442740780) (lf 3211631)) (node (lf 16040468655) (lf 712787) (lf 2023603) (lf 109962437656616)))) (node (node (node (node (lf 4630585349) (lf 138551351017536) (lf 4630585349) (lf 4630585349)) (lf 62126769446929) (lf 52232641470487) (lf 16712114405)) (node (lf 10403094675) (lf 12819325083) (lf 123710025162911) (lf 3195139)) (node (lf 105014166282395) (lf 1441187618913386528) (lf 66527500754985) (lf 3506497)) (node (lf 10920688686960707141640) (lf 15906611405) (lf 13503521126143398363182) (lf 3539321))) (node (node (node (lf 4764917767) (lf 136355548954736) (lf 4764917767) (lf 4764917767)) (lf 3557187603) (lf 1794139) (lf 2056315)) (node (lf 47832446984211) (lf 68723839311901) (lf 1153045214564941984) (lf 3277079)) (node (lf 10625756950164884652048) (lf 1630279) (lf 136905372803303) (lf 3473749)) (node (lf 12483674284) (lf 8781650092566125265038) (lf 141303419363565) (lf 3539327))) (node (node (lf 110510650499207) (lf 12685058213) (lf 6241869853) (lf 14020088509751603462204)) (node (lf 10404369013426366930962) (lf 139100905971885) (lf 107598678058756990325784612) (lf 3408169)) (node (lf 55528894341157) (lf 1035941177416278150) (lf 9150666052579048063144) (lf 3539301)) (node (lf 1433647) (lf 132505178595473) (lf 811091) (lf 1966192))) (node (node (lf 87420906365063) (lf 16711606453) (lf 139103053652125) (lf 210014103650366)) (node (lf 88521223397525) (lf 4228243487) (lf 13208364209916567142438) (lf 3506485)) (node (lf 56628540203047) (lf 1794255) (lf 139104396091597) (lf 3408241)) (node (lf 16040583343) (lf 14430134419) (lf 1859795) (lf 131952670539816)))) (node (node (node (node (lf 9463472261) (lf 131954818023496) (lf 9463472261) (lf 9463472261)) (lf 132504104607919) (lf 999917328870719638) (lf 16443547829)) (node (lf 14161240211) (lf 9224227824150620029082) (lf 1008928926708908190) (lf 3293443)) (node (lf 8191210140627843104918) (lf 1613893) (lf 62129454227497) (lf 3211591)) (node (lf 10920940892388331913224) (lf 6376005711) (lf 131407143362735) (lf 3391869))) (node (node (lf 13355786375) (lf 12550840499) (lf 14967087323) (lf 1007707)) (node (lf 10256777031044682629126) (lf 68723570745373) (lf 1859683) (lf 3326235)) (node (lf 123705863954577) (lf 12027664488512367419398) (lf 136904835915945) (lf 3391835)) (node (lf 4094009381) (lf 62128917192781) (lf 132507057660081) (lf 131951059927056))) (node (node (lf 110512261177481) (lf 1396149973036711974) (lf 6510321693) (lf 9445872513900345131228)) (node (lf 120407060603027) (lf 1564735) (lf 130307497435301) (lf 3162411)) (node (lf 125905424130181) (lf 114912455614661) (lf 62129722662989) (lf 3457383)) (node (lf 3154436111) (lf 132506252353741) (lf 2023669) (lf 98966515908636))) (node (node (lf 927837190414786694) (lf 12953493673) (lf 6510338135) (lf 141304224751809)) (node (lf 8117414157133615939732) (lf 105015911309471) (lf 8781695141208057757862) (lf 3424567)) (node (lf 127005338443943) (lf 6241787981) (lf 139104127590573) (lf 3539313)) (node (lf 35737416622121) (lf 679957) (lf 2007157) (lf 125356540198966))))) (node (node (node (node (node (lf 1106053) (lf 109964048269376) (lf 1106053) (lf 1106053)) (lf 35737416605737) (lf 958485) (lf 8389566565)) (node (lf 7674566190327676371080) (lf 136352328237224) (lf 6376054863) (lf 141303956250817)) (node (lf 52229017165851) (lf 35738356260897) (lf 62129454243941) (lf 3178813)) (node (lf 127005338427527) (lf 7315628109) (lf 7584211047) (lf 3252619))) (node (node (node (lf 13221666949) (lf 138553498501216) (lf 13221666949) (lf 13221666949)) (lf 132503030833297) (lf 794711) (lf 16577781975)) (node (lf 3556941829) (lf 68723570860085) (lf 6510321745) (lf 3449251)) (node (lf 35736342749213) (lf 125907840344261) (lf 62129453998121) (lf 3162443)) (node (lf 11879653513) (lf 14966989007) (lf 62129856946225) (lf 3539325))) (node (node (lf 13355901063) (lf 33538661720085) (lf 14967070875) (lf 16846119099)) (node (lf 118209782210711) (lf 103916399665309) (lf 1876069) (lf 3178789)) (node (lf 864779649745649808) (lf 118210990497927) (lf 136904835899593) (lf 3514795)) (node (lf 11879686285) (lf 62128917192721) (lf 9445818463007429755056) (lf 1490998))) (node (node (lf 24740957921293) (lf 12282388647) (lf 68725718491165) (lf 9445872510601273245884)) (node (lf 981871590655615122) (lf 35738356146207) (lf 9003074083391570215076) (lf 3326251)) (node (lf 1026915284316102788) (lf 1044945627757707400) (lf 68726792429613) (lf 3178861)) (node (lf 91277957943850287122137102) (lf 132506252353681) (lf 2056439) (lf 126454307012636)))) (node (node (node (node (lf 1089541) (lf 126456722931776) (lf 1089541) (lf 1089541)) (lf 35737416572945) (lf 6376054855) (lf 7852564533)) (node (lf 1543675923) (lf 12819341499) (lf 123710025195735) (lf 1157563658807279808)) (node (lf 86441664369572614550765582) (lf 1441187619047702560) (lf 66528037642343) (lf 3408193)) (node (lf 1035927981531652230) (lf 14832738501) (lf 7584210991) (lf 3449251))) (node (node (node (lf 4764803079) (lf 131956831289446) (lf 4764803079) (lf 4764803079)) (lf 8855301943827497320616) (lf 991329) (lf 206716307144808)) (node (lf 98966516703364) (lf 68723839311925) (lf 123710025212065) (lf 3211529)) (node (lf 53330676293661) (lf 125358017413317) (lf 136904835916005) (lf 3342667)) (node (lf 1433773) (lf 13893165199) (lf 13577312605488242360368) (lf 3441023))) (node (node (lf 40134925950981) (lf 11363716796102272647188) (lf 1810525) (lf 14020088513050675347516)) (node (lf 32437673631771) (lf 139101174472877) (lf 107598678076773038304280644) (lf 3227943)) (node (lf 29139809902597) (lf 127007486173319) (lf 136905372803241) (lf 3391845)) (node (lf 15906218149) (lf 114912858284177) (lf 1007715) (lf 1835104))) (node (node (lf 95118293049477) (lf 9076653868811560468630) (lf 139103322218701) (lf 210014909087838)) (node (lf 33537319477269) (lf 4228341791) (lf 13208364209916567371846) (lf 3391797)) (node (lf 30239321546759) (lf 181425459019852) (lf 139104396091621) (lf 3285391)) (node (lf 11745419407) (lf 745555) (lf 2056419) (lf 117659019165736)))) (node (node (node (node (lf 2483200005) (lf 117661166649416) (lf 2483200005) (lf 2483200005)) (lf 91882494582086001678942224) (lf 12617996332616565440534) (lf 16712114357)) (node (lf 14161191059) (lf 16845889723) (lf 123710025097375) (lf 3227907)) (node (lf 122606218076311) (lf 12953559201) (lf 57731273269289) (lf 3522881)) (node (lf 10920940892388331929636) (lf 15906480269) (lf 132507192058063) (lf 3187075))) (node (node (lf 4765048839) (lf 3959873587) (lf 6376104027) (lf 1024123)) (node (lf 30238650327047) (lf 33538661785629) (lf 9445746397716005126304) (lf 3293463)) (node (lf 88521357631633) (lf 56629748359175) (lf 132506789404873) (lf 3490133)) (node (lf 3288703013) (lf 1712209) (lf 132507192107217) (lf 1179664))) (node (node (lf 110512261111943) (lf 12148056213) (lf 68725718605853) (lf 139105067180221)) (node (lf 87421711769747) (lf 139100905971869) (lf 107598678076773038304034852) (lf 3424553)) (node (lf 55528894275589) (lf 1035945575865442438) (lf 8855486620552901755048) (lf 3359079)) (node (lf 3288719399) (lf 123709085556937) (lf 811059) (lf 2031736))) (node (node (lf 96217938927759) (lf 12953510057) (lf 1135028616763637916) (lf 1720442135247568958)) (node (lf 88521223397517) (lf 106115691405495) (lf 131407143297191) (lf 3522869)) (node (lf 56628540137479) (lf 14631420108) (lf 139104396091565) (lf 3441009)) (node (lf 16040452239) (lf 14698569875) (lf 1859763) (lf 105565330604086)))) (node (node (node (node (lf 11074084997) (lf 136352864600136) (lf 11074084997) (lf 11074084997)) (lf 132503030849681) (lf 1108007568553951382) (lf 1135043461982748852)) (node (lf 7748434236364146507923) (lf 1548349) (lf 1004422578034032798) (lf 3318163)) (node (lf 8191210140627843072142) (lf 6778593349) (lf 66527500738633) (lf 3293511)) (node (lf 11879653543) (lf 7449747535) (lf 131957436235982) (lf 3416479))) (node (node (lf 10134610055) (lf 12148170899) (lf 14832853203) (lf 1007675)) (node (lf 100615985488019) (lf 95507501207548606221221916) (lf 6913040483) (lf 3522845)) (node (lf 123708011454623) (lf 12027736550504854511622) (lf 128108608430249) (lf 3211615)) (node (lf 7315234853) (lf 53331750395921) (lf 9445818464107210014928) (lf 1277980))) (node (node (lf 756683911430455428) (lf 1396149973036711958) (lf 68725987057741) (lf 9445872513900345131196)) (node (lf 120409073885339) (lf 4362592315) (lf 9003074085041039229124) (lf 3195179)) (node (lf 99517413499013) (lf 128107132035271) (lf 62129722662957) (lf 3506535)) (node (lf 7449468967) (lf 123709085556881) (lf 2056437) (lf 100066027552796))) (node (node (lf 927837191354310790) (lf 16711688373) (lf 6510338127) (lf 141304224686305)) (node (lf 8117414157133615939724) (lf 105015642808479) (lf 9076843046387410583718) (lf 3473719)) (node (lf 127005875314855) (lf 7315529805) (lf 1080994217999302828) (lf 3359091)) (node (lf 26941189333009) (lf 6241804309) (lf 8389599349) (lf 126456051843126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20de09382e3061d 0x20e6217842b1041 0xbcc41dc6370ce5 0x1d3e3cf874e907b) (w 0x177c331483f8eea 0x1eac37c46638cce 0x2106240883c8ccf 0x402421c79f0f39)) (q (w 0x13a2422c393071e 0x972271c4e30bc2 0x5640d682f102d6 0x1a4c34c86c70dc2) (w 0x13a600286910d2e 0x392423c5870ce1 0x97a424c0f5012a 0x12441bb484b8ba6))) (q (q (w 0x97a427c497109b 0x214e05c88518462 0x1e6c42ac7ab0f51 0x10742f5842290af) (w 0x108e2498341083b 0x193442cc8430ee9 0x1ea433a485b8b52 0x19ec405485d8d56)) (q (w 0x1a2440a480b8cfa 0x1972413c80b104e 0x1eac3c4485f8bce 0x217438648618f52) (w 0x1e7c387485d8616 0x1ca63cc872890c7 0x1d0a432c3e10961 0x176a433c7a90f56)))) (q (q (q (w 0x18ca3bfc6ab0efe 0x1ea433948698c26 0x1bc2435c70d0d56 0x143c2d7486d8f1e) (w 0x21c633386ec90df 0x1f5a399c79f0e65 0x21ce3e587d10a8e 0x1f1c3e182770f91)) (q (w 0x189c0bf84fe90eb 0x1f343e587c3068a 0x1d1243bc7c70fa6 0x218c37747458e8e) (w 0x1ecc3a284ac90f3 0x1f0c29f88768f67 0x108243bc7d30f96 0xa0c3eb487b868a))) (q (q (w 0x19ba43ec7c30f92 0x44127487f8c6e 0x220e24a841e9103 0x22163e1827d0f91) (w 0x1072443c6370ce1 0xb943394889868e 0x1c32446c6371117 0x1c34189488f8f56)) (q (w 0x19c4448c7a90d56 0x22563d5879a9127 0x2f244bc6670e19 0x77412e46b18d62) (w 0x1be412e41dd83c2 0x22662e9866e83c3 0x92612985cd0491 0x1d5c129c7ab0ee5))))) (q (q (q (q (w 0x22762b786629137 0x1cb234fc69f0d6d 0x6b41b786e50e82 0x227e1a3800c8d6f) (w 0x186c450c2cd0cc1 0x6b435186e69147 0x22962f184208dcf 0x229e377879f0f15)) (q (w 0x1982454c5d709a9 0x20f2455c2d70c36 0x1aca456c4ad10ce 0x161c33a46b38f0e) (w 0xd9c1c48368915f 0x22ce3cf86ee9163 0x11d445ac5750cc5 0x22e61a38420916f))) (q (q (w 0x22ee3ea85190fa1 0x19d2447c88f0f51 0x21e418a48bd9122 0x9442ec840a917f) (w 0x1cde3a3873684a3 0x1082460c45b0fb1 0x156433148c38bf2 0x231e3c7878c918b)) (q (w 0x232e31788c98e22 0x1eac3ab48cd8626 0x19ca468c74d119f 0x15bc2df48d38c7a) (w 0x235e2e9867291ab 0x113246cc8d109e5 0x11bc25848db8c86 0x1b9637281ac91bb)))) (q (q (q (w 0x19c4129c2530f51 0x238623988aa91bf 0x16fa471c3ad0b45 0xe3c1bb48e58722) (w 0x12e425d83ab087a 0x17962f2865c91cf 0x3761fb80dd0899 0x13ba474c5850ce9)) (q (w 0x1bea475c6ab0eae 0x8c4377825f0d4a 0x23be44b830e91db 0x1e82436c86d0f41) (w 0x21b432848f18f1e 0x92247ac24911e7 0x22fe0a88211117e 0x1c3c47bc2e5061d))) (q (q (w 0x8c412686ef0d4a 0x23ee22085fa91f3 0x1a9c31b87a10ca1 0x18dc32846a78de2) (w 0x7ec09183148de3 0x23fe1a287cc91fb 0x1e6a480c6370c9d 0x12a432849038cce)) (q (w 0x1eac386879b061e 0x18dc172825d0df2 0x972254c60b055e 0x18dc17286511206) (w 0x241621687ca9207 0x1f14483c2750f8d 0x1aac3d4883a9213 0xb9412e47a98f36)))))) (q (q (q (q (q (w 0x243621688069217 0x97247fc8ff1209 0x1fb2477c2e511de 0x218c3ce47ed885a) (w 0x1b52487c30f10c7 0x1c42488c6ef0f3e 0x23fa489c6d70f1e 0x191c2fd48ff884e)) (q (w 0x1184479824a922b 0x245e31b860b0576 0x1db248cc12b0f81 0x16543b6c36f0e52) (w 0x24760a481969237 0x1bf2391c78f0e45 0x97437ec7af0f1e 0x1443db491f8ce6))) (q (q (w 0x248e3c386969243 0x1602492c0050dc2 0x249e26f84e5039e 0x1b5a494c2d50369) (w 0x65c3bb86d78f1e 0x24a616489289257 0xdbc00289230e55 0x1a943ce86509247)) (q (w 0x24be118824a925b 0x11320f0c6ab03c1 0x137a498c0db08da 0x175c12e49338af6) (w 0x24de118825c926b 0xb2e16582d90369 0x27a16cc6a30d41 0xabc48446a1847e)))) (q (q (q (w 0x9042fd46a384b6 0x1ce63a387389273 0x65a49dc05906d5 0x18dc326493d82a2) (w 0x25061728936927f 0x1f024a1c6430bf5 0xbcc48f41398272 0x13524a2c6370902)) (q (w 0x18ca4a3c1510a46 0x243c32849498c2a 0x253643c830e9297 0x7242df494f849a) (w 0x25462df85830b8a 0x67e0f4819f0315 0xc544a9c8630c9d 0x193a4aac2af0c16))) (q (q (w 0x1d1c39249578ac6 0x1a6434b80048e4b 0x1a6630a84de8d2f 0x98a3a3c0d90239) (w 0xfcc48a49598162 0x256e1c1864c922b 0x1c0a36dc6a90db5 0x257e12e895d8d52)) (q (w 0x6b24b0c6a90ded 0x1b840d64925924a 0x258e2e784ce8dc3 0xdba4b2c5231055) (w 0xb1c0da472b8e56 0x1dec3bc42d385a6 0x259e2f982588ef3 0x1c5c2d886a90ef9))))) (q (q (q (q (w 0x25a62e9888a8d53 0x124b5c57d09c1 0x1b62348c6930d22 0x1e7437846938ef6) (w 0x25b638786d98d4a 0x139440648f791ee 0xdda4b7c14902a2 0xb8c131497181b6)) (q (w 0x25d6118826092e7 0x23bc17285cd1295 0x148c0cc45cd8c6e 0x1be413048ef82a2) (w 0x174c32846ab8d56 0x1e744a5c24d0df3 0x222352c6a50dde 0x174c12646ef844e))) (q (q (w 0x1e9437a894a8f3b 0x1eac36947a58c16 0x25e6171893692ef 0x19324a6c94d0495) (w 0xa642fd497b8ab6 0xae432742998536 0x1ca439f429b8ac6 0x83c18a472986de)) (q (w 0x19bc12985aa8e7f 0x21c6438824c92fb 0x47c08e83af12e1 0x1254259484f909e) (w 0x25fe36d819692e3 0x260624482eb0ce5 0x93c4c1c5d709a1 0x1e3c37b8751130b)))) (q (q (q (w 0x1bde3d387a10e32 0x135c2eb8409049d 0x1bb43a6864d09a2 0x14740a8860b0f36) (w 0x237c2d549878ab6 0x26262c3866e91bf 0x33e06780d10d6d 0x19bc129c2530b5d)) (q (w 0x26363c787ae9317 0x188429784c309fd 0x26464788750931f 0x124c20d49938c9e) (w 0xfcc247841a932b 0x26661fa8420932f 0x40a4cdc62b0186 0x173c326499d8286))) (q (q (w 0x193c44a8756933f 0x181c25f855b09e2 0x26861d685a0912b 0x268e2c885930d6d) (w 0x226e2d5889b09dd 0x1dda4d2c4c309f5 0x13c43ad85ab0f1e 0x12fc2c3855b0eef)) (q (w 0x26a6244883c934f 0x1bfc33b85d304c9 0x1d743c7877b0f5e 0x20fc2d549ab8eb6) (w 0x26be2c384ee935b 0x29415d846504a1 0x26c62c385aa84a3 0x9924d9c5cf09dd))))))) (q (q (q (q (q (q (w 0x13c438c85d70e06 0x12244d489ab0f6a 0x12ea132c2f30172 0x13c2381c46f07ae) (w 0x1e3c3a849a99356 0x26ae2ac865e8ea3 0x12e24c6c98d0eb5 0x18dc4c549b588f2)) (q (w 0x1d763bd875c9317 0x12e24dbc4950971 0x12ea4dcc3d10926 0x11ac25a49bb88e2) (w 0x25dc3ab49bd891e 0x25de2ad864e8eaf 0x94639a86f304a1 0x1e3239ac77b0ea5))) (q (q (w 0x17c1b4475391e2 0x23c62b7865e8f1b 0x262a4dfc03d09fd 0x21642d849c18b0e) (w 0xe3425d48598c9a 0x150c1f085c49387 0xb6616c8004938b 0x3c40798067019d)) (q (w 0x14844154067824a 0x161c13240cf8a4a 0x496232865081e3 0x2172132c3b70971) (w 0x12fc278485d8b0e 0x27261a48368938f 0x1ef242ec21110b9 0x17ea3dec211041e)))) (q (q (q (w 0x1c6438b49cb8526 0xc463da83110e2f 0x19924e6c3c50b61 0x1f524e7c5590c6a) (w 0xed24e8c7b70426 0x263433a49d380f2 0x1d6e3c7875a93ab 0x137a4ebc3c50f6d)) (q (w 0x6d24ecc571064e 0x13e2162c2cf058a 0x84c40849db8986 0xc444c047b98f72) (w 0x2602188c2eb0c6e 0xad43f348118c6e 0xbac44849819066 0x17bc27348919022))) (q (q (w 0x122441d49dd8cba 0x8c0e6816693bf 0x25ae30c896a93c3 0x25ca4a3c60f128d) (w 0x18644ee49738172 0x946304825093bb 0x213a37bc60f0ded 0x141c4d3484f8276)) (q (w 0x22562838894934f 0x1234ec69d0009 0x1a6c00246958d2a 0x1a6e36e81ac800b) (w 0x6b236ec6df0359 0x1ba40f341ad8dc6 0xa36382828c83cf 0xdba36fc72706dd))))) (q (q (q (q (w 0x1cbc1b746e38e5a 0x10ee39e843a86df 0x1302374c74b0981 0x1e042ed44c18e92) (w 0x1c9e3c185da8e0b 0x1b022edc7850bb5 0x1e7c21d46c18f56 0x1c163cf87048877)) (q (w 0x1c9a0f3c77b03cd 0x1c6435f47278f1e 0xa3638c828c8d7f 0x1b7a34dc7970d35) (w 0x1e6434a46df8f2e 0x1b763cc86dc8d2b 0x1c6a367c7870d9d 0x1dbc36447198f0e))) (q (q (w 0x1c6e3b787628d93 0x6b2002c76f0009 0x1d0435d41ad8ede 0x1b163a086c48d77) (w 0x1a7238fc7410e3d 0x1d04371469d8e82 0x1af638586bc8dc7 0xc52385c1511309)) (q (w 0x54426b472d9196 0x544454824a8e5f 0x1d0617588cc8e7b 0x1d2611a82331249) (w 0x1d2e124824d029e 0x183c459874f0e79 0xf84195836a8e7b 0x1a9438747638a86)))) (q (q (q (w 0x18441568465062a 0x260c125476f814a 0x1e9c3d089610ea2 0x54428e855b0c9e) (w 0x2e412f477b8c16 0x181c4bb478185c6 0x1e1631484fe8f07 0x744330478782fe)) (q (w 0x229c126478f8afe 0xc3a3cbc2310c5e 0xab439647999192 0x1e663cc862e8e5b) (w 0x156c4e6479f85d6 0x15441b447ab842a 0xe0c35b48a787c2 0x134426a81bb1153))) (q (q (w 0x233610a88cc9193 0x1f7241bc8cb106d 0x19723eec2af056a 0xf44258478f8f1e) (w 0x8c4438885292ef 0x1cd4268487185c6 0x1dec12585cf0de6 0x156c0a8860f0a3a)) (q (w 0x19c23bdc77b0ba6 0x18d428189838b0a 0x2c421049858bde 0x210c4cf84d0939b) (w 0x248a4cfc6070e9e 0x24924f1c3f107de 0x13c24f2c16d02e6 0x279e25f858702e2)))))) (q (q (q (q (q (w 0xdba469c47b11a5 0x10824f4c3b9077a 0x5c44e349eb8be2 0x27be108831493db) (w 0x190c24c83f31261 0xfd4060809e9263 0x27c605480d7047e 0x27ce37187690ad9)) (q (w 0x19824fac23904bd 0x6b438449f78c8a 0x13ca161c2c30e13 0x12fc4d749f982e2) (w 0x27ee2e9825c935f 0x19ca4fec16f04c1 0xd143f349ff85de 0x31444447e18fc2))) (q (q (w 0x280631b87829113 0x22e215fc707057d 0x18ec3284707818a 0x181c2ad893e9173) (w 0x7640ed86709407 0x1b7c3b3856a940b 0x75c4fd8a048dbf 0xd1420d4a0783b2)) (q (w 0x6ec2b54a098c4e 0x282e2eb84f28ad7 0x22e2506c1d904b9 0xd427948b9854a) (w 0x76c0eb89c6941f 0x284e39a87909423 0x133a507c033141d 0x17cc3304a15897e)))) (q (q (q (w 0x18fc3394a1784b2 0x285a50dc2df1433 0xd1427c4a178c36 0x159c0dc864e943b) (w 0x288616f830e943f 0x662511c0290019 0x2c420e4a25802e 0x28a6063826e944f)) (q (w 0x28ae19a84790839 0x11fc3394a2d8162 0xb9e1738312945f 0xed2518c63f0ce1) (w 0x1e41ea85970696 0x1da42b44a338936 0x1dc42ca47698dc6 0x28861528a208ee3))) (q (q (w 0x28d62cc818509f5 0x28de18989130335 0x98a51cc9130625 0x3242104a3b92ba) (w 0xc3a51ec62b068e 0x21ac1874a3f8e2e 0x21544b4825e9483 0x1d5c0cd49698cce)) (q (w 0x19344c884ce9487 0xdee303856506f6 0x14344f683a109e5 0xda24c8c171097e) (w 0xcd420e4a45868a 0x14dc5224a478162 0x243e48786f09493 0x197a525c6450cbd))))) (q (q (q (q (w 0x29360da89290aee 0xc3a527c95d0ec1 0x11ec371495392a6 0x11ec3954a5188fe) (w 0x172c269472b88fe 0x7860f086d289a7 0x27322e5c9130615 0x1ed433a4913866a)) (q (w 0x19e416b88b6939b 0x5c452184f294a7 0x2592521c50d097e 0x8740da49658a4e) (w 0x17d427f4a55844a 0xd041bb4a57884a 0x1c34333825e94b3 0xf6c194836a94b7))) (q (q (w 0xd0424d841a94bb 0x298602a836894bf 0xd9a531c3cf06d1 0x25a2532c8b10666) (w 0x7c40c5496985ca 0x2972533c4ff09f2 0x841b14a5d80b2 0xccc1b1402186d2)) (q (w 0xbac24088bc94d3 0x247636b891c94d7 0x1922536c9590839 0x64c2d54a6f8882) (w 0x29c63bc84d1138e 0x29ce1a380c90839 0x22253ac3f50019 0xda253bc21f00ee)))) (q (q (q (w 0x219c41d4a79866a 0x29ee1d485a090cf 0x972101c20305cd 0x222170c2e102ea) (w 0x193a173c08b003a 0x10641a94a7d855e 0x1ca53fc0470756 0x76044808b003a)) (q (w 0x12e2039c3bf0959 0x2a0e24b8a818796 0x216e2c3863710b5 0x47408d81f300f9) (w 0x7ce38287ac80fb 0x25f62c3863712f9 0xc0618081b30605 0x237a181c3ab06ad))) (q (q (w 0x266a46fc55b0c6e 0x19fc32e4a85868a 0x2a262b7865c950f 0x102a545c7790b5d) (w 0xec4df4a8d8e6e 0x2a3e2b885c6937f 0x1fd2548c559099d 0x1eb2549c7f10a32)) (q (w 0x632496c637125a 0x13de02481f109ee 0x2a561758481115d 0x138254bc8ff09f1) (w 0x130c34c4a998986 0x130c54b4a9b8a5e 0xd8a54ec6210a5e 0x7a40c64a9f868a)))))))) (q (q (q (q (q (q (q (w 0x2a861f085c683d3 0x1342551c98d0ce1 0x12e2552c4bf0a0e 0x130c2fd4aa787c2) (w 0xb9412f4aa98c2a 0x2ab6157877a9557 0x243a557c6890969 0x119409382e3056a)) (q (w 0x18bc50984ce9563 0x19fc1f384b69427 0x2ad615a86f09567 0x12ca55bc34309f1) (w 0x287255cc4930796 0x1b643c54abb8c4e 0xf4c25c46d98c5e 0x2afe052824c957b))) (q (q (w 0x21ea560c6270841 0xd141b3487b8c4e 0x29a60108a6886cf 0x2b0e55083e10aea) (w 0x23824bfc97f0ea9 0x25843aa48e18cf6 0x1dfc376824c958b 0x2b263108632958f)) (q (w 0x113c2054acb8a76 0x2b3e157890e959b 0xc4a52dca5b061d 0x14ec4584ad1841e) (w 0x26342774ad3868a 0x188429a863295ab 0x2b6638b875495af 0x99256dc52f1591)))) (q (q (q (w 0x11c20f42658246 0xd3420e4add8836 0x4ac189434d818a 0xec42d04adf85c6) (w 0x2b8627f84f9030e 0x10741d383f306ed 0x188c1b488b10842 0x18ca458c03b008a)) (q (w 0x2b84571c6230d0a 0x114210841d0bc6 0x2b86311835109fe 0x16a2572c56f09c1) (w 0x299241fc4cf107e 0x18cc2f08615137e 0x1884003853b0692 0x2ba609d84b495cf))) (q (q (w 0x242a575c25509c1 0x932576c76112ba 0x2a22577c2310c16 0x17c456e4a898c32) (w 0x270c3314af18bce 0x1c1611887049387 0x932579c4951111 0xf5c2594af58462)) (q (w 0x2be63c4862e95ef 0x1602525c56f1495 0x130c2724afb83a6 0x236e24788da95fb) (w 0x23c2450c6831141 0xb9418648f18c32 0x189c1a2850095ff 0x255e15989569603))))) (q (q (q (q (w 0x2c0e238813b0965 0x26ba582c2311555 0xf142d749af8a0e 0x8442d74b07842a) (w 0x27364ae89cc9613 0x188c53388b109fd 0x130c458c53b068a 0x227616b889c9617)) (q (w 0x9ba586c3550835 0xfcc20f4b0f85ba 0x2c4e0f685a29623 0x9ba58ac3e106d5) (w 0xab43cf4b178c56 0x2c6e1b9849c9633 0xcca58ec1cd02c9 0x2c7e1b180210722))) (q (q (w 0x107420f835114e9 0xf41ab4b218c4e 0x2c8e1b1836b075a 0x2c961c3843706dd) (w 0x1ada49cc6291271 0x592593c2ed05e2 0x130c3c34b298052 0xf3e1e789d28f0f)) (q (w 0xb6605180a705b1 0x236e23483f311b5 0xdda14ac29501d1 0x6d24e9c3cb07ae) (w 0x198432e81d1051e 0x1d263a4824c9657 0x1e1a596c2b90ca1 0x1e4431747878a66)))) (q (q (q (w 0x6144d24b2f8d26 0x2be63338af8934b 0x2872598c16112d5 0x27542784a1d8986) (w 0x2cce37e867093ab 0x262259ac3910661 0x11f43374b3788f2 0xd2427f447d8c6e)) (q (w 0x14943174b398302 0x2cf61c684de9677 0x15fa462c29f1189 0x198259fc39703a6) (w 0x25843b04b4188e6 0x2d161d384ba9687 0x26925a3c2eb061d 0x23f425d49a58c52))) (q (q (w 0xf742e348fd9542 0x11bc4e14b498aea 0x2d2e4c689889387 0x271a57dc39715f5) (w 0x188454b4b4d8a12 0x220e3118882952f 0x2aa2525c6191495 0x186c4504aa98c42)) (q (w 0x279e28989e69143 0x1eaa397c60f0e5d 0x181c50f47ab8a36 0x80e0948202943f) (w 0x29aa1bdc37d06f5 0x18143964a6b8256 0x1c2e307870a8e5b 0x29324c2c5e71309)))))) (q (q (q (q (q (w 0x19fc5614a4d8c36 0x18c00380649587 0x2b400480ae80c7 0x13f42f4850080cb) (w 0x2be28689ec815b 0x20a227ec6050f2d 0x2662280c5150a42 0xe4c07f47978126)) (q (w 0x11641b740ff871e 0x183c26a499988a2 0x22724f6c4bf02a2 0x24843e5489d88e6) (w 0x2cfe59f81029243 0x283c4924b4f8cc6 0x92c0ec828b011e 0x24dc1308197049e))) (q (q (w 0x8c44ae86db12c2 0x6e412541d982e2 0x1b6c4b081d9032e 0x65a0ecc1710462) (w 0x143450881e303c2 0x1a720f0c0af02e2 0x98400c8a0f011e 0x1d3c333824f09aa)) (q (w 0x183c36a86d31166 0x14340a884bf0462 0x22040ec401982e2 0x176a0ecc23112c2) (w 0x15ac34e863907e2 0x232400a83830b4e 0x7643aa84d509a2 0x640cc8197005e)))) (q (q (q (w 0x183c372869b0ece 0x5c428684f31322 0x54411881e1097e 0x278c2ed4019815e) (w 0x7861c186df0c76 0x78432083ef0bb5 0x13442d381bb0032 0x183c0ec875509aa)) (q (w 0xbc0cb80af1322 0x5c428684f30332 0x4ec075402f897e 0x59c08081030012) (w 0x11b445540eb93c2 0x19e443441018c86 0x78e1c8866283c3 0x183c1278ac509a9))) (q (q (w 0xfc649a84f08707 0xb562bb82d50cc5 0x15ae1688473169d 0x12a22edc55d099d) (w 0x2d1425a44a98462 0x1b7e23986648c83 0x12de1ee8471096d 0x2584434c74f0e15)) (q (w 0x1cba440c7950f16 0x1d3c4cf870b0812 0x2cec3ca878b12c2 0x54429086010ab6) (w 0x97401980bc9193 0xf420e493584be 0x218431749918072 0x12540608b20933f))))) (q (q (q (q (w 0x94c33a49e38012 0x189c1a2899684a7 0xbcc05c8262941f 0x18f4241866e9423) (w 0x2d3e09e811a968b 0x120e24184870d6d 0x2d463d387170619 0x220a0f0c62303c1)) (q (w 0x4ac4a74b53818e 0x120433985c911ae 0x1b440bd4b5585d6 0x10bc3eb46d18d3a) (w 0x42c018810c96af 0x43616c80d50063 0x78250ec5311439 0x1fbc3f687f50a8e))) (q (q (w 0x7843ea47ed8fe2 0x1f3448285530feb 0x24408547ed8fda 0x14a40cd4091811e) (w 0x14ac267410b82b2 0x164c0ed810b02a2 0x52c3f6410b8356 0xb408741ab82aa)) (q (w 0x6b40ef81e50216 0x35435c86c90e36 0x14c08540318062 0x1b2c3b286af03be) (w 0x1a5c34e86950dc2 0xdfc1df81ab0062 0xc63168481077a 0xc41b786bd0219)))) (q (q (q (w 0x101405284ad073e 0x1f6421684270806 0x18fc00b85cf0b92 0x19d441d88d30ce6) (w 0x120409586c10122 0x1d3c36b874505d6 0x1c3438787110e2a 0x2d54175812b061e)) (q (w 0x235c095894d16ae 0xbac24086730b92 0x24619b84f28063 0x130c0bf853309f5) (w 0xc451f87b481ab 0x1ab2018c12b05d6 0x1a74365410b8d22 0x1b3c0bc410d82b2))) (q (q (w 0xf0c2d7410f8dc2 0x15d41ec85be82f3 0x11d4236837682ff 0x9842eb84f08357) (w 0x2ccc49b41ad919e 0x7960ba859305e2 0xfd431580c3083d 0x78e1c781e2866f)) (q (w 0x8c41dfc151049d 0x1f2413c887d0f8e 0x17cc2f245298fae 0x1f544eb87ca8a57) (w 0x93400b810c8bcb 0xe742d440178496 0x21542c6866f021b 0x17ce3c887790f12))))))) (q (q (q (q (q (q (w 0x1a460d781b305b5 0x252a2cac1db0b29 0x210c4598465014a 0x18441568abe8d5b) (w 0x10ac21888168d5f 0x1af631480d48d73 0x97a360c1510339 0x24da364c23115f2)) (q (w 0x18dc42346cb82e2 0x1c6e18f89ec8d9f 0x19c441d84851345 0x1fb6597819c8ecb) (w 0x622b1c5630d6d 0x1b2c12582ed0382 0x233c33388b30462 0x1b543a784d10da6))) (q (q (w 0x205e28684bf02a2 0x92a4a5c97f09a1 0x544118819d1222 0x2ca426f497f8c1e) (w 0x49c3a049d789c2 0x20ec2ff899e947f 0x9c04a800c95f3 0x215446b825c812b)) (q (w 0x2cbe3ca878912ba 0x6f60de81c109a1 0x2cce15082ab0dcd 0x2c9243cc8790619) (w 0x1bc40bb859105b2 0x19c4445824d0c9e 0x21544598843126e 0xc34386870f0cce)))) (q (q (q (w 0x18dc30882e50462 0x68c2704b25855e 0x2c3656e8b0c8347 0x25740b88a0b1215) (w 0x282e3c488cf0f2a 0x1a5611c86950d61 0x18ba029c10b00a5 0x114c326410b8c02)) (q (w 0x1241aa46b18c72 0x24f43ab89c696ab 0x2a9446880188eaf 0x1dec15c82a702a2) (w 0x5a00cc60b0ab6 0x1b2c126825f011e 0x255c3c181770462 0x18dc30582af1282))) (q (q (w 0x210c3da896112ba 0x5e17286cf0f5a 0x1e8c467875114e1 0x23e25f879b0f42) (w 0x1d462af855d0d6d 0x23460a8860f0495 0x29c60b8881711dd 0xc325accb510f05)) (q (w 0xd52447c6cf111e 0x8cc12540438086 0x1d9e34d876696b7 0x13560a9832309a9) (w 0x16ba5aec2df1461 0x12ca1cec39d0b1a 0x5bc34b4b5f87c6 0x844186416f8dc2))))) (q (q (q (q (w 0x18e421b864c96c3 0x18ec153864e96c7 0x232e465830c96cb 0x26225b3c1b90d6d) (w 0x8341864b698c6e 0x1b325b6c2b316d7 0xdf42d44b6f8dba 0x1e2c42185610c9a)) (q (w 0x5ea5b8c7910ef2 0xb7c3724b6f96de 0x26cc4234b7385d2 0x107a5bac5871367) (w 0x5a427a4b778bc6 0x2dee2e784f096f3 0x1a5a5bec5871312 0x64c1254b7f8176))) (q (q (w 0x25744b0830d126e 0x1435a4b818e2e 0xb943654005926a 0x12fc0ec81988d6b) (w 0x4c456841d982a2 0x2e0e0538696926b 0x536371814d0dc9 0x2d02077c0ef0619)) (q (w 0x40a5c2c67f05ae 0x159c3274b8788e2 0x227633f889c9713 0x19c231dc63b0c9d) (w 0xab41244b8b85ca 0x1c241604b8d82a2 0xaac0aa82488583 0x2e261598b888e13)))) (q (q (q (w 0xd8a5c7c193138d 0x171a5c8c53707c2 0x2b25c9c56f0a86 0xa9431d48e991d2) (w 0xce40b686b6972b 0x2e660c484fe972f 0x1b82512c0111449 0xaac12441ff83fe)) (q (w 0x18fc4ff4b9b8296 0xe8431e836e93ff 0x19d21b7c6750ce6 0xbb450c43a18b1e) (w 0x8c40a584e89433 0x13043bf44e982a2 0x82c10086e08983 0x7fe10481fe8403))) (q (q (w 0x7fc0eb80530331 0x2d6a029c6970dc2 0x14c0cb41d7854e 0x1040c6405393ca) (w 0x8260118b1c83ff 0xade0a582b70491 0x13d2029c23300a5 0x161c2604b1d82e2)) (q (w 0x17bc26f44c18cd2 0x2d6e29684de8cd3 0x2d6a4fac0b513e9 0x4fc3e04b5b8986) (w 0x8442d84b9d8f9e 0xafe34d82be973f 0xd8a5d0c5871611 0x11ac1bb4ba38a7e)))))) (q (q (q (q (q (w 0x2e9e3bc85aa974b 0x19525d4c4bf09a1 0x174c1254655855e 0x14ce2998afc9757) (w 0x2bf615082ab0dc9 0x1f125d5cbab0ca1 0x2a825d6c7bf014a 0x156c26b4baf8aa2)) (q (w 0x21603b80849763 0x2ece17f82fd0369 0x24a25dac1fb0615 0x5fc32f85c703da) (w 0x2ede30d857507b2 0x320e5c1cb0cc5 0x1efc5dcc0a90156 0x18e631c843a9777))) (q (q (w 0x2ef61f085510b89 0x2efe15581550495 0x1cb25e0c2f70369 0xbe45e0472d842a) (w 0x2f0e2c786709783 0x18a43c389a101a9 0x19c42ca830c81ab 0x2ecc3a381b48b2b)) (q (w 0x1e1e502830c8e8f 0x24925e2c58f0b55 0x13ea492c0a3014e 0x19ec5a04bc79342) (w 0x2f262cc84fa9683 0x13825e5c59b0b85 0xcc25e6c56f0a8a 0xcd420b4bcf871e)))) (q (q (q (w 0x258e4b1897a882f 0x13ea5e8c7170ef9 0x1c9c3d04bd38b0a 0x2f5e5028bc497ab) (w 0x139427080271669 0x7ce0f98a30966b 0x120a5ecca4f138d 0x15842b14bdb88c6)) (q (w 0x2f7623883768ac7 0x2f441894bdf88d6 0x2f8e198892697c3 0x138a574c47315d1) (w 0x1e1a5f2c571064e 0x8145e2478785d2 0x2f9e4d787d2978b 0x2fa62ee85e909c9))) (q (q (w 0x2fae29e85531035 0x1ada4e3caa3138d 0x15a25f6c46308a6 0x1b1437245698ece) (w 0x2fbe3bc8b068ecf 0x2a825f8c3d90b8d 0x11943df4bf3963e 0xcec19c892297eb)) (q (w 0x248e1e385ae8673 0x2fde09882150625 0x22ba354c6a90619 0x19a432e4bf985d6) (w 0x19a630c857b064e 0x69c5e68b490665 0x229c0108363034a 0x2b243e94bcd87c2))))) (q (q (q (q (w 0x48c5414beb97d6 0x2ff6467802e97f7 0x93c1c186ed0646 0x18440a884bf102e) (w 0x53c2744bff8462 0x30061688b4089d3 0x1d543a686db17f9 0x8c425f815109a2)) (q (w 0x300e13f87c497fb 0x1a6427082cf1651 0x1d2a602c56f11e2 0x184c60042b7856e) (w 0x301e2c28a969803 0x1c2e12488c50e15 0x259a604c5470c65 0x1844382496793c2))) (q (q (w 0x27862cb80ac8e0b 0x1f442898c050fa9 0x18b413f828310fa 0x17a42f385050c26) (w 0xb345944c058cfa 0x23c434c84e1059e 0x184c3e887d50ade 0x2ca633e85e90bce)) (q (w 0x302e195816309c9 0x2b92022c04509fd 0x33c5494ae58c32 0x2a4e29087d0819f) (w 0x30363e185250fa9 0x14ce195815d0a65 0x1a4c3ae84d5005d 0x183437d86ff0e9e)))) (q (q (q (w 0x303e1188151097e 0x2df2608c7b516f9 0x19a5bec8cf10aa 0x2e4a033c0f300d2) (w 0x292c52a406987c2 0x27861a189e09497 0x1982499c3271265 0x165c55b446d88da)) (q (w 0x2e4e60786ca956f 0x1f1c3e982e50a1a 0x2ea62868ba89827 0x171a60ac59b0b7d) (w 0x305e4eb84e10386 0x70e4eb81c309c1 0x19cc33782df1345 0x191451a81b49833))) (q (q (w 0x2ecc08f4c1b8bde 0x307e2968a98983b 0x2a925ffc50d17fd 0x8cc0f949ad935a) (w 0x19744f28b730c6a 0x1a744d685590abe 0x12fc2c3875702e6 0x5443ea82110a3a)) (q (w 0x12c20f9c6110c26 0x8ba552c3cb092e 0x7ae046808703d6 0x14a117c69d15f9) (w 0x1b4c376824f046a 0x3024312828480a7 0x308e17587ea9843 0x309636586fd115d))))))))) (q (q (q (q (q (q (q (q (w 0x1e3a613c58514d5 0x25aa3c7c65d071a 0x1aba0e5c57d0396 0x81457e457d8462) (w 0xf6c036839892d7 0x11d62bd832708ea 0x922614c14b0495 0x11241fc4c2b90f2)) (q (w 0x235c126409d813a 0x1c3438788551166 0x27414e4449861a 0x66a49cc2411272) (w 0x21e41264c2d809a 0x2872617c23105ca 0x150c5f24a1d8c4e 0x278629b89e097cb))) (q (q (w 0x27b256dc61515b5 0x19fc5a449ed8a1a 0x24fe2ff893e9693 0x2d025c2c61b1709) (w 0x18546044b418c26 0x30c63428aa69813 0x1a2605c61d1815 0x181457a40698cfe)) (q (w 0x28d63148a3495eb 0x2cb255bc537156d 0x17fc59d4b2d8c16 0x30ce28789b09677) (w 0x295a38dc5230e35 0x183426a4a578c4e 0xa6e305829a89ab 0x2ec25dfc60f177d)))) (q (q (q (w 0x182c53e4bb18c0e 0x1956305865494fb 0x1ab24bdc60712f5 0x1a456146ad8c16) (w 0x14a630785289587 0x2ff23abc50d0ead 0x141c4d64bfd8a1a 0xbe0a8802e935b)) (q (w 0x2f32047c513011d 0xaec3564bcd8cfe 0x205e30788168d5b 0x2ff2607c50d181d) (w 0x15445e64bfd8c1e 0x184c33d8aca979b 0x15bc57588f0986b 0x1c4c2ac8ba695d7))) (q (q (w 0x11e46184ba789c2 0x11a42584c378246 0x175c4af4c398922 0x161c45789d50f6a) (w 0x9545d3830c92bf 0x145c41749d5853e 0x9ec3e34ba78a4e 0x1d3c26a80529877)) (q (w 0x54430887ad10aa 0x12245fc4053897e 0x198418e8acc987b 0x184c31985e717d2) (w 0x30fe21387ce959b 0x2ba432087031099 0x26ba426c4730276 0x1bb416f88cf172e))))) (q (q (q (q (w 0x1efc15682b71856 0x30f45a287c1109a 0x5b42ae855f00a6 0x8443ab89ad02e6) (w 0x18cc2a687d50b0e 0x1f4c609850d0c4a 0x1f0c3e58151186a 0x19ec21486130f8a)) (q (w 0x30f2029c60d187e 0x28ea429c8530dfa 0x28ee4af87610822 0x2e5e3e58c210fa1) (w 0x9340a4829f1599 0x2b364598733049e 0x30fc33d8053172d 0x14e2148613060a))) (q (q (w 0x304e4678693005d 0x1d6413084131639 0x2b34610c1710df6 0x30246028b290b0e) (w 0x8c45ff87d110e6 0x30d43e982790f8e 0x1f0c3e587c90c22 0x202c3e783ed0f8a)) (q (w 0x14e214842700a6 0x102c025831d1629 0x1b6c39981fb0336 0xeb43b087590b8a) (w 0x11a419a837709e6 0x197c3308b1f089e 0x143425f860d098e 0x104c279480b87c2)))) (q (q (q (w 0x104e37d875904c6 0x2a942cd865b0b7d 0x13ce1f08c3906ee 0x16143868bb50b89) (w 0x25cc09389a90cce 0x13cc3e080b90912 0x2edc405829f1252 0x12fc0b883ed07c2)) (q (w 0x279a2cdc2e50a1a 0xb9428681711476 0x23842cd87be9017 0x1f542a686330bce) (w 0x1f2c61a87d31016 0x19ec13a87c70852 0x166e30984270f9e 0x103c1318a4f1639))) (q (q (w 0x144c2c3895f0822 0x179c2f48aeb0faa 0x1f4443982e51812 0x9d43e381710b36) (w 0x30d43e986130cf6 0x109c3e784290f96 0x166c13f87c88b37 0xc2a029c0530f86)) (q (w 0x2ef461881fb0246 0x22cc1d683ab0e1e 0x11bc15686af06ee 0x2d0433087bf08d2) (w 0x30ec118867b0c26 0xddc32d8aa48617 0x1a44471817f0b7e 0x21c43e0884d1872)))))) (q (q (q (q (q (w 0xf845e6830b053e 0x179c1418c350c22 0xb9433d86330bd2 0x5fe61d86130aa6) (w 0x21c44a78bfb0f81 0x11a423782ad06ee 0x184c5a086610f7e 0x19d2185c2310cf6)) (q (w 0x199c42a8b050822 0xc2c14f824d0dda 0xb940bf87d50b0e 0x18cc3e982310bce) (w 0x30d433d887d1876 0x1f2c3e786110aa6 0x109c21486130f8a 0x214a0bfc0530322))) (q (q (w 0xa040bf430b85ca 0x7042d5405380a6 0x14e02987d682ff 0x263a208c12f0f7d) (w 0xdaa0c3c349030e 0xc4a2cdc01f0052 0x73c07540ef81de 0x4043318a170c8a)) (q (w 0x5242ac894a81d7 0x17b42f382590cbe 0x214c279892890a7 0x2a0c09e87b7041e) (w 0x2edc1f08c3906ee 0x153430986330bce 0x247412c44f38cf6 0x161c07789d50e22)))) (q (q (q (w 0x2bac3ea82110a26 0x179c2f485ed02e2 0x21cc61a8c090fa6 0x184c33d80a10f96) (w 0x7ca429c2e5098e 0x9e431987c90a9a 0x1f4c309867b0c4a 0x2e4a0f9c7cb186a)) (q (w 0x14340f987c705e6 0x29c23987d30f82 0x2eb461a884d0146 0x1f0c3e587d10f8a) (w 0x30fc029867b07da 0x16144d441f38852 0x156424480b90b7e 0x153427984cf0f82))) (q (q (w 0x104c3ea874f07c2 0x101420382e51016 0x2841228c030f92 0x9d43e38171097e) (w 0x30d43e9850d0cf6 0x1f0c3e884290f96 0x7ce0298c3f03e6 0x2e5c60485e71801)) (q (w 0x131c309867b0f96 0x7cc0298429175a 0x136c3194407987e 0xb5c2f38a170cc6) (w 0x184c33d847311c2 0x1efc42987c88827 0x9143e18c030f8e 0x101c050841304ea))))) (q (q (q (q (w 0x30fc029842903e6 0x101e2c788bc83e7 0xb5c23980eb1155 0x40c4b386de81d7) (w 0xb5c239861b167e 0x1f5a075c0eb0cfe 0x1d4426741f383e6 0x136e5bd88468827)) (q (w 0xb942c989cd05c1 0x1b7e33c8ad689e7 0x1f5439c84171799 0x2e43c0830b0e02) (w 0x8c43e085e90912 0x154c426863317d6 0x1f2c33d8c3b10fa 0x2eb42148c3f0f8a))) (q (q (w 0x7cc0c8805307da 0x1f5c0f982810c26 0x1fc428487f280a7 0x14543e941f38a02) (w 0x1f0a20bc7c30617 0xc1c3ce45019526 0xd741c48330860f 0x11a424884b48e03)) (q (w 0x1e0621580528e73 0x1e763e885090fa5 0x186c49489f70369 0x17bc2f086608fe3) (w 0x3560fa80d48fe7 0x1c2a405c0b11609 0x1c2e0a888b30e9e 0xaac5b984070dc9)))) (q (q (q (w 0x55c3a444078542 0x1c2630787090492 0x21a2203c96b080d 0x1e408f484d9166) (w 0x35435e4497892e 0x906120826e81ab 0x263a35ec2330499 0x6dc18a4853978e)) (q (w 0xefa0dbc2ab0492 0x83461743bf8c1e 0x1c0c1bb48698556 0x2e74541873910e3) (w 0x1ce634184a10f82 0x672455c1411565 0x147440c48e1841e 0x1eda40cc965103a))) (q (q (w 0x5ac49b472d8e5a 0x1d4043491d85e2 0x252e05d89fc80eb 0x97c33984150981) (w 0x1a74176863f1462 0x8c44a5885509d2 0x13063738770882b 0x2342274c619183d)) (q (w 0x8c4468463f90f2 0x15dc0e285c28ee3 0x258451283be838b 0x2ff45d487550db6) (w 0x8c4307850d02a2 0x17bc478487982e2 0x25961e584b091e3 0x19843c783170975))))))) (q (q (q (q (q (q (w 0x25ae2d185c292cf 0x25ce3de89210339 0x2e9c40e85131035 0xb5616a87f09353) (w 0x76636d817103b1 0x760d7821f0039 0x23823f8c1fd0625 0x64c5a648e180a2)) (q (w 0x1fc20c9c6011752 0x87c0da47f185d2 0x30cc2c38192939b 0x1e24467878b0e9e) (w 0x2df20c9c7910ef2 0x1dc00e49d582e2 0x27de2c38b44803b 0x2dfa4fec2f50ce9))) (q (q (w 0xe2426f40b5816a 0x143c3ea4a17871a 0x15646194a258fa6 0x8e01181649477) (w 0xd8a549c5cf1311 0x25a2552c36b007a 0xdda05cc4890172 0xf641bb496987ba)) (q (w 0x5045af43cd879a 0x6960d2836a9567 0x2ce2161c1bd0585 0x2b362fa85eb0a7e) (w 0x55c36e82a10495 0x183c0bd86d10d9a 0x27d412f80bb177e 0x8c44ae8961126e)))) (q (q (q (w 0xd1429f84fe8177 0x5ee3a9862e82af 0x106a125c59713b5 0x50c55746cd8bc6) (w 0x1d4e42b8a7c8da3 0x276e10885131135 0x12b24fac53b09f1 0x5ac0b74aaf93d2)) (q (w 0x19c42d38a7c82df 0x1bb44b088550f4e 0x182c118824d185e 0x12f42704aeb8c6e) (w 0x1d740cb84f10292 0x14742d54b298d26 0x5d44e34b398ab6 0x1240c549c785e2))) (q (q (w 0x194a0c5c4fb09f2 0x294232824d10da 0x135a59fc2bb0c16 0x3e40724b418a3a) (w 0x2d3608880990522 0x74c0e788490055 0xd741b0800d0362 0x186420d8add0afe)) (q (w 0x2d3433086630bba 0x1f321b0c0990222 0xdd41f485bb03c2 0x11a4309865d06e6) (w 0x2f442d648498c86 0x161c10a82e50626 0x20943dd88230ff6 0x302431186251012))))) (q (q (q (q (w 0xedc56583e10f1e 0x1eee309865d0ab2 0x14c32184691092 0x4fc25881230fae) (w 0x14e23484b5027a 0x2fa4411c1630019 0x10741ae835f1622 0xf843c787cd15e6)) (q (w 0x44407084b10f02 0x4fc09d80e305b6 0x198432e81d1096a 0x6d2070c64308d2) (w 0x10743138b5503f2 0x16dc35c83751622 0x44c07083e90b7a 0xdd40718111022a))) (q (q (w 0x12d409e805306e6 0x197433081d10962 0x1f32029c64308d2 0x14e3c0805311b6) (w 0x1134088841f0f99 0x1e0402985dd0bc6 0x14e23484b50c86 0x18ba070c7810f99)) (q (w 0x22cc3c580e3944a 0x5243e286030492 0x19843c784e5053e 0x17742f4835d06be) (w 0x228c20f841d175a 0xf8425a814706c2 0x107a088c4b107c6 0x3e433083610bba)))) (q (q (q (w 0xfcc46d8a0f0222 0x12d4321837301c2 0x11a425883e100a6 0x107400583548223) (w 0x44e1488b4d01ca 0x44c33085dd1619 0xd5451a81b48227 0x2c4420d8add0196)) (q (w 0x198c2ee85770b76 0x37c07c87f30cc2 0x12d41ba83f311b6 0x190c06e80530962) (w 0x10c43e540dd88d2 0x3e613684fa81bf 0x1fcc33185bb0b6e 0x2b7404c8b4d0196))) (q (q (w 0x236c08986271622 0x12c4321837507e6 0x11a425a814300a6 0x44608880de822b) (w 0x15fc1f38115028d 0x198433181b10c32 0x2c4404c8b4d01ca 0xdcc1ba81130c4e)) (q (w 0x11a425884b50c86 0x14e46d83f300a6 0x14c0a080dd07d1 0x12c425a837306ea) (w 0x14e3c087cd08d2 0x184c3dd83170cc1 0x14c3eb83e30246 0x11a425884b50c86)))))) (q (q (q (q (q (w 0x2e7a029c1110f02 0x12413740dd97a2 0x446247805281cb 0x44e3c087cd0d06) (w 0x198a08ac3410835 0xb3c01141f9862e 0x15ec1cc866313ba 0x8e34183d7064e)) (q (w 0x198a148c49312c9 0xc7c50a42cf8af6 0x13840e689d685b7 0x4562498114839b) (w 0xa7c16281d500cd 0x75618c866280cf 0xcdc1afc0210019 0x124c1e5834114e6))) (q (q (w 0xfa613c87d686c3 0x11bc011457f81be 0x16ee2498a808047 0x33c2ba81d51691) (w 0xddc23787030cd2 0x44c341850506c2 0x3842bf83e904ee 0x1f1438587d0819f)) (q (w 0x1f0c3418bad0046 0x18bc3c5827108de 0x9dc34187030286 0xfa4067857f0c06) (w 0x213403389aa83ab 0x18bc3ca878b0d7e 0x48c227839b0c06 0x139c3bc8a3a80cf)))) (q (q (q (w 0xd94317801f0f22 0xcac3e987d513a2 0x19c3e885310a86 0x1efc3db8bad0f8a) (w 0x17d4006814504e2 0xcdc23985f10bc6 0x4542dd836114e6 0x124c14883cb0682)) (q (w 0x1f0c39c81d506ee 0xfa4301857f019e 0x1a0c13b80e10c56 0x17d420d40678226) (w 0x44e1d28376819f 0x217a0eac4931579 0x177436643cb8bba 0x1f145d684fc89cf))) (q (q (w 0x19c3eb87c708e6 0x15fe32f82cd053e 0xda419984d90a0a 0x2bc44c8862306ca) (w 0xa44249811509ce 0x296400689d306ee 0x15fa2dec6830222 0xccc26c85050a8e)) (q (w 0x124c4c8836506d2 0x344e983770522 0x29642de85f10bc6 0x78a26cc6830222) (w 0xf5c01c8365062e 0x15fe1a386830e06 0x153421085f112cd 0x8c3eb86130c46))))) (q (q (q (q (w 0x1f5a011c68308de 0x8e1a380230aa6 0x8a2dec5e713d5 0x11bc1a385bd1142) (w 0xf2c452865c8047 0x13f43e243cb8b7a 0x178c330829f0f8e 0x18b42aa887b175a)) (q (w 0x1c0c0a180670046 0x14142ba85bd1142 0xd9402b857b163e 0x1a0c23783cb0722) (w 0x342bf834707ae 0x1c065402389b2 0x163433a40238046 0x30c006434788fe))) (q (q (w 0x120a2aac0c909b3 0x13422bfc2b3054a 0x1ebc3a7875b171e 0x2da42c3897d0f5a) (w 0x17762ad8607097e 0x2d6232ec2b91851 0x15b2334c2e50c6e 0x13922b6c6e70ed6)) (q (w 0x301c43f46b98a5e 0x1c2e15780308d9b 0x83c02885cb0339 0x1ce6157830c8b97) (w 0x21fa3b5c211111d 0x1a1456b47bb88f2 0x1d743da84da9093 0x1b2c28986ff12ba)))) (q (q (q (w 0x14bc429484d82e2 0x13a62b784e890a7 0x18dc42fc99f0ce1 0x1ca424648a18bfe) (w 0x1ca62388af6891b 0x8c405180a70009 0x22960518b82800b 0x46a46dc5e31105)) (q (w 0x1f620e807d075e 0x17721d2c3a506a9 0x218443f45dd8a1a 0x5e65f0817890c3) (w 0x28c24b2c3750c91 0x161c535496785da 0x1e2c421893e92fb 0x1bb460986f29323))) (q (q (w 0x4fc4db49ab8462 0x27ae1798c2493bb 0x12d2429c62110a5 0x189c0ab4a318716) (w 0x28d61f1897082af 0x228251dc6230835 0x296a540c50f0b0e 0x168252dc231055e)) (q (w 0x2af627f84f903e2 0x30424eac51313a9 0x2bde37f895d0eba 0x18ba586c53b14cd) (w 0x188458649919322 0xaf45eb86b6961b 0xaa623384570552 0x2b7215ec49315b9)))))))) (q (q (q (q (q (q (q (w 0x4a44484457891e 0x2cf659e89269123 0x2d361ce858d10fd 0x24fc2f982a90f05) (w 0x1e2c421855b0c6e 0x1e443bc878910aa 0x1d602a80748553 0x1e0e29d834314d1)) (q (w 0x22cc42186f911a1 0x1cfe098873e8df3 0x234645988431755 0x2d5610781290629) (w 0x25d2125c34b0495 0x1264588497582e2 0x182c157894c96b3 0x8442938178929b))) (q (q (w 0x1ce6108873882f3 0x189c27c83b10835 0xeb41d8841c96bf 0x1160228a6696fb) (w 0x2656313834b1329 0xc525bfc2a702dd 0x2c425c1c2b5025a 0x1a142584b11891e)) (q (w 0x130c35c4b8f87a2 0xd145c846b98c2a 0x27b40b888d89723 0x78246cc50d097e) (w 0x4a456849ed8a9a 0x2e9e2bc8bf0972f 0x2af41b883a90f05 0xb9444749f593ea)))) (q (q (q (w 0x2eae37e8a109753 0x2ba03fc1f700fd 0xbac48741f79546 0x20f442b897a9547) (w 0xacc5f6483d8c6e 0x237c334858d054a 0x215e28e82e50422 0x22425dac58d17d9)) (q (w 0x199c4ac4bb7841e 0x66c19a86d3083a 0x156406e49599486 0xc1412d828481bb) (w 0xcd4461826e9487 0x230e27884ef02d2 0x25740b889fb03ed 0x257a0fbc0af0ec2))) (q (q (w 0x257e28982e502e2 0x3144fdc0c10019 0x1d6c1f840c59642 0x50425d475b92ba) (w 0x16fc10e85a2977f 0x2f8611b816e978f 0x2fae34385410c65 0x1eba5e3cbc70b8d)) (q (w 0x1d6e33887b50eb6 0x13e427d8049033d 0x2fee4d0818a833f 0x902547c3d9151d) (w 0x292a120c62b05ee 0x3ea10ec21d058a 0x189c12540fb81b2 0x31c31584248497))))) (q (q (q (q (w 0x1fe1d9807e858b 0x12b2456c4811159 0x219e24082eb10ce 0x161c46788551365) (w 0x292e2ff86d89367 0x19824cfc99f115d 0x8725fec6650b6a 0xcd4277421d8d02)) (q (w 0x14c40f884fe8d03 0x168431383450986 0x212c5c5459f8b3e 0xf3e5be83ce9097) (w 0xe6258dc3711635 0x2962038c32900e2 0x14b412543999692 0x1226244883c8497))) (q (q (w 0x2be241ec3511581 0x17fc4804ac185e6 0x1d6c2e787769803 0x16823bbc2e50b0e) (w 0x146c5834c0583ea 0x941c983308a37 0x2dcc1c386e2804b 0x19c43278651090e)) (q (w 0x21543d38b4510fe 0x2c1e31b86ed12c2 0x2f4a03ac3db00e9 0x2d160cd85ab02d2) (w 0x17e419a8b791451 0x2de6063841f083a 0x2f4e31483491731 0x13ea47dc3f711f5)))) (q (q (q (w 0x18a449c826b180a 0x1a8613686a0980f 0x6144d281f504dd 0x276460341f58c52) (w 0xeb4147837706a6 0x130c314878504de 0x17c4005861d0476 0xa3e1fb809b07ea)) (q (w 0x301e2c08ab706ed 0x139427083910662 0x18a449c82c904aa 0x6c4004861d0986) (w 0x24e61fb83f50be2 0x24e4135828f09f5 0xd4a147c4c30c52 0x2684061837713b2))) (q (q (w 0x1e1427d826f075a 0x17ec14b86470016 0x18a4261823b051e 0x301a49cc1b30c3a) (w 0x2cd427284e10722 0x191c49c86a104ae 0xa3c2fd82990c8a 0x8ec26186290362)) (q (w 0x20e43eb428f8c3a 0xd74323c4b10533 0x16843468abd143a 0x25941bb8441088a) (w 0x9d404b8b350bf6 0x7442b9825904e2 0x2cc427284e10722 0x18a40c281b502c2)))))) (q (q (q (q (q (w 0xa3c30e823b0986 0x13842b98c04812f 0x7d413781b504ae 0xa3c30e823b0126) (w 0x25c27d8785075a 0x962220c6290986 0x18740b084e103a2 0x24cc321837683a3)) (q (w 0x249c38086468d43 0x19245378373088a 0xd4c2fd86a10d1a 0x9c413a80c30136) (w 0x7440da8bc903ea 0x1e1427d83ad0882 0x24005828f012e 0x187411d84c30c52))) (q (q (w 0x6d41fc89ca812f 0x2cd42b9837504b2 0x58c60584e106a6 0x137a04dc61d000e) (w 0x15bc60d8bfd179e 0xd3c0fa85a11252 0x6243c284fb008e 0x187411d862917a6)) (q (w 0x25c00684c31662 0x16741a98784851f 0x9644948185134a 0x1c0b18c0b166a) (w 0x187411d84c3051e 0x160416481b4851f 0x2cd419681d104b2 0x302c04d84e509c2)))) (q (q (q (w 0x26940c4800d02c6 0x130c31484fb09f2 0x26e04b861d0476 0x9c59a8bd30019) (w 0x130c0b081d109ca 0x74604b861d0476 0x137c2da85b70961 0x110c21f83730662)) (q (w 0xa6414b85fb07f2 0x11c4d0827504de 0x18a45e981890f0a 0x25c30e823b0986) (w 0x6d404b800d0136 0x10fc258426f83a2 0x16dc2fd83770886 0x160414985970b6a))) (q (q (w 0x9d419682590532 0x302c27284e1166a 0x18a40da826f02c6 0x26c30e823b0986) (w 0xd4a137c1d1051e 0x1e14023800d1816 0x9bc0c2859d03ea 0x26c04b823b0986)) (q (w 0x18a41a88b988137 0xb242cb858083eb 0xcb412c84e106ee 0x130c00680271446) (w 0x208c27240278c3a 0x7440da8915004e 0x18a427f84f9030a 0x7d404b861d0476))))) (q (q (q (q (w 0x1602013c4c30136 0x17ec0c28bc90cae 0xddc48a83f3036a 0x138459a832d04b2) (w 0x744006816309ca 0x25c30e823b0c52 0xd2c1a284c303ea 0x2072013c09b004e)) (q (w 0xfcc4a140978862 0x61606f87d68137 0x9e013852f0a62 0x74632483750b41) (w 0x1ee2137c29f13dd 0x114c31c428f8f7a 0x10dc48d429387de 0x19c40ed85a70746))) (q (q (w 0x1e5438b830d0ce6 0x29f41c3878910aa 0x17fc15786f10c6e 0x2e0a0edc78b1086) (w 0xf641b54297841e 0xb260a281d48533 0x1db21a7c68515b5 0x292c3278595070e)) (q (w 0x194421b86370bfe 0x210c3ca87170c6e 0x18bc3c488550f16 0x228457c83a30bfe) (w 0xad44b6830c86a3 0x184c36f443785ca 0x110609e8496887f 0x2d92221c4731155)))) (q (q (q (w 0xfcc22b44978c16 0x15ce09e8a3488af 0x2a3a2cac61517d5 0x18ac514459d8a86) (w 0x16de30486b08b4f 0x197216dc60d05b5 0xd2c5af46298c16 0xbe118802e8c73)) (q (w 0x1e0a323c4c310a5 0x182c468465786e2 0x1a8630386f88cbb 0xaa20ecc50d03b1) (w 0x18844fa42a98a32 0x1b7e31588c28d63 0x1f0237cc12b10cd 0x2542380cbad0276))) (q (q (w 0xc9c1bb476d91ca 0x1e0e5c8824b141e 0x2e004800b00c1 0x13923dcca0d032d) (w 0x1d2411c5310656 0x441c1407580da 0x24bc0cc89ab002a 0x12fc1188171102e)) (q (w 0x260c2e0401182a2 0x1c34282855910aa 0x18dc187879912a6 0x150457141998bfe) (w 0x214e0968ad09073 0x219e24a8a31136d 0xdda42bc8571405 0x230e1e988ab87be))))))) (q (q (q (q (q (q (w 0x2bc420d83d706a9 0x17c42f383710962 0xbac4358b4691a3 0x23962a68ae290d7) (w 0xe2e25a838b0971 0x2b8a48ac231129d 0x148c360491b8a9e 0x13ec2c28b8a8d83)) (q (w 0x24e62ea8a8c9267 0x20f657085f51079 0x8443bb85591651 0x1dde289858702e2) (w 0x29a24a1c58703ed 0x1d6a4b2c363071e 0x2af24b6c1710b0e 0x239c58a498386a6))) (q (q (w 0xf84010813d00b2 0x26ae28989b0934b 0x11324d8c72914b1 0x2f8a06dc0db08d6) (w 0x2af45338371000e 0x83c51b49cb8986 0x142425f8a1293b3 0xe5c2c149f58c02)) (q (w 0x6f460041d383a6 0x6f6421874f0ace 0xa9416f8b510c75 0xd261a48a60872f) (w 0x13c231dc53b153d 0x2eba278c58b02da 0x89c4e6458b834e 0x26ee09d89ba844f)))) (q (q (q (w 0xe3c1ca858b1629 0x20e630a88388b17 0x10de3048465086d 0x2736195805b06d5) (w 0x1bba506c68f15b5 0xf9c25946ef80d6 0x5400d87ec9427 0x6e38c8324802b)) (q (w 0x14545058a4704c5 0x1e544ae82e502e2 0x33e0678aba864b 0x1c6617181291199) (w 0x2352021c3af0085 0x1b6c3dc43af8cfe 0x1a23dcc16b12ba 0xaec57a421d843a))) (q (q (w 0xb343e248cd814a 0x23561c0895a859b 0xaf622b82bd06ed 0x33e3138345019d) (w 0x1da246ec67f11b9 0x2f824adc6b7040a 0x9e45334a0b8472 0x2b9c56583450bc2)) (q (w 0x188c34482830a76 0x28c637b864c9453 0x1014130891311b1 0x1f4c5ff8171181e) (w 0x18cc2f085e31162 0x1a1c21387cd0c46 0x1f1c11882830f86 0x1f3246cc54d04f2))))) (q (q (q (q (w 0x16543118913987e 0x236625088d90fa2 0x28d6314886d1659 0x1f5460188d90f95) (w 0x2b1c264897e91b3 0x171c15d8b3f03f6 0xe5402587bf175a 0x239c1bb8b1508e2)) (q (w 0x91426389650756 0x8c41f084bb087a 0x91c0ca44c98c22 0x210c349840b0ca6) (w 0xc7437d86ff0e66 0xd8c50881fb0096 0xeac3e089c506d2 0x15c41bb8a830762))) (q (q (w 0x17a40b88c170ab2 0xd3c30a8c090fa6 0x1f6431b84c90fa2 0x914070861107da) (w 0x10f422787c30a9a 0x1f3461883e10976 0xddc1ca8bc6832b 0x1f1c0ca85bb1452)) (q (w 0x12ec21e854d04f2 0xa0c618868707c2 0x2c520cac7cf0f96 0xf844738303007a) (w 0x1f5446c8194807b 0x156459f41959806 0x91e0a18aa10f7e 0x8c42a68687187e)))) (q (q (q (w 0xc6c13c87c70c6e 0x1f62264c1950f96 0x1034264865381c2 0x1efc4a281388993) (w 0x1f3c3e9891702e2 0x18dc12381511162 0x18cc3ec87d10bc2 0x1f3431189ed0b2a)) (q (w 0xc6c3e382310992 0x153414187c304f2 0x300c34381950f96 0x124406d41398faa) (w 0x5d450381e681b7 0x65617881dd0b26 0x233415d846511e5 0x9c43e241dd8c0a))) (q (q (w 0x12401d836483cf 0x5ee0bd8c00848f 0x124629b83450041 0xdc41ba84770521) (w 0xd0424983b488ef 0x165630f85fa8993 0x187e30282bb02f5 0x26e4466cbdd0975)) (q (w 0x1a2c0a188d9937a 0x1f6415d86d891cf 0x7cc36cc6050f7e 0x113c20b86d891e7) (w 0x239c3e2827700ce 0x1f9248bc3e10922 0x187c31787db1102 0x21823edc1f30c0a)))))) (q (q (q (q (q (w 0x15642e1862f0b0a 0x23cc3ec84030fb6 0x7cc43284790c0a 0xddc1f084910b3a) (w 0x9dc48b8865091e 0x19c1f088e70f8a 0x1b623edc68b04e2 0x113c20c80210a0a)) (q (w 0x7a425c84bb0482 0x1c3ed831b14aa 0x9c43e2849104ee 0x1a2c1f088e708ee) (w 0x8945d3424180ce 0x106621587cc844b 0x10f625c843d0975 0x9063ea82410831))) (q (q (w 0x11de0c484f70f19 0x155427bcb1106ed 0x296236cc62b06c2 0x18ac061899b1622) (w 0x115c21183768f1b 0x323edc62b0192 0x21923c6c7db0f1a 0x1e3420c47db891e)) (q (w 0xc6c2e1478d8482 0x168c1c783910976 0x1a2c58b8183048e 0x17e4064837107c2) (w 0x15e44b54247947a 0xbdc5e082f914aa 0xf84345824705ef 0xdc417b424786e2)))) (q (q (q (w 0x1924262859485ef 0x6340f481b30b3a 0x9c458b837300ce 0x1a2c1f083f505ee) (w 0x91c00682430186 0x30e13b862b09d6 0x1f820d9c5370fa5 0x266c30f84bb0286)) (q (w 0x7cc0068559072a 0x19c1238833178e 0x2f943e2837107c2 0x1a2c0d9822502ca) (w 0x2c5a0f4c27704e2 0x266c2fc800d0076 0x7a41a2887b1492 0x1a2c0d982251782))) (q (q (w 0x1064061855507c2 0x1f5409c82410f1a 0x125c35b40c381be 0x7a652687c48367) (w 0xae460081bf0491 0xbbc17a86b6837f 0x89621787ce83e7 0x1ae412b82550205)) (q (w 0x2bec2c083950722 0xc1461d82848483 0x67c2e24247920e 0x9c624c8376833f) (w 0x11f43e687bb0189 0x1f04157865d0f5a 0x9c3e2845b0e16 0x130c27080290292))))) (q (q (q (q (w 0x1f6456d85b50d32 0x130c54b85850c2a 0x128450642f58a5e 0x275a17ac2f5060a) (w 0x18dc4aa42f78b02 0x7c1b380e085f3 0x14bc30a832b1046 0x38218dc4c305ea)) (q (w 0xbd418d800d150a 0xbd6261852f17a6 0xc6e55e826d16f9 0xbd63e382f51209) (w 0x288c12183f51551 0xe3e29784c303ea 0x1f2224bc26d0841 0x1c4c142f585ea))) (q (q (w 0x249c0e7816506e2 0x18543108a9b0d72 0xbd2262c52f0986 0x25ca17ac7c704f2) (w 0x1e9c09186db03d6 0x18dc293864f12aa 0x1f243e586a30422 0x130c493838d0412)) (q (w 0xd9c3ec87d50c16 0x5240e78165003e 0x1f1454d85590d72 0x1f0c01386150a5e) (w 0x19ec088420984f2 0x15ec1bb87cf06cf 0x826104834b1536 0x82427f831b09f1)))) (q (q (q (w 0x82629784c30c42 0x268418dc1af05ed 0x263c1a583770136 0x1854310826904da) (w 0x3e4013852f0986 0x130c3108555065a 0x1a3a07cc2090a5e 0xdda04dc09b1622)) (q (w 0x19ec3e74269865a 0x17ec4eb81b10c92 0x3419883f50722 0x2b6c133809b04d2) (w 0x9c13c861503ea 0x13ec55d80f90412 0x14bc31084f90696 0x26842de409b8986))) (q (q (w 0x13844eb838f035e 0x9c29784c30c2a 0x2af40d789a084d3 0xe443e7867b05ee) (w 0x26c56d8b7d04d2 0x1854310820901f2 0xbd4013852f0986 0x844188409b8f8e)) (q (w 0x1f543e187c10d46 0x48c3e680f98f92 0x4845f184770112 0x17ec1fc809d0012) (w 0x9ac1ba83b10766 0x168453d81d104ce 0x6bc0d881c90c8e 0x19ec3ec8afb05ee)))))))))) (q (q (q (q (q (w 0x14bc26186150c42 0x1a3a0e4cadb004e 0x722104c8210f02 0x8443b741c98722) (w 0x202441287ef0fc6 0x224091814101f2 0x2f8c04e84770242 0xdc41d883b30bf6)) (q (w 0x29ec0e8826704d6 0x6bc0d886470b42 0x13844eb81cd0052 0x19ec3ec81c90386) (w 0x130c30a86210412 0x1f1413c852f15b6 0x174c53e409d804e 0x268433d831a81f3))) (q (q (w 0x11c1a983270412 0x274136898f075a 0x9e401384c30c2a 0x131204ecadb0a5e) (w 0x1854493838d06d6 0x59400f852f0986 0x1ae40138a9b039e 0x1e0433d88208243)) (q (w 0x274444887c08387 0x1f240e4c7c30f6e 0x12cc032813b0282 0x2aa42258445013e) (w 0x341bb88fb07ee 0xc9c195834306ba 0x19626186150c42 0x17ec1fc800917c5)))) (q (q (q (w 0xdd417b81b10c92 0x1f34032835306e2 0x9b413382090fb2 0x27427d84f90312) (w 0x188456d81c30242 0x9c29784c30c2a 0x1f1c17a809b04f2 0x26e5db87b680cb)) (q (w 0x19430a88490f9d 0x1963e3827b05ea 0x1f2204ec3df0975 0x2ab43e1409f84f2) (w 0xacc37341219876 0x6c621487ca8313 0x1f12090c1211211 0x48404f41c384ea))) (q (q (w 0x48603287d10f8e 0x73649089d10d81 0x280207cc0f90499 0x125457441cf8f4e) (w 0x75445584ba83a3 0x231426b42098282 0x25cc36a874f0e7a 0x54418f84730412)) (q (w 0x1efc1b388190c1e 0x1f0c3e887c90f96 0x30ec03287c501c2 0x19ec61a87c700ce) (w 0x1f1c13a81210fb2 0x7560ea837684cf 0x4b43e087b710ce 0x2eb445f8123024e))))) (q (q (q (w 0x3b43e187d10f92 0xab404f42698f8a 0x1f14070836704d2 0x30ec032826704ea) (w 0x1f6433d87c700ce 0x2072090c7d50242 0x1e043ec4267885a 0x27c3e68aad04d3)) (q (w 0x30ec3e1426b8fa2 0x1f54032826b05eb 0x9ae3e382750f8a 0xbde29d83450d61) (w 0x309c3e04311920a 0x21ec13680c7015a 0x24142fa853b068a 0x1f0c04f82110622))) (w 0x1f1c3ea8c3b00ca 0x26b84d6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,767548818549701477223274553350),(5,109962438271113),(8,287233524986002379870711488553),(10,36574286156379930770087941),(11,4612194981814492127285),(12,37783101291044110716018729),(13,14647165196274395291652),(14,596749970605233053198351302801),(16,1044949476249747589),(17,5132006767728730303081102806540434),(18,13423386765),(19,127008962437301),(23,886454532439467932373360123908),(24,436884902009806879),(30,42540184500305487750577539494706733216),(33,126457260597391),(34,609136625549358428175966994583),(41,1153060607929073883),(49,109962438246537),(50,136904701681718),(51,139103321989303),(52,9335137994716411928752),(56,71334740861516989435453573),(57,106389051217826614702506001),(58,61964864567030738534408327),(62,549710363109187388973622886534),(63,131402243891334),(66,53199193144132843315757192),(71,943345372953688209717109497897),(72,108202698242201285311119367),(74,108312298430598),(75,131954818097264),(77,5313225291014890397727),(78,9445746396615486472337),(79,16711606336),(86,1071984270166769830),(87,13208364209366676987945),(90,1787976884513071108),(92,1860034479222349855),(93,71946534327728328561881216470743367720),(97,8301904128510815764552),(98,1040453574142976132),(103,8781695141207789461705),(106,8855477612801408032937),(109,9224385467181551575197),(110,97025041289728867464388649),(111,1638521),(112,2072790),(113,1693485416722669684),(114,74356280566225577106915463),(117,626466576951970530033482834068),(119,11806208975237974040597),(120,309519165813135867924619509791),(124,7708078258235046549356053585633300),(125,56826413324834500674486412),(127,7564052382712339865754),(128,1153060607526084765),(133,206716307046501),(134,111225344864161882050388047),(135,17531416839961858464342022),(136,1153060607929049303),(137,119860794851527),(138,9076811512392852299977),(144,1121528264114577462),(146,14020088513050674954269),(156,136902150586440),(166,250091091644622525645348741157),(171,8523413693780588830886),(183,17531453724441157293981700),(188,279807697917532493240246542368),(189,4612231017761222754364),(191,111225344864159680141066285),(194,2031816),(195,9187519006128850985095),(196,15089999637986056552494),(197,609138438975003871658447847592),(201,113945723119710775861354537),(202,128462463042699176935047215),(204,4888575750733743584399049871556640),(207,5192905997880718362548362532225206),(209,73753182904656193364828329),(210,8560226109437798326437),(213,139103053660317),(214,1022632168259496368033604354070),(216,1638487),(217,7707625167041774001019491640000556),(219,96725429056282854917668884),(222,1032479776160504647003449081901),(223,114859316620755654112813076),(225,16711606324),(226,77380587593335930254500013),(228,72541747994534431242772545),(229,77380587552798587014054061),(230,732933046185468203851162492969),(231,1945623766084919356),(232,9445872500154502996125),(233,138554371768461),(234,77379554472072366437695633),(235,11363757363134139375652),(236,1072164277162103378765041541161),(237,113945870729688861471391797),(238,4612235524106072006685),(240,1139547611097530583),(241,1153060606586691772),(242,549495783079452719),(243,12953509940),(244,77380587633869974691758132),(245,4868293345967529398097962876371080),(249,3320765255824324263967),(250,8560329705974398378119),(251,4058747622507218919465),(252,9445872506202152771745),(255,1035923583082487951),(256,1783487578738401321),(257,1441187618040832017),(260,77379554481081215698051217),(270,9335137994716411928769),(274,1835129),(275,132503634845841),(279,19647295310230786880356356),(288,41875732781499015497627369880409079965),(291,136901412003894),(292,1387141674136010772),(293,1085494519158989007),(296,15643401961846073491485),(297,34156213156235533949059120),(306,1153045214563803169),(307,131954818023521),(308,1015895),(309,1121528264113528886),(311,11806767449630455439392),(312,1004420928229703839),(326,130870721258093759498174490),(327,1080969473349263401),(328,9445746396616157946057),(329,1878069770399211546),(330,981889732597473426),(331,11806479192864413949969),(332,8892375591354986168456),(333,14020088513050473570349),(340,13909408048058460839965),(347,6247269378149671555078905619709958),(350,9076811512392852275335),(351,19345063877848428137775132),(352,37479061866046405432672284),(353,484582695882368074248633360126632775761948),(354,8191322758108935544991),(356,9445746393866841890961),(357,139100905914525),(358,139101174472756),(359,9445872502353862172860),(361,103915996954781),(362,9445872508950931742894),(364,224853684822022),(365,13134568226422474448969),(368,11437445232199360462895),(371,7674638256168252850309),(378,16710549544),(379,75264487748622920126750921),(380,4612172442924828983328),(384,105565935550622),(385,1035950524204638342),(387,762608242948684792899551109140),(389,126451958226985),(402,933473892936810283072366239785),(411,122060220588179),(412,31133160660864922755940356),(419,1720437186572705854),(420,8560329696077853892743),(422,999917328669073543),(423,1121528813870424289),(424,309521583959927514208957612092),(431,8560226109437932355718),(432,8560302678328783478967),(435,1139547610023682263),(439,15054263590886797008958),(445,37783433336941040001228877),(449,257522057164172478927826354196),(453,1153045214564819104),(459,4612208495362153340976),(460,5132046386948807724935747141689520),(462,13577312602189103489072),(464,1720437186371239983),(466,1035942826683719814),(471,76473450493253093336817872),(479,11363649242107862130708),(485,77380587570808036982833302),(486,132505782591689),(487,549710364843370507276530139281),(500,12953510008),(504,886458763938104537795170590758),(515,122105677168612308198793248),(520,85768417058849),(521,484581366593525060521805575663116125421614),(522,4605525852907653741202617226711445052175040516),(523,126455112474729),(524,1753209),(526,122060220711062),(529,1013428127551529110),(539,562985691240595485),(541,126035018123768025208995866),(542,1153045214363517088),(543,139104932995303),(544,8301967182756440096913),(545,9335137992517186986129),(548,287230501269325153310247092244),(555,1108009218089869447),(566,77380587633871626173907101),(570,9335083938325132976273),(574,1720443784515035223),(577,3505273228957730586668),(580,37783101282031965806452767),(582,29017724957496355706208286),(584,8892371093253386739845),(587,9076766473646994022567),(596,4612122903329062166566),(603,77380144799411770892746909),(608,33854018585804027250196524),(612,71939388270291888180371598),(617,107598714970261185723138084),(618,13134550210374361489413),(620,968374535333134468),(621,945894393044345653132953894950),(625,1062977070777794724),(627,134705074331846),(628,1139543212379906212),(632,108203030288100962167283753),(633,3800452653286959759407),(635,9076811512392583839894),(638,4464580473187998277652),(640,125355600846953),(653,111225344864158031679070225),(660,11363734836890000859156),(661,1153060608667254963),(665,9003051565391755419781),(682,118209782145156),(689,37783101318059662709833774),(692,33853944789819433645621292),(693,5192923328738667936540987093131412),(694,37480722248663321169739820),(697,8302025743298309906577),(702,1387144423049437213),(703,37782437136186119910039598),(709,633898146455049163783311794345),(717,1044949476249477253),(719,8855513641600037798089),(723,7932955736241568268447),(731,208915598770267),(733,9445746393866841956512),(741,2109551357672841624852033526038545),(742,37782326356633689086279712),(749,881448370989392170525762625604),(750,4612194981816908365865),(754,131954818285649),(761,13909394532861196697679),(783,4612231013362907389981),(788,11363757328498919055401),(796,8560329705974398599375),(797,9187518998432739565764),(799,250083535267882063511752671273),(800,1153045214430617760),(809,1753212),(810,14020088505352482988085),(811,9187519005579565195465),(814,15385147558008749203492),(817,1153060608667254972),(819,3383607),(820,37783101282017120587538480),(832,13208765033582005379170),(840,864795044384989340),(841,3481897),(842,25993934493262710520725508),(843,218254266122244),(845,213858904293420),(846,222652312633348),(847,3318039),(848,126035128835757662777286697),(850,126035128903311657187844116),(851,1391681012119601212),(852,279807093712908628154984661040),(853,1860016886029533206),(854,229256563433501),(855,1387144422915194909),(857,3252503),(858,11437445232199360487465),(859,3320765255823988736044),(861,3318043),(862,11363716799951167463444),(863,3547421),(864,89464237222577361335427080),(866,3318049),(868,36574286156376082949251094),(869,11437445230550093045801),(870,945861454206631246657414242398),(871,1720443784716410942),(872,9187491980684071280797),(875,3449129),(876,70125999540867744992256132),(877,3547433),(878,216057927548972),(879,7261635009754919340917610303512674),(880,217707194990636),(881,222657145061452),(882,222105241501740),(883,224854020571180),(884,224307217989731),(887,72845455256526777952116878),(888,1711436585662906428),(891,115154169283443240294711316),(892,4612122918174146961439),(894,3137847),(896,1013408883009634325),(897,9445872500153832251552),(898,15385134050509878386741),(899,9076766473647195152519),(900,762601591975086493424551100422),(901,563003284097769503),(907,3547457),(908,299616552525263421529078882321),(909,13134545706773056495657),(911,3318087),(913,3449161),(914,3514697),(915,15532708012996233412658),(916,8302034745000006516893),(917,217709812637772),(918,356563305489665432460772769821),(919,107598382910851808959569961),(921,3416405),(922,3481957),(923,3514709),(924,96718677764131257546350633),(926,126034354072493372836585513),(927,11806353092076122742801),(928,36574286156377731746758687),(930,3514721),(931,549700692219197856098387468438),(932,6247269378149671555080554283057156),(933,6247269378149671555080555692457990),(935,3416421),(936,34156176249234388490338350),(937,14130768977492395434037),(939,33249260523574189116170278),(941,36876296250373396186456102),(942,3481959),(945,8892362091551219843205),(946,7748189990480797316849609201778719),(947,158883322904620),(948,33853944789827131569438764),(949,37783101291024319976538153),(950,633901471333153050184327495877),(951,4611978781543446609949),(952,11363649245956488470569),(955,8620628266417277851149370780999721),(956,3481969),(957,4612194980714644938793),(959,15237560107816880586802),(960,2072663),(961,8892371100951109099721),(962,8560329705973257527462),(963,14094753691269427855407),(967,633901773896676373164203933905),(971,1108003719121903763),(972,36574286156377732686512160),(974,126459139006569),(975,36574286156377732552065055),(978,15790975927630359339028),(980,209465354469438),(981,111225787599526599590420497),(985,14130642861308592652320),(988,130870057143776410199203876),(990,1080943079768596521),(1005,77380144799410672321093833),(1006,810733703222796349),(1014,36574286156368385428193288),(1016,1441187618040913952),(1017,1153060608063275196),(1018,1139547610493411440),(1029,1396198901975277621),(1032,1720443782971269151),(1035,10957829906074121445417),(1043,1157562001754161216),(1051,299616552193046385068060434461),(1052,1121528813736173783),(1053,210015110283326),(1054,75264192600716090767753351),(1055,2353039321721917269672125079879748),(1056,1720443783642275871),(1057,3416445),(1058,7564052382712138514580),(1059,1720442135448969278),(1060,1121530463808970977),(1061,115463853249954483406299158),(1062,34156213151714340457848873),(1063,68009604521225754697244822),(1064,1396149973036736534),(1065,11806208975237504278545),(1066,3383679),(1067,940872212958171026043586330665),(1068,2535603292889062655211326757535792),(1069,309520072839564499570479824976),(1070,279805582186631672750512873504),(1071,4501550553319099662398),(1073,3121473),(1074,9445818456959444811977),(1075,9445746393866707402911),(1076,35063018025749120331128852),(1077,4501428928088258117663),(1078,3121461),(1079,111225640025578959729721392),(1080,77380587521267340966174880),(1081,128101158518856),(1082,4295409704),(1083,8338387735762541396008),(1084,3984960646211910934569),(1085,1040449725517078678),(1086,8053588008),(1087,210015110414430),(1089,9187491976835109216406),(1090,12147228712),(1091,210015110414398),(1092,999917328266420359),(1093,1720442134173589559),(1094,1720443783441031223),(1095,37783101291024319976538160),(1097,4501500985682430394400),(1098,309521886228302928163606331430),(1099,2629943),(1100,210014103650355),(1101,279807698323500495343442247728),(1102,9335137994716411764893),(1103,968384434159108228),(1104,563016481257619518),(1105,9445872513898734166197),(1106,218256615055366),(1107,8892344063958369771656),(1108,32946549349750620708782124),(1110,37782510945682611237027871),(1111,1720437186975481918),(1112,75264155684704446714396840),(1113,3416373),(1114,9445872508950931939516),(1115,9445872508949925167261),(1116,14020088509750529499195),(1117,131956697145449),(1118,4058707070319363227680),(1120,16912228445),(1121,123709689569425),(1123,3449209),(1124,4612231016111485132841),(1125,36574286156377732686512176),(1126,77379554472068518281216157),(1127,3383655),(1128,633901168695811224612172914893),(1129,210013231210558),(1130,14020088513050675093573),(1131,210013029646387),(1132,77380144799407922803376285),(1133,9187582054325550309526),(1134,9335137992517187403981),(1135,37783101322570960462135344),(1136,89464347903048400192700433),(1137,131407076188334),(1138,9187577559522687508681),(1140,115460976102887664130965566),(1141,15237506058024618049606),(1142,1391646373409366038),(1143,89464237222577360865640456),(1144,9445872508951536099516),(1146,309521886338902304169849552916),(1147,37783211921949166198513696),(1148,35061247115800046077214740),(1150,435603969843311442845647254387574379651132),(1151,15503777889),(1152,1711436585663037500),(1153,309520072064607569498224345126),(1154,1638497),(1156,16710549556),(1157,1396151622304153638),(1158,109964048474176),(1159,37783211921949166332772384),(1160,2531625),(1161,1835222),(1162,287221736446443472858439221268),(1164,86867928686625),(1165,9187577559522687508649),(1166,1396146124611772457),(1167,4501428926438655279142),(1168,109960826789897),(1169,111225344864159682556985361),(1170,2140061028622279024646),(1172,139100905971886),(1173,13614165527149926465572),(1174,1724947384545017916),(1175,11363716799950899028004),(1176,1139531116677685405),(1177,7748489605220487460358429744832567),(1178,11806353092076256960529),(1179,1396149973036736550),(1180,15827828887231570411540),(1181,8560226109437798129797),(1182,89464348029142593159110694),(1183,1711436585998581852),(1184,1396151622304178214),(1185,4169428086949476229161),(1187,107598124629397786098835497),(1188,1153058410315186405),(1189,11437373169107428777991),(1190,37781330218939061262123040),(1191,287221736446443471758726266900),(1192,633901471333153050184327495884),(1193,309521886338974364513270726688),(1195,114852565098911132782436397),(1196,302206466937805720125092042900195741319176),(1197,2211030262009598127979195036737580),(1198,3547447),(1199,4169428083101386858537),(1200,3547445),(1201,63145550647122476797166260155119796292),(1202,8560316192426267582662),(1203,210014103363639),(1204,1085491219885859022),(1206,36876406930837838443765801),(1207,4949482415780776796520441406890021),(1208,8302025743298779676831),(1209,732933046185468205499892965412),(1210,11437445226701668032534),(1211,9445818456959444811983),(1212,11437274089915827929119),(1213,14020088513050473963612),(1214,4169428084750654242847),(1216,9298194926832661831741),(1218,14094443002827449352254),(1219,124523971655826516107239465),(1220,1720442135448969310),(1221,37783101322570959992520752),(1222,3137895),(1223,1121523316177813670),(1224,4612231017761222754396),(1225,13171538285660035973180),(1226,1040455223410835663),(1227,1108009218089869510),(1228,224306882388046),(1229,118210789040275),(1230,68010194790013415992754316),(1231,36574286196931572561330238),(1232,131957435981998),(1233,4095641104608263618604),(1234,633898146455049152785108050053),(1235,4612194981816907989030),(1236,1080990367828746281),(1237,13577312604388663361577),(1238,287236245327382478658266857508),(1239,1612350795918647366),(1240,557140121105158536195325821085),(1241,15237519568823499931710),(1242,1153045213624926303),(1243,9445746393866908729503),(1244,9445818456958974943392),(1245,9445746390018416697501),(1246,9445746396066401747101),(1247,9076843046387410083975),(1248,37783101295548812472483888),(1249,9445872500153832145056),(1250,77380144857962415681773744),(1251,36876296250373398803701807),(1252,8560329696077853819015),(1253,343045504566678581970258927178231936630952),(1254,8560320688878599348357),(1255,9335151500565008048237),(1256,131951059410985),(1257,123709689569481),(1258,15237519568273140015145),(1260,257511175503508768520681955336),(1261,279807698323495988993156718633),(1262,9445746393866908999839),(1263,1720443782971244575),(1264,1085494517682479270),(1265,1040455223410417811),(1266,31131979875570177766735876),(1267,13208377720165559099433),(1268,1837530776884428881),(1269,34155954856761063452778527),(1270,1139547611097391305),(1271,11806425149670160670752),(1272,968373436358566035),(1273,37480722248671019093557292),(1274,544994935452770372),(1275,1720437186975457367),(1276,108202698242201285109932073),(1277,968361341193601156),(1278,1720435537103675423),(1279,210013029621791),(1281,1711436585461653596),(1282,210014908588079),(1283,1720545485649223727),(1284,1040453574143393993),(1285,2029371555881054167044),(1287,1040455223679312073),(1289,8892344075504718184593),(1290,107598678076773038438522948),(1291,9003056068993060839629),(1292,210013029621815),(1293,210013029670971),(1294,1071983720276877513),(1295,14020088513049668231213),(1296,1441220604597854240),(1298,131956831363177),(1299,122060220710935),(1300,9187519003930767466689),(1301,118207567093831),(1302,118203875909655),(1303,1720442134375030846),(1304,20771662175345689966629207120894263316),(1305,8892371093253319286929),(1306,37783433282871452972195881),(1308,1337604827618082848),(1309,1121518367436062918),(1310,968389382095954055),(1311,36574286156377731746750493),(1312,4501428928088392564768),(1313,98967321321527),(1314,8560329699926614810760),(1315,122060219670551),(1316,8892371093253386739848),(1317,563016480854868028),(1319,2941239),(1320,222657614962764),(1321,9335174030109158318237),(1323,70126220933327874010955926),(1324,981902929958609095),(1325,37781330218940160975044630),(1326,1044947826981871749),(1327,9076766473647598149791),(1329,8560221605838304977032),(1330,8560316181430479683716),(1331,609136625549358428175966994566),(1332,8560316185279173566662),(1333,495449289687171103),(1334,93699942342885263777652774),(1336,287233222680634396380099846152),(1337,999917328266616967),(1338,118211661054084),(1339,72845455265533977341075596),(1340,1044949476249239623),(1341,131957436063918),(1342,14020088513050138124341),(1343,122608969900183),(1344,563016481458937918),(1345,9445746389468392456351),(1347,76473782561672966145056988),(1348,9445872513900143747292),(1349,15680241429891131244592),(1352,107603142224867673034735684),(1353,1720437186975522910),(1354,14093821435703349223455),(1355,9187550532977523703905),(1356,9003074085041173471396),(1357,1121526065091354820),(1358,1121527164602982497),(1360,77380144848956865694474416),(1361,37783211921949166198325279),(1362,1044949476249731207),(1363,9445818456959444656288),(1365,1396151622304153622),(1366,4612194980714980483113),(1367,1010265461698397453190494371872),(1368,4612208471721982025757),(1369,8302034753246343700625),(1370,14020088509750529499165),(1371,9076883578784056991945),(1372,8302025743298712903840),(1375,11363716799950764785693),(1376,4612231011163213062175),(1377,76473450466227645402628272),(1378,2924853),(1380,1153058410180968679),(1381,1153058410180960457),(1382,1040447525889581191),(1383,37783211921949166332715040),(1385,9187518998432538239112),(1386,14130701413602044952646),(1387,1153058410181042407),(1388,2924865),(1389,140754200355045),(1390,1108007568553951367),(1391,11806353092075787255839),(1393,9187577559523157352663),(1394,9335137996365948010660),(1396,9445872500154972758173),(1397,309519164374105167747145441300),(1398,1616828004045307942),(1399,11363757332347545362452),(1401,1013428127148531847),(1403,11474383777786751598630),(1404,563016480854884414),(1406,1819489987679658030),(1407,1441187618913443888),(1408,8781695141207319584934),(1409,8302034746649542385821),(1410,1396151622304178198),(1411,765084727490368035942113443884),(1412,111225344864159681416273961),(1413,75264155698215245596508328),(1414,616563963369035775440288284806),(1415,9076622340864584368191),(1416,1108009218089869462),(1417,131407076245681),(1418,8892375602350102446216),(1419,7932955736241568268438),(1420,299616552193046381218226233373),(1421,123160269267102),(1422,108202919607636518030991401),(1423,8744801651410163278022),(1424,1040453574142902404),(1425,72241878047169870420320452),(1426,4612149924926826389552),(1427,3320765255824324354092),(1429,77380587633871626241040558),(1431,1697908740726382630),(1433,1842007985816510510),(1435,1720497661390233703),(1436,111225787599531549271654441),(1437,1693422187489140777),(1438,623995533130310267332200112324),(1440,881448370989410184922258546724),(1441,2941237),(1442,4103740051730536010594129705137440744288886792),(1443,1441187618913255455),(1444,9335137996365679403184),(1445,1616859344019447902),(1446,115465993139847419222679600),(1447,68010268423848631332905102),(1449,9187491976835109413023),(1450,11806208974137992667153),(1451,2031713),(1452,1108005919286091926),(1453,9003096605238333579460),(1454,210014103412795),(1456,11806425149670295044137),(1457,14020088509751603486811),(1459,27203708975711765798461486),(1460,1720443784716410974),(1461,11806425149670295044141),(1462,11806479219254303899693),(1463,30829748429675369062522886),(1464,933444573054567718107344601165),(1465,222105711403052),(1466,115465624150917801633693758),(1467,1108020213407473814),(1468,59487942833847847839469779504709042279),(1469,13208422760010325221414),(1471,2535452245765937192140834678652932),(1472,8782570580117619737042018246213673),(1474,9335178533710127866013),(1475,68009641365157813406564492),(1476,114852565098911131977130029),(1477,1720442135247331383),(1478,93091014645392451370721300),(1479,9187564039927511089359),(1480,8892371098751414640836),(1481,31435871794157193626296361),(1482,14020088509751603241019),(1483,11806208975237504294929),(1485,11363487112520941248532),(1486,106113677393950),(1487,111225344855152482161532969),(1488,111225344837137533896237097),(1489,8523332621290513662121),(1490,1013431426019328157),(1492,37783101291024319842279472),(1493,1724926489730007071),(1494,12080873493),(1495,77380144848953015792959657),(1496,107599010140684363212816420),(1497,105015642783903),(1498,37783101327068509889740844),(1500,99516339626118),(1501,99515802632220),(1502,77380144857960215047700649),(1503,9445746396615687774353),(1505,1720442135448633391),(1506,13577312604388730609711),(1508,74357830281905344559308966),(1509,77380144848943670346776751),(1510,626471413245747492230952173737),(1512,3023169),(1514,14056968487099469283378),(1515,115465993126336620609208367),(1516,11474370266987869544486),(1517,37782437163213764518330412),(1519,123709890871453),(1521,5111771407403501709985382984646788),(1522,1085493418036633764),(1523,1612415118019960902),(1524,1112516666678870180),(1526,4612104896077579534380),(1527,128452537793668146686074897),(1528,77380144848956864352297136),(1529,5192893615759873448193380253745328),(1530,10470006877),(1531,11806425167262682431505),(1532,14093821435703147896863),(1533,4990067043843388858156450749726888),(1535,3800484172986658922516),(1537,16711688244),(1540,1153058410315161801),(1541,8560320698774204096645),(1542,131952670613609),(1546,77380144848956864553672879),(1548,945823066051981443245023961132),(1550,67102135271650004401569934),(1552,1029999361982862476944028876841),(1553,819741997962616886),(1554,34155954856764911877791785),(1558,89464347903039054343880711),(1559,35061247115800046077345812),(1560,9187564039927510933664),(1562,1139547610426384585),(1563,9187564039926100779041),(1565,16711491638),(1567,1835095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695979,get4 s2695979 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695979 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8cc15082df0c7d 0xc6e2fa887a8623 0x486090826b0f9d 0x9ae4de84b706ed) (w 0x1f2c291831f06b5 0x26ec1bb432d8fa2 0x177c2f180cd01b6 0xf8456589e10922)) (q (w 0xe3600380090d0a 0x148c1c7c2eb0b95 0x1f2c3e887b70f82 0x3dc07a802b0292) (w 0xf741978377089a 0x5040318bdf0962 0xd4c13580c70246 0x13ec3c2859714fe))) (q (q (w 0x21242ef85e10bc6 0x1941c687c9055e 0x1f140c880070c42 0x48429a868504ea) (w 0xcb2015c26d04f2 0x113c32887a10e46 0x248425c84b5076e 0x18e3e482af028e)) (q (w 0x243c07ac2eb0f81 0x12e4227812301ef 0x29fc03183e70962 0x31c2f08785066a) (w 0x1f24157863715c6 0x14d434282750f8a 0x1f32031c0650242 0x18e031826b8362)))) (q (q (q (w 0x1edc356870f052d 0x26943e2809f0f7e 0x18c1f08491019a 0x9d413c826d0056) (w 0x2409085350d0a 0x24e44a3402b800e 0x94412487350dea 0x11940a882bb014a)) (q (w 0x182401587c680c7 0x1f6430988488057 0x1f0a015c1210056 0x1f1c01580cd84f6) (w 0x1f243ee80f68057 0x3422780bf17be 0x9d461884b10246 0xd4c1f082790d0a))) (q (q (w 0x3d44a940f7808e 0x2a843e487dd0ab2 0xdac02f80830282 0xdcc21e83330246) (w 0x3dc00680bf093e 0x1a1413a835307c2 0x18dc023827b04f2 0x1f64023859709b2)) (q (w 0x17f4309878509f6 0xac31080650bc2 0x2b5c13681210a6a 0x1f3c3e381210d0a) (w 0x113c2ac88fc8057 0x1c3c3d386f114fa 0x18dc1f088b312c2 0x74c044405f855e))))) (q (q (q (q (w 0x17142e3883d00fe 0x1edc0fd87cd07ce 0x2d5418688110246 0x1cf438787ad061e) (w 0xc7c3e2864b055e 0x1f0c03287d10a46 0xac3e082eb04f6 0x14d43e7868504ea)) (q (w 0x38203fc09f0242 0x2b8a041c61315c6 0x10a43e6408991b6 0x1f6403f8089017f) (w 0x14d43e7802b0106 0x10f4466407f8242 0x1c040a0809a8113 0x21ec5d687cd0112))) (q (q (w 0x195c02f85e30492 0x1fc3e5884907c2 0x183c04187d9055e 0x1f0c3e8809f02a2) (w 0x9d43e2802b00ca 0x48429a87cf0d0a 0x10b4015c7c704f6 0x1fac1db86f880ff)) (q (w 0xd141b9849914d2 0xe44fd408388b6 0xfd44df800c8137 0x127404d84210bea) (w 0xf3452484910cae 0x14d403286210106 0x4e43fb802b0942 0x1fe43fd83450b4a)))) (q (q (q (w 0x2922041c12100fe 0x1140ab83cd0342 0x107420d85f507e6 0x18843fd83450106) (w 0x1fc3fc81210a6a 0x2012022c02b084e 0x1160908045087e 0x19743d6407f84f6)) (q (w 0x27c0a8847d055e 0x116c3e187d10f9a 0x9d43e280650fb2 0x1614309807f008a) (w 0x14d401585e1152e 0x23fc24b40658242 0x1fe022802b0c42 0x1fc27f83451209))) (q (q (w 0xac2f085e30c42 0x2b5c03281210a6a 0xca431d40658242 0x2adc1bb85b9001a) (w 0x17d41f98a9703ea 0x19401585350c42 0x1141a2899b0242 0x16e403f80ac8107)) (q (w 0x20c51e800d0042 0x11429a83451336 0x202203fc12100ca 0x1a1c015807f084e) (w 0xac486812100ca 0x1fe09080650d0e 0x112041c9050055 0x109c3e6409b84ea)))))) (q (q (q (q (q (w 0x17d423c86cc81eb 0x31c42a887b083a 0x116c32887c10f36 0x14d431b870b055e) (w 0xd14022802b0242 0x1f64308807f0106 0x1f1409080650cf2 0xae01580f50136)) (q (w 0x29ea022c55510f5 0x7c401d83690b72 0xac12d898f161a 0x84459c403b8986) (w 0x184c33d8ac880cb 0x20e2398bbe80ff 0x26e11881510705 0x2ec207bc68715ad))) (q (q (w 0x4860a883bf158a 0x181c3a7884312c5 0x215449941578ab6 0x1bc4481879b02d2) (w 0xa043e241d38c6e 0x6ce14d81b283e3 0x4e20fac42d0271 0x1e1c05d42518852)) (q (w 0x9d620181d28177 0x212402f85e1049a 0x1f543e582af0d0a 0x182429e86210f92) (w 0xac14087c50462 0x1f3c14187cd0852 0x18dc17280ba852f 0x1e6c42a8717055e)))) (q (q (q (w 0x64427586550f4e 0x73a05dc02b0f8a 0x2ec201824d12c2 0xabc01582310c12) (w 0xa5c3e6855b0f8a 0x1f4426182748177 0x8c4304853d0c42 0x73e3e282af0056)) (q (w 0xac0e782e515d5 0xa5c05d87c5055e 0x644316887d0502 0xcc00240bb8ca6) (w 0x2ee07a80ba800b 0x2c433a86fd1609 0xb9420d842108f2 0x2c1213ac585039f))) (q (q (w 0x1bc43d3895d000a 0x184417284a90062 0x1412e4297855e 0x4ac002c23104be) (w 0xca638b895d061e 0x156c3e886151531 0x9d4056432f8ab2 0x2b60158621068a)) (q (w 0x2504058816914ad 0x17d40564275960a 0x12a454b890502d2 0xa043e2853d0056) (w 0x48c4de43538176 0x100c1bb87bf129e 0x18e40e983dd08ca 0x1a142f085e3033e))))) (q (q (q (q (w 0x18841a987cf1236 0x1844118853d04b6 0x1f14157802b05ca 0x2ec21f87d90502) (w 0x93420186f0833f 0x1ed43d689611086 0x18dc0cf85851716 0x8c421f87d9055e)) (q (w 0xac14087c50c22 0x2e2c201892c833f 0x1844157863715d6 0x14cc006435385ca) (w 0x17d41fa8acd05ee 0x1f3c4828345039e 0xd4c3ec861300fe 0x1f1429e802b0c42))) (q (q (w 0x2ec0cf87d50502 0xe9c13880ca839f 0x299456983690012 0x21ec20d81810342) (w 0x2a742fa8345015a 0x1fc3e78a97120a 0x14f4015825b0c42 0x161405d82810f8a)) (q (w 0x12f45ea40ad839e 0x100c1fe81d30de2 0x1f64157863715d6 0xb940cf87d5015a) (w 0x1844118853d0c42 0x21f401582810f8a 0x802056c62d0322 0x23bc49e804d114a)))) (q (q (q (w 0x258431481d702de 0x28c05387550db6 0x18242ad81211682 0x148c0a8831f0462) (w 0x26e44b48088809b 0x50c4de804d0faa 0x1f4418f80630f7e 0x28a456d87c50f96)) (q (w 0x1f0c3e7868904fe 0x13630480ad0056 0x252c31481d71249 0x1d544ae89610f72) (w 0x156c304872f0242 0x280a031c1510462 0x18c20286f70802 0x1f343e2851d02a2))) (q (q (w 0x18b42ad827f10fa 0x18e02683050056 0x13403180bf0271 0x1a2456d87d0809b) (w 0x14a2026c04d0f9e 0x27445d686c11222 0xc140a281431242 0x732031c7c50f96)) (q (w 0x190425d837707be 0x1a4c39b840b089e 0x26c37986f50baa 0x1f2c18f86110a52) (w 0x2842b58bac8137 0x14143e880630136 0xd9c3e28adb01ee 0x18b4070827f00fe))))))) (q (q (q (q (q (q (w 0x1f0c30983050056 0x209c3e78c35015a 0x136182804d0fb2 0x58c12b8b8717c5) (w 0x185454d84e1004a 0x2fea031c52f0986 0x272c0318241035e 0x1854015825b0c42)) (q (w 0xea031c52f0986 0x96c310818b1342 0x2b6c29784c30056 0xddc22384b28077) (w 0x2f7c193835d01fa 0x2ee45338a9b0686 0xec0d781870482 0xac12d862100c6))) (q (q (w 0x169429784c3015a 0xe742b18b448077 0x1f2c49084850a4e 0x1de4458888d1786) (w 0x1c4c3e688550dae 0x7243e0870d0e22 0x48c0a0813b0626 0x14bc261825b0c42)) (q (w 0x2b43e182110b4a 0xb9415a87bf054a 0x1f3c01d86370056 0x1efc15787c5053e) (w 0x1343e487d9056a 0x1edc5f7871280c7 0x2ee0a4832e8137 0x1f0417185cb0d52)))) (q (q (q (w 0x50409d87b70bca 0x8442d2802b0246 0x2b43e187cb0a4e 0x25cc05d8b44817f) (w 0x14bc26186211242 0x1f2c29382110b4a 0x1c4436b80ad0f86 0x7aa05dc7130ef2)) (q (w 0xcc41c4819d0096 0x5240b18161004a 0x14bc2ac832f1536 0x1f2c29382110b4a) (w 0x1c4436b80ad0f86 0x210c48087c90176 0xac57f86090e1e 0x2fc05687c30422))) (q (q (w 0xa143e487d90a5e 0x96056802b04b6 0xac01284370f7d 0x1f6405687c30422) (w 0x95401d40258f92 0x1f04327813b065e 0x1c3438780b91086 0x18dc21b8b610f7e)) (q (w 0x2c2c14287cd05ca 0x96c1088063004a 0x2b43e187c90056 0x1343e787d90c12) (w 0xd3c3ea40258a5e 0xa12012c7cf004a 0xac12d88490c2e 0xee02687cf015a))))) (q (q (q (q (w 0x1f5410886690055 0x4d2031c0ad0f86 0x1b7435b86c3090a 0x1eac1dd8bc5111a) (w 0xb9418987ad056a 0x156c28e8b9f073e 0xacc152877500ca 0xac01287d100c6)) (q (w 0xec3ea82110fb2 0x1f0c387804d0f92 0x2e942594065815a 0x195c44684790e52) (w 0xc4c03281230f96 0x1eb45cf83b705ca 0x844015870f0eea 0x1f0c3ea851d0ab6))) (q (q (w 0x18c15a87bf015a 0x1f3c01287d10076 0x18e02687c90fb2 0xb9446f858f10ad) (w 0x18c421851d0422 0x943e8803b0faa 0x1f0c3e4802b0fb2 0x98a012c04d015a)) (q (w 0x102a01dc25f1416 0x199c399870d01de 0x2b645b040638df6 0x175c158855f099e) (w 0x2c4031825f0076 0xd2c4ca841d07d6 0x844227846f06ee 0xcd419640638c1a)))) (q (q (q (w 0x17c43888a3b0e46 0xedc3c783131242 0x12d42588123027a 0x3143df800f00c6) (w 0xd9c015849515d2 0x1f54108807f0a0a 0x2b43e186131092 0x19ec56d87d1063e)) (q (w 0x104a007cc350f96 0x173c31e858f0b1a 0x215444586751432 0x196387874f0e1a) (w 0x12d425888c3028d 0x49c189806508f2 0x1963e087c90f7e 0x179433180dd172d))) (q (q (w 0x19410482d70f6e 0x1f043e487d50422 0x1efc249806280cb 0x194237847306ee) (w 0x96c14283670f86 0x1fc28280ad0056 0x183430988490faa 0x19ec56d87d1063e)) (q (w 0x3840078c350f96 0x49c51c40638f92 0x13c0a987bf033a 0x1f04032806308e6) (w 0x1fc2828367001e 0x18343e187d50422 0x1f2c56d87d1063e 0xa1442487c9186a)))))) (q (q (q (q (q (w 0x2b412d86130cf6 0x94172802b01c2 0x13401587c90f9e 0x961188b80801f) (w 0xdda026c33f06b5 0xae45bf406388de 0x1fe213800e80cb 0x19205cc42d001d)) (q (w 0x2b22032c0a3014e 0x14ec3e486130cfa 0x2b2205dc0b90f96 0xac12d88b10bc2) (w 0x156c51840bf8a76 0x1f443e2851d02a2 0xac12d8b0b04fe 0x4e43e580ad0f86))) (q (q (w 0x18243e486370172 0x3c05d87d908b6 0x37600784a11226 0x8c44c380650d55) (w 0x10843e2877b0162 0xd1413f87d10bea 0x1fc3e68b0b1162 0x1f0c12d862101ba)) (q (w 0x2e409c87cb015a 0x1f643e486370056 0x1fc3e640658176 0x2ee4df89c880ff) (w 0x37603282e50055 0x2fa077c905001d 0x3c25080ad0d1e 0x1fc3258065060a)))) (q (q (q (w 0xc6c45840bf81de 0x2c6a07bc02b04b6 0x17d4006841b0182 0x3dc1a4802114d2) (w 0x1f2c1f288b1068a 0x188449a87b70172 0x3c01584a104b6 0x1f0c26380dd00ca)) (q (w 0x2b403f80bf0a6a 0x1f2c291819a8173 0x2c405e80f7005a 0x97413186b30472) (w 0x15940fe816b0e56 0x28bc3268b890982 0x18dc420883b0ce2 0x3742d2802b09d6))) (q (q (w 0x215433380ad0f86 0x22e438886d70e1a 0x194303870f1086 0x1fc20680bf08b6) (w 0x241205cc0b9001e 0x2b412d87d11616 0x1fe03f800f0056 0xef40a640b98172)) (q (w 0x17242e785b109a2 0x234c4458a190ea2 0x163442a874f0ef2 0x1c3438787130b1e) (w 0xb941088313117a 0x2e605c87d8817f 0x9140568a4300c9 0x2ee407e40dd8056))))) (q (q (q (q (w 0x297c38381170356 0x48c208891905ae 0x17d420d8479017e 0x22c41a280f70a3a) (w 0x1f143e180e10faa 0x3bc05c843f01ba 0x2b4007806500fe 0x3e015825b0c42)) (q (w 0x127a015c9d30041 0x272032c4b11376 0x26f40ea407f8282 0x2e2a04ec14100fe) (w 0x16342b140ad8f5a 0x2fe150894e8173 0x49206ec13f10cd 0x18b443e40ef8576))) (q (q (w 0x1f4a07ec19101ef 0x4860f88117802e 0x1f543ec800f01fa 0x188c07040fd9876) (w 0x1f2c2a981258c66 0x3f607e86130cf6 0x2a2458a85750665 0x12bc0038057150e)) (q (w 0x2f341d5803d06ae 0x78431985e70bd2 0x1a142a7800f0c26 0x7ec17c87c8829b) (w 0x1f642ac84dd0352 0x2c5414087c5029a 0x15c45380490a9e 0x12607e85a50272)))) (q (q (q (w 0xccc02481a30b8d 0x1a1431985e907c2 0x153c02b8b15000e 0x7b4471400781fa) (w 0xc9c1c8876d0b8e 0x15c58a88a7000e 0xf84342854f001e 0x19ba003c0fd029a)) (q (w 0x1f1423c86370ea6 0x3f40a687d90502 0x2a842c285590f92 0xc0c45381a7177a) (w 0x169409c800f000e 0x3f42a7868515c6 0x229c0d389c4800f 0xdc41d583b114d2))) (q (q (w 0x162c1bb404987c2 0x1c09184bb087a 0x153c342804907c2 0x296401e400781fa) (w 0x12ec21e858b12ca 0x160c550403d87c2 0x254447181ed035e 0x308a0b0c3e114d2)) (q (w 0x18dc4a9818185ca 0x1f64305827b055e 0x48c14087c5029a 0x1a140038615007a) (w 0x1f2400780fd0a9e 0x15641c88b23092a 0x58447181ed1542 0x4e40a680070c2a)))))))) (q (q (q (q (q (q (q (w 0x153c00786850b4a 0x2c5201ec0fd07c2 0xf842e2876d034e 0x7b401e8bf2830f) (w 0x1c30a81870b46 0x1a142a7800f0092 0x1f2c07e814d07c2 0x184c33d8124800f)) (q (w 0x30ec0078120807b 0x1f2c2a9803d0fb2 0x1260c8862d10fa 0xf43ec8609159d) (w 0x12c43e282e5089e 0xf8414081231876 0x1f243ea86851862 0x154c14180070092))) (q (q (w 0xb9452d40078f96 0x184c33d8632807b 0xc9c0d28be48093 0x5544d640fd87b2) (w 0x2502090c20d0abe 0x126c1e7412597b2 0x188c4cb414d94b2 0x1fe238807e830f)) (q (w 0x62e3da876116e9 0x6763118b770c65 0x1120cfc30501ed 0x14dc58040458922) (w 0x68e44287c48343 0x1820d2ca0f0055 0x212a030c08b05ce 0x1e543c4895d10aa)))) (q (q (q (w 0x124c5c741a785ca 0x6be1ee88dc8357 0x1f120e4c60b0d49 0x57c3e241cd847e) (w 0x73e12c87c482bf 0x1f12055c0ab0f89 0x185c3e240a98152 0x75630d87c483a7)) (q (w 0x1f120ebc61d0f89 0x9cc3e241eb84fa 0x80611d87c483db 0x1f1211dc23d0f89) (w 0x56c3e2423d858e 0x58e0b187c482b7 0xa1211fc2450511 0x9140b24241848a))) (q (q (w 0x95616b87c482cb 0x1f1212bc2d30f89 0x27c43e242599252 0x9ee52987c484e7) (w 0x1f1213ec8a30f89 0x4043e2427f913a 0xa0612286908203 0x2eb2142cb850f89)) (q (w 0x2eec3e24289848a 0x3ae07587c4858f 0x1f12169cc0b0f89 0x91438042d585aa) (w 0x9e01387c4848b 0x6ca16bc231157d 0x156c2f985b717ae 0x21543c588430c6e))))) (q (q (q (q (w 0x6ce3c887790f12 0x7ce245848503e5 0x1de43c488551699 0xf1412942e78f22) (w 0x28145b342f7842a 0x17cc2d58b630516 0x1de43c5884302f6 0x215443f88a10f22)) (q (w 0x17fc3178b710f12 0x181458c428b8c6e 0xc0e43c87c685f3 0x2fb435b832102ad) (w 0x55e2ad88430b6e 0x8ee11d823d039d 0x1a720c4c2a50311 0x17320b7c16f185a))) (q (q (w 0x210c07c423d82e2 0x253207cc60b1166 0xb9411889530996 0xc6e15786370c0e) (w 0x32c5888a590841 0x7243c542bd857a 0x18dc3b2431f8c5e 0x2eba197c237065b)) (q (w 0x13da198c68b0452 0xcac00f8be517d2 0x11bc52c43338ec6 0x1a2c4ee433f88d2) (w 0x175c4fc434387c2 0x25741a4c8cf04ba 0x8a1a7c7950f12 0x8e4ca842307ea)))) (q (q (q (w 0xaf21a9c1d311c9 0xaf62f685f9039a 0x16ec381805306ed 0xd6e2cf8a1c80a7) (w 0xd7619a84ed14d9 0xd3a077c60901dd 0x150c26f434f82e2 0x250a1c1c3270ae2)) (q (w 0xf341b5438985ca 0x2bb45bd438d8a86 0xe7e172875b0ba6 0x1bfc3ad875d16f5) (w 0xb944a08587074f 0x5c4172875a8757 0xa5c353824c875b 0xa5e22d8231055e))) (q (q (w 0xe9e0b883a70d95 0x53c2eb84f10e91 0xec6124824d0296 0x962023c04701c9) (w 0x16c2072c659182a 0x5b415b43b393e6 0x1e9c27a896102e6 0x18dc0e486510eb2)) (q (w 0xade15d860b0b0e 0xa6a1e2c7b317f1 0x18dc4b08b070f4e 0xdc08743cf8c16) (w 0x16ac0e0830c806f 0x1894604410f841a 0xc3617483a08383 0x188c0c3845706a9)))))) (q (q (q (q (q (w 0x12c4468811286ab 0x2de21d0c5f10836 0xdd41aa43d98c56 0xab447c4355801e) (w 0x58e0b181ce86eb 0xf7e49b803310a1 0xfae2a386230091 0x2e545e285f302ad)) (q (w 0x18342ad863712ae 0x1e443bc878b1086 0x173c548866487ef 0x95433143f98c6a) (w 0x11c403243fd8cfe 0x1abc43680ee80cb 0x1cdc20585d90ba2 0x11a403144058f4a))) (q (q (w 0x104e23788b480c7 0x108608885bb10e1 0x1c46380e30fad 0x309433a87c30f5e) (w 0x1b22003c58709d6 0x21340cf40e3944a 0x107405880e30fae 0x1c23c84b1067e)) (q (w 0xd643ea858709d6 0x274c4ee87c105e6 0x38430886830222 0x97c19f8a26800f) (w 0x19c423c85d30962 0x1e244ae8855115e 0x28942c3862f0f2a 0x1c60187d70c06)))) (q (q (q (w 0x274c4ee87c105e6 0x1a0c07081110faa 0xe6458f400789d6 0x4442a883310452) (w 0x38e10e83e10d06 0x44452c833f1169 0x17c4257841a8453 0xcc632f86630bce)) (q (w 0x240498167039d 0x108c264803f0196 0x2c7c1bb82bd0b66 0x8a419885770aea) (w 0x1f0c5c982cd03aa 0x1f5c3e8879d01c6 0x1c4f683e1043a 0x4fc088825b09d6))) (q (q (w 0x3842108b9d05e6 0x78a003c4a10d06 0x2e442ba8aa10632 0xb5a004c6830a6e) (w 0xa7c16680b111da 0xfe30186630796 0x21540b4898504f9 0x1fb43c48b2f02a2)) (q (w 0x1f0c02589d10c5e 0x22ec3e88ba306ca 0x2401f857b0722 0xf5c23784b108f2) (w 0x8c3eb83770c06 0x1c3e9800f068a 0x1efc5ce813f05e6 0x4442108143028a))))) (q (q (q (q (w 0x1a0c250825b01c2 0x13d2004c0df000f 0x233c1308023948e 0x161c0cd86d30cce) (w 0x124c41c87d513a2 0x141400787d302e2 0x248430986230c66 0xfe00386830592)) (q (w 0x248401f8a710fa1 0x3c3e982c910fa 0x1f2c07087d70c22 0x8c40038683060a) (w 0x12e1bb803f8012 0x11bc2ba81f90975 0x1f5c1b389690096 0x2401f868301c2))) (q (q (w 0xc5c16785568013 0x184c31182830c66 0x12e2378683001e 0x1a0c1b380dd06ed) (w 0x1bec45982d68127 0xa7c16886cb0f7e 0x1f0402589c305e6 0x18443e9887d06ee)) (q (w 0x1f5c00783670126 0xfc0038683060a 0x38400380df0012 0x2460181848013) (w 0x3a45a74007800e 0x22c030800b0072 0xe60b786e48013 0x26ba01fc58705ed)))) (q (q (q (w 0x9c45d404b9696 0xbfc58b4061944a 0x73a045c0c90306 0x65c0208149058e) (w 0x4ec24a8169023e 0xbac3e080c70b4e 0x24e3df820105ba 0x173c16180270fa1)) (q (w 0x286c45786730fa6 0x32e2d28061061a 0xb1c05580c91641 0x3263df802701d6) (w 0x1f4c4d589cf108d 0x48c06584790192 0x844049831316c2 0x75432587c90322))) (q (q (w 0x11cc12a85a500c2 0x215426d40618f7e 0x892049c587119e 0x1f0a064c3e900ce) (w 0x10bc1f440cb9676 0x231c13b80ca81bb 0x28743e940cb8f5e 0x19c2071c5850b0e)) (q (w 0x18dc3ea80e30196 0x32e13c87d70fb2 0x106406585a50185 0x37c1ac82790fae) (w 0xb7406480dd0f9e 0x10c406140cb87d2 0x6ca071c5a501bb 0x21d459d899108c6))))))) (q (q (q (q (q (q (w 0x1824182825b03ce 0x38c3ea88bb0ab6 0x38e3e882790fae 0x3a631b87a912f5) (w 0x116c07481f516ad 0x1f4407187cf0902 0x1f0406487d90196 0x112064c2dd05f6)) (q (w 0x21dc3e585f507c2 0x13ac12d85210a3e 0x14dc06740458f9a 0x11e42c281850197) (w 0x1160228af91142 0x10bc3e7842b0f9a 0xb74067c7d50c5a 0x37c4d8841c81c7))) (q (q (w 0x10d43e780c70276 0xcb44d18a510f82 0xa9442a86e50f7e 0x164c2b28567056a) (w 0x292c3e684790f12 0x2be408588a11322 0x38c3e9879d0856 0x3243e485ff05ba)) (q (w 0x284c3db40e3898e 0x2fb451081230252 0x164c38b81bd091a 0x11e43ca878b0b22) (w 0x12fc57c810b1142 0x17fc16e87d30f3a 0x113c26387d50f92 0x1f3c215845308c6)))) (q (q (q (w 0x10ac3e6804508b6 0xb74071845b0f9e 0x1163ea80c90c5a 0x10ac3e787830f99) (w 0x1b62071c0df085e 0x105c1f089cd01fa 0x10c431787cb0a0a 0x3a621587cd0bfe)) (q (w 0x1f0c3e08b970f6d 0x1d8c4e680c700b2 0xcdc539800d0666 0x37c2a1836107c2) (w 0x1c5c42a867308f2 0x1f3407487950f12 0x1f4407186370856 0x11411280e38faa))) (q (q (w 0x11606487c905ba 0x3a63e8851f0f95 0x22ec51280d51819 0x9c1fb87d081ab) (w 0x18bc2c381db0fa6 0x1142d280d51142 0x3243e485ff05ba 0x3260f687c2808b)) (q (w 0x276206acab301bd 0x2794048405180a2 0x8cc11a814f0762 0x145c12682490bae) (w 0x3ae28582da8123 0x1f543db89d11245 0xc1412d824081fb 0xcf4025413f8322))))) (q (q (q (q (w 0x51605284048097 0x170c282858510bd 0x11e456041678b8e 0x56e0ad87c282df) (w 0x1dca0c1ca4f13f1 0x263458e41b38126 0x6f62c3851316d2 0xba077c63701dd)) (q (w 0x205c3a680a7119e 0x762017c71b17fe 0x16640d041d9919e 0xb7c10386e68343) (w 0x1fc4599830f062a 0x78e1d184c083b7 0x174c46b81f99716 0x8a61bf856c843b))) (q (q (w 0x9862b0845f10b5 0x1f0203bc07703fd 0x9de3df81ff824e 0x1f3a13ec9190f9d) (w 0x4c43e742838822 0x2c5c03b811e8263 0x2c0434077818e 0x2408d81c7052a)) (q (w 0xf4c24a80790846 0x2e2b980de8013 0x1064063844100c6 0x1edc14181c30fae) (w 0xdda043c7bf025a 0x2c23784690012 0x48c0438bb305fa 0x4b43db80c703da)))) (q (q (q (w 0x1f5c14184190f7e 0x9c28040098386 0x119403b8a4b0017 0x243ec8045056a) (w 0x1efc24a812d0f6e 0x80414187d70832 0x260e181ed0246 0x178c238884f0589)) (q (w 0x57c03781cf0206 0xb1c00682570e8e 0x125408f804103de 0x80458b827301da) (w 0x1141128077818e 0x70c3eb84190246 0x8943eb40878012 0xff20e3c1c30237))) (q (q (w 0x18214ac4730aee 0x1b6c3a788550ef2 0x1e2c3c487910e2e 0x30343ea862f0f2a) (w 0x71c03b8bb3052a 0x106404387d90c06 0x70c09183050fae 0x2407681ed0f86)) (q (w 0x7b400584168013 0x1f62005c1c30fae 0xbac2d2827f01c6 0x9dc0e187d70f82) (w 0x1de263800904fa 0x1b3c030c0610fb1 0x9c3e980770faa 0xbac0ff81ed0f86)))))) (q (q (q (q (q (w 0x1e5436d87170f82 0x1e2442a878b0e9e 0x180c31787910ef2 0x2c13e83050832) (w 0x1de0e180090fae 0x7b43e183f700c1 0x1e5436d871703fe 0x1e2442a878b0e9e)) (q (w 0x180c31787910ef2 0x2c13e83050832 0x1f440e180090fae 0x124c1bb406180ee) (w 0x19fc45b8087891e 0x1f4a071c2550886 0x22e40678565065a 0x180c5c482eb127e))) (q (q (w 0x113c06a40cf8c6e 0x1f6457c8479019e 0x1f4403087d501c6 0x1e24421885500ee) (w 0x1edc301862f0f16 0x10643e082eb0252 0x243eb827704fa 0xcf2004c00b0386)) (q (w 0x150c1d7400b8772 0x9b4281406187c2 0x124c2cb834b084a 0x19fc20940778c56) (w 0x3562ac8166819f 0x1f620e3c5510f85 0x126c1a641ed8c26 0x4c609887b683ff)))) (q (q (q (w 0xff203ac13700e9 0x181c5c4426d88e6 0xa5630882d684ff 0x271a161c32b0719) (w 0x9e43e342c58b26 0x48630781208593 0x2e2166c12705f1 0xabc07c40b98b1e)) (q (w 0x46286801081f3 0xfe2072c65b01c9 0x6ec4ad42cf8b92 0xb5e2f383a08377) (w 0x1f0a0a2c2bb0289 0x8843e142db8a9e 0x88e11187c28443 0x1f0a17bc5490f85))) (q (q (w 0x15143e142f98aa6 0xbf62a587c285f7 0x1f0a17fc5390f85 0x7ac3e1430d8a7e) (w 0x8ae11587c283d7 0x1f0a10dc21b0f85 0x1743e142198432 0x15e02b87c280bb)) (q (w 0x1f0a0bec17d0f85 0x16c3e1415d82ba 0x7c60f887c280b7 0x6320d4c1a90f85) (w 0x6440b2418d8322 0x8b60c8822c82cb 0x155a143c191050d 0x64411f43158322))))) (q (q (q (q (w 0x6460c88240847f 0xada02fc60b00bd 0x77c10e42418a26 0x9fc12f8263046e) (w 0x77e31b82e51716 0x201a10ec3e11489 0x4e440a880913da 0xb4423642378faa)) (q (w 0x3c3e942b78c86 0x88c10d81b4862f 0x1b1c00181588447 0xaac34f869b017a) (w 0x9341278afd0542 0x974002825f02ee 0x18444b0895d0462 0x524452824e8007))) (q (q (w 0x5a40bb81a90dc2 0x25e40fd820d0542 0x258456f830f05c2 0x4ac308871712ba) (w 0x2bba05ec2e30462 0x2a9c1d24159855e 0x2c401e81230972 0x11e456e819d09ce)) (q (w 0x178c0e981ed111a 0x188c00782db15c6 0xd541bb403d8d0a 0x1a141c589b9154e) (w 0x2e3400d86e0833b 0x1a0420e401b9736 0x19c405884790b9e 0x25741798851133e)))) (q (q (q (w 0x1e2442a88cf0f2a 0x7b62c386050c5e 0x1f1a106c2ab16d5 0x2ec1af42e180ce) (w 0x14c4261859f0752 0x2ee1a28627143a 0xc7a18cc2e31229 0xab405284650c0a)) (q (w 0x1074021811e863f 0xc9c2a182988087 0x22bc51589b28533 0x11e4597432790aa) (w 0x77a196c171064a 0x1e244ae884310aa 0x98a0efc7950f16 0x7c40b887770dfe))) (q (q (w 0xcc617281d30a8e 0xcce0b481490351 0xcd41df8b43135d 0xcf61b5836505f2) (w 0x1bba1a5c3270e19 0xf3a08ccbb30232 0xeec4f9434d8b0e 0xd9615386bc86bf)) (q (w 0xad415287670269 0xba42c98886826b 0x144c0b883aa8717 0x159c0aa84d0871b) (w 0xae42b389930c16 0x7643c441558c16 0x5f45e441d98f2a 0x71c5f842ff85fe))))))))) (q (q (q (q (q (q (q (q (w 0x25740b883f08723 0xe663c488cf0f2a 0x168a1d0c49312ed 0x71c1c885bf0436) (w 0x71411685c28723 0xd741cc41c58b46 0x1e544ae82f3069e 0x3944788ae4845b)) (q (w 0x592072c2fb02b6 0x32a014c1cb0052 0x170a0b2c4930b2e 0xa520e5c3dd0af2) (w 0x26e41bb42958576 0xb8617087d886bb 0x25c21ccc2151245 0xc842ed43a993a6))) (q (q (w 0xda423589b08763 0xf8c02e8ab30282 0x1ac110808c8773 0x3ac3e5406b826e) (w 0x180c15788ca811b 0x1cf420482488443 0xeee15781510d42 0x6a60ad82fb0351)) (q (w 0x19d21e7c0c70f81 0x138a183c66f060e 0xf0c5d0415d82ba 0x1bbc24d8c1c8787) (w 0x4dc06383d500f2 0x12940ed899880f3 0x27f435b43d388fe 0xf7c11743d59346)))) (q (q (q (w 0x247430282e5004a 0x3343eb402592ba 0x2fe11980be845f 0xe665fb8bd10731) (w 0x2dbc25f82cf0e4d 0x25042d480330ada 0x1d3c3bc82051556 0x1ebc3d8825312ba)) (q (w 0xd1c2c687b50f5a 0x2fc203829f0dc6 0x129c251886911f2 0x113c201840107f6) (w 0x116422886110c96 0xce17282310c26 0xc244b083290499 0x161c45782530f6a))) (q (q (w 0xcc25584a50fa6 0x3c3e3823105ca 0x8bc3eb8611081a 0x225c00240338faa) (w 0xc61728031061e 0x93a05fc2db03c1 0x25744b089410666 0x2fc3eb420583f6)) (q (w 0xc447c40338066 0x100c10240318c22 0xd1c2c687b5117a 0x184457e86b714a2) (w 0xb94118845908a2 0x782102c2a10556 0x14443e942538a0a 0x94c13387cb001e))))) (q (q (q (q (w 0x1eda167c0330fae 0x81410a830980ba 0x141425184f3117a 0x161c01882e50462) (w 0x1f1c00787d3081a 0x94c16780cd0faa 0x1ed2102c0330fae 0x141c27988af0006)) (q (w 0x1f1c11882e50fa6 0x4ac25287d5019a 0x1f5c0078253040a 0xdda001c40d0066) (w 0x1f2a019ca5914c6 0x2302102c7d30a22 0x2e6c1d940038006 0x1c3c38988b30ef2))) (q (q (w 0x162458442538422 0x144c38982530ef2 0xb3e18b87d684a7 0x24c423a814d06ed) (w 0x215444c83be829b 0x2c243be877312c2 0x1b943738a5113d2 0xc44090875702da)) (q (w 0xc3e10885870a26 0x21541e98a930dbd 0x1dcc12982dd119e 0x1edc07e83c70732) (w 0x1f1c06387cb029a 0x161c28987d10f82 0x1164187821112fa 0xe3421687d908a2)))) (q (q (q (w 0x11743df87d50806 0xe167845b0006 0x2412129c54103c1 0x1f5c00187d913da) (w 0x1f6c1aa400388b6 0x5441c743298d0a 0x1f2c3e887c10f6e 0x1fc14f84bb0246)) (q (w 0x141445b83dd1376 0xd9c02480bf06ee 0x27b43e788390356 0xc9a199c6230cf2) (w 0xd1e17286671016 0xfa1c7c0030f9d 0x1edc43987c105d6 0xfe31180490a0a))) (q (q (w 0x1df4330871704dd 0x48c1db8b0905ae 0x22f2137c4b50962 0x48c2958555161e) (w 0x274c381855900e2 0x1d5c18a89ad02d2 0xfc1bb84c702a2 0x161c13784790926)) (q (w 0xd9c3098611001e 0x74431180490a0a 0x64433d809d0f7a 0x1dca038c7d5060a) (w 0x1f1c3e5851b068e 0x14142c387d10f6e 0xbe43ea86230092 0x27403880cd05ee)))))) (q (q (q (q (q (w 0xccc1c7867b0092 0x3c001844f0fa6 0x4642d340718c46 0x63400683370486) (w 0x1b452e807514ee 0xf9403c813706ee 0x188c00780c716b2 0x21ac3e040798a9a)) (q (w 0x48c23c82af0c6e 0xf7425889bb0976 0x6ac342832906ee 0x18c450b4119889e) (w 0x2c4420e85f50226 0x12d431180c71106 0x64430a84950966 0x233c1ec4243860a))) (q (q (w 0x2c2416e87fd0ee6 0x8442c3876b1752 0xb5e41588290a26 0xb5a199caad0fa9) (w 0xedc157800f0486 0x4ec19984950966 0x1f04175876a8487 0x90c15782d78faa)) (q (w 0x113c08c800f0fa6 0x4661c780710fb2 0xabc31b81811481 0x26ec25d84790246) (w 0xddc06683dd0962 0x6060d586850652 0x1f54121c0170f8d 0x3c3e980cd0302)))) (q (q (q (w 0xcce00b82f48303 0x258438283ff02b1 0x6020acc7b50f5a 0x1c43ec838f0232) (w 0x89c0e54071889e 0x71432281b50b46 0xf740678a870502 0x3c0d583770aea)) (q (w 0x4661b3867b0c26 0xe94023808b1655 0x10744e985f10bf2 0x125406384b1083e) (w 0x19ec3098623001e 0x4643ea404786ce 0x2172045c44f060a 0xab4175826f08f2))) (q (q (w 0x1f4c3df87c10b0e 0x19ec309800f0116 0x188c024850506ce 0xc140c8804704ee) (w 0x2fd43e787d9089e 0xd1c376857c808f 0x1f4c3ea87bf0f8e 0x12405f80cd0a0a)) (q (w 0x1f3c311800f0fb2 0x56401e408b808e 0x1f9406684bf0fbe 0x18dc00787e71072) (w 0x3343ef411988ca 0x1f9c08c87e9002e 0x1f3c023808b08ca 0xe038800f0006))))) (q (q (q (q (w 0x1f5a023c3e112e1 0xcac0ae40038006 0x4441d0837680e3 0x1f4a045c67f035e) (w 0x1f4400782c9005e 0x8dc05f87c9005f 0x169420680030c96 0x1f3a05fc1e10a82)) (q (w 0x2fc08cc7d908b6 0x21610c8084817f 0x82c0a5892b1355 0x144c0b883a7164e) (w 0x1f1c1cd819f0b0e 0x1f4c2bd827906ee 0x156430982b7001e 0x56633e82d10cc6))) (q (q (w 0x3c3e982790605 0x5640cf815d8fa2 0x1efc16886630ab2 0x1f54228845908ba) (w 0x2fc3e4867d089e 0x188c60440bf8006 0x46405f87ce82b3 0x163c5da40bf8fae)) (q (w 0x606001887c8233 0x71603380070f8d 0x7140e5cbf50fb1 0x27444e041e1817e) (w 0x274c4d487d30faa 0x12ec4de8479076e 0x7840a186d1013a 0x3c34481c50fb2)))) (q (q (q (w 0x2fc0c0844f0fae 0x156425e889a813b 0xcd400f84e309ca 0x7e195802106d6) (w 0x12f43b9833511d5 0x274c59e85af030e 0x151c195801f076e 0x2743e4401f8c2a)) (q (w 0x1c164409d8006 0xf7425d81430396 0x113c0d5832906ee 0x2fc3eb809d0d0a) (w 0x27aa001c0030f92 0xae4370409d8902 0x108c27b40bf854e 0x2d2452c8ac28303))) (q (q (w 0x25920c3c67f0222 0xd140d241c5867e 0x72e5a183be834b 0xf120f0c231077d) (w 0x2942105c12b0902 0x84c1e3898b04c2 0x1a5a109c5130b0e 0xf52059c0b70166)) (q (w 0x21543a288d300e6 0x29ac38687150b22 0x1204095820f172e 0x3ec0da407385d6) (w 0x1ce2042c0850596 0xabc17586f110c6 0x62c395836e816f 0x257445282d90f6a))))))) (q (q (q (q (q (q (w 0xb941d5800502ee 0x4ae17b894881f7 0x1efc3db84730411 0x1bb43b9857d0a36) (w 0x8bc3e887c7068e 0x12433d858705ee 0x1f3c3e4820506aa 0x188c0cf800f0fa6)) (q (w 0x62e3ea87d7120a 0x1f4c066824310f9 0x1f5c0c587d9001e 0x2420c5c7cb0faa) (w 0x1d643d3814b12c2 0x18dc0e4865111ea 0x2a2c37f40918c16 0x230c05889d112ea))) (q (q (w 0x12544db8043076e 0xb7417987c1173a 0x1a2413c87c7074e 0x161c3e783551352) (w 0x52e00787d30faa 0xbac10482771179 0x124c01f87c100c6 0x1f4c2c38479092a)) (q (w 0xfe3eb867b001e 0x48c09e809b13dd 0x31c20e81130972 0x253c2e988928137) (w 0x26c3e0827705d6 0x11bc14487bf055a 0x131c01f826f08e6 0x184c024867b062a)))) (q (q (q (w 0x1f3c1aa89a90c46 0x1f1c10886110b0e 0x24140a587c9071a 0x1f5c00787d30316) (w 0xb74021403f8faa 0x223c1e78245092a 0xabc05b809105ae 0x8443e3803f0fb2)) (q (w 0x18440a587c9071a 0xc3e987d50f9e 0x1f5c007818b120a 0xd2c189403f8f96) (w 0x3bc43682948087 0x1efc20883748123 0x11d4019409b8512 0x22a42d640b780ba))) (q (q (w 0x1de40ca80050816 0x11fc33388550e66 0x1c3c38985d10c7a 0xa8444988bd0e1a) (w 0x8541e38bf70556 0x2dc09887b70062 0x414308809b1262 0x161c1188003081a)) (q (w 0x1f5c01f82f905ca 0xf1c18480bc800b 0x1f0454a820b0f6a 0x25407f403185f2) (w 0xcf40358085053e 0x1d41ed806d0e12 0x174019813701f6 0x1bb43a687b70762))))) (q (q (q (q (w 0xd1c1cc817702ea 0x141c25f81251262 0x1430887d10136 0x161c1728031020a) (w 0x1f5c17c8003081a 0x3dc1678231007e 0x1f62002c7cf0fae 0x1400787d3002e)) (q (w 0x1f5c17a87d701ee 0x1f6408b82f4800b 0x3c07b80050092 0xfc3eb82f90c46) (w 0x72c05740058faa 0x18cc33e8190802f 0x8c400b40318c26 0x5c05282c0802f))) (q (q (w 0x57430780110abe 0x302443982ed05e2 0x161c33e8031074e 0x1f4c3e487d90a26) (w 0x1f543eb8623001e 0x1412d803f06b2 0x29444f482608023 0xd4005401788f6)) (q (w 0x2bdc3a18975095a 0x4cc00b89d5037a 0x1b1438f82130122 0x79417686e50dce) (w 0x161c31b83a7146a 0x1f4c0b88513013a 0x1f5c0078003081a 0x8c401f83590faa)))) (q (q (q (w 0x2e008860b000a 0x188c60486890321 0x1f4c3e780190fa2 0x1f5c00780110016) (w 0x96c01f87d5000a 0x4616487c88017 0x7c14783e31275 0x5e2a385130656)) (q (w 0x2e3eb800b0021 0x233c42a8b3707b1 0xef42b640118b0e 0x1dcc0db8b090b56) (w 0xba4008870d0dda 0x84444982dd05be 0x2aba00fc5870a26 0x1d7c38b874503b6))) (q (q (w 0xc633686df0ec2 0xce141814d0261 0x161c2e7863d0061 0x844289804305ba) (w 0xa240a680fc8063 0xc4008801f0ee6 0xf3c019804305ba 0x144c2c3897d0f82)) (q (w 0x3024347864b062e 0x1f1c2508623098e 0x7e108813f060a 0xc3c1b6863d0095) (w 0x1b9438e88a514a2 0x5b40b986dd0dc2 0x26b409087570aba 0x1f440a8860f0622)))))) (q (q (q (q (q (w 0x84400f83170b0e 0xc3ea840d06b2 0x2c3eb803f000a 0x220c5798a74803f) (w 0x1f642aa82af05ae 0x161c18283eb002e 0x10ca00bc00f0fa6 0x1d5c0b686dd0e76)) (q (w 0x5c3e883110242 0x1f4c3e787c70b0e 0x4fc1ac800f0422 0x1f5c01f80050016) (w 0x163ea801f081a 0x24143e78839005d 0x142d287d70272 0x1f3a005c7c910fa))) (q (q (w 0xf200bc839120a 0x3343cd87c710aa 0x1243ec82af0de2 0x1f4430789050f9e) (w 0x7e00b862305b6 0xbe1448b8d0f7d 0xbc03f814106b9 0x24143e783550d0a)) (q (w 0x1b6c4b088e10f6e 0x145c0a8871b0eaa 0x7c3e987cb0fa2 0x1f5c0078003002e) (w 0xe42005c00b000a 0x178c0b08395022a 0x20e434284950962 0x188c00783e111ca)))) (q (q (q (w 0x6a00bc54d13da 0x514079814f070a 0x10443df824906ca 0x1cfc3db80790512) (w 0x1f0414b87c7019a 0x258438b840d0e16 0x21541c587a70d7e 0xabc30586510f36)) (q (w 0x1f4c4f687d90c6e 0xd6409c87c9001e 0x2d4c0c8401b8b4a 0x16941ac8139002e) (w 0x20ea00bc8e50bc6 0x1f041758aa3186e 0x215400d87cf002e 0x182c15786510f36))) (q (q (w 0xc3e487d90c6e 0x2c1ac813913da 0xe3eb80050b4a 0xe1c1c0837d107d) (w 0x3e42018654800b 0x11940a2400b9086 0x29c20a40178c16 0x2584577892f0146)) (q (w 0x19443d3879b12ba 0x6e31b860b0ef6 0x109c00fc0030f99 0xc32940318f9e) (w 0xf62438562806b 0x2da44fb89670c9e 0x1bb44b088550f4e 0x8c430581e5049a))))) (q (q (q (q (w 0x9aa01fc6370b0e 0x2443e340498006 0x12e01a87d7013e 0x90c00780910ffd) (w 0x1ae02580350fae 0x200423286a70af9 0xd415d860b00d6 0xc1a035c22f0096)) (q (w 0x161c1a68241081e 0x1dbc3d682bb0c16 0xc5c05284650d5a 0x12c01a8211003e) (w 0x1efc3ea87d700d6 0x16c02b800c8097 0x22406d89d280b7 0x302454185e70bd6))) (q (q (w 0x6407887d10f82 0x50c34487c702e2 0x2bda035c3170a26 0xc744ba840b17b6) (w 0x12f40a7896f016a 0x22cc3998705049e 0xfc15c80bf1842 0x5c411883ed0c16)) (q (w 0xe9c176863703ca 0x6f201fc5130b0e 0x22942b0833b0906 0x28d442180bf0c9a) (w 0xfc2018c210036 0x161c0f283a705da 0x1f4430a85470c6e 0x1ac3fb82310032)))) (q (q (q (w 0x27c18b85130c16 0x1f5c43e8049003e 0x6601880350096 0x643eb8333062d) (w 0xce456a401b806a 0x8d42418c19029e 0x9345cd82490bae 0x144c31b860b069a)) (q (w 0x223c16f82e90b0e 0xa4a00fc2af0422 0x15843ac801f0906 0x1aec4ed84ef01a6) (w 0x8d43a58b730676 0x182c1268b9b0bae 0xba417585870a26 0xd34108888f05be))) (q (q (w 0xf44d5401f855e 0x21543bc8b6913ee 0x7a01ec79b0f46 0xb7c01e86f10806) (w 0x182c18b888f05d2 0x6c3e68211055e 0x3b43eb80030032 0x663ea80350096)) (q (w 0x6e54485ef15c9 0x642d281390321 0x1f5c34281c10fae 0x1f2200fc7cb0032) (w 0x642d2803584a2 0xf63eb80030f9a 0x15642c2800b0159 0x7ec1f08aa10b8a)))))))) (q (q (q (q (q (w 0x10a459286370f96 0x1a1406687c704d2 0x1f3400787d30062 0x6416d803d0006) (w 0xdcc032400b8fae 0x1f440b0802f06e2 0x7c2a683e100be 0x30fc21486850f96)) (q (w 0x1f5c007878104d2 0x2c00187cd0032 0x2a941ab4003807a 0x6e40bf400b86c6) (w 0x7e21780028033 0x27fc17781070519 0x21543ca82a70466 0x1f62018c6370f12))) (q (q (w 0xa01ec2e1000e 0x18c014403f8862 0x13a42b7861916b6 0x19fc12584c30a5a) (w 0x1741f18a448053 0x266c05d4049861a 0x5a423c88e88097 0x2574172894104ea)) (q (w 0x17e3c488550f2a 0x2ea015c02b0189 0x159450a406593c6 0x146430f406b91aa) (w 0x2622036c0030ab6 0x210c42a829b03e6 0x18bc3c5878916e2 0x18142c3850f1502)))) (q (q (q (w 0x12a03ac6370006 0x2f940c0404b868a 0x5243e880c70c56 0x5c47a84cd0f8e) (w 0xa245fa831f03ba 0x1f2431b86050f7e 0xc01f87cb0686 0x107401089fa802f)) (q (w 0x2c0c023846b14b2 0x125457980170276 0x5e01f87cb07c2 0x30c3e482771545) (w 0x1efc5fa81dd0f8e 0x18dc01f80030c0a 0xc6c3e340218f82 0x16c3db899b0252))) (q (q (w 0xd441a2821d00ba 0x5c3e082eb0fa6 0x1f5401f87cb038e 0xc44d140798006) (w 0x18bc450846308a6 0x14240aa8a4b0f3e 0x18dc3028079097e 0x71c00b87c105d6)) (q (w 0xc3ea803f0f96 0x210c0df876880f3 0x114c201848b1166 0x2a8c520870f070e) (w 0x18dc3028b4712a6 0x21a03fc2eb0006 0x71c02e83b90532 0x1edc094807e810b))))) (q (q (q (q (w 0x1f0403c87d1010a 0x1f540e380170042 0x22203cc03f0f96 0x1fe34581430b76) (w 0x5c01080790f92 0x1f2c3ea83e1038e 0x1fc3df4021807e 0x8415782bb0f92)) (q (w 0x1f5401f87cb07c2 0x7e00f87ce8043 0x1f1a010c7cd0042 0x22c617806306c2) (w 0x18140e884950512 0x61c0fd867f0006 0x14a03cc03f0f96 0xa240a3844908f2))) (q (q (w 0xbac01f87cb0c0a 0x14e00187c90f82 0xb2c1d080cf06ed 0x1fe33f811108e6) (w 0x1efc156807900a5 0x7ec10d822b00fe 0xf433f81870f92 0x1f6401f87cb038e)) (q (w 0x1f343ea8021003e 0x1f1c0258a248043 0x1b4048831f0fa2 0xfc3e585a50006) (w 0x2894091872c80a7 0xf5c1a289710ae6 0x18ac0c0841d08de 0x1f2c2d28003018e)))) (w 0x36c495007e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,983093),(2,287236245327364463160044789837),(3,139103321989175),(4,100609676443681),(5,70126184003807081819349188),(7,2040039),(8,8377167537955761254773703444332647),(10,36574286156379930770087941),(11,596757224935094135502257225781),(12,13577312605488242204717),(13,77380587593332633129156772),(14,596749970605233053198351302801),(15,1835061),(16,61578422951976),(17,886432171443916293582604255255),(18,1072092646425507117296733274116),(19,127008962437172),(20,626470506182461410584700559401),(21,4706091024355606073637313569144991),(23,11363896966476653305897),(24,13909408013969573290015),(25,5132016673969644225106433607737377),(26,136896714563648),(27,21460573363691889757585447),(28,402911603879095863382613444073036984762372),(29,93694038664121072536961028),(30,15101075580),(31,598069),(33,4361089480952886546018234444152864),(34,105015642398841),(35,72846082657524706085961887),(36,8523409190180961263656),(37,8855477612803018793143),(38,446504633550722663928413208842008329781254),(40,257513593465923039463133675537),(41,7932662963775297986589),(43,110510113611816),(45,110510717607976),(46,110510650499112),(47,933476915842078520595783802933),(48,9335137999664482885833),(49,139103322218702),(50,72544072604087828451238047),(51,139103321989303),(52,9335137994716411928752),(53,7708197100479039342841568797958221),(54,5132006767728066067134122538999837),(56,8707908163812029669416),(57,2089328377351435606538920967528465),(58,563012082740928543),(59,596756922740577786780687392951),(62,549710363109187388973622886534),(65,9445872500154033217681),(66,596756318240729447622268559400),(69,9335137992517187502295),(70,1603391425755275365),(71,943345372953688209717109497897),(72,68723168157725),(73,15237519568823499866150),(75,131954818097264),(84,86321663205428),(85,86321663090740),(87,13208364209366676987945),(89,1787959290716413956),(92,4612194986215491715130),(93,8855477612803018793106),(97,8301904128510815764552),(100,12281348136),(101,8892402627247810994377),(103,1139543211977056444),(106,5192893608504399605203343332188222),(109,9224385467181551575197),(110,1013416031312355440),(111,1638521),(112,2072790),(113,76473450434696947499671604),(114,5192923329040936266926642786893864),(116,125357748330601),(117,1603340847884836937),(122,1753185),(128,1153060607525888052),(133,206716307046501),(134,111225344864161882050388047),(135,911220587149068666456068571181),(136,1153060607929049303),(138,9076811512392852299977),(140,4612194986214417711148),(141,2031840),(149,1153058410315161640),(152,123154966519841),(154,2535538904591296874710678026567696),(156,136902150586440),(171,8458074323888559693641781550104620),(172,1153058409174196425),(173,125905154768936),(175,95118829854772),(176,5192920853160968417173928217772233),(177,73752924452052735045443636),(178,8892371098751414689993),(179,5192893616968061177321394935857214),(183,8227810873355314585631),(188,279807697917532493240246542368),(189,4612231017761222754364),(190,127005338427432),(192,9076811512392449597590),(193,93997819861729392307134505),(194,2031816),(196,1842040971433844782),(198,1035923583015108649),(201,113945723119710775861354537),(204,4888575750733743584399049871556640),(206,9187564039927511048352),(208,8892371093252916764838),(209,4295393320),(210,8560329705424642711685),(211,1697917537020731414),(212,72846230033291969760231464),(213,9187564039927376830671),(214,1022632168259496368033604354070),(215,1139543211977195725),(216,1638487),(217,13614206090337059323942),(221,269901155030468521481835331633),(225,16711606324),(226,626467785988668796629268693193),(227,132506789158952),(230,12013690932),(231,9002857882567748780084),(232,9445872500154502996125),(233,16712114228),(234,16980549684),(235,16443547700),(236,113945538607230190979817513),(239,933444572685569779638280314902),(240,11363649243207575085076),(241,33854018585813373099032620),(243,12953509940),(244,77380587633869974691758132),(245,12952436776),(246,532350791068189452387303727135),(248,16710533160),(250,136902150586465),(251,4058747622507218919465),(252,63473111530030778348448003184524640300),(255,118211392823431),(256,12282388532),(257,1441187618040832017),(258,126457259892841),(262,11806425149670294986797),(270,72846340961486832418758792),(272,37783396443433098956677168),(273,132503634845736),(274,1835129),(276,37480722248666069948809260),(278,933473892936733721878029738015),(285,9002853371271070253108),(286,309516143055693821953406476320),(287,136352327180329),(291,136901412003894),(297,1139547611097506007),(298,139100905775156),(299,103915527053364),(300,139100905914420),(306,1153045214563803169),(307,131954818023521),(308,1015895),(310,9335137998564702265396),(312,1004420928229703839),(313,968361341596360756),(315,86871888109601),(317,9335174030109158121524),(318,123155906043937),(319,14020088513049668362285),(322,9335178533710127669300),(323,136352328237097),(324,10469416981),(325,4612231016112089563240),(328,9445746396616157946057),(329,1878069770399211546),(340,13909408048058460839965),(350,557138004968402315688916795444),(351,19345063877848428137775132),(353,8892362087702929145989),(354,4501473984978004402223),(355,81922609283100),(358,4464580475936642949149),(361,8560320698774203703348),(362,9445872508950931685428),(371,13909408043659810168880),(381,132506789388328),(382,128108474212392),(383,9076883578784056729640),(384,105565935550622),(389,126451958226985),(390,128108608430120),(395,2039910),(396,287221736372633977464543240212),(402,933473892936810283072366239785),(403,124829523650764230888316990),(406,933471773848556985929699876905),(407,7748189984737403486445896762490911),(408,5050887028599950503431043195240470),(415,9335065932723656401095),(417,8892344071655152689311),(419,1022603456381960985033633620021),(420,8377402720568368475406257415856166),(423,113945095885355379990126633),(424,309521583959927514208957612092),(425,9187564039927041171508),(426,1121520016971981000),(429,8855477612803018834121),(430,77380144799409572540940448),(431,2515298598248603967193475201966124),(432,8560302678328783478967),(445,37783433336941040001228877),(449,9003096601389707141321),(452,4169428086949677555753),(459,4612208495362153340976),(462,13577312602189103489072),(463,4058752127206559244326),(468,68010194902618253036880031),(470,36876296250373396387782697),(471,76473450493253093336817872),(476,574472188497092523602652307496),(477,1032535084664271924030656127017),(481,911158024905830687024360202281),(485,77380587570808036982833302),(486,132505782591689),(487,118209782145054),(501,9335174023513431007433),(524,1753209),(526,122060220711062),(539,562985691240595485),(541,126035018123768025208995866),(577,3505273228957730586668),(580,37783101282031965806452767),(617,107598714970261185723138084),(618,13134550210374361489413),(638,4464580473187998277652),(682,118209782145156),(692,33853944789819433645621292),(703,37782437136186119910039598),(717,1044949476249477253),(723,7932955736241568268447),(733,9445746393866841956512),(750,4612194981816908365865),(809,1753212),(819,3383607),(820,37783101282017120587538480),(842,25993934493262710520725508),(854,229256563433501),(858,11437445232199360487465),(859,3320765255823988736044),(861,3318043),(868,36574286156376082949251094),(869,11437445230550093045801),(877,3547433),(878,216057927548972),(880,217707194990636),(881,222657145061452),(882,222105241501740),(884,224307217989731),(899,9076766473647195152519),(907,3547457),(908,299616552525263421529078882321),(914,3514697),(916,8302034745000006516893),(928,36574286156377731746758687),(935,3416421),(950,633901471333153050184327495877),(952,11363649245956488470569),(956,3481969),(959,15237560107816880586802),(960,2072663),(961,8892371100951109099721),(971,1108003719121903763),(972,36574286156377732686512160),(974,126459139006569),(975,36574286156377732552065055),(1016,1441187618040913952),(1017,1153060608063275196),(1018,1139547610493411440),(1051,299616552193046385068060434461),(1052,1121528813736173783),(1053,210015110283326),(1056,1720443783642275871),(1057,3416445),(1058,7564052382712138514580),(1065,11806208975237504278545),(1066,3383679),(1068,2535603292889062655211326757535792),(1074,9445818456959444811977),(1079,111225640025578959729721392),(1082,4295409704),(1083,8338387735762541396008),(1085,1040449725517078678),(1091,210015110414398),(1092,999917328266420359),(1094,1720443783441031223),(1098,309521886228302928163606331430),(1103,968384434159108228),(1104,563016481257619518),(1110,37782510945682611237027871),(1115,9445872508949925167261),(1117,131956697145449),(1120,16912228445),(1124,4612231016111485132841),(1127,3383655),(1132,77380144799407922803376285),(1135,37783101322570960462135344),(1147,37783211921949166198513696),(1154,1638497),(1156,16710549556),(1157,1396151622304153638),(1164,86867928686625),(1167,4501428926438655279142),(1168,109960826789897),(1183,1711436585998581852),(1195,114852565098911132782436397),(1196,302206466937805720125092042900195741319176),(1198,3547447),(1199,4169428083101386858537),(1200,3547445),(1202,8560316192426267582662),(1206,36876406930837838443765801),(1210,11437445226701668032534),(1216,9298194926832661831741),(1222,3137895),(1226,1040455223410835663),(1229,118210789040275),(1230,68010194790013415992754316),(1235,4612194981816907989030),(1237,13577312604388663361577),(1241,15237519568823499931710),(1242,1153045213624926303),(1244,9445818456958974943392),(1250,77380144857962415681773744),(1257,123709689569481),(1258,15237519568273140015145),(1263,1720443782971244575),(1267,13208377720165559099433),(1270,1139547611097391305),(1271,11806425149670160670752),(1274,544994935452770372),(1281,1711436585461653596),(1282,210014908588079),(1283,1720545485649223727),(1284,1040453574143393993),(1287,1040455223679312073),(1295,14020088513049668231213),(1296,1441220604597854240),(1298,131956831363177),(1302,118203875909655),(1305,8892371093253319286929),(1311,36574286156377731746750493),(1312,4501428928088392564768),(1314,8560329699926614810760),(1317,563016480854868028),(1332,8560316185279173566662),(1340,1044949476249239623),(1344,563016481458937918),(1345,9445746389468392456351),(1347,76473782561672966145056988),(1368,4612208471721982025757),(1369,8302034753246343700625),(1370,14020088509750529499165),(1372,8302025743298712903840),(1376,4612231011163213062175),(1393,9187577559523157352663),(1401,1013428127148531847),(1404,563016480854884414),(1409,8302034746649542385821),(1412,111225344864159681416273961),(1417,131407076245681),(1422,108202919607636518030991401),(1423,8744801651410163278022),(1427,3320765255824324354092),(1437,1693422187489140777),(1451,2031713),(1454,210014103412795),(1456,11806425149670295044137),(1457,14020088509751603486811),(1462,11806479219254303899693),(1469,13208422760010325221414),(1480,8892371098751414640836),(1482,14020088509751603241019),(1483,11806208975237504294929),(1487,111225344855152482161532969),(1493,1724926489730007071),(1509,77380144848943670346776751),(1519,123709890871453),(1522,1085493418036633764),(1523,1612415118019960902),(1526,4612104896077579534380),(1530,10470006877),(1532,14093821435703147896863),(1537,16711688244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695979 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x19651280651175 0x1f6401e806d0f91 0x13f43c587c70d5a 0x181414480650c5e) (w 0x1694001803f0f96 0x843e6801f0f7e 0x1f2401e8224803f 0xc00f82bb055a)) (q (w 0x24443a401f8f7e 0x1f343df802100a6 0xc64261887680a7 0x289428788bb055a) (w 0xf43e48277059a 0x1694001860500a6 0x7c3e087bf0042 0xc112803f0512))) (q (q (w 0x31c3158180803f 0x283c1a2802a80a7 0x1f2015c495061a 0x32036c0d70182) (w 0xbf41dc806d00e2 0xa2c2ac855b0fa2 0x1e241a387c9007a 0x19457986050c5e)) (q (w 0x1ca402987c70b4a 0x161c24a801f0276 0xfc3e5802b0fa6 0x89400187cd0042) (w 0x22ec36440658006 0x1f1c058835b05e6 0xfd44cd887b132a 0xd144e98a4500b6)))) (q (q (q (w 0xc302830d141e 0x1943e080210b4a 0x1b63e6803f0f96 0xdc55982030f6d) (w 0x2fe44d9809308f2 0x21541758b5d041a 0x1e2423987c90e2e 0x18bc3ec803d0f2a)) (q (w 0x28942c3807503da 0x1f2c302806d0fa6 0x169400187cd007e 0x1943e0801f0042) (w 0xa00fc003044a 0xeea00fc01f0856 0x18bc3ca878b12c2 0x8600186050a42))) (q (q (w 0xe1c229848b0375 0x292c57c82210062 0xbac3cf862f02f6 0x5c3e987c10a2a) (w 0x843e885430f06 0x1f2c00f8605055e 0x2e5a00bc003007e 0x20c3e087b705d6)) (q (w 0x1c5c4b0802f03a2 0x1814290862f0f2a 0x2c4a010c003003e 0x150c1d7802f86c2) (w 0x843e8802900d2 0x1f2400b87d90cfe 0x1f2c3ea80c307c2 0x5e001801f007e))))) (q (q (q (q (w 0x8600188c9003d 0x1f4c00880750f81 0x11401087d10096 0x169401f87cb0c6e) (w 0x1814292862f0f12 0x8fa014c003003e 0x18b400b8029007a 0x5e00187cf003e)) (q (w 0x25941c9899d0f91 0xa2414f8a6900be 0xd1429b8b910142 0x25843e981e10ee2) (w 0x1484317879503b2 0xc00f86050fa2 0xa601f87cb07c2 0x1f2417983430f81))) (q (q (w 0x1e544ae86b50d96 0x1e0c3e985150c5e 0xfc3e586050052 0x1f22014c003003e) (w 0xf405180a7004a 0x1e544b0802103c2 0x7c30285250c5e 0xfd408a40218006)) (q (w 0x96313835b0176 0x27544ba8a2d1639 0x1f4401287d30b0e 0x1e244ae88cf0042) (w 0x1f54292862f0f2a 0x181400b87c70052 0xc00f803f0f96 0x10bc00184190f9e)))) (q (q (q (w 0x11e419240038006 0xb940b881b2802f 0x2c4193401f8786 0x161c1728789034e) (w 0xa600181f08043 0x5e2018c68f02b1 0x6a01bc2e50b0e 0xc0ad867f05f6)) (q (w 0xad4097823c8037 0x12e2c383ac807f 0x223202fc6670691 0x18dc3f88a2103f2) (w 0xfe230803e80cb 0x15a2036c0030191 0x199c0d6407186fe 0x1e600181c280eb))) (q (q (w 0x1454317801715f1 0xb94196401785ca 0x12e289804a80fb 0x174c5bd866b04b9) (w 0x20e0b1800c80ff 0x151c13487f50f99 0x94c13340878fb2 0x9a43e680870fb2)) (q (w 0x7c45ab408796ae 0x1c432640898006 0x1eb438b88430fe2 0x246442088ad0f6a) (w 0x18dc22d86090f82 0x9c2038c2b3054a 0xb4c006888903fe 0x24600181d70706)))))) (q (q (q (q (q (w 0x17d438382c70105 0x1c413980910bee 0x1efc0eb84c7053e 0x17d420f40718006) (w 0x24405884790107 0x21541398263111a 0x1e9c3cd827d12ba 0x1efc038865111ee)) (q (w 0x188c31b803f05ca 0x116c30485470942 0x1f2400787d302e2 0x3d400183590272) (w 0x21c5ab80890f8e 0x10a038c9050faa 0xcc428982110162 0xb9400787d303e2))) (q (q (w 0xdc3e540438006 0x5c404940378fa6 0x10c482408785ca 0x2d5c13487cd00e2) (w 0x2260ac80f48087 0x1f3431180370255 0x12843478089084e 0x192c18285a5001e)) (q (w 0xde5ab80710086 0x9f401980b10661 0x1f6413487cd0fa6 0x3d2019c003001e) (w 0x1284019864b0062 0xc1403885a516ae 0x7c0144031806e 0x3c3e982050f96)))) (q (q (q (w 0x7e018807116ae 0x1f24018c0031805 0x7e5ab801f0067 0xc00f890916ad) (w 0x15402c800c803f 0x18c1e880e4806f 0x7c3e7867f0036 0xc0af401b8006)) (q (w 0x15600181e68087 0x73202cc003039d 0xc0e940718006 0x24e00181d48113) (w 0x80204ac00303ad 0xc12a409b8006 0x27e00181a2813b 0x95a050c0031211))) (q (q (w 0xc12c40a38006 0x29e0018272814b 0x9ea056c00303d1 0xc08040b58006) (w 0x2ee0018284816f 0xafa05ec003058d 0xc16a40bf8006 0x9e00180268183)) (q (w 0x2aa054c0030151 0xc15e40ab8006 0x316001823a8187 0x56a063c00306a5) (w 0xc0f540c98006 0x35e001826c819b 0x22071c00301c5 0xc0d440098006))))) (q (q (q (q (w 0x1f6400d87d48007 0x145403e862e8037 0x1f243eb80e58c06 0x1f3c070803d1072) (w 0x1f5400d87d9003e 0x227c02b83688037 0x3b405580bd0152 0x1c404880c280af)) (q (w 0x11ac16140718bee 0x2bcc023805b001a 0x48c09487c1014e 0x1c402c829f0332) (w 0x1edc02b80c50446 0x32404283e117ca 0x1f3c04a8ae30fae 0xa02bc2fb003e))) (q (q (w 0x2bcc02e801d031e 0x48c09682770f6e 0xad421b88f703f6 0x2f9402b87bf17ea) (w 0x13ac17280df07c2 0x2b8c3eb80c90c12 0xbec00f87cf012a 0x1f5a001c09f0036)) (q (w 0x1f3421580578052 0x7c3e740038006 0x14540b7822c80e3 0x1460948050810b) (w 0x17a048cbab13bd 0xd0c06f405f82e2 0x18bc04280bd8f82 0x20e43eb85150c12)))) (q (q (q (w 0x1f5c07287c90f9e 0x7c3e7801b1072 0x2a0c1bb40858006 0x168a061c0db0276) (w 0x27143db8a83003a 0x23dc0fd820f0246 0x1efc5fa82b5086e 0x2541f083830186)) (q (w 0x2443e081b10c12 0x17a42f587c905ca 0x25431980310bce 0x1a142a0817109d6) (w 0x2143e6842b0fae 0x6c00f80030f9e 0xacc0f140038faa 0xd4457c88a1054a))) (q (q (w 0x763048ab08037 0x10ac3e6878301bd 0xc3e9800f0fae 0x2cc01d401f80e2) (w 0x209401280968077 0x20bc00788350856 0xe0018071003e 0xd3a00fc0ab0019)) (q (w 0x21543398263145a 0x1e544ae817100fe 0x17a03fc789119e 0x940c24085866a) (w 0xe00187c68123 0x18f4087839d06bd 0x1c343b98b090b56 0x21c2c3895f0096))))))) (q (q (q (q (q (q (w 0x21e293821105ca 0x1f4c51280210c5d 0x180c00185a5013e 0x1c400185a50122) (w 0x1f4a048c0570c5a 0x1c3e4809101ca 0x1f5a04bc0710fb2 0x131c04387cb07d6)) (q (w 0x1f6404880710006 0x1f6400387d30f92 0x1f2a043c09700e2 0x16940388097804a) (w 0x1f5c04384310006 0x37a043c087001e 0x34421d40ab804a 0x18f4242845507de))) (q (q (w 0x16ec39483768167 0x1a3404b881b1302 0x11e400185a5060a 0x13c00a804c812f) (w 0x8e404b80390002 0x2e421a84390efe 0x99439086e9173e 0xc4c15281890246)) (q (w 0x1c943bc8b6116da 0x163c23c87170db6 0x1e243c9879105ce 0x22843468af90f2a) (w 0x18b42928b3b0bfe 0x1c420685a5098e 0x84417283050c96 0x21c31b80910096)))) (q (q (q (w 0x12c3e940018006 0x24400180870c6e 0x3c012881e802b 0x1c400185a5002a) (w 0x3c0c240018002 0x60008359002a 0xc1798a810fa5 0x8c03a4015810e)) (q (w 0x1f040b88587092a 0x1e2400a88cf0fa6 0x24429280871676 0x1c4055800300e2) (w 0x1f5a00ac0030b4a 0xc441840238066 0x540114025901e 0x5620c80018002))) (q (q (w 0x543eb403980ae 0x18dc0258317002b 0x400180390ca6 0x401980148003) (w 0xb8c09383128003 0x600087c68007 0x64114401580da 0x1fc45ae886f1356)) (q (w 0x1c5c42a877913de 0x131c3ca87890f22 0x428982110012 0xba00cc587002a) (w 0x9c03080690a86 0x18d40b3402f8002 0x1f6401781848067 0x1f4a017c11b0faa))))) (q (q (q (q (w 0x180c292862f0032 0x1f5c00a8001004e 0x150c2e04019805e 0x15643ea80df07c2) (w 0xe8c4218bed127e 0xa940fd81fd0b0a 0x228457c878b0566 0x2431787990e82)) (q (w 0x89400a80010c12 0x9c185402f85d6 0xe0a01cc001002a 0x1f0402984950106) (w 0x25401783cf01be 0xe43ea80010c56 0x443e9402f844a 0x1d043c487c1008a))) (q (q (w 0xbc10885251676 0x401386090012 0x1f5c00c8637002a 0x1f5a008c00100f2) (w 0x4600887cd0856 0x4600880790001 0x400ac0550f91 0x181c55a40018022)) (q (w 0x6626984d68023 0x7a013c17d0341 0xa408d401f8152 0x1efc01f87c6805f) (w 0x3c3e487d90fa6 0xdec1e4403980f2 0x9f43e088ad00e6 0xb940fb8591097e)))) (q (q (q (w 0x62439882b3054a 0x1f442868637058a 0x60c131403f8002 0x107c20d80b1066a) (w 0xf342cd404b82e2 0x12c2fc83f300b2 0x29c444801f001a 0x34c14986e2809b)) (q (w 0xddc3d6823906f2 0x126c24c883b123e 0xfc082804d08f2 0xa9415986e50d76) (w 0x3b43118089053e 0x12fc0b887d50a9a 0x16442868637058a 0x1f4c17287d103ee))) (q (q (w 0x408d800f005e 0xf9453c805e807f 0x4c43cd80a7006e 0xfc11e865104fa) (w 0x153431b82e50a1a 0x1f243e887d30c1a 0x23043ea87d90142 0x408d802f001e)) (q (w 0xfe4f687d4806f 0xe201bc11b006e 0x46c0178037007e 0x46c0fa842d0f96) (w 0xe243e940378f9e 0xe600087c90fa2 0xe201fc171073d 0x46c01780a1001e)))))) (q (q (q (q (q (w 0x1f3408d8031006e 0x443df402f884e 0x1f3a008c0010fa2 0x714432402f805e) (w 0x433f83e1038e 0x25942aa83ca806f 0xd1429b81a5163e 0x136000867f07c2)) (q (w 0x2f7a027c0010fa1 0x2c0c0238a690682 0x11e00083e10276 0x14e284860100d5) (w 0xbfc148808d0fa5 0x1fcc2f3855906ee 0x35c05b88b70182 0x19fc239809d0176))) (q (q (w 0x19fc088835c80ab 0x1bac10b8081028e 0xac415180cf0dba 0xc41b8a07053e) (w 0x257438b8305020a 0x1efc3c488550f2a 0x1e2c3a787d500aa 0x13c3ec86010c5e)) (q (w 0xdc06f4003805e 0x1f5400187c1092a 0x302001c7d9005e 0xf841a2802712ca) (w 0x1f54074879d0cfe 0x1f6401780030a0a 0xec37040038002 0x28fc15882a303fa)))) (q (q (q (w 0x1e544ae82e5106e 0x173c06a40278c5e 0xc8c26a81530032 0x1efc51f802703f6) (w 0x2e5c3db80e307ce 0x1d3c3ca871705ca 0x1804290862f0f16 0x1eda00cc02f0cfe)) (q (w 0xddc3df8a3310a6 0x4440e881af0fa6 0x1e5438b82e500fa 0x1f0401784950cfe) (w 0x148431787d50032 0x1f6402786010006 0x1b43e340038f9a 0x24c019865e8033))) (q (q (w 0x1f4a013c02f0cfe 0x10c44fa87cb009a 0xddc1cd86b70642 0x9c2ac867f0222) (w 0x33c3df80b30546 0x81c14f80e307ce 0x1d043cf87b703f6 0x1e2c01782eb172e)) (q (w 0x1e5438b80090fe2 0x9e30085210c5e 0x1074045833f01bd 0x9c3e083cf092a) (w 0xc00c87d50f8e 0x13c01787d90f9a 0x6c02986b68007 0x2be450283a3090a))))) (q (q (q (q (w 0x1d3c17587411142 0x1c5c510878910aa 0x1e2c421827f0f2a 0x13c31b86010c5e) (w 0x4c0168694804f 0x4240cd81971216 0x1940ef81fd02d6 0xb9400b888d0036)) (q (w 0x1e5436d895d0e2e 0x18dc3c5884304fe 0x18bc3c488550006 0x4e02786010a42) (w 0x77c12f8053065d 0x1e544ae80270212 0x1e2c421827f0e9e 0x215444682e50c6e))) (q (q (w 0x13c300862f0f12 0x465fa8010802f 0x1f0406f81c7008d 0xbc4468479002e) (w 0x1e2442a87d50f9a 0x18bc3c588430022 0x64001804f0c02 0x1efc14f8844802f)) (q (w 0x26423c801d1482 0x4a443d8a090f8e 0xfd44cd879705d6 0x16c1bb87c10f6e) (w 0x189c1a2802b00ba 0x8740b28b91141e 0x5c28280e90f3a 0x1f340018637005e)))) (q (q (q (w 0x1f3200bc0010faa 0x2f7a009c0170026 0x40c2f085e300ee 0x34021806f00b2) (w 0x6d4051818d003e 0x47c06c81ef0082 0x4ec053811d0b4e 0x9c3e083cf092a)) (q (w 0x1f1c04d8009008a 0x1e2c42180110026 0x1f5400b85210c5e 0xbc30080030f9a) (w 0xf445e54003809e 0x29433f80630cb6 0x2d40d58376801b 0x46063835508e6))) (q (q (w 0x161433b898d015d 0x51c31a821f0b86 0xf742ba84bb150e 0x6ac060847906ee) (w 0x31c1aa80890116 0x1a1403c87c70052 0xbc008800f0fa6 0x1d3404283b48027)) (q (w 0x156405680eb00f6 0x3200bc65f053a 0x5a006c0a5043e 0x39c006865f0b66) (w 0x51c2f885f907ea 0xf4424989b90096 0x188c180801300c6 0x141401480c706aa)))))))) (q (q (q (q (q (w 0x12fc03c87c715c6 0x1a14044800f0fa6 0x2562006c02f0022 0x4f43db8921041e) (w 0x14140638495033a 0x1f4c0b8808915c6 0xa403c87c7001e 0xf9c0a088d88023)) (q (w 0x4c00e87be8027 0x343ec80510f6e 0x5c417280110f82 0xa43e985050f8e) (w 0x22457180790f96 0x1f5c0638685001e 0xc1400187cd0faa 0x1f4a001c04f005e))) (q (q (w 0x161406f80cb00fe 0xbcc56088a108f2 0x33429086010c5e 0xbc3e4803d0faa) (w 0x2f402780030f9a 0xc3e487d50f9a 0x3743e3400d805e 0xc01787c9001a)) (q (w 0x10ac001c0030046 0x46014800d8fae 0xeb400585850ed9 0x14340b0863706e2) (w 0x2843e980e104d2 0x103402783e10a9a 0x34342800f0006 0x2e0008011005e)))) (q (q (q (w 0x2c3e584290005 0x1f540068003006a 0x1edc02487d28007 0x180431787190042) (w 0x1f443eb87c70a32 0x4001802f0f9a 0xfa005c305050e 0x612006c0030b0e)) (q (w 0xaa005c7c10016 0x42c01087d3050e 0x1f343e887d70a32 0x2c0018305005e) (w 0x2e3e381850002 0x107419a834517cd 0x43e887cd0006 0xf3c3e0849501be))) (q (q (w 0x233c03682110e82 0x180428c862f0f12 0xbc3e687d10fae 0x400580090006) (w 0x1ff400688288013 0xe4014400b8002 0x3c00183050f8e 0x2600480790012)) (q (w 0x255c5018b950231 0x1c3c42a8843110e 0x156c30386370e1a 0x1c3e4400d8006) (w 0x1f22003c7d9005e 0x1f6400387c700ce 0x27a003c009005e 0x5bc3e040118012))))) (q (q (q (q (w 0x283c1bb83a90e52 0x1f240a187d31572 0x243df8007005e 0x18b43e382a9030a) (w 0x113c292855b0326 0x1e2c421804f1406 0xc00380111676 0x20b4018880c8023)) (q (w 0xa440940138002 0x5e00880cd0012 0x1dcc233810d164d 0x233c5018a1f017e) (w 0xbb444a89a716c6 0x17744f382c5011e 0x942c3896d02e2 0x18dc40987f7001e))) (q (q (w 0x4c28e855b0c0e 0xc43eb40138006 0x2400880170026 0x2400a4007800e) (w 0x9a4003c7cd000e 0x4621580068013 0x20a400185130015 0x4008882d001e)) (q (w 0x3e00880568017 0x1eb41db89b51119 0x464091815710b2 0xc4c159858f0b1a) (w 0xb94334800d11be 0xc142d288030d1a 0x18341cb86370f02 0x9a42ad8211005e)))) (q (q (q (w 0xc00380110a3a 0x4e123800f0016 0x22342bf83c10269 0x122442c83130f5a) (w 0x163408c800d02ae 0x19a446f82b30b1e 0x156c1cb801305ca 0x1474134860d0c6e)) (q (w 0x128400782110016 0x2e0038003005e 0x120a006c0110fad 0xbb45018a1f000a) (w 0x12fc162808f134e 0x161c0b885dd12da 0xc5c28e86070ab6 0x18dc00780070fa2))) (q (w 0x400680030012 0x200c01887f68003 0x6008800b0002 0x80790019) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h12 h28 h42 h44 h59 h63 h64 h76 h92 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2695979 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4061,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1189,(R u44 (R u42 Z2128 42) 44),(R u57 Z2948 57)⟩,⟨Z353,(R u92 Z1435 92),(R u63 Z2392 63),Z3305⟩,⟨Z722,(R Z1602 u127 127),Z2645,Z3578⟩,⟨Z972,(R u37 Z1910 37),(R Z2803 u117 117),Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4124,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1220,(R Z2220 u108 108),(R u121 Z3027 121)⟩,⟨Z459,Z1501,Z2435,Z3327⟩,⟨Z776,(R u42 Z1729 42),Z2662,Z3651⟩,⟨(R u92 Z1023 92),(R u37 Z1970 37),(R (R Z2856 u117 117) u127 127),Z3876⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1274 121),(R u101 Z2310 101),(R u57 Z3124 57)⟩,⟨Z551,Z1524,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3460⟩,⟨Z818,Z1796,Z2684,Z3756⟩,⟨(R u21 Z1085 21),Z2027,Z2908,(R (R Z3919 u12 12) u76 76)⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z1365 u28 28) u59 59),Z2345,Z3207⟩,⟨Z657,Z1558,Z2589,Z3521⟩,⟨Z927,Z1851,Z2767,Z3792⟩,⟨(R u21 Z1143 21),Z2054,(R u121 Z2932 121),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4069,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1194,(R u42 Z2135 42),(R u57 (R u42 Z2952 42) 57)⟩,⟨Z403,(R u92 (R Z1446 u76 76) 92),(R u63 Z2401 63),Z3309⟩,⟨Z731,Z1620,Z2649,Z3602⟩,⟨Z982,(R u101 Z1932 101),Z2812,Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4141,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1226,(R u44 (R u42 Z2225 42) 44),(R u121 Z3040 121)⟩,⟨Z491,Z1510,(R u44 Z2448 44),Z3339⟩,⟨Z785,Z1751,Z2668,Z3663⟩,⟨Z1038,(R u101 Z1987 101),(R Z2880 u64 64),Z3880⟩⟩,⟨⟨(R u65 Z130 65),(R Z1309 u28 28),(R u101 Z2320 101),(R (R Z3155 u117 117) u127 127)⟩,⟨Z558,Z1533,Z2542,Z3493⟩,⟨Z883,Z1801,Z2688,Z3773⟩,⟨(R u85 Z1106 85),Z2034,(R u57 Z2915 57),(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨Z262,(R u92 Z1370 92),Z2358,(R u63 Z3225 63)⟩,⟨(R Z669 u69 69),(R u63 Z1562 63),Z2593,Z3540⟩,⟨Z936,(R Z1869 u108 108),(R Z2776 u53 53),Z3816⟩,⟨(R u85 Z1156 85),Z2060,(R u121 Z2936 121),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4075,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1200,(R u44 Z2177 44),(R u57 (R u42 Z2956 42) 57)⟩,⟨(R u1 Z411 1),(R u85 Z1481 85),Z2412,Z3317⟩,⟨Z751,(R Z1630 u64 64),Z2653,Z3616⟩,⟨Z989,(R u101 Z1937 101),(R u63 Z2823 63),Z3862⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4151,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u57 Z1239 57),(R u44 (R u42 Z2237 42) 44),(R u92 Z3096 92)⟩,⟨Z512,Z1514,(R Z2482 u108 108),Z3424⟩,⟨Z797,(R (R Z1760 u97 97) u106 106),Z2676,Z3696⟩,⟨(R u85 Z1062 85),(R u101 Z1998 101),(R Z2885 u64 64),Z3884⟩⟩,⟨⟨Z160,Z1313,(R u42 Z2330 42),(R Z3181 u64 64)⟩,⟨Z622,Z1542,Z2563,Z3505⟩,⟨Z898,Z1811,Z2692,Z3778⟩,⟨(R u85 Z1111 85),Z2045,(R u57 Z2924 57),(R (R Z3932 u12 12) u76 76)⟩⟩,⟨⟨Z291,(R u92 Z1421 92),Z2370,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z694,(R u63 Z1571 63),(R Z2616 u59 59),Z3566⟩,⟨Z945,(R u101 Z1889 101),Z2791,Z3825⟩,⟨(R u85 Z1168 85),(R u57 (R u42 Z2074 42) 57),(R u121 Z2940 121),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4106,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1214,Z2214,(R u121 Z2977 121)⟩,⟨(R u65 Z443 65),(R u85 Z1490 85),Z2421,Z3322⟩,⟨Z770,Z1646,Z2658,Z3620⟩,⟨(R Z1013 u28 28),Z1957,Z2839,Z3868⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1251 57),(R u37 Z2287 37),(R u57 Z3111 57)⟩,⟨Z531,Z1518,(R Z2486 u108 108),Z3446⟩,⟨Z806,Z1782,Z2680,Z3722⟩,⟨(R u21 Z1078 21),Z2019,Z2893,Z3903⟩⟩,⟨⟨Z180,Z1339,(R u42 Z2340 42),Z3200⟩,⟨Z647,Z1546,Z2579,Z3512⟩,⟨(R Z906 u17 17),Z1818,Z2753,Z3786⟩,⟨(R u21 Z1131 21),Z2049,(R u57 Z2928 57),(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨Z335,(R u92 Z1427 92),Z2382,Z3301⟩,⟨Z700,Z1584,Z2641,Z3572⟩,⟨(R Z957 u17 17),Z1905,Z2795,Z3829⟩,⟨Z1180,(R (R Z2112 u97 97) u106 106),(R u121 Z2944 121),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4062,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1190,(R u44 (R u42 Z2130 42) 44),(R u57 (R u42 Z2949 42) 57)⟩,⟨Z396,(R u92 Z1438 92),(R u63 Z2394 63),Z3306⟩,⟨Z723,(R Z1604 u127 127),Z2646,Z3579⟩,⟨Z979,(R u37 Z1911 37),(R Z2804 u117 117),Z3837⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4126,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1221,(R Z2221 u108 108),(R u121 Z3028 121)⟩,⟨(R u42 Z469 42),Z1503,(R u44 Z2436 44),Z3328⟩,⟨Z777,(R u42 Z1732 42),Z2663,Z3654⟩,⟨(R u92 Z1026 92),(R u37 Z1972 37),(R (R Z2858 u117 117) u127 127),Z3877⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1277 121),(R u101 Z2313 101),(R u121 Z3137 121)⟩,⟨Z554,Z1525,(R u121 Z2516 121),Z3470⟩,⟨Z819,Z1797,Z2685,Z3758⟩,⟨(R u85 Z1103 85),Z2028,Z2909,(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨(R Z192 u76 76),(R (R Z1366 u28 28) u59 59),(R u42 Z2346 42),Z3208⟩,⟨Z660,Z1559,Z2590,Z3522⟩,⟨Z929,(R Z1865 u108 108),Z2768,Z3797⟩,⟨(R u21 Z1144 21),Z2055,(R u121 Z2933 121),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4070,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1195,(R u42 Z2142 42),(R u57 Z2953 57)⟩,⟨Z404,(R u21 Z1449 21),(R u63 Z2402 63),Z3310⟩,⟨Z747,(R Z1627 u28 28),Z2650,Z3613⟩,⟨(R Z983 u81 81),(R u101 Z1933 101),Z2813,Z3859⟩⟩,⟨⟨⟨Z87,Z4144,Z87,Z87⟩,Z1227,(R u44 (R u42 Z2226 42) 44),(R u121 Z3041 121)⟩,⟨Z502,Z1511,Z2450,Z3341⟩,⟨Z787,Z1754,Z2672,Z3665⟩,⟨(R u21 Z1044 21),(R u101 Z1995 101),(R Z2881 u64 64),Z3881⟩⟩,⟨⟨Z141,(R Z1310 u28 28),(R u101 Z2322 101),Z3158⟩,⟨(R Z559 u76 76),Z1536,Z2554,Z3495⟩,⟨Z894,Z1808,Z2689,Z3774⟩,⟨(R u85 Z1107 85),Z2042,(R u57 Z2916 57),(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨Z287,(R u92 Z1372 92),Z2359,(R u63 Z3226 63)⟩,⟨(R Z670 u69 69),(R u63 Z1563 63),Z2594,Z3546⟩,⟨Z941,(R Z1870 u108 108),(R Z2777 u53 53),Z3817⟩,⟨(R u85 Z1158 85),Z2064,(R u121 Z2937 121),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4076,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1201,(R u44 Z2179 44),(R u121 Z2973 121)⟩,⟨(R u65 Z434 65),(R u85 Z1482 85),Z2413,Z3318⟩,⟨Z752,(R (R Z1631 u28 28) u64 64),Z2654,Z3617⟩,⟨Z990,(R u101 Z1938 101),(R u63 Z2824 63),Z3863⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4152,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1242 57),(R u44 (R Z2248 u12 12) 44),(R Z3099 u108 108)⟩,⟨Z524,Z1515,(R Z2483 u108 108),Z3425⟩,⟨(R Z798 u12 12),(R (R Z1763 u97 97) u106 106),Z2677,Z3708⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),Z2886,Z3885⟩⟩,⟨⟨(R Z163 u12 12),(R Z1314 u28 28),(R u42 Z2335 42),Z3183⟩,⟨(R Z639 u5 5),Z1543,Z2564,Z3508⟩,⟨Z899,(R Z1813 u97 97),Z2693,Z3780⟩,⟨(R u85 Z1112 85),Z2046,(R u57 Z2925 57),(R (R Z3933 u12 12) u76 76)⟩⟩,⟨⟨(R Z298 u69 69),(R u92 Z1422 92),Z2371,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z697,(R u63 Z1572 63),(R Z2618 u59 59),Z3568⟩,⟨Z946,(R u101 Z1891 101),Z2792,Z3826⟩,⟨(R u85 Z1169 85),(R u121 Z2102 121),(R u121 Z2941 121),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4107,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1215,(R Z2217 u108 108),(R u121 Z2979 121)⟩,⟨(R u65 Z447 65),(R u85 Z1493 85),Z2426,Z3323⟩,⟨Z772,(R u92 Z1649 92),Z2659,Z3635⟩,⟨(R Z1014 u28 28),Z1958,Z2842,Z3873⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1265 121),Z2299,(R u57 Z3112 57)⟩,⟨Z532,Z1519,(R Z2487 u108 108),Z3447⟩,⟨Z807,Z1785,Z2681,Z3726⟩,⟨(R u21 Z1080 21),Z2023,Z2897,Z3908⟩⟩,⟨⟨Z183,Z1341,(R u42 Z2341 42),Z3204⟩,⟨Z648,Z1547,Z2580,Z3515⟩,⟨Z924,Z1841,Z2764,Z3787⟩,⟨(R u21 Z1133 21),Z2050,(R (R u57 Z2929 57) u59 59),Z3943⟩⟩,⟨⟨Z336,(R u92 Z1429 92),(R u63 Z2385 63),Z3302⟩,⟨Z718,Z1585,Z2642,Z3574⟩,⟨(R Z959 u17 17),(R u37 Z1906 37),Z2796,Z3830⟩,⟨Z1182,(R u44 (R u42 Z2118 42) 44),(R u121 Z2945 121),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4063,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1191,(R u44 (R u42 Z2132 42) 44),(R u57 Z2950 57)⟩,⟨Z400,(R u92 (R Z1441 u76 76) 92),(R u63 Z2398 63),Z3307⟩,⟨Z724,Z1606,Z2647,Z3596⟩,⟨Z980,(R u37 Z1912 37),Z2806,Z3841⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4129,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1223,Z2222,(R u121 Z3029 121)⟩,⟨(R u42 Z478 42),Z1504,Z2439,Z3331⟩,⟨Z779,(R Z1735 u33 33),Z2665,Z3658⟩,⟨(R u92 Z1029 92),(R u101 Z1985 101),Z2859,Z3878⟩⟩,⟨⟨(R u65 Z128 65),Z1288,(R u101 Z2316 101),(R u121 Z3138 121)⟩,⟨Z556,Z1530,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3473⟩,⟨Z823,Z1799,Z2686,Z3762⟩,⟨(R u85 Z1104 85),Z2030,Z2910,(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨(R Z193 u76 76),(R Z1367 u59 59),(R u42 Z2348 42),Z3209⟩,⟨(R Z665 u69 69),(R u63 Z1560 63),Z2591,Z3524⟩,⟨(R Z930 u81 81),(R Z1866 u108 108),Z2770,Z3799⟩,⟨(R u21 Z1145 21),Z2056,(R u121 Z2934 121),Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4071,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1197,Z2170,(R u57 (R u42 Z2954 42) 57)⟩,⟨Z405,Z1470,Z2404,(R Z3312 u127 127)⟩,⟨Z748,(R (R Z1628 u28 28) u64 64),Z2651,Z3614⟩,⟨(R Z985 u81 81),(R u101 Z1934 101),(R u63 Z2814 63),Z3860⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4145,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1229,(R u44 (R u42 Z2234 42) 44),Z3052⟩,⟨(R (R Z508 u76 76) u106 106),Z1512,(R Z2459 u64 64),Z3351⟩,⟨Z791,Z1757,Z2674,Z3668⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1996 101),(R Z2883 u64 64),Z3882⟩⟩,⟨⟨Z151,(R Z1311 u28 28),Z2325,(R Z3179 u64 64)⟩,⟨(R Z560 u76 76),Z1539,Z2557,Z3500⟩,⟨Z896,Z1809,Z2690,Z3775⟩,⟨(R u85 Z1108 85),Z2043,(R u57 Z2918 57),(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨Z288,(R u92 Z1375 92),Z2365,(R u63 Z3227 63)⟩,⟨Z671,(R u63 Z1566 63),Z2613,Z3563⟩,⟨Z943,(R u37 Z1879 37),(R Z2778 u53 53),Z3820⟩,⟨(R u85 Z1159 85),(R u57 (R u42 Z2067 42) 57),(R u121 Z2938 121),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4077,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1202,Z2183,(R u121 Z2974 121)⟩,⟨(R u65 Z437 65),(R u85 Z1487 85),Z2415,Z3319⟩,⟨Z753,(R (R Z1632 u28 28) u64 64),Z2656,Z3618⟩,⟨(R Z1010 u28 28),(R u101 Z1939 101),(R Z2829 u53 53),Z3864⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4162,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1245 57),Z2276,Z3105⟩,⟨Z528,Z1516,(R Z2484 u108 108),Z3427⟩,⟨(R Z799 u12 12),Z1765,Z2678,Z3712⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2009,Z2887,Z3886⟩⟩,⟨⟨Z174,(R u92 Z1325 92),(R u42 Z2336 42),(R Z3184 u64 64)⟩,⟨(R Z643 u5 5),Z1544,Z2565,Z3509⟩,⟨Z901,(R Z1814 u97 97),Z2695,Z3783⟩,⟨Z1129,Z2047,(R u57 Z2926 57),(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨Z331,(R u92 Z1424 92),Z2375,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z698,(R u63 Z1573 63),(R Z2619 u59 59),Z3569⟩,⟨Z954,(R u101 Z1895 101),Z2793,Z3827⟩,⟨(R u85 Z1170 85),(R u121 Z2106 121),(R u121 Z2942 121),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4110,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1217,(R Z2218 u108 108),(R u121 Z2981 121)⟩,⟨(R u65 Z450 65),Z1496,(R Z2432 u127 127),Z3325⟩,⟨Z773,Z1712,Z2660,Z3644⟩,⟨(R Z1015 u28 28),(R u37 Z1960 37),Z2851,Z3874⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1268 121),(R u101 Z2304 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R Z534 u12 12),Z1520,Z2488,Z3449⟩,⟨Z812,(R Z1787 u33 33),Z2682,Z3735⟩,⟨(R u21 Z1081 21),Z2025,Z2901,Z3914⟩⟩,⟨⟨Z186,(R (R Z1363 u28 28) u59 59),(R u42 Z2342 42),Z3205⟩,⟨Z651,Z1553,Z2586,Z3517⟩,⟨Z925,Z1845,Z2765,Z3789⟩,⟨(R u21 Z1141 21),Z2051,(R u121 Z2930 121),Z3944⟩⟩,⟨⟨(R Z349 u69 69),(R u92 Z1431 92),(R u63 Z2388 63),Z3303⟩,⟨Z720,Z1591,Z2643,Z3575⟩,⟨Z969,(R u37 Z1907 37),Z2797,Z3832⟩,⟨Z1187,(R u44 (R u42 Z2121 42) 44),Z2946,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4067,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1193,(R u44 (R u42 Z2133 42) 44),(R u57 Z2951 57)⟩,⟨Z401,(R u92 (R Z1445 u76 76) 92),(R u63 Z2399 63),Z3308⟩,⟨Z728,Z1609,Z2648,Z3598⟩,⟨Z981,(R u37 Z1913 37),(R u63 Z2811 63),Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4139,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1224,(R u44 (R u42 Z2224 42) 44),(R u121 Z3039 121)⟩,⟨(R u42 Z479 42),Z1507,(R u44 Z2446 44),Z3333⟩,⟨Z780,Z1750,Z2666,Z3661⟩,⟨(R u92 Z1032 92),(R u101 Z1986 101),Z2863,Z3879⟩⟩,⟨⟨(R u65 Z129 65),Z1305,(R u101 Z2317 101),(R u121 Z3150 121)⟩,⟨Z557,Z1532,Z2541,Z3488⟩,⟨(R Z824 u76 76),Z1800,Z2687,Z3763⟩,⟨(R u85 Z1105 85),Z2031,Z2911,(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨Z261,(R u92 Z1369 92),Z2349,Z3210⟩,⟨(R Z666 u69 69),Z1561,Z2592,Z3525⟩,⟨(R Z932 u81 81),(R Z1868 u108 108),Z2771,Z3810⟩,⟨Z1154,Z2057,(R u121 Z2935 121),Z3954⟩⟩⟩,⟨⟨⟨⟨Z35,Z4072,Z35,Z35⟩,Z1199,(R u44 Z2175 44),(R u57 Z2955 57)⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),Z2409,(R Z3314 u127 127)⟩,⟨Z749,(R (R Z1629 u28 28) u64 64),Z2652,Z3615⟩,⟨(R Z988 u81 81),(R u101 Z1936 101),(R u63 Z2815 63),Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4150,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1230,(R u44 (R u42 Z2235 42) 44),(R (R (R Z3074 u28 28) u59 59) u64 64)⟩,⟨(R (R Z511 u76 76) u106 106),Z1513,Z2465,Z3352⟩,⟨Z793,(R (R Z1759 u97 97) u106 106),Z2675,Z3670⟩,⟨(R u85 Z1060 85),(R u101 Z1997 101),(R Z2884 u64 64),Z3883⟩⟩,⟨⟨Z157,(R Z1312 u28 28),Z2329,(R Z3180 u64 64)⟩,⟨Z621,Z1541,Z2562,Z3501⟩,⟨Z897,Z1810,Z2691,Z3776⟩,⟨(R u85 Z1109 85),Z2044,(R u57 Z2923 57),(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨Z290,Z1393,Z2369,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z683,(R u63 Z1569 63),(R Z2615 u59 59),Z3564⟩,⟨Z944,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2790,Z3823⟩,⟨(R u85 Z1167 85),(R u57 (R u42 Z2070 42) 57),(R u121 Z2939 121),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4104,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1205,(R Z2196 u59 59),(R u121 Z2976 121)⟩,⟨(R u65 Z441 65),(R u85 Z1488 85),Z2417,Z3321⟩,⟨Z763,(R u92 Z1644 92),Z2657,Z3619⟩,⟨(R Z1011 u28 28),(R u101 Z1941 101),Z2838,Z3866⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1248 57),(R u37 Z2278 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z529,Z1517,Z2485,Z3428⟩,⟨Z805,Z1775,Z2679,Z3713⟩,⟨(R u21 Z1077 21),Z2011,Z2888,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨Z177,(R u92 Z1328 92),Z2339,Z3193⟩,⟨Z645,Z1545,Z2567,Z3510⟩,⟨Z903,(R Z1817 u97 97),Z2696,Z3784⟩,⟨(R u21 Z1130 21),Z2048,(R u57 Z2927 57),(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨Z334,(R u92 Z1425 92),(R Z2380 u106 106),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z699,Z1580,Z2639,Z3570⟩,⟨Z956,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2794,Z3828⟩,⟨(R u85 Z1171 85),(R u121 Z2109 121),(R u121 Z2943 121),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4111,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1218,(R Z2219 u108 108),(R Z2998 u106 106)⟩,⟨Z455,Z1500,(R Z2434 u127 127),Z3326⟩,⟨Z775,(R u42 Z1726 42),Z2661,Z3649⟩,⟨(R u92 Z1020 92),(R u37 Z1961 37),(R (R Z2853 u117 117) u127 127),Z3875⟩⟩,⟨⟨(R u65 Z125 65),(R u121 Z1271 121),(R u101 Z2307 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z550,Z1521,(R u57 Z2490 57),Z3458⟩,⟨Z813,(R Z1791 u33 33),Z2683,Z3752⟩,⟨(R u21 Z1083 21),Z2026,Z2906,(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z1364 u28 28) u59 59),Z2343,Z3206⟩,⟨Z654,(R u63 Z1557 63),Z2588,Z3519⟩,⟨Z926,Z1850,Z2766,Z3791⟩,⟨(R u21 Z1142 21),Z2052,(R u121 Z2931 121),Z3945⟩⟩,⟨⟨(R Z352 u69 69),(R u92 Z1433 92),(R u63 Z2390 63),Z3304⟩,⟨Z721,Z1596,Z2644,Z3577⟩,⟨Z971,(R u37 Z1908 37),(R Z2802 u117 117),Z3833⟩,⟨Z1188,(R u42 Z2124 42),(R u57 Z2947 57),Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
