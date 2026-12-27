import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2517491 : Store4 := (node (node (node (node (node (lf 155653) (lf 1450033) (lf 123710025195735) (lf 3260777)) (node (lf 82209907429036952849072140) (lf 106115557073053) (lf 131957033582760) (lf 86871887822876)) (node (lf 6936696433977169445004) (lf 15503909063) (lf 1711436586065559612) (lf 117659019165736)) (node (lf 88859811084653856798556166) (lf 14027448465) (lf 3473719) (lf 14362173526))) (node (node (lf 4630585349) (lf 132503030800529) (lf 12986944728738600452128) (lf 3408249)) (node (lf 10182728842672787832836) (lf 106115691372719) (lf 132507057627309) (lf 10469965852)) (node (lf 35736342749209) (lf 745549) (lf 3293443) (lf 876596)) (node (lf 10920940892388331929608) (lf 14765555860) (lf 3293509) (lf 983140))) (node (node (lf 4764917767) (lf 1396146124410372118) (lf 13134550210374361710628) (lf 3383707)) (node (lf 100615985488007) (lf 141300197744817) (lf 62129856946225) (lf 131951999451166)) (node (lf 123705863954577) (lf 5436448781) (lf 3490077) (lf 12214829110)) (node (lf 1433773) (lf 6241869907) (lf 3277139) (lf 1433773))) (node (node (lf 11342520455) (lf 12685107355) (lf 1908841) (lf 1335320)) (node (lf 50029859676187) (lf 1614019) (lf 1007699) (lf 15033720928)) (node (lf 29139809902597) (lf 7449862223) (lf 3195179) (lf 819267)) (node (lf 12684992677) (lf 14832853149) (lf 3490145) (lf 12684992677)))) (node (node (node (lf 1106053) (lf 35737416572945) (lf 123710025097375) (lf 3285391)) (node (lf 1204243) (lf 4362592315) (lf 876643) (lf 10469408796)) (node (lf 1302559) (lf 127008023044231) (lf 7449862207) (lf 15771959336)) (node (lf 127005875314855) (lf 14027432081) (lf 3211583) (lf 14362312790))) (node (node (lf 10000343173) (lf 3959857203) (lf 1153045214564942032) (lf 3506553)) (node (lf 1237015) (lf 105015642808479) (lf 7584211047) (lf 92369580261406)) (node (lf 53330676293663) (lf 1679555) (lf 3514795) (lf 1015860)) (node (lf 101716168335497) (lf 12617996332616565440534) (lf 3227975) (lf 131956831289446))) (node (node (lf 13355786375) (lf 855785096552431766) (lf 13208364209916567371846) (lf 3539327)) (node (lf 819742003734659206) (lf 141300197695649) (lf 13577312604388730732592) (lf 426019)) (node (lf 123708011454621) (lf 100344827939109294114897932) (lf 3490079) (lf 123158187999296)) (node (lf 1532079) (lf 14967087323) (lf 3539287) (lf 1532079))) (node (node (lf 756683911430455428) (lf 68723839311931) (lf 66528037642343) (lf 12885426200)) (node (lf 120407194837147) (lf 1679557) (lf 679987) (lf 15436374118)) (node (lf 55528894275589) (lf 16040845519) (lf 3326251) (lf 1925187)) (node (lf 3288719399) (lf 14832738461) (lf 3342691) (lf 3288719399)))) (node (node (node (lf 1204359) (lf 91882494649641645491191824) (lf 1004422578034032798) (lf 3457393)) (node (lf 10134659219) (lf 4362592287) (lf 1941613) (lf 13087506460)) (node (lf 122606218076311) (lf 15637995657) (lf 210014103650366) (lf 12214255668)) (node (lf 8486322024707362447522) (lf 16174948497) (lf 3408193) (lf 15772418144))) (node (node (lf 13221601413) (lf 33538661834773) (lf 1153045214430625952) (lf 3375485)) (node (lf 47830836387863) (lf 1441187619047702576) (lf 7449927727) (lf 10603749406)) (node (lf 35736342732817) (lf 1794255) (lf 3522835) (lf 117659958689846)) (node (lf 6789194545579406164104) (lf 14899929238) (lf 3244363) (lf 16108052592))) (node (node (lf 13356032135) (lf 104465886920854) (lf 128108608413863) (lf 117657408552976)) (node (lf 1677910037) (lf 9445602264933595480224) (lf 141303419314353) (lf 12885426211)) (node (lf 303139) (lf 15906611405) (lf 3211559) (lf 15772155968)) (node (lf 3288703013) (lf 68725987057755) (lf 3244381) (lf 3288703013))) (node (node (lf 112710479126669) (lf 35738221977629) (lf 62129454227497) (lf 15033171992)) (node (lf 1286173) (lf 1630279) (lf 8389615707) (lf 16107044899)) (node (lf 1368103) (lf 53331750412305) (lf 3391797) (lf 16107724912)) (node (lf 7449468967) (lf 6510338127) (lf 3457381) (lf 7449468967)))) (node (node (node (lf 1597587) (lf 132503030833321) (lf 53332690051105) (lf 3506547)) (node (lf 29138736029715) (lf 4228309023) (lf 68727060930605) (lf 126454307012636)) (node (lf 18144022470681) (lf 127556637982856) (lf 3162371) (lf 14362001460)) (node (lf 26940786663461) (lf 6107586579) (lf 3522881) (lf 15435874404))) (node (node (lf 2617319431) (lf 1387141674136010772) (lf 59930430971941) (lf 3473789)) (node (lf 47832447049751) (lf 106115691421873) (lf 1080995317913600174) (lf 10604019742)) (node (lf 53330676293649) (lf 1053962173398220994) (lf 3490073) (lf 12214689846)) (node (lf 8560118009301034123400) (lf 8120885273) (lf 3490125) (lf 1925244))) (node (node (lf 13745036271621) (lf 4228358203) (lf 1071984270166769830) (lf 9664659472)) (node (lf 1677893641) (lf 565315) (lf 9445818464107209818288) (lf 1597603)) (node (lf 1351843) (lf 6376005711) (lf 3424553) (lf 14362001475)) (node (lf 7315234853) (lf 68725718491165) (lf 3244383) (lf 7315234853))) (node (node (lf 87420906365063) (lf 68723570810925) (lf 16175145191) (lf 1925144)) (node (lf 51129237020685) (lf 12027736546106338197510) (lf 8255135803) (lf 1015843)) (node (lf 56627600613383) (lf 12396644407632502292496) (lf 3522869) (lf 1597564)) (node (lf 12819226791) (lf 6376054863) (lf 3424615) (lf 12819226791))))) (node (node (node (node (lf 155655) (lf 62125695688745) (lf 123710025195679) (lf 3309933)) (node (lf 7674566190327676371080) (lf 105565801365676) (lf 1925227) (lf 10469269532)) (node (lf 8117288054694580748428) (lf 14430036103) (lf 14020088513050138345532) (lf 123156577386536)) (node (lf 88859811120685952352403462) (lf 132506252353743) (lf 3506487) (lf 15772336214))) (node (node (lf 2483200005) (lf 132504104607889) (lf 123710025212113) (lf 3424633)) (node (lf 10537312403) (lf 106115691372703) (lf 131957302050988) (lf 10469998620)) (node (lf 53328528793625) (lf 745551) (lf 3326211) (lf 1925172)) (node (lf 10920940892388331913224) (lf 1761367) (lf 3342661) (lf 1015908))) (node (node (lf 4765048839) (lf 1396149973036613654) (lf 13134568224772871192612) (lf 3408255)) (node (lf 118208171532423) (lf 106115557171361) (lf 62129856913457) (lf 10604183582)) (node (lf 123708011454623) (lf 6241755205) (lf 3522845) (lf 12885450816)) (node (lf 1532077) (lf 6376087635) (lf 3359063) (lf 1532077))) (node (node (lf 9731907717) (lf 104466222637210) (lf 62129454243941) (lf 11274616856)) (node (lf 10404224882845128286226) (lf 1630403) (lf 1007667) (lf 819235)) (node (lf 55528894308389) (lf 16040730831) (lf 3244331) (lf 1597540)) (node (lf 11611185293) (lf 15101305037) (lf 3514795) (lf 11611185293)))) (node (node (node (lf 1204357) (lf 62125695639569) (lf 122610245099679) (lf 3342703)) (node (lf 1543675923) (lf 35738356211743) (lf 1007723) (lf 100066027552796)) (node (lf 86441664234464075638292494) (lf 8486466157489704943750) (lf 210014909087838) (lf 131952670539816)) (node (lf 127004935774343) (lf 132506252353741) (lf 3309887) (lf 15033204832))) (node (node (lf 11074084997) (lf 3557187603) (lf 1013431976714698912) (lf 3539321)) (node (lf 30238247673875) (lf 864796144299262110) (lf 7584211023) (lf 10603626526)) (node (lf 18143888220177) (lf 1794253) (lf 3547567) (lf 105565330604086)) (node (lf 128105521160359) (lf 122609976533143) (lf 3293511) (lf 15436021862))) (node (node (lf 10134610055) (lf 104465954168998) (lf 13208364209916567371814) (lf 9663873040)) (node (lf 963857191810515078) (lf 7121298999747529801888) (lf 132507192107241) (lf 1335348)) (node (lf 123708011454609) (lf 14027432133) (lf 3522847) (lf 12885721152)) (node (lf 1925295) (lf 14967070875) (lf 3359067) (lf 1925295))) (node (node (lf 24740957921293) (lf 68723570860085) (lf 62129454243881) (lf 548888)) (node (lf 120407060603027) (lf 13758931077) (lf 1666398938913718322) (lf 1925155)) (node (lf 88255274378863047984037892) (lf 14966972559) (lf 3178801) (lf 1597547)) (node (lf 4228259887) (lf 1826911) (lf 3375461) (lf 4228259887)))) (node (node (node (lf 1335431) (lf 106114751783081) (lf 1843297) (lf 3482023)) (node (lf 10403111059) (lf 4228341815) (lf 68727060930661) (lf 117658213859356)) (node (lf 8191210140627843104918) (lf 14027366537) (lf 141303419248833) (lf 12885426228)) (node (lf 8486285992611741450374) (lf 132506252353681) (lf 3440961) (lf 131956428636256))) (node (node (lf 11074183301) (lf 1387141674136125476) (lf 6913040483) (lf 3391869)) (node (lf 30238247673863) (lf 1441187619047702560) (lf 7449731119) (lf 13087522846)) (node (lf 53330676293661) (lf 1925327) (lf 3178773) (lf 123157516910646)) (node (lf 8560118009301034123428) (lf 14430027926) (lf 3260747) (lf 983147))) (node (node (lf 1122313) (lf 106115288719529) (lf 131407143297191) (lf 123154966773776)) (node (lf 2214797335) (lf 9445602264933327044768) (lf 9445818464107210014928) (lf 12886237248)) (node (lf 319523) (lf 8707854109071898083468) (lf 3227943) (lf 131954281152576)) (node (lf 4094042157) (lf 68725718605853) (lf 3277149) (lf 4094042157))) (node (node (lf 918828891648401540) (lf 68723839311925) (lf 66527500738601) (lf 819224)) (node (lf 18143888236565) (lf 56630687948871) (lf 8389615675) (lf 16107462768)) (node (lf 30239724216359) (lf 62127843434513) (lf 3424565) (lf 983107)) (node (lf 7449600047) (lf 6510338079) (lf 3539301) (lf 7449600047)))) (node (node (node (lf 873787397950718084) (lf 132504104607917) (lf 6510338081) (lf 3539315)) (node (lf 29139004465171) (lf 4228243487) (lf 68726792429645) (lf 10469859356)) (node (lf 18144022470673) (lf 127557309087880) (lf 3187075) (lf 15033172020)) (node (lf 57727649128485) (lf 12470404365078690807826) (lf 3547567) (lf 876644))) (node (node (lf 4764803079) (lf 1499191) (lf 59930162274341) (lf 3506557)) (node (lf 100615985488019) (lf 106115691389105) (lf 1076488969238724782) (lf 126454441230366)) (node (lf 88521357631633) (lf 1679437) (lf 3522841) (lf 15772074038)) (node (lf 8560118009301034107016) (lf 8120967193) (lf 3178833) (lf 16107110512))) (node (node (lf 22541666164741) (lf 4094124083) (lf 127558852591782) (lf 10469212184)) (node (lf 10330320810210796666888) (lf 581699) (lf 9445818464106941382832) (lf 14362001443)) (node (lf 1368227) (lf 7449747535) (lf 3457321) (lf 14362894422)) (node (lf 7315365933) (lf 12839366271999406604316) (lf 3318163) (lf 7315365933))) (node (node (lf 113810124972175) (lf 68723570810909) (lf 132506789404841) (lf 16107044888)) (node (lf 51131384569877) (lf 14430101703) (lf 68726792364093) (lf 1335420)) (node (lf 56628540203047) (lf 12396716465226540220432) (lf 3359031) (lf 123159664394326)) (node (lf 11745419407) (lf 6376054815) (lf 3457383) (lf 11745419407))))) (node (node (node (node (lf 286739) (lf 26941055115281) (lf 123710025162959) (lf 3342701)) (node (lf 7674638247921714299016) (lf 103916332482716) (lf 893035) (lf 10940022812)) (node (lf 8117414157133615939732) (lf 15503777927) (lf 14020088513050138345532) (lf 11275108392)) (node (lf 100617059377319) (lf 15101206733) (lf 3522871) (lf 131955757547606))) (node (node (lf 4630683653) (lf 8855234388183685070992) (lf 141302345490653) (lf 3449251)) (node (lf 10537312389) (lf 106115691307167) (lf 130307833036972) (lf 10603487262)) (node (lf 35736342749201) (lf 12175328519692063703106) (lf 3350935) (lf 16107044916)) (node (lf 101716705222823) (lf 6376054867) (lf 3162439) (lf 15435915366))) (node (node (lf 10134560903) (lf 105015777091735) (lf 13134568226422339960868) (lf 3441023)) (node (lf 118209782210711) (lf 106115557105825) (lf 13577312605488510992464) (lf 10604216350)) (node (lf 106113677893777) (lf 7315497029) (lf 3359007) (lf 13087801408)) (node (lf 1925293) (lf 6107586587) (lf 3408215) (lf 1925293))) (node (node (lf 11342520453) (lf 1548349) (lf 66527500755045) (lf 426008)) (node (lf 10404369013426366930962) (lf 1613893) (lf 811091) (lf 1335396)) (node (lf 55528088969221) (lf 14966972615) (lf 3260715) (lf 15435874371)) (node (lf 15906218149) (lf 15101304989) (lf 3539297) (lf 15906218149)))) (node (node (node (lf 1335429) (lf 62126769446929) (lf 122609976598687) (lf 3375473)) (node (lf 5570207763) (lf 4362592311) (lf 1941739) (lf 105563585773596)) (node (lf 86441664369572614550798358) (lf 15637995717) (lf 210014909087806) (lf 11275272232)) (node (lf 127005875298439) (lf 16175079633) (lf 3350935) (lf 126458870415456))) (node (node (lf 13221568645) (lf 3691405331) (lf 1153045214564941984) (lf 3187075)) (node (lf 47830433718291) (lf 1581121) (lf 7584210991) (lf 100066161770526)) (node (lf 35736342732825) (lf 1925325) (lf 3383707) (lf 12214362166)) (node (lf 101716168319113) (lf 14899929286) (lf 3162443) (lf 15436054630))) (node (node (lf 11208417415) (lf 104465954168982) (lf 13208337187768711561254) (lf 9663963152)) (node (lf 963870386419851410) (lf 9445602264933595545776) (lf 141303419363505) (lf 12214255651)) (node (lf 864779649745649808) (lf 14832771277) (lf 3227941) (lf 126456722931776)) (node (lf 1053944579064430754) (lf 122060556427418) (lf 3440987) (lf 1053944579064430754))) (node (node (lf 42333143965709) (lf 68723570860061) (lf 66527500754985) (lf 1597464)) (node (lf 837756402579759250) (lf 1613957) (lf 25233924200) (lf 1335403)) (node (lf 95119098552453) (lf 8781650092566125265038) (lf 3326257) (lf 1925315)) (node (lf 7449485359) (lf 6510338139) (lf 3391845) (lf 7449485359)))) (node (node (node (lf 1597575) (lf 132504104607919) (lf 6510338141) (lf 3359091)) (node (lf 84672462880915) (lf 4228341791) (lf 62129722662989) (lf 123155772080156)) (node (lf 8191210140627843104910) (lf 127557309087940) (lf 17248944320) (lf 548916)) (node (lf 8486322024707295297670) (lf 6107619411) (lf 3473729) (lf 15033368672))) (node (node (lf 13221666949) (lf 1387141674136125460) (lf 106993846205060452603936802) (lf 3416479)) (node (lf 47830433718279) (lf 1441187619047604256) (lf 110620845065368920025317422) (lf 117658348077086)) (node (lf 35736342700049) (lf 1794243) (lf 3375385) (lf 12214632502)) (node (lf 8560081976655523119240) (lf 8120967255) (lf 3293515) (lf 1925240))) (node (node (lf 13745036271623) (lf 12886417590) (lf 130857454854342) (lf 126453501706256)) (node (lf 1677910025) (lf 9445602263833815416992) (lf 9445818464107210014896) (lf 1597475)) (node (lf 417827) (lf 1695823) (lf 3375401) (lf 12885884992)) (node (lf 7315267629) (lf 68725987057741) (lf 3342685) (lf 7315267629))) (node (node (lf 918828892453707908) (lf 68723839311917) (lf 66528037642281) (lf 15435874328)) (node (lf 51129505521685) (lf 47834057990151) (lf 1007707) (lf 983075)) (node (lf 56628003282983) (lf 62128917192781) (lf 3473717) (lf 1597560)) (node (lf 7449468943) (lf 6376087639) (lf 3359079) (lf 7449468943)))) (node (node (node (lf 1089541) (lf 106114751733905) (lf 6510321745) (lf 3252619)) (node (lf 29139004497941) (lf 96111964126363120197550110) (lf 68726792429613) (lf 15771861020)) (node (lf 35736342749213) (lf 127557309071496) (lf 3227907) (lf 819252)) (node (lf 10920940892388331929636) (lf 1810629) (lf 3178821) (lf 1925220))) (node (node (lf 2617368583) (lf 1396149973036711974) (lf 13134568226422340206660) (lf 3539325)) (node (lf 118208171532435) (lf 106115691389089) (lf 1974385) (lf 10604077086)) (node (lf 106113677910173) (lf 5436448837) (lf 3277083) (lf 131953610063926)) (node (lf 385069) (lf 1794139) (lf 3211601) (lf 16107143280))) (node (node (lf 22541666230281) (lf 94905178124558541550665754) (lf 1071984270166769830) (lf 10603446296)) (node (lf 1269787) (lf 680003) (lf 9445818463007429755056) (lf 14362632278)) (node (lf 29140078370853) (lf 6375989319) (lf 3522857) (lf 15033172035)) (node (lf 11879686285) (lf 15101305051) (lf 3342687) (lf 11879686285))) (node (node (lf 783713206245908614) (lf 68723570745373) (lf 15638257833) (lf 983064)) (node (lf 85837127663781805736280084) (lf 15503843527) (lf 1711436586065690716) (lf 100066832859176)) (node (lf 56628540137479) (lf 15101206735) (lf 3408183) (lf 14362116182)) (node (lf 16040452263) (lf 6375989279) (lf 3178857) (lf 16040452263))))) (node (node (node (node (lf 9518817198302440767492) (lf 62125695672361) (lf 123710025162911) (lf 3211631)) (node (lf 7674638256168252850312) (lf 1564735) (lf 909419) (lf 92369446043676)) (node (lf 8117414157133615890572) (lf 127008023109831) (lf 1711436585126035516) (lf 126455112319016)) (node (lf 100616656707719) (lf 16174948557) (lf 3522875) (lf 14362280022))) (node (node (lf 4630814725) (lf 3691421747) (lf 123710025212065) (lf 3473785)) (node (lf 85771907383428) (lf 105015911309471) (lf 1957999) (lf 10940039198)) (node (lf 53328528793617) (lf 1695949) (lf 3416479) (lf 983092)) (node (lf 97318121824393) (lf 6376054807) (lf 3211591) (lf 15772467302))) (node (node (lf 11208302727) (lf 105015642742935) (lf 1892455) (lf 3473791)) (node (lf 118209782145159) (lf 106115288670369) (lf 13577312605488510992432) (lf 11275624488)) (node (lf 123705863938193) (lf 7315628109) (lf 3408159) (lf 117660629778496)) (node (lf 1433763) (lf 104576584825608357357961242) (lf 3490135) (lf 1433763))) (node (node (lf 11342585993) (lf 35738222026805) (lf 57731273498665) (lf 12214255640)) (node (lf 87421711769747) (lf 1459208065340948484) (lf 811059) (lf 15435874339)) (node (lf 55528894341157) (lf 16040714439) (lf 3309867) (lf 15436636262)) (node (lf 15906349229) (lf 123709890863261) (lf 3195235) (lf 15906349229)))) (node (node (node (lf 1597573) (lf 91882494582086001678942224) (lf 1008928926708908190) (lf 3408241)) (node (lf 82814444134824463330082835) (lf 4362592303) (lf 1958123) (lf 10469531676)) (node (lf 88521357615255) (lf 13356277897) (lf 210014908956734) (lf 11275305000)) (node (lf 6715398561535624495238) (lf 15101206673) (lf 3375425) (lf 15033262176))) (node (node (lf 10000375941) (lf 33538661834789) (lf 1153045214564843680) (lf 3219847)) (node (lf 30238650343447) (lf 35738356260913) (lf 7449927759) (lf 105563719991326)) (node (lf 53328528777241) (lf 1695939) (lf 3457297) (lf 13087719478)) (node (lf 101716705222793) (lf 122060220711062) (lf 3195211) (lf 16107044971))) (node (node (lf 13355901063) (lf 101167352037526) (lf 13208364209916567142438) (lf 9664102416)) (node (lf 963870386419851398) (lf 9445602264933595545760) (lf 141303419347177) (lf 12215148598)) (node (lf 1335331) (lf 15906513101) (lf 3162407) (lf 12885778496)) (node (lf 1417261) (lf 1810525) (lf 3178845) (lf 1417261))) (node (node (lf 95118293082253) (lf 35738221977645) (lf 66528037642341) (lf 14362001432)) (node (lf 981871590655615122) (lf 13758931077) (lf 1024123) (lf 1925283)) (node (lf 94569074278532) (lf 1712209) (lf 3375413) (lf 16107044931)) (node (lf 4228243495) (lf 6510338135) (lf 3424613) (lf 4228243495)))) (node (node (node (lf 1335443) (lf 106114751766697) (lf 53332690051153) (lf 3391859)) (node (lf 1220629) (lf 4228309039) (lf 68727060930637) (lf 10469802012)) (node (lf 1318945) (lf 114362498449544) (lf 17248813248) (lf 1597492)) (node (lf 1384489) (lf 5839151123) (lf 3506497) (lf 15033401440))) (node (node (lf 1105927) (lf 1387137825643986964) (lf 59930430972003) (lf 3441021)) (node (lf 47832447000599) (lf 1441187618913386528) (lf 132507192058063) (lf 123155906297886)) (node (lf 53330676293657) (lf 1925339) (lf 3408153) (lf 126456051843126)) (node (lf 8560118005452542083208) (lf 6510272537) (lf 3342667) (lf 1015915))) (node (node (lf 22541666164743) (lf 12886417576) (lf 130857454854310) (lf 15771762704)) (node (lf 2214797333) (lf 1597507) (lf 8892402629997261095088) (lf 1335363)) (node (lf 811043) (lf 5436465223) (lf 3408169) (lf 12885917760)) (node (lf 4094009381) (lf 68725987057693) (lf 3211615) (lf 4094009381))) (node (node (lf 17043571204103) (lf 68723839311901) (lf 13282160193960349040680) (lf 876568)) (node (lf 51131384602653) (lf 12027664488512300269574) (lf 1007675) (lf 1335416)) (node (lf 56628540153895) (lf 12396716473473078771788) (lf 3506485) (lf 1015875)) (node (lf 11879702695) (lf 6376087583) (lf 3408231) (lf 11879702695)))) (node (node (node (lf 1409359877) (lf 132504104607913) (lf 6510321697) (lf 3375481)) (node (lf 29138736029701) (lf 106115691405495) (lf 110016382146554406048989228) (lf 131951865233436)) (node (lf 18144022437905) (lf 647245) (lf 3252619) (lf 15435874356)) (node (lf 10920940888539839889416) (lf 1613973) (lf 3227973) (lf 16107044964))) (node (node (lf 2617434119) (lf 1396149973036711958) (lf 13134568226422340206628) (lf 3359103)) (node (lf 118209782145171) (lf 106115691323553) (lf 62129856946281) (lf 15771877406)) (node (lf 123705863954589) (lf 6241787981) (lf 3293467) (lf 12214796342)) (node (lf 10994736881380318609442) (lf 6376104027) (lf 3227987) (lf 1015928))) (node (node (lf 9731907719) (lf 12819341499) (lf 130857387475110) (lf 286744)) (node (lf 32437673631771) (lf 811075) (lf 1007715) (lf 15033172003)) (node (lf 55528357437477) (lf 7449731143) (lf 3162411) (lf 15033983072)) (node (lf 15906250925) (lf 123709890977949) (lf 3408225) (lf 15906250925))) (node (node (lf 927837191354310790) (lf 106115557187741) (lf 16175145129) (lf 1015832)) (node (lf 85837127663781805736230924) (lf 13893165191) (lf 1711436586065690684) (lf 13087604776)) (node (lf 88858040197222780681601030) (lf 16174948559) (lf 3424567) (lf 126458199326806)) (node (lf 16040583343) (lf 105784551419033653416149022) (lf 3211625) (lf 16040583343))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa643e0c4ef0a1d 0x7840f181008f87 0x786270850e8203 0x183c0f1c6350bd9) (w 0x1f1632085c28bdb 0x1f0a3e3c6410af5 0x18d431947c987e6 0x14323e6c5df0f97)) (q (w 0x89c11f47cf8952 0x18fa3e9c0b90fa3 0x1f5e31887d58c82 0xfec3ecc5010a1e) (w 0xbec1d747db89de 0x1f2c30747dd880a 0x1f8626284fd0fbf 0x9c43f1c09d0469))) (q (q (w 0x10cc22447e589d2 0x18fc320861e8fcf 0x1b0c0a187548fd3 0x18d42c847eb8f2a) (w 0x1fbe31785ae8fdb 0x13aa3f8c38d0851 0x143a30ac52d0c2a 0x1fce2c7852d0c7e)) (q (w 0x15ba2b9c6250ae5 0x94c33447f58f8e 0x116a3fbc6670cc6 0x19bc33183010312) (w 0x17823fcc6670cea 0x1fb42b845e18bc6 0x198c23e87f88ff7 0xc041d947f98cea)))) (q (q (q (w 0x1ffe277850a8ffb 0x1432400c01f046d 0xc0c1d7480389de 0x13bc146850e900b) (w 0x2026320858e900f 0x18c2405c4650f15 0x1f1c2c7480d8c82 0x204610b81cc901f)) (q (w 0x8f2409c2e90741 0xe34218457b8af6 0x205e1138236902b 0x17d440cc6410c19) (w 0x14a629485409037 0x16d22a0c6350c1d 0x6fc19285670bb6 0x207e181801a903b))) (q (q (w 0x15a60df85250ad1 0x20862b886350c41 0x15c2411c4e70881 0x1dd400d48258c6a) (w 0xc0c1d947758dee 0xfa405183a0904f 0x11bc339482985d2 0x202431f482b8cf6)) (q (w 0x12a423187e0905b 0x19ca417c4ef0926 0xb8c40f44438886 0x5640ad81b6903f) (w 0x20ce31286229063 0x20de27688358b26 0x10044024839856a 0x20f632085f49077))))) (q (q (q (q (w 0x143a41fc4f50a1d 0x159c0df484189c6 0x18fe40c863e8acf 0x206623e818b0371) (w 0x136a421c3670975 0x3ac1e648458a26 0x212610f84da908f 0x15c411f85270af9)) (q (w 0x6a425c817044e 0x1b3a359c6a70d66 0xaca426c15b049e 0x15cc31b480f901e) (w 0x9ec28082350ae7 0x213e277809d07ae 0x1402428c6250c6d 0x215611c88538ae6))) (q (q (w 0x164442bc28d0565 0x89c11a85710a4e 0x216e1eb850090b3 0x140242ec3e91025) (w 0x13bc27f485f89de 0x1f6627787d890c3 0xaca431c28d0479 0x203c11e48658b1e)) (q (w 0x1fb43194867851a 0x164a434c2b30fdb 0x17222acc5590c4a 0x164e2c283a90a56) (w 0x12d419287ef0c0d 0x1914312857e8b93 0x158c30e851c8aff 0x89c119486b800e)))) (q (q (q (w 0x21be26f843e90db 0x8f2296c52d0af5 0x1494291457b844e 0x14962f185c68a47) (w 0x13f22e3c1630339 0xa7c167487189de 0x21d6434850090e7 0x8d43fdc7fb0565)) (q (w 0x136c0ef84d290ef 0x13fa43cc4d3094a 0x14ac29d47ed8fda 0x147c28e80068a77) (w 0x7e40fb82cc8a3b 0xb361a284fc83f3 0x161228fc52b0ab9 0x14ac2bc455d8a56))) (q (q (w 0x161643581be8a57 0x10f22b1c563037d 0x16c4192486b89be 0x184630986108b63) (w 0x1a121c0af0485 0x90a28cc51b0a32 0x184c2ad42438532 0x149c319885e8a37)) (q (w 0x215e42b85910ab7 0x9022e1c8090b85 0x39c0824809844e 0x21f6271850090f7) (w 0x15c4319887f846a 0x39c04a45278a4e 0x13bc28145718146 0x18ec2bb887e8a07)))))) (q (q (q (q (q (w 0x21fe07481048c77 0x13f2440c7fb0465 0x9e427f48838926 0x1fbc2eb48858932) (w 0x98414145d7864a 0x142c31f84c684c3 0x1fbe25682030507 0x10aa443c7f50469)) (q (w 0xb941d04889880e 0x9dc09682b69117 0xfec148850e911b 0x2246273843e911f) (w 0x15e42f78893846e 0x18f431b859b0c4a 0x136c1a784d48af3 0x5c00980ca869f))) (q (q (w 0x225e254850a912b 0x226606f80e11039 0xc5c18c838d0901 0x227631286449137) (w 0x70e0e081c30555 0x227e00580090195 0x13fc450c8510bdd 0x229620283ac9147)) (q (w 0xeca453c4010759 0x2fc3ba48a9817e 0x22b626f84fc9157 0x9fe13f82810399) (w 0x13fc2fac80d0be9 0x203621984930896 0x22be0278051049d 0x22c625784b11039)))) (q (q (q (w 0x203627784a91019 0x131a459c3fb0f85 0x12a422448b58bda 0xb54150827e916f) (w 0x9fc43948b985a6 0x22e410d8215039a 0x22ee25484c690e7 0x10c245ec4df0891)) (q (w 0x18942f748bf870a 0x1414450843e8bdf 0x17e20afc49d02be 0x184c2fd4505913a) (w 0x2276203842e8bf7 0x10ba0afc27d02bd 0x10b2460c383080a 0x13fa461c40107be))) (q (q (w 0x114412748c58926 0x184c2f844518766 0x231e1e783a08be3 0xa7c150821b0399) (w 0x188a16ac2cf05aa 0xbc4226462390a2 0x148c00348518866 0x3fc03588988a47)) (q (w 0x1e7a035c11b01fa 0x93a464c47508e6 0xa443ed418d831a 0x232e0fe824a8fb7) (w 0x131a466c4330895 0x16622a0c6330a82 0x10cc22645998b36 0xe3423c831a8c67))))) (q (q (q (q (w 0x33c00880cc919f 0x33e31285f8819b 0xa160e081c90509 0x233a2a5c59b0a95) (w 0x13bc44745f9860a 0x6460ad81908c4b 0xc2a25dc48f0975 0x56c0c7430b85c6)) (q (w 0x6560ad8194831f 0x12e20c9c15b0325 0x123425144b9891e 0x129624684a48947) (w 0x210a0acc15902dd 0x121424f416f891e 0x5fe0a9817e893f 0x6020c1c1530305))) (q (q (w 0xb741cd418182a6 0xbde16d82f68737 0xb9a17cc2db05f1 0x121c25a42e785b2) (w 0x10d62448434896b 0x20620b5c15102d5 0x118c406448980c2 0x206624388b0901b)) (q (w 0x23a003c521000d 0x157c0df408f8a62 0x14c62b081be8a43 0x9720dfc565037d) (w 0x16b4192425d8b0e 0x15862d783248abf 0xc922b2c5b30649 0x16dc19245878b6a)))) (q (q (q (w 0xd262dc8348864b 0xe6a2d6c5bf0735 0x172c1e3439b8b82 0xf1e2e683c68b5f) (w 0x10d22d9c5e90869 0x185c27544358bce 0x16de30d84ea8b6b 0x1512275c61909d5)) (q (w 0x19042d745458c82 0x16d631a85b48b5f 0x14e2297c6130a5d 0x178c2a445398bc6) (w 0xd262f183488a93 0x23a2a1c59b0a85 0x166c12e408f8b36 0x153e316854e84bb))) (q (q (w 0x14822cdc62d0b49 0x18b42af45218c5a 0x14c631785308abf 0x10d22b0c62f0ac1) (w 0x18742a644358c5e 0x154e30e85528a9b 0x16a22cfc61d0b3d 0x18742d645a58c3a)) (q (w 0x16b630486008b53 0x15920dfc609037d 0x176c29f45658c12 0x16862ed85a08a7f) (w 0x1a2d5c5db0b55 0x176c2c340078bb6 0x15b62c6856c8b0f 0x6a2c6c76d0035))))))) (q (q (q (q (q (q (w 0xb8400d432f865e 0x16e636a801a85c3 0x6a2dfc76b0035 0xb8c00d42d785ae) (w 0xca6194801a85c7 0x6a19ac3350035 0x1d8c00d45c18dfe 0x17363a2801a8b97)) (q (w 0x6a2edc7790035 0x1d6c00d45e38ee2 0x17a6397801a8bcf 0x6a300c7670035) (w 0x1d7c00d46098cda 0x185e38b801a8c27 0xce200dc6910035 0x1b6419c40198032))) (q (q (w 0x3e00783388c33 0x186200ac0150671 0x1bbc2c643398dde 0x53e0a785b88b1b) (w 0xb5a2dcc6ed0b7d 0x55c2d942d78dae 0x10d60ab84348b67 0x172a2dfc6c70b81)) (q (w 0x1b4c2e645c18dca 0x173637d85da8b97 0x179a2edc6f30bc5 0x1b3c2f445e38dba) (w 0x17a637486008bcf 0x184a300c6610c11 0x1b2c30b46098dc2 0x6e342801a8c27)))) (q (q (q (w 0xada30bc1631125 0x58c2224619906e 0x58c41182328c37 0x18b614888388c3b) (w 0x18be13882730d45 0x18d611582290b09 0x187641281e30c39 0x3c00a80190ee9)) (q (w 0x224411946418f6a 0x18f431b852b0bde 0x58c238849309fe 0x19242ae823e8cdb) (w 0x2e411382991166 0x1b3e14c87d28d23 0x89c27688210469 0x13b441a82b28dab))) (q (q (w 0x1c7a36cc2910daf 0x1c7236ec7250952 0x1ea2377c72508de 0x115a37fc46508de) (w 0x17c421f47178312 0x19b411984df0aea 0x138c249816308e2 0x129c286466d8cda)) (q (w 0x5942ce82e68e5f 0x22b421f41658abe 0x16123a2c1e30f96 0x14720bac17502f2) (w 0xfb441f475b8156 0x1d8e0bb88cc8ebf 0x8b6055822d047d 0x1d9e23a84710f41))))) (q (q (q (q (w 0x14423b5c0c50761 0x1902288c29907e6 0x22da3b6c40d0816 0x642e547718866) (w 0x143a3bcc00f002a 0x10fc37147d3852a 0x1d6a410c15102ae 0xc0434c40b38166)) (q (w 0x208e057823e8eb7 0x10f2402c0c31009 0x13fc3db48358926 0x231241bc4850916) (w 0x30c413483989de 0x210e2798500907f 0x1dd2447c49310e1 0x22aa448c0bd0186))) (q (q (w 0x7b42864893818e 0x3141d948ab83d6 0x844290856a915b 0xdec2af85ba9163) (w 0x233e18083ac86f7 0x234617385230b45 0x1132469c2d9004a 0x7a446640418082)) (q (w 0x17c431348d583da 0x10601f80408be3 0x10f246bc33d05cd 0xd1c22248d98866) (w 0x121c28548db8686 0x13dc28748dd8916 0xc0422a48df8512 0x238e219804091c3)))) (q (q (q (w 0x13fa472c2890565 0x8c0cf486b90d6 0x6400a85c091cf 0x31412848e9801e) (w 0x1de63a8877891d7 0x1432476c3f10a1d 0x6417148ef89ee 0x161c301849e91e3)) (q (w 0x23ce30584b48c07 0x178a134c26911c9 0x1e0c00c800f002a 0xad42ac81a091cb) (w 0xad644983b08343 0xc0c2acc0c70765 0x23de2cc82b291eb 0x67a3f9c7f30565))) (q (q (w 0x143a47cc25102e2 0x237c40e48fb8c92 0x22443b683ae91bf 0x13f4450843c91fb) (w 0x8fa450c49b067a 0xd7c22648ff8526 0x5dc21984670ec6 0x240e2fb844c9203)) (q (w 0x11e4482c3010635 0xdfc1c38640920f 0x242e2bf87c89213 0x21d2434c86910bd) (w 0xaca43ac3d704ee 0xfb42d847ed8fda 0xbf422e43ed87e2 0x14b42aa445d896e)))))) (q (q (q (q (q (w 0x243629c80da8a5b 0x243e10d82150399 0x23c617d830311e1 0x1ec400c80150bb5) (w 0x163c3e3823e9223 0x2456175831c9227 0x245e17d840d0759 0xb618d802d0629)) (q (w 0xc5a48cc045062d 0x246e03182eb0712 0x10fc4668199098d 0x10c17b491d8c22) (w 0x24860be8240923f 0x159c2b180070166 0xd6c1ab84489247 0x249e2098516924b))) (q (q (w 0x10ba494c27309fd 0x190a495c40906fa 0x13bc141492d8b6a 0xd9418542838952) (w 0x1f363e6842086cb 0x24be382846f0e15 0x1f661eb827b0fb1 0x1440fe84530325)) (q (w 0x232e0ff88ca88a7 0x20d2498c04d0325 0x18fc26248358866 0x64a31fc4a9112e) (w 0x24ce12481f783ee 0x143249ac38d09b9 0x118c21f49378a0a 0xb2421549398866)))) (q (q (q (w 0xb26202837d0852 0x8fa49dc4ef0eed 0x13bc2da493d851a 0xbb41d0493f8c42) (w 0xeec3ae4941814a 0x25161dd866a9287 0x251e27685f10879 0x252616f82d908de)) (q (w 0x252e0a3838f0855 0x21924a4c4931291 0x45c277828d0c2a 0x89c16f82dd0856) (w 0x24fc276486584e6 0x10141be842a927f 0x6400782d6929b 0x13b42ad8620929f))) (q (q (w 0x254631084ec8ab7 0x254e28989490edd 0x1ff404981110191 0x25562328765119e) (w 0x13b4310893b0b69 0x1d644aa82dd05be 0x1cb4113866b0772 0x1d6249dc7610e2a)) (q (w 0x14ac2f949558772 0x256617d83b292af 0x256e30a856f0469 0x1dca411c2271045) (w 0x244c159493b9276 0xb6c05b83a892bb 0xa64411495f85ba 0x1d6420386b112c3))))) (q (q (q (q (w 0x16dc292855d12be 0xb7c16e822709d6 0xec2275c3eb09de 0x160a027c3ad009e) (w 0x17b426245258a92 0x89c11a4549887a 0x17b613882348b07 0x19aa4a2c9450ee5)) (q (w 0x101c077495f8772 0x149411f49638796 0x203c411410d821a 0xa2c090871504e6) (w 0x101c402428b8d62 0xee43ac828b0a4b 0x1d743b987770cd6 0xa2e396893b128a))) (q (q (w 0x440668963009d 0x203e49d89450eba 0x203c088880512a9 0x44649d87730cd6) (w 0x2012407c83b12a9 0x3bc1dc875912c6 0x19ac0088111101e 0x24ec3b989450eba)) (q (w 0x203e29289548223 0xc0c1d784eb0e29 0x20ee33583b90eb2 0x5427583850855) (w 0x1da41f2894d0e2a 0x13a275c7770292 0x19ac06684eb0796 0xa2c3a181111076)))) (q (q (q (w 0x1dcc4a2875d0eee 0x19ac407893b0e5a 0x24ec3b989450eba 0x44609082b2819b) (w 0xa2e41e861f09d9 0x13ae3b48015129d 0x19ac1dc88cf0eb1 0x1d9425b8879084a)) (q (w 0x1024215442588ca 0xb7c16e893e901f 0x1ddc4a487609077 0x1da421287609277) (w 0x11841f183dd09d6 0x1ddc49d876f1076 0xdf42754425844e 0x1096212834d07ba))) (q (q (w 0x1d6441dc2fb0759 0x1b3a49dc66b0772 0x1ac43ac80b90b26 0x24ec1f58409080a) (w 0x2e638a82dd05b6 0xb74277892d0f85 0x101c358877705be 0x89c1f5895f0eb2)) (q (w 0x1d0a2c9c72d0e2a 0xe2c432842912a6 0x13ac3b089490ede 0x109405c8593079a) (w 0x1ddc066872d0e2a 0x336113893c8173 0x1dca212c4630ee1 0x9cc11940b98172)))))))) (q (q (q (q (q (q (q (w 0x164e054823e89d7 0x2e63b980b91285 0x19aa358c2fd0635 0xa1c12840b98172) (w 0x1cb61c6831c8d9f 0x11323b8c3e31025 0xf24207477782e2 0x24b613886d890cb)) (q (w 0x103a49dc189049d 0xb6c45b493d8656 0x3ac04a42db85be 0x22de16d876e81d7) (w 0xc5a49fc2730565 0x84c408406380c6 0xd9c024830a9023 0xc924a1c315063a))) (q (q (w 0x20724a2c347077e 0x5fa4a4c293052e 0x253e224844d03e2 0x3c00a80190c01) (w 0x3c48849538cf2 0xa40d849118f62 0x18d411a40338066 0x13bc13d885a8c6b)) (q (w 0x5440aa84ea90b7 0x1b2413987fb09d7 0x255606286a48ff7 0x13b24afc3bb0cbd) (w 0x197a4b1c51b0c4e 0xaca4b2c6f50772 0x1740cf4967823a 0x5540a9886292d3)))) (q (q (q (w 0x5400c814e92d7 0x257c37a414f801e 0x25b623286e292bf 0x20824b7c57f0a19) (w 0x20822f8c4ed0be2 0x1b22410c6e30926 0x11bc41044eb89d6 0x11bc37148218dc6)) (q (w 0x5b40dd49718de2 0x25ce23a84ec8377 0x2542445c0971115 0x1bac0a74975904a) (w 0x1a941c9889c829f 0x45c098811d0c9a 0x1b6c36482710566 0x17c437a464d92ca))) (q (q (w 0x129c10084d48be3 0x1184248850b056e 0x13b427f8415083e 0x1b2413984ef10be) (w 0x18842c8856f0faa 0x13ac295863d104a 0x13b226ac6f90dea 0x13ac412862112da)) (q (w 0x1ff2375c6f90dea 0xf6c326829112aa 0xd1c1e085a90ba2 0x217c27f86150d9a) (w 0x140aa84ef12d6 0x9cc4b286db02ae 0x16442b787c70d92 0x13ac295863d104a))))) (q (q (q (q (w 0x1b9c26a86df0df2 0xf740a740058dd6 0xe2c0a7415787c6 0x230421684310802) (w 0x23040ab89650db6 0x257c36f89650db6 0x129c24884d2829f 0x13b428584ff08c2)) (q (w 0x1f541c683eb09de 0x18f441286210ade 0x1a0c13d82330a56 0x257c36f814f0292) (w 0x54437c80050da2 0x160aa86c90dea 0x14214883b02ad 0x1b6c4af86df071a))) (q (q (w 0x78c410400592ca 0x1bc437c86f50c42 0x11bc276414f800a 0x1bd400286f10dc6) (w 0x141444b4005829e 0x1b8c24985f0829f 0x144c4b886f90de2 0x1bd400283bb0dbe)) (q (w 0xa4435241518cbe 0x1be428b87c1080e 0x143ea83b107d6 0x164b286db0da2) (w 0x55e2b784eb0df1 0xa4409087fb0df1 0x218c36680c50d4a 0x197c0ab87c7000a)))) (q (q (q (w 0x259436d815502a6 0x16ca002c1510da2 0xb7c21a415185be 0x556232863282a7) (w 0x21d20abc4851289 0xcfc45044358266 0x13ae233876289ab 0x141623684730f31)) (q (w 0x16ce38680670cb1 0x174638680610ee9 0x11022f8c0910765 0x1612319c43302c6) (w 0x7ac12c808b0082 0x9040ce82370466 0x157428f852b0af6 0x7ae0028177044e))) (q (q (w 0x7ac0ce81d30465 0x5dc113851f0a56 0x7cc296819c83d7 0x13ac0bb846711aa) (w 0x10404580068a5b 0x8dc2208241004a 0x155441281e30f8e 0x8ec05c82270aae)) (q (w 0x5dc23381630866 0x20040f54585800a 0x8ec05c82270a56 0x841a282e683d7) (w 0x7ac2f98441087e 0x159c2d08585033e 0x14b4219817708ce 0x13ac2438163044e)))))) (q (q (q (q (q (w 0xe642db452d800a 0x167c17344f989f2 0x19361a285858b62 0x14b432684f911a1) (w 0x110421f834503aa 0x8ec05c81eb0be6 0x67427584871202 0x119c226819f0076)) (q (w 0x7ae002843302ee 0x67a275c169046d 0x10c20bcc17900ae 0x255c22044f9871e) (w 0x96c11e464d846e 0x1e74474465f84b2 0xf940a484308d07 0x2312352c513071a))) (q (q (w 0x78c30b46c990de 0x18ac310852b0d9b 0x1b6e1e1839a8da3 0xa3411389130561) (w 0x1b8e3f484ec8dbf 0xc0445346e78f86 0x18e17680628dd7 0x1bc627a83f50a15)) (q (w 0x141fa83f91039 0x1be600288988deb 0x2062035c00500d5 0x140ba4763800a) (w 0x1466002851882eb 0x1472291c0050a45 0x14003451d800a 0x159e0028566800f)))) (q (q (q (w 0x158a2b4c0050ad1 0x142904563800a 0x14c600285308a43 0x237a0dfc005037d) (w 0x1440e47fb800a 0x206600288b09003 0x2ca40ec00511a5 0x1449140b3800a)) (q (w 0x218e00289489043 0x442002c0050c69 0x1f0433f41118522 0x1efa31ac29107e6) (w 0xfcc3e086350776 0x1c2b346358522 0x18d447b864890df 0x5fa094c1290522))) (q (q (w 0x18220bfc5630aa6 0x1e4400c800f002a 0xa5c4b7857a8c6b 0xec243ac17b0962) (w 0x58c11b4899817e 0x6e403286009143 0xf6a244c47d0912 0xb422afc55f0b9e)) (q (w 0x13122e7c1e703be 0x1f54255850b06b2 0x22c631386110c3e 0xe84468c029062d) (w 0x2dc11f48d385da 0x87c38448d5844e 0xee43c148df8f62 0x23de0bb857a91d3))))) (q (q (q (q (w 0x237e234846d11bd 0x19e2480c4ef0f9d 0x258c0d149138776 0x25161dc89529247) (w 0x252619b8333065a 0x126440049558f06 0x259604c881c92bf 0x120418d82f10849)) (q (w 0x195c111838f0f62 0x1c24223805300ba 0x58c39146578f3a 0x195a4b5c4670346) (w 0x1c243ce84670516 0x258c4b546578cf2 0x80448987910cae 0x195e3ce870908ce))) (q (q (w 0x8cc14981db0a59 0x1f1c412822711ee 0x78c21f8555107a 0x119c21981630aae) (w 0x92c498824c8a5b 0x195e32b87b49227 0x1e72498c52d0339 0x184445d89638926)) (q (w 0x1ed446f84ed0c4e 0x80432b821f0f62 0x18c2c646578f72 0x8940c7838f017e) (w 0x117c23e8479009a 0x1e443fe830111c2 0x7141dc83bb11ca 0xccc19681cb091e)))) (q (q (q (w 0x1e9c3da818f866e 0x52c21841c58cae 0xcb40e28952844b 0x16d20e2c3370666) (w 0x1b8c3e0432d872e 0x1ed40c786788667 0x1afc090862c831f 0x7143a88201080e)) (q (w 0xe5e2478716866f 0x15743ea88410479 0x1ee211ec62b0c3e 0x76c21f458d84e6) (w 0xa343a841db83ae 0x11943ce462d838a 0x1afc19b876a8caf 0x1cec1dd81210f22))) (q (q (w 0x1664158862d0cf2 0x195c27686190c56 0x63c3d382010b1a 0x25540e287510e46) (w 0x7160628248831f 0x24c20c7c18f0f69 0xcde233817702c6 0x1636114822b02e9)) (q (w 0xa3435f81c50e75 0x1ed20e2c2870522 0x18b63c186199292 0x6460c988f50321) (w 0x18e441e85ef1239 0x195e21986310c6e 0x231426382af0f9d 0x17ec3e5860d0c8e))))))) (q (q (q (q (q (q (w 0x12a424985f7107a 0xb9446342af89de 0x8dc30d8745012e 0x78c41281630926) (w 0x1f3e0b182328e2f 0x1ed4463c3bb0f21 0x123c46fc4d9071a 0x19e43d8818f091a)) (q (w 0x24c61148232923b 0xfc61f884af0a15 0x231a4a4c09f05cd 0x1ed43a8891d0a26) (w 0x249a463c7b10cf2 0xf94444491d855a 0x135c1c68516924f 0x63c246848f08fe))) (q (q (w 0x7141594955855a 0x644391825704e6 0x15c20c8c2ad0396 0x249c35f41c58176) (w 0x45c096869d0242 0x16641dc87830322 0x118423c84ed0c56 0x24743c8838d09ae)) (q (w 0x63c246848f12aa 0x1ed446386790f62 0x63c246848f11be 0x63e3dc86790f62) (w 0x78c30b82310e2d 0x1e7424988c50e46 0x18ac29584ef08ea 0x1ee44b986210f96)))) (q (q (q (w 0x6463da8709031e 0x72e27883bf09f9 0x13fa246c05b0a39 0xe5a279c4f304d6) (w 0x1e9a2b8c7a708fa 0x1ed42308469072e 0x20021cbc191031e 0x13bc44b470983a6)) (q (w 0x1f5444b85708e2f 0x64427784ed0c3e 0xe5c3da818f0f72 0x11a437187168323) (w 0x1afc20388cf0f4e 0x63c3dc87910532 0x64439d86190f06 0x89c39141918f6a))) (q (q (w 0xe5e1d880a9047e 0x118423488e10f4d 0xccc247c7b5091e 0x1ee430c87830322) (w 0x1ed20c8c18f0f6a 0xeec0c845718776 0x24fa0c8c6790f6a 0x14c42a84619826e)) (q (w 0x13f419f84c48f07 0x184431087cb092e 0x124c26247b18c4e 0x1e0e3c18180918f) (w 0x63c3dc88c50f39 0xa543d888008f3b 0x1da424185090536 0xff43dc84ef031e))))) (q (q (q (q (w 0x1e9a241c19107ee 0x1afc2418901119e 0x6441f583b1018a 0x187c3ea87b9031e) (w 0x14244b184c48907 0xdbc0c787b90322 0xf940a4842b072e 0x9cc13d87510d3a)) (q (w 0x2214241873b0f3a 0x189c2ae87cb0c22 0x13bc276862b0c42 0x63c3dc819107d6) (w 0x1c8c31687910f6a 0xa3c14485668323 0x19e42b88190872f 0x64424788e88323))) (q (q (w 0x63e3da818f0cf2 0x112a018c031020d 0x646254889709be 0x120e0f781f30895) (w 0x13fa247c1410861 0x7a40c144df893a 0x68a2b8c19f0346 0x10c0cf462d80ba)) (q (w 0x1a7626287ae8cf3 0x1afe0b182710471 0x1c8e13781670471 0x233226fc27509bd) (w 0xe3418a41998332 0x11e418a473b88f2 0xa840ad81cc8ea3 0x63c126824f053e)))) (q (q (q (w 0x1e4600f88e68ed3 0xd7e1ab835f0989 0x1e7624288710f6d 0x68a3d3c4f70fa5) (w 0x96428747b583aa 0x80c2b144f789ee 0x9ac4984207840e 0x3e407a80808f73)) (q (w 0x3e611486148103 0x68a227c763089d 0x3d415941a383b2 0x63c0e640fb81f6) (w 0x9fe0c7827e839b 0x22e23e9c18f10f1 0x63c16a4879831e 0x3e0c7800e85ab))) (q (q (w 0x6200ac18f0029 0x63c4874019831e 0x21ce0c788729173 0x204246fc18f11e1) (w 0x50c32e418f831e 0x3c30948118ce2 0x3c00c85e691c3 0x23a600c85cc91cf)) (q (w 0x3c00c80150bd1 0x6400a88e091e3 0x3c00c85be91c3 0x2476219843e921f) (w 0x8ca283c2730a0d 0x54474493189c6 0x24c428048e9801e 0x11062198440927f)))))) (q (q (q (q (q (w 0x11124aac47f1269 0x225412744458926 0x524357489582b6 0xa9c0e64963827e) (w 0x5400d42a78552 0x136a154c00f0032 0x243a4b5c38d08fe 0x54473490f802a)) (q (w 0x25b614f81cc91cf 0x44a0c0c1ef0301 0x5c40c8404b8096 0x25b6150896c8323) (w 0x21ca4b7c4ad0a19 0x22ac15848738a26 0x25de25684c692e3 0x25e606080bb0ee9))) (q (q (w 0x25ee1c282eb062d 0x19023efc7df1189 0x12a445e497d8812 0x5160a282ca917b) (w 0x25da019c1950065 0x125c4af41959156 0x25de0f8850c92bf 0x11624b8c28f12e1)) (q (w 0x24dc466497f894e 0xe2e1c58430926f 0x40a4c0c38709b9 0x5f4437498381d2) (w 0x21be153825082fb 0x17ac28f883d03d5 0x10cc0b1843f0be6 0x7e448945eb844e)))) (q (q (q (w 0x12dc26d41f98496 0x2326464892e930b 0x20c6418818f0371 0x24be3c9846f0f15) (w 0x1ea24c3c4730ce5 0x1aa4c4c70708ea 0x1e62035c0ff00da 0x26124c5c79f08d2)) (q (w 0x119c48e498586fe 0x26364168840923b 0x21da45ac8b51271 0x11e422e498d931a) (w 0x18ce233863288bb 0x22ea493c13f124d 0x118c15748bb88d2 0x21ce0a48872855f))) (q (q (w 0x17aa4afc48512bd 0x118c45a45eb88ce 0x7ae0b181ea916b 0x7aa32bc46b0cad) (w 0x25f24c7c83d0a36 0x58411b497d8806 0x26364c682b282c3 0x1c1a4c8c4330f55)) (q (w 0x1c16282870508ca 0x1c2a4c3c9870cc5 0x203a4c9c46908da 0x119438f480f86fa) (w 0x202c3c649958e3a 0x19cc23286749017 0x1b9423286e8932f 0x266e00c86b29333))))) (q (q (q (q (w 0x1a7a37fc6ff1315 0x124c5c69708de 0x16391823902d2 0x60a366c8250d99) (w 0xedc33e41838072 0x123e1c7848e933b 0x26321d3c3a701b5 0x8a411a499f8522)) (q (w 0x268e05186129343 0x1dd243dc0a310f5 0x74415b49a58146 0x23ea137c26f0472) (w 0xee439348fb8aba 0x211e4238018934f 0x19ac28c85330141 0xa5c0b9857a8143))) (q (q (w 0x1e603c808282e7 0xd2e1a583630029 0xd8e30e888b0471 0x228228cc56911e5) (w 0x17cc28f852b0f22 0x119c0b185eb123a 0x186a299c177044e 0xee433145eb85ca)) (q (w 0x222e4ab82388f23 0x160a479c3b90ce1 0x2440534957813a 0x26ae1c284289353) (w 0x1362443c88711a9 0x11e44c249ad8976 0x60e0c1819c930b 0x3de07b80f50471)))) (q (q (q (w 0x78428581f30969 0x12a4378419d89c2 0x138601180a083c3 0x1a7624284870d39) (w 0x24e21c0c3810d61 0x11a433d422f845e 0xa7c12546b18cea 0x12418a46f19062)) (q (w 0x9c44b34831863a 0xdfc1c3800e92cf 0x82e105862c935f 0x282316c29f04c5) (w 0x11bc3cd408b8116 0x11f422d49b18f5e 0x9cc3f649b38602 0x188e31184ec936b))) (q (q (w 0x13b43d284650f35 0xc41d0479b919e 0x9ec34d80a50292 0xa443a782650e42) (w 0x31406386bd0b72 0x1e7428683b1079e 0x187c3e587d509fe 0x122c242879b0c42)) (q (w 0x22643db87b3090e 0x26d2018c7390f02 0x26c239cc1210522 0x13b43a7869b0d4a) (w 0x13fc390873904f6 0x190c32287cb1066 0x12143db87b30ffe 0x1af433b84870916))))))))) (q (q (q (q (q (q (q (q (w 0x1e0401883eb080e 0x1e3c1dd86768063 0x282018c7b30062 0x19ac28e85b107a6) (w 0x100c1ee842a8143 0x124c23884c68917 0xa5c0bd893688e3 0x1a6e09086d882f7)) (q (w 0x25ba35ec4051075 0x237c39d474f8536 0x3c48888f105c2 0x1df23cdc0150032) (w 0x1e76380878708e6 0x1b523d2c4070191 0x2fc17047b7813a 0x9ec4ab483b818e))) (q (q (w 0x24de0a5808691e3 0x78c0678199087d 0x12a414186430c8a 0x66624984330e2e) (w 0xc924abc2a30499 0x2fc04a49b187a2 0x26d617183ac812b 0x19b24dbc2710251)) (q (w 0x9cc09449b984f6 0x6c60b681b08253 0xb3e0a4827f059d 0x221a065c0910195) (w 0x16942b14887844e 0x22ec1af81d105ee 0x56c22f435f9272 0x13bc371850c9177)))) (q (q (q (w 0x26ee1a3855e8dc7 0x22ea2ebc5d707fd 0xf3c28148bb8602 0x140e172843b0742) (w 0xeca1aec35d1001 0x15cc42d43118622 0x22fe1f188be937b 0x26fe1f185131029)) (q (w 0x1ffa0ccc4670331 0x23ac35347e98fd2 0x5c14682910bce 0xa1c0ad8013001a) (w 0x23be14988ee91d7 0x5c3ba83bb0cc1 0x11224e0c013001a 0x21c248fc44b123e))) (q (q (w 0x15d24e1c6210f96 0x15d6113856f131e 0x131a44ec1431139 0x118c25484ef0fbe) (w 0xf7421647df8926 0x1dd41dc8600931f 0x4c00b800d138b 0x272628a842c938f)) (q (w 0xade1068135056d 0x11d437489b30d8d 0x343ba815b08d2 0xce2363c013002e) (w 0x1aca374c3e307ba 0x26ce1f584070dce 0x17a42e084a9118d 0x1a14493836f119e))))) (q (q (q (q (w 0x189c308852b11e2 0x15744b086a7080e 0x184c33084ed0c56 0x270437087750d8e) (w 0x5c00689c70bc6 0x942353c6fb0026 0xd7a463c0c50546 0x1094466829b0086)) (q (w 0x22ec2f484a91202 0x1bb40e3894d0972 0x187c3ea883d03c6 0x231c35986270c22) (w 0xf3c24984f302b6 0x9ec34281491106 0x18843e585c1118a 0x271c2f186c709da))) (q (q (w 0x184c25e877509de 0x3435385e70df6 0x270437080170026 0x9cc46286e482b7) (w 0x13b431087cb09de 0x271c2f186c70b96 0x343ba815b0c26 0x56e37d8013002e)) (q (w 0x71e23484a90dc5 0xd7e113827312b9 0xeb41d987a50c69 0x7f425c46858776) (w 0x1dd20fec45b08aa 0x180419483350d0a 0x11560ad82e3065e 0x8a410380570919)))) (q (q (q (w 0x22842e3819f0456 0x108c207448d82c6 0x233c1d080c5062e 0x67c04b80530ffa) (w 0x14ac3098163091a 0x1dd4276862b0a3e 0xb8419a82d70b72 0x7f42e084610c02)) (q (w 0x12f40ad82e3065e 0x11540c485bf02e2 0xfac3ff85cc85af 0x13b430f87d5075a) (w 0x129c2308775081f 0xcbc0fe82d708be 0xb5e25e815b05c6 0xb8c3ba8469081d))) (q (q (w 0xb5c2f484a902b6 0x103e237833285af 0xb5e16b83b911c9 0x24c2211c9c309d9) (w 0x1156442827902ce 0xcd4194832f05ad 0xcd44a9877502b6 0xb5e0ad8329065e)) (q (w 0x9b413e81951001 0x13a0cac3d907a6 0x1004027432f880a 0x123625587fe88bf) (w 0x15a44af827d09fd 0x144c1c982248973 0x8140d184fe844b 0x65446241a384fa)))))) (q (q (q (q (q (w 0x124c27788711162 0x187c3ea86210f96 0x1e20cac6270c22 0x21f43e7407980be) (w 0x24fa102c8250f96 0x20022dcc8250f96 0x50c495461387b2 0x1a9e20583b08d0b)) (q (w 0x3a363c2731101 0x2292372c3e907c2 0xf740074307860e 0x1e9620083b08ddb) (w 0x8e21c5c3e30715 0x41a43ec09d04f6 0x1cea083c10304c2 0xf9421542618602))) (q (q (w 0x74c0e882389103 0x4b404e887683a7 0xd8428648bb844e 0xfc3ea80a1100e) (w 0xf642c780230136 0xacc363887712ba 0x13bc113886710ae 0x26e13b828d1176)) (q (w 0x29a050c4a11301 0xf8c46983a10be2 0xeec33246c785d2 0x237c17d800e90cf) (w 0x23361488868918b 0x237e20283e311c1 0x15841f684f5112d 0x29a27ac5a70b4a)))) (q (q (q (w 0xf6c27e49318012 0xa6c14a84b912be 0xc942b285d70ba6 0x1dac38844b989de) (w 0x134c10a84ba8acb 0x174e23188d889a7 0x247a269c4d309b9 0x20f43ea84dd89ea)) (q (w 0x456074811489eb 0x1bac49fc2e911c1 0x1bbc4ca830704c2 0xe82183c8670e36) (w 0x10449043138626 0xeb417884488083 0x219c38d46ef89ca 0x253606287fc9243))) (q (q (w 0x1c9a49ec3271279 0x1e9c3b1486790ce 0xc2618483b292bf 0xcca4c0c0bf049d) (w 0xa643938995860e 0x1aac47a87110e52 0x13c1f588270186 0x206e40d84c4904f)) (q (w 0x270615784630fcd 0x1c6a4d1c0a51345 0x237e1e4886711be 0xe842008405127d) (w 0xeec38d48df91be 0x1c9c33288df127f 0x2486490872691bf 0x23824e1c4830a19))))) (q (q (q (q (w 0x271e49083dd0d7a 0xbb41e680930669 0xeb41d8804f118a 0x237c36589c70742) (w 0x24fa19ac813009f 0x13c19a881387c6 0x1992027c7270cca 0xa7219ac7271026)) (q (w 0x7cc27b880104ea 0x162c277850f0ffe 0x5c40aa44f78b0e 0x5c414581548b17) (w 0xa1c14c871104a2 0xfac20386ab132a 0x1ca438f82f10762 0xc1c3fe83850d8e))) (q (q (w 0x3c439389210e3a 0x204e41389a28e23 0x13c38888278d12 0x237e3b187e68e23) (w 0x9b413e82f10e3e 0x13fc363890707a6 0x1f2c41e872510e2 0x13b4310861f032a)) (q (w 0x13bc1c283530922 0xd401780290e52 0x1c7440986891352 0x1c9c18387210e2a) (w 0x13c38883350676 0x9b63938665127e 0x238213ec0111261 0x234219ac401080a)))) (q (q (q (w 0x1f741be89a9006a 0x13c36588e1118a 0x3c413688670e36 0x1a2646989a8806b) (w 0xdcc25c46c7875e 0x131438b8901067a 0x1f2c3068647087a 0x20f42fd864f03c6)) (q (w 0x124c212814b0bee 0x1c5439285150dba 0x10cc394871b0e42 0xa342b243738e3e) (w 0x9dc36c86d70d56 0xbc41b985130e26 0x10ac21481170d8e 0xcd402783070746))) (q (q (w 0x1c741ee83bd04da 0x1c6c01a86eb01e2 0xd6393872910ce 0xe34392819509d9) (w 0x1c8438a8729006a 0x219c38d871d060e 0xd602788270e4e 0x10aa027c3e11305)) (q (w 0x1f2c4354147828e 0x20ec3fe426d83c6 0x166c2dd430785da 0xd5c106837905ee) (w 0x270431f82830086 0x12a423182af0896 0x83624984ef0866 0x1a4a03cc38900f1))))))) (q (q (q (q (q (q (w 0xb9a141c66f013a 0xb5c2ed43358042 0x56e0ad86f286af 0x6321b9c1210d01) (w 0xb7c07c418d818e 0x181c2b0853105ba 0x130c1a381d5096a 0x20dc1b083bf03da)) (q (w 0xac4276885f1252 0x188431e850f0a1a 0x209429587d50b22 0x3e613984ef0ade) (w 0x13041b083bf0b91 0xac4287850d03da 0x187c3ea862b0b32 0x13bc4948347106e))) (q (q (w 0x18843e5827310be 0xf741f1890e85bb 0xba41c3831c85bf 0xe2613986ca86f3) (w 0x60611f81810481 0x9d415881d509fd 0x1f040f987fe84eb 0xf741f1864083e7)) (q (w 0x12d64c98988887b 0x26aa260c4070ed5 0x3144ab44c387c6 0x121e2438518898b) (w 0x1e6a0f5c22703d5 0x11bc0ca45198672 0x1ae08d806a832b 0x1ae208dc8dd09ed)))) (q (q (q (w 0x1e8a27bc6bb08ca 0x6ca2b2c7ad08ca 0xd5a2cdc21f04a6 0x76443645bb801e) (w 0x18ac295827910c2 0x1e322edc6210f96 0x1402303c78b0c66 0x442278c4f1077e)) (q (w 0x1f8a306c625105a 0x96411f464784f6 0x1c403c423f84b6 0x8400f864c80f3) (w 0x14b4436819f0aea 0x58c219822702ee 0x1f5439784d6803f 0x1fb42c784610922))) (q (q (w 0x8627782b30dae 0x96e1ad83590ffd 0x15da1acc403131d 0x11440c9435b921a) (w 0x11461d588af049e 0x7aa2bac3e51295 0x67c2c0805b0bf6 0x119c0b1852d0482)) (q (w 0x228404f81ea8c9b 0x17ec28d857d104a 0x70422841eb8b02 0x2502228c3b30ed2) (w 0xf7c1e6451b87ca 0xee43c443df81d2 0x6ee03281ba8c9f 0x251a0d0c2090341))))) (q (q (q (q (w 0x1bc2104c4650866 0x63c0d846ab8312 0x1c620d8c29f12da 0x76c4304035806a) (w 0x76e3e581e3093a 0x16862b385a111ad 0x244a177c2ef0741 0x19448a46c79196)) (q (w 0x144c0a188148d97 0x19944d380348dbb 0x51e1f28146806b 0x160a332c3391189) (w 0x12dc3bf46f184f6 0x1bce230846509b6 0x2392166c3430599 0x10b421783dd0706))) (q (q (w 0xcbc00a43838716 0x942c2432f88be 0x209406b85828717 0xa34066895d0afa) (w 0x21fa388c273044e 0x25bc301471387c2 0x1f0428683611002 0xa96152827e8e2b)) (q (w 0xd5a38cc3070631 0x22f444b471b8612 0x1c7e1f182ee8e3b 0xd5a390c05d1031) (w 0x1932392c0a50146 0x197c390464d82ee 0x67c24281d502e6 0xcdc29681eb003e)))) (q (q (q (w 0x89c0b184670a66 0x7ac47b401f82ee 0x2cc1f64173844e 0x47e08f80da83d7) (w 0x258219bc90b12c1 0xfb611386470fea 0x21f2296c299110d 0x89c3264533937a)) (q (w 0x21ec29283568c9b 0x52428d83e50d82 0x9ec2ae869f12c2 0x13b436a862b04ca) (w 0xeec3c983b90f0a 0x157447f88208a4b 0x27c068862b0bb6 0x1ebc29284ed0132))) (q (q (w 0x13bc43a82270ede 0x14963d486ff0f7a 0xec21efc40307bd 0x245c372465f817a) (w 0x201432f83571282 0x149629287ba8cbf 0x1f0a390c3b90f09 0x1c82393c9610afe)) (q (w 0x1ef439386c1080e 0x233c390472987d6 0xeec3c947298e52 0x14963dd85250e52) (w 0xf3c27d85eb0741 0x9040f7817c8bd7 0x19ea0bec2270fa2 0xc52120c0350a4a)))))) (q (q (q (q (q (w 0xeec33d42ff85fe 0xf1a292c7930f76 0x8ac19643c7872a 0x1440238316865b) (w 0x1ca61dc87ba80a3 0x9443cf883d0b15 0xccc27682870c3e 0xfac17887a9096a)) (q (w 0x2fc44c88a90ffa 0x120418e44b58f7a 0x1c7c46980290602 0x1206176838507c6) (w 0x23240b1897510f9 0x65c3dd87bd0f3e 0xd5c28d869f006a 0x65c3dd88f5096a))) (q (q (w 0x31c05f8356896b 0x1ca425a87848b17 0x1bfc19944b58e7a 0x226412683eb050e) (w 0x24ec1d9830306ae 0x1c8412987bd0b16 0x6c4125469f8e16 0x56c178815502e2)) (q (w 0x187c41e806504a6 0x25ec452891082b7 0x13b40ad8065114e 0x56e3cf87a90dfe) (w 0x1aae129847d0d55 0x194355815b0e41 0x1eec25a870b0d3e 0x904292867b0e7a)))) (q (q (q (w 0x1b2c0dd84a482b7 0x94c10f847f126a 0x244a0ddc38d0a26 0x188c4304241850a) (w 0x11e412081f8896b 0x6ec1c683ab005a 0x34439876912da 0xd4425242418a26)) (q (w 0x136423c86c68a4b 0xe3428982c5126a 0x11e4180802c8c47 0x1af425d84da8d3f) (w 0x5bc45246c7871a 0x10141b6416f8976 0xf74214436d85f6 0x12841b6800f0802))) (q (q (w 0xa8403e816f09b2 0x7e40a582bf12da 0x144c44e800905aa 0x6ec1c6869f001a) (w 0x5be0b784d885ab 0x25b415082b903ce 0x244a15cc38d0a26 0x188c1694215842a)) (q (w 0x9043f846238a26 0x79e28981e70a4a 0x79c15c82150c45 0xe3434f800d03f2) (w 0xb520f3c5130376 0x1a7c00681e70572 0xd4426c41e7871a 0x1e9421884bb001e))))) (q (q (q (q (w 0xa8415d82bd0fba 0xe3434f8513048a 0x1f41b686ec83f3 0x14941a885cf0296) (w 0x196a03ec89d0012 0x9ec25a421584f6 0x128413181cc8483 0x524161800f01de)) (q (w 0x1fc416484310802 0x3400584cb00fa 0x79c0fc8513113a 0x144c363816f071a) (w 0x3a03ec38d0d3e 0x230c460843107ce 0x1bb2077c5130292 0x5be28984270986))) (q (q (w 0x55636685f702a9 0x5c40aa41cd8f46 0xbc1a982510922 0x234c38f82f10756) (w 0x1eb435187a3013a 0x1c14175867f0e1e 0x1a1c368869682ab 0x1c14131c24109da)) (q (w 0xaee04b871e8573 0x136427684a70fd1 0x55415d82b90922 0x1a7c38287f107d6) (w 0x1fc4200800f071a 0xb4401a81bb02de 0x1f41c680ef050a 0x1f60f381f90a26)))) (q (q (q (w 0x10c420083e3001d 0x79c03e82c7085e 0x1f6289838d0d7a 0x1042050c21b0141) (w 0x3be26183e30dba 0x1f428983270656 0xa423c872c82ab 0xf7446983a10616)) (q (w 0xbb4004838d001e 0x79e17e873a82df 0x7e615f82c71265 0x19fa10dc4230f11) (w 0x124410d83b90846 0x7e426d84d908c2 0x1fc40a183cf113e 0x144c1b28367085e))) (q (q (w 0x79c0dd8009071a 0xf1a004c2ed02de 0x126c41988010df2 0x13b40af82950536) (w 0x13bc19984230866 0x19cc32e867507f6 0x19dc331866f0cb6 0xd20afc66b0cfe)) (q (w 0x1a4c2ad821b84f6 0xee40af42858f12 0x11841e78685050a 0x79c004802d11a6) (w 0xbb40dd816f06aa 0x261c685130a36 0x57e21783c90861 0x56c03e81550011)))))))) (q (q (q (q (q (q (q (w 0x1f4c25b87048013 0x200424e867282ab 0x1f2c28083d907a6 0x13b414d82950c42) (w 0x19dc33584b50666 0xfec4c3821b09de 0x104c408867f0cb6 0xd20b7c3550d4a)) (q (w 0x18843e58501042a 0x5520f3c4ef09da 0x79c33f415588c2 0x5bc40a83cf02aa) (w 0x5be352838d0a26 0x19d417282090ce5 0x25544c289430922 0x5bc10f847f12d6))) (q (q (w 0xe3428989450772 0x12ec0c4859a82df 0x255425281c103ca 0x144c10f847f12d6) (w 0x196c4c3824083cf 0x124401a83b90cfe 0x86e19881e70d4a 0xb1c31688951171)) (q (w 0x57c10d8935058a 0x1fc41e586dd071a 0xd2210dc51307ba 0xb3424d84d500da) (w 0x1ffc142c76307b2 0x18a43e581db0faa 0x13b414a86210c3e 0x19d427783330866)))) (q (q (q (w 0x19fc32d86730c96 0x11e41dc866b0cba 0x8941f5821b08c2 0xef41ee87f10dba) (w 0x5be352851302de 0x11e43bf84330509 0x68c3ff84a70fa6 0x18a428f87cb0faa)) (q (w 0xa5431586210c3e 0x1e7402e833309da 0xfac35a86510e02 0x8943be81e709de) (w 0xf7433787f10dba 0xe342898331077a 0x1e2435286930eb2 0xf641e981648347))) (q (q (w 0x596211891d11b2 0x1e2421d887d0069 0xd20f3c6a50d26 0x55210dc7010c66) (w 0x20cc27684611092 0xd413d85010c6e 0x20541c183cf06d2 0x1a94349838d0a26)) (q (w 0x1df2142c78909de 0xe34289821f0de6 0x5561c6851302aa 0xae61c683670fa5) (w 0x1df422e821b0efd 0xc6c1728069008e 0xe3428982b9062a 0x1fc41e78422808f))))) (q (q (q (q (w 0x25ac4aa83690922 0x18840f18047043e 0x1e24289815509da 0x592023c2850296) (w 0x14ac0f1821b03ce 0x1df43bf862b0c42 0x11fc23c84ed0e02 0x8ec018804708c2)) (q (w 0x1e2435286930eb2 0x68c472866f06aa 0x11e004815b02de 0x2fc41d82e30629) (w 0xb8418a4155818e 0x1e9446280150032 0x23120b2c6bd02aa 0x5be05f88a90f4a))) (q (q (w 0x31c22f87dd0029 0xd413282048347 0xa1c1e7862105a2 0x52c11184f909da) (w 0xfac44d80690666 0x17342e082e30b7e 0x118423f8479136a 0x144c0b2816f05c2)) (q (w 0x1fc20b2c1a3071a 0x1af419c86e90802 0x56c289804702ca 0x29c1d040478012) (w 0x5c35283e305d2 0x13642488262814f 0x7e415e825108a6 0x1c14454872d08a2)))) (q (q (q (w 0x1a404b8091006a 0x23d411283a10652 0x130c1f188bf05d2 0x29c1c685130d4a) (w 0x12844d641a3888e 0xa7c4b682a11172 0x73438741e7864e 0x25c0d184470e0a)) (q (w 0xc3424883510742 0x7dc229834f09b2 0x9440b888a905e2 0x144c1c681e7006a) (w 0x111c47a8329017e 0x79c1268253014e 0x111c47a8329017e 0x68e053838d0a26))) (q (q (w 0x11fc05081550ed1 0x2861c6851304a6 0x18ac32a851f12d1 0x7dc0fd84ed126e) (w 0x79c12881710326 0x1c1c33a81630622 0x118423c879911ea 0x28401a838d0a26)) (q (w 0x5243ad4155814e 0xd4445482410862 0x134c38283290922 0xc9c1c688f50f5a) (w 0x2842898155006a 0xca20aac7fd014e 0x68c0aa80c7017e 0x88c49b40a7814e)))))) (q (q (q (q (q (w 0xcac05380ee82ab 0x144c0048047064e 0x1244120400982b6 0x13cc400404788c2) (w 0x21840ec823881df 0xa6c400419384f2 0x5e440e41a3852a 0x27421f8699068a)) (q (w 0x187411c84e70456 0x14ac28f81630f9e 0x73631081e30c56 0x25020ecc3451039) (w 0x162414e41f7879e 0x138c49441f98a62 0x86e277873883f7 0x1d1436680970bd5))) (q (q (w 0x2002111c16303c6 0x7ec11a42858fde 0xa8631e883883f7 0xae60b1882506c5) (w 0xaee15c83cf0409 0x1b2215ec58b0e35 0xafe24981e30f96 0x267a161c2730c19)) (q (w 0x20b43e042c58242 0x1b9417742c78c32 0xd2c18d42c9801e 0x3ba168c31908b2) (w 0x14ac15040ef910a 0xb561b085c88543 0x124c1368503057d 0x134168426d8f96)))) (q (q (q (w 0x77403a404d808a 0x16ea03ac0870106 0x1402041c019002a 0x9c445d408787a2) (w 0x99e133887683bb 0x1ada15fc55d12c1 0xe1404142d18e4e 0x186c19e84c885d7)) (q (w 0x13fc2b9858285df 0x20e217ec09d04f6 0x8d2185c7170fae 0x89c04d885f01ea) (w 0x101c3be430d84ee 0x5a42d0431b8d72 0x5ec31f85d309e6 0x78c25484931272))) (q (q (w 0x190c3e584ef110a 0xe5a19cc4630e2e 0x24e426385ab03a2 0x17bc308891f1202) (w 0x18dc31c89250faa 0x10cc44787e10c62 0x118c24984a9055e 0xa341af41d189de)) (q (w 0xcf60938420855f 0x1f84318837509e9 0x12a424984631106 0x13721a4c4ef0866) (w 0xd241ea84171036 0x118c219871707e2 0xd26254849309de 0x223a1a5c4631069))))) (q (q (q (q (w 0x1c021a4c3490fae 0xeec33143518f22 0x218c08d435f8e06 0xa04039411b8f82) (w 0xcac09e8713009e 0x208c3fa88f0809f 0xa06139885680e7 0x10d409984e310ed)) (q (w 0x11cc276413384e2 0x4b404e826e86c7 0x23a413b877884df 0xfdc0d142778552) (w 0xd842eb41a387fa 0xaa6277850d0f82 0x30606080bb0bc5 0x5821b2c2931041))) (q (q (w 0x22ac3844161813e 0x22c426381cb04b2 0x184431087cb096a 0x1f543ff86e30c4e) (w 0x13bc27687b10c3e 0xfdc1fe84b88397 0x54007899a84b3 0xbae1be82ea86cf)) (q (w 0x216a1b6c8390f41 0x26921bac3d70f9a 0x1f2c0fd437d9282 0x249c35c41fb904a) (w 0x77438880af0d2e 0x19ca0eec28d0ce6 0x10a435c83eb0e4e 0x7743a58513113a)))) (q (q (q (w 0xd444c873503bb 0x1cd40ee80348707 0x1c121cbc38d0f46 0x53436c80210442) (w 0xa4401a851b04e6 0x130447a86b90b82 0x1e8c3a58383072e 0x10ac3d08513022e)) (q (w 0xe0e1c688cf0fe2 0xe5e19982c5132d 0x243a5829104e6 0x25c3d081dd0e6a) (w 0x1dc43d1803504c2 0x100418d868305d2 0xe8c1c183eb080a 0x93a0eec38d097a))) (q (q (w 0x135c1d581af034e 0x11fc253831d062a 0xd9c354850b05d2 0xa4424882bb0faa) (w 0xccc25a86210c3e 0x13bc1f5827309da 0x6be0518328834f 0xf4c1a9868d005e)) (q (w 0x1b4c25a85270922 0x25040d74383812e 0xc740238352835f 0xd41c28029005e) (w 0x1a343ab82e90eaa 0x23d43b886d3035e 0x20f40b8844e808f 0x187c24e82510706))))))) (q (q (q (q (q (q (w 0x90414382950c42 0x1d34232833309da 0x2441f582f10602 0x11c19488990be2) (w 0x1d5c0d7868d04f6 0x1d0c3aa86d30d5e 0xcec47a84c10e96 0xba401a8771070a)) (q (w 0x1f540c88798808f 0x187c2498251107a 0xccc2768241050e 0x29e00480a70dfe) (w 0x119c0b882b91205 0x2840f3870d04a2 0x10cc185815b0a26 0x9ec05387a10f56))) (q (q (w 0x5c0058035070a 0xbc444c83eb0122 0x2863b885f10602 0x1eb4004828b0849) (w 0x2843df87a30aca 0x1dc42f8830105e2 0x12a424981ca8143 0x1a5c34c800908ca)) (q (w 0x28434786a10d46 0xc441485f10602 0x2863b883a30476 0x72c35584a90d31) (w 0x124c04b802904c6 0x1a3c34b898b0742 0x12f416b851b05da 0x146c35040a78012)))) (q (q (q (w 0x29c35141918eea 0x64400482d70a36 0x8ec01888f5006a 0x229c17540a78746) (w 0x10943d6419191a6 0x20f40c882f10602 0x1f423784ed0c3e 0x1efc2e687a30012)) (q (w 0x964480407d91ea 0x1e643e587d50e2e 0x188430f87610d72 0x9042768493092e) (w 0xd418084bd0dfe 0x2425e82d70322 0xc447a84c10826 0x1f405383a30476))) (q (q (w 0xdb42fa842484c7 0xa2e18087ab05e2 0x3c2ab81e711f1 0xeac02e81630572) (w 0x196438684610802 0x8940dd872d0852 0xa2c0ad838d0a26 0x1e8437b86bd0602)) (q (w 0x29c01a827b0cfa 0xbb41d0802900fa 0x1f647a82630eea 0x1f4469838d0321) (w 0x1f647a82630eea 0x1f400b80a102dd 0x1b0c162867c80fb 0x8340d386c08143))))) (q (q (q (q (w 0x104c18d84f70d76 0xfac35e84c10746 0xa441cb40a78802 0x19fa053c3eb014e) (w 0x28405386c5058a 0x11c41480970c5e 0xc0419d83850ee2 0x2264454816f07d6)) (q (w 0x1f42608017006a 0x4742b2892c82df 0x6bc46986a30602 0x130437d85cd0d8a) (w 0x1dc41c2816f11ea 0x69e03e8047006a 0xd4c21484cf0a29 0xa401780a7063a))) (q (q (w 0xd413980970676 0x1f402381a705d2 0x1982053c3850ee2 0xca435989990d36) (w 0xd413984c1014e 0x5bc03e8047034e 0x234c15e40a791ea 0xe140b783010e76)) (q (w 0x124439c41a785d2 0x13bc017867d06a6 0x29c3df86c30eea 0x1dc40238035034e) (w 0x23d4260838505d2 0x1452023c16f00fa 0xc740a6808509a2 0x2722042c4290856)))) (q (q (q (w 0x2141c6838f029a 0xbc07681c900fe 0xe8420083cd0052 0x130428d82ed001e) (w 0x5bc03e86bd11ea 0xe244da407f808e 0x119419986d907d6 0x18042e681210522)) (q (w 0x1acc2f485cb0eea 0x23d4260807f0b82 0x20a03ec16f00fa 0x1bac03fc519097a) (w 0x1af4023807d088e 0x45c157874c808f 0xe343f8842b0a26 0x11c37587370802))) (q (q (w 0x1d6c32f86ba80fb 0x15743e882410532 0x1ea424984ed0c56 0x2a43d6807d0dfe) (w 0x1e6445383b1006a 0x1bac39b84010f56 0x1a943a6407d808e 0x13b434c82730dfe)) (q (w 0x209430f86f10b06 0x2222042c57d0f8e 0xa643a686bb0286 0x1b9a053c7d1019a) (w 0x101c35d8961132e 0x29c05483b107d6 0xe140238737010a 0x1dc404b80350f5a)))))) (q (q (q (q (q (w 0x1af403e807e810b 0x1f404287aa80fb 0xc5c0228356810b 0x1ff418081910122) (w 0xba43b8808504c2 0xeca03ec07d070a 0xca042c3031232 0x50c0e081df04aa)) (q (w 0x3241a988890946 0x2441ab802f0902 0x1dc403e8447008e 0xce1c282e9010a) (w 0x187c41e87d50e39 0xce439f40a789da 0x3b63d987a10f7e 0x111c07686ff014d))) (q (q (w 0x1b0423286e6814f 0x1e7c39e87bb0f7a 0xfac20382f1014e 0x11c01983b10766) (w 0x1a02019c03500fa 0x3b637386d504f6 0x38406f85fb11bd 0x212c086858102ce)) (q (w 0xa644b080af0232 0x3b4362867f0d46 0x1bf2057c22708ca 0x73428984d308fe) (w 0x9ec276872b0922 0x1ab408c892d0482 0x2bc3a0868b0cce 0x2be23284470172)))) (q (q (q (w 0x28c2f389b30b99 0x2143b880471282 0x774232838505d2 0xeca06fc07d0066) (w 0x133c1a940ed8d12 0x26a4014802f063a 0x101c26183b1005f 0x11c07682f1015e)) (q (w 0x25c01a833b064e 0xe14174803303ba 0xec2057c07d0ee2 0x249c05180df0192) (w 0xba40428047015e 0x1d52057c771070a 0x258440386c30dba 0x191c2b787c70faa))) (q (q (w 0x1cfc1be86a1044e 0x11c05787bf0cfa 0xba40428033006a 0xba057c771070a) (w 0xec404880c9124e 0xcc05783eb0986 0xe141748771010a 0xf34007402f808e)) (q (w 0x1af41d889a9021e 0x9ec1454033805e 0x1e843df87bb0d42 0x5f4377808e810b) (w 0x205c11f81d70a12 0xfac11386d50fa2 0x20f4315852b0aba 0x654345408f8c3e))))) (q (q (q (w 0x56c04787410e6a 0x189c308869d0a2a 0x37404286ff09da 0x3c1b7838d079a) (w 0x26a4215842d003a 0xeb41d880330152 0x111c02380b90d7a 0xfac04b802f00fa)) (q (w 0x2440644085806a 0xfac042827d0762 0x19941d94085808e 0x1af419780c90f4a) (w 0x2be0178047011f 0x2443ee87a50031 0x56c28a40c9805e 0x10ac216838d014e))) (q (q (w 0xeb417880350066 0x21406480af080e 0x249a019c07d008e 0xcbc0478357071a) (w 0x11c01989410146 0x100400c4033805e 0x249c0474085908e 0x1af40428047071a)) (w 0xbb40428357005e 0xcc19786bd0742 0x85805e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,51177428023221085793878941840464576518),(3,1823994134176776196),(4,1013416031312355440),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,277329702366310821784260517913),(16,4888575750733743584399049871556640),(22,127557309087877),(23,123709823836365),(24,7181353014),(25,123709823836309),(26,52),(32,886458763716739102561779728391),(35,123709823836343),(37,67102393472023290715431047),(38,8560329701575210754183),(39,66195809783272061550067844),(40,114362363994247),(49,114362498031749),(53,386578382959305066761281567924922548912145),(57,37781219506949420338094105),(58,515044717463179285298995593348),(60,7563885733583007129735),(62,123709823836262),(63,8302016736099391078502),(64,673467491848248150193405566990),(65,131956026753228),(66,123709823836317),(67,14020088513049400139836),(69,1033125767164584837124),(74,968374535534575763),(77,37782842865465004040388637),(80,47756997516729645820977172),(89,14647012062339038109700),(92,1491011),(96,7896030709700805820502),(101,963857191810539654),(102,1396151622304178198),(103,3449191),(117,986374640124461203),(119,4237311749177297981555786200275051154778791982),(123,11363613213309903577117),(124,93394131796240165501386805),(125,11806335077677747380245),(128,6383316631413488566420),(131,66498004403236016451911820),(136,1441187618913247257),(138,67103463518288104782012558),(141,519972227992796289400722214285663157977118),(143,84625951183758698876117000),(148,563003284097769503),(153,37782510824075525559132180),(162,58337681405931764137042065),(163,1013431975908974737),(167,1616859344019447902),(168,224307217989731),(169,216060880781411),(170,72846082603469412171366536),(171,15053034108739421585474),(172,11544076420),(173,16107708528),(175,1153045214363517088),(176,11363433067675876794373),(178,4888617852485020938458728072511609),(181,10773348923201055662084),(185,31133566376633007601950745),(186,2150190453584585897409895756611588),(188,89464348038143194538647559),(189,36876296250373398803701807),(191,262460819745340580137078677510),(192,767611684168060962188527058950),(193,49187399129987718660769329979488239625),(198,1040449723772100743),(199,869296994543542434),(201,14020912673427523215380),(202,933444573017660715312148398109),(204,4612194981816908365865),(206,115465919294318281243648078),(208,257511175503508768520681955336),(209,32040039443471537736613919),(215,8117490719426792824966),(216,3914978002217119378890358059499653),(223,1806001728584532012),(225,105565935476894),(226,100615985537171),(227,563016481458937918),(229,309521583996848027255427629122),(232,309519165886922851918522531905),(233,1387137825576951828),(236,490930293943975942),(237,15385147564608570802221),(240,1720437186975457367),(241,3416421),(245,2150175607069490846926199471661060),(249,210015110283311),(251,10537181277),(252,262462633466165444101101944862),(253,126035128867268016761905172),(254,1080991469421576390),(258,126035128835757662777286697),(259,14610330271413866733609),(260,544994935452770372),(261,89464680084040120937947153),(266,702630265440608280),(269,4612172442924828844057),(273,1032479775680835256239520129065),(274,1085491220019945617),(278,1396149973036507155),(279,881447464110555515214675484723),(286,1697908740726382630),(288,4612231013362907389981),(289,1396146123605008409),(300,517249969199435361293535723282381404626975),(301,210015110176847),(302,130870721258093759498174490),(307,19647332230744382502076436),(308,1441220604597854240),(310,126035977494082992298827836),(311,96725429056282854917644313),(314,114859759342613973703311405),(315,8043708269823675039805),(319,869298643609600157),(320,4612100385330925314080),(321,963856087936049173),(322,11145210123771448621903518679906219808083902038057),(336,1391681011918348348),(338,7121303503895436451997),(339,860288145685758111),(340,63473172362402495258932434535149191198),(343,4611978782643293782038),(346,999917327058239608),(347,11806425149670160539665),(349,126035128849273409461723177),(351,1950088878778212377),(353,4612077867332654063641),(354,28412155107918484628250644),(355,37782510954681564624494617),(356,981897979001733253),(358,1711436586065436741),(359,633893309312767021187264168093),(360,554644894781843556679561945113),(362,2271904730338006225373277352116270),(365,1612350795985772611),(366,113945870644100677342052405),(367,1013431426019033128),(368,887298196832829572),(369,896305396087570564),(371,178125984538628),(373,131956496613585),(375,61151708623732123861249260337978802217),(379,1468220762757849094),(380,1468229558850871302),(382,37783433354930146722947097),(383,1044949476652384391),(387,1040449724644516002),(388,127008022642823),(389,4612194981816908365884),(390,940927521757162771095495286813),(392,128107534270601),(393,120960306020489),(402,15053020595190753755202),(406,15385134050510213914643),(407,123709488201863),(409,563016480854884414),(410,178125984538633),(411,4612122897831369629721),(412,309519165886922851918656495669),(414,106389051217826614903824401),(420,2535581006945672002919285763260482),(421,13134644792563942072388),(423,9445818464106941358256),(424,117659019452456),(428,1153045214363123871),(429,11400231966485950660616),(430,2150170653798176453410861072367660),(431,123156577591336),(433,206716307021865),(434,3456759802610970305608247201837756456032681988),(435,981897982155931678),(441,5829873724570430832665),(442,37782510954689810357551133),(444,132506722082952),(445,277330608654923736974124138512),(446,990878239684608120),(448,1044962121035686024),(453,32039854985043497856811029),(461,1801489334743490578),(467,84628312646228808489402376),(495,123709756268701),(502,4611933745546032029721),(504,1720442134777831503),(519,4612231016111485468734),(529,563016481123401820),(530,1612350795918647366),(542,123709890871416),(544,13134550211474074664996),(545,13134568223121590222872),(546,107599010140684363212816420),(554,114859316620751259287593005),(558,132506654990502),(568,111225787599531549271654441),(577,13208337187768711503919),(579,33854018585804027250196524),(580,69822255277290414245298200),(581,1013430326641557663),(582,1720443784716337231),(583,1153045214430224529),(591,13429734148748914294828),(594,15906472108),(602,563016481123401788),(605,131407076245678),(608,123709488029855),(610,968380035106267295),(618,37783433336941040001228877),(623,14020088513049668362285),(624,1365185175439622160390),(629,11363649242107861958661),(632,1711436584253612092),(633,1711436585125765173),(642,126451958226985),(643,14020088505352482988085),(648,1720435537305067551),(653,15100780677),(654,1787965337157812228),(655,3547433),(656,1751958533056086060),(657,1842008532686258180),(659,15385147558008749203476),(660,3514653),(661,3547445),(662,26296350433634148340146196),(663,3481873),(664,1769972931565568044),(665,4612122896730717134873),(668,3514649),(669,3547417),(671,3318043),(672,14056927951404959334448),(673,3547421),(674,3383583),(676,279807698323500494243930701892),(677,3547423),(678,3252517),(679,3186983),(681,3252519),(684,118210789040263),(685,563016480854868028),(686,3547447),(687,262472305979671133941301526556),(688,14499618272979467206722),(689,1783483730447679532),(691,1819512527466643500),(692,1842030525603495980),(694,3350833),(696,6004321182859828938078344638955526),(698,123709957578897),(700,115154169283443240294711316),(701,1396149973036736550),(703,3137847),(705,1387141674270367764),(706,32039854985043497856811012),(707,14942340130748496445506),(709,1080982120351064196),(710,2150190453584401461496005454520324),(713,1396198901773951026),(716,3547457),(719,3252549),(722,3252551),(724,1787978535861379090),(725,3318087),(726,3285353),(727,124826092304153396034289690),(728,14610298737421724516418),(729,75324599894032),(730,1878068121400131634),(731,1945622115810689074),(732,15385147558008749203492),(736,80273342496868),(737,2810177),(739,89464348029142593159110694),(742,80273342496892),(744,657600871001948200),(749,1697925782686834733),(752,3514721),(753,963850593599782998),(755,819735405523927094),(758,11363487112521276694548),(759,3449189),(760,118210788761747),(764,1085494518889906311),(768,80273342496792),(769,2271899778577775274351287710793772),(771,107602884456835000595554345),(772,1008886589873487968),(774,4612077867333123825689),(776,3481969),(777,20771337599841348607198328976205774877),(778,1860053722890649650),(779,881506399244266231986032812052),(781,107598382910851808959569961),(786,1720443782971269151),(793,13134545706772720951337),(794,1008926177124515936),(797,15790975927630359339028),(799,36876406948852789460844624),(800,119860593524856),(803,11363757328498918924313),(806,31133566345106709893292054),(807,117656066662425),(811,115154353777909426801123369),(815,1080985970789310621),(822,4612194980714644938793),(828,89464347894028006462652423),(840,562997785868541983),(847,1085494518219407493),(850,132506252222621),(851,120410952949910),(856,1080990362527146008),(857,711649014467035166),(862,15101255887),(863,93091014645392451370721300),(870,126034501659974902867107860),(871,100616455241791),(874,4464580473187998277652),(875,4464580475937247166496),(877,1801492083522560018),(878,1085491220019945631),(879,2398346975800010866710),(881,563016481257619518),(882,121509860581509),(883,4612231011163213062175),(884,123709890871459),(885,127008694296791),(890,262472003526792244406432153644),(904,4611978782643293724694),(905,8080520668986331078804),(906,4259612494375747470105333765986047986839797804),(907,1720443784716410974),(908,70126220901793329763860616),(913,11363649248705133256724),(914,131951932645510),(915,4612109387032487518233),(918,1085495068646211720),(935,1720442135448510495),(936,1085494517749563588),(943,210013231210558),(945,33551491928950896100589612),(947,7584161833),(948,869295895434592406),(950,1004420928095117432),(952,15101173908),(954,80273342496888),(955,13208620915095327490118),(961,262474118076930293647676858374),(979,210013029621791),(984,113945870734198511432958029),(986,89464532510089730620424200),(987,36573843236356081890598937),(988,1387177408666705956),(992,210015110283326),(993,1720443783440949279),(994,3383639),(995,3383607),(996,1720443783642275871),(997,3416445),(1000,1396149973036736534),(1001,9445818464106941382860),(1002,3383679),(1004,4612122919272450531357),(1005,4612100397426224365599),(1007,4612194981816908087344),(1010,11363568183911840456729),(1011,13208364209916567396422),(1013,725145517147291678),(1014,37783433354935644885319712),(1015,36876406948852788856479785),(1016,1153054010859307228),(1017,4501428928088392564768),(1019,833201119059836952),(1020,459414444615991320),(1021,63472786966907651102848931733105393708),(1022,15503909014),(1023,210015110414430),(1024,262470492037476332793191841836),(1025,210015110414398),(1026,122060220391559),(1028,1396146124611698710),(1029,1035951067718557792),(1030,4612194981816908087334),(1031,1013430876330262687),(1032,869283245211238424),(1035,1387138925356941332),(1038,342311506240749574),(1039,968383332164452484),(1042,3416373),(1044,13758603411),(1045,131949516365848),(1047,4612194981816908349520),(1048,127557309071495),(1049,3449209),(1052,1711436585461653564),(1053,7932987261437885997188),(1054,3383655),(1055,14429708423),(1056,210013029646387),(1057,1711436584052031547),(1058,72846562326919316090921136),(1061,2287643992258964013076),(1062,101166009729078),(1063,4612122896731656658969),(1064,13208765030283403370534),(1065,1391681012522254396),(1066,37783433282875301464145940),(1067,4612100385331260874784),(1068,2398346975800010735636),(1069,1711436584387518493),(1070,13758603412),(1071,208915598639164),(1072,208915598770236),(1073,262470492037476332793527459884),(1074,1008928926910234782),(1076,4612100385331395133472),(1078,1387141674270367780),(1079,6752283041383941660822),(1082,549495783079452719),(1084,633883637574137181230851162269),(1085,8117414157133750182035),(1086,11363757328497979400217),(1088,1013431975908999325),(1089,14020088513050473963612),(1090,14020088513050473570349),(1093,1607818055877165076),(1094,11806479192864883712025),(1095,1711436585461653596),(1096,968361341193584760),(1097,968374535333118072),(1099,1720442135448969310),(1100,122060220588179),(1102,9445746393866908999839),(1104,11363649242107862130708),(1105,1607853794636169276),(1106,123709488226502),(1108,118210789040275),(1109,210014908588079),(1110,118210789040287),(1112,13909394532861196697679),(1113,1720443782971187231),(1114,34156213174254881670037540),(1115,1612420614974136387),(1119,140752589529248),(1122,981902929958592674),(1123,968380035039019167),(1126,4612100385331260686367),(1127,15503966423),(1130,11437373172956055117849),(1131,178126320082948),(1133,13134550210374026240036),(1134,25636462686),(1137,13208337187768912502791),(1139,981897982156128310),(1140,119860593524860),(1141,118208439263295),(1142,1720442134375030846),(1143,210014103363639),(1144,11363757329598631878681),(1145,123153423269975),(1146,14429905031),(1149,170982246170686),(1150,7933018794881413316728),(1154,1044962121573073032),(1156,132505782591608),(1163,14430101663),(1165,112713230590085),(1166,13134568225872583925796),(1167,886463599641382996314285588558),(1169,4464580466589988847624),(1172,14020088513050138124341),(1173,1153045213557817503),(1174,36573843258872979106553885),(1175,1080987063992262752),(1178,9445818463007429894320),(1180,13134590746619634556964),(1182,123160269267102),(1184,14765236357),(1185,8818588628804915822788),(1188,11953832471272177737749),(1190,127008022913183),(1191,7261830578286269596025549368918022),(1192,27918278760),(1193,119860593524760),(1196,14430101654),(1197,36875853429412795251048468),(1198,19647332235249081641074710),(1199,7748155322416967704697188575969311),(1200,1396146124611641369),(1201,1013398437381013534),(1202,2804215876716876439558),(1203,11806208975238309601309),(1206,869299743725289634),(1208,14094753691269427855407),(1209,206716307120169),(1211,1720442132025958439),(1212,824246153117728888),(1214,1013432525396369528),(1215,1044962120431878255),(1216,968375087236694163),(1218,1153054011261837488),(1219,92367097765912),(1222,28412155116929533650141204),(1224,126451891085411),(1227,126451958226968),(1230,8053858391),(1232,1387141674538803220),(1236,85772041625732),(1239,132505782591621),(1240,1010196854899879905402200621122),(1243,436884901539864605),(1244,4612194980714175078429),(1245,269902968640626434001976442908),(1247,1085491219013312672),(1249,945894393376387046459726118959),(1250,80273342496855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2517491,get4 s2517491 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2517491 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119413d87b70cc1 0x1dd42e682e10036 0x1f402385c10bce 0xcbc01a83a105da) (w 0x6e042802f0066 0x10041d880930799 0xbc35e801b0032 0x13b429386208037)) (q (w 0x2292017c09d04f6 0xf7400b8019118a 0x1d4a019c01b07c6 0x1af4041404782b6) (w 0x1f600d83e307ba 0x254c0bb824306cd 0x59428988e7113a 0x15743e5850104ee))) (q (q (w 0xb7c276862b0c42 0xc54230847f09de 0x3c47482e305c2 0x10f403f80150dd2) (w 0xcc03e838d0d7a 0xf3c1ee83e307ca 0x17641ff401b8036 0x185428783c30b52)) (q (w 0x6c39840338faa 0x1fe055818080fb 0x127a041c15d0f69 0x9cc2808929068e) (w 0x110404c81d8810b 0x10cc232843f102e 0x29e479877a811f 0xbfa055c3b70f0d)))) (q (q (q (w 0x20c2057c01506fe 0x1e1a057c0af070e 0x213c3df40c9933a 0x3b61c6888081bf) (w 0xd42086c1410855 0xfcc3d3414d8036 0x1c340a6835e82b7 0x10e021817e829b)) (q (w 0xfe2bd803f0fa1 0x15ea0a7c14f0849 0xa5c3e387d512ee 0x1dc4245895282bb) (w 0xec43374165901e 0x261c19983eb07f6 0xa1c12982450cfa 0x5be33f82a30cba))) (q (q (w 0x19bc1fd840f0011 0xa8c32e82870036 0x12220bec67f0ce6 0x5fe4cb81891302) (w 0x260430080650361 0x214433a41918cc2 0x5c412381890766 0x19bc0bf88f50322)) (q (w 0x198414f818f076a 0x1914067816f0ce6 0x5f433883f30f82 0x19fc14382a30cba) (w 0x33c4c38332819f 0x19f40be867107e6 0x19fc151865d050e 0x5be1398034819f))))) (q (q (q (q (w 0x13bc06786690a02 0x5fe223899682fb 0xd20b7c16f0cd1 0x4c407d820f0d7e) (w 0x180c20c856d0abe 0x12d4158834702ae 0x5f41df816f0dae 0x1b8c2588275095e)) (q (w 0x18842cc852b0f96 0x5fc19984ed0c56 0x19a414386770cd6 0xd207dc4ef019e) (w 0x19ac276815785ba 0x884325416f8cd2 0x8e41c6808109ae 0x157c2de898706ee))) (q (q (w 0x10542b084390ce2 0x13c424883470c06 0x14bc287892910be 0x16442ca87d50f96) (w 0x7d425982b10b1e 0x19dc33581bd03da 0x9cc230867b09de 0x10e43394081894e)) (q (w 0x18f4079825c82fb 0x17b40be89290fda 0x3ce13982290f72 0x217c042843901ed) (w 0x16643e582b31252 0x181428786490c86 0x3cc243856906c2 0x3e413984ef0cee)))) (q (q (q (w 0x106c0768670810b 0x45c3ea850f07d6 0x5f449487ed0c62 0xf6a076c27309de) (w 0x16642dc82b3083e 0x175428786490c86 0x15a418f832306c2 0x196c07687b9090e)) (q (w 0x19ec2778677010a 0x21607c808104e6 0x75431b85ef0885 0x157a079c2b104ea) (w 0x24a4278834706c2 0x1f543e585b90a1e 0xb94079858f0b22 0x19ac32d83e50742))) (q (q (w 0x19c413984ef0cee 0xf6416a850e81e7 0x163c46687d507a6 0x9cc2778967023a) (w 0x139c04b80f2831f 0x196c07682330472 0xa9c32e8129031e 0x19840408085039e)) (q (w 0xd407c82730cee 0x33c334867b02de 0x20607d82870cd6 0xaac1e5825f0209) (w 0x135c1b481ff12a6 0x41c1c98071028e 0x42409281c30c96 0x592038c1170cd2)))))) (q (q (q (q (q (w 0x196c038865d071a 0x8e407b8671012e 0x12440be83cf083e 0x24a442f8201022e) (w 0x16643e582b10566 0x20428686490c86 0x118401a827301f2 0xa1c33d80fb02de)) (q (w 0x1c627780cf0cd2 0x1b8c27684a902ad 0x19ac03884bd1056 0x1c60678669050e) (w 0x2062b485d507b5 0xc5a042c3bf07fd 0xfe443140ed935e 0x3de0db814c81e7))) (q (q (w 0x3e6206840b0c69 0x22a07dc1831245 0x1f42011c03f0046 0x47432e403f91f6) (w 0xdcc32d408b825a 0x4dc329408b8116 0x4e433841078c96 0x4b433e4139826a)) (q (w 0xb3410441478d42 0x6643d041578936 0x5963dd87bf0f56 0xbaa0b7c47f0299) (w 0x314060417d871a 0x3e620380f88183 0x1e2083c139020d 0x29416440798276)))) (q (q (q (w 0x4e61c98154814b 0x161209dc4b102f5 0xb641c5415585b2 0x47608e892c82f7) (w 0x25c20c1c27303f5 0x1254177418f89de 0x69e11182ba8323 0x5320d8c2170299)) (q (w 0x5b40a641b78432 0x6ee109814c82db 0x5320dec21d0299 0x11ec0a641c3843e) (w 0x73623e814c8393 0x5320e7c2530299 0x6940a641d58442 0x19e033814c834b))) (q (q (w 0x532030c0610299 0x6140a641ab8356 0x62e0c5814c830b 0x5320c4c1890299) (w 0x6a40a6406580ca 0x6b60d6814c8353 0x5320c3c1870299 0x6e40a641b38366)) (q (w 0x5360da814c8373 0x95a034c19700d1 0x237408d4197832e 0x6d624287148237) (w 0x116a0ebc1c30371 0x12c44e141d98312 0x22b20eec7d5107a 0x23ac35985e705c6))))) (q (q (q (q (w 0x173443488cd10ae 0x18241dd877483bf 0x9fa0f3c6010036 0x92416581ed830a) (w 0x73c06282a3109a 0x27142f141f58476 0x7240a641fb83ce 0x79a0a6c1d50312)) (q (w 0xae01581ad1302 0x25b20d6c1cf03ad 0x73c07b824b02da 0x75625787e682db) (w 0x2820ebc2730b05 0x7ea050c7bf04e6 0xf8c4a941ff8146 0x124c0d3420987ba))) (q (q (w 0xa640188258841b 0x12a40e387170f62 0x187c3ea86210f96 0xec2109c4ef09da) (w 0x1ff43c6889707d6 0x108c0fb8694842f 0x1e2c2768493032a 0x1f0c399858b125e)) (q (w 0x1d7425e88cf07d6 0x11a410941958f1e 0x85c3cb81950f1a 0x29e053875d0746) (w 0x67c2c689651141 0xd1418b80530106 0x5e4303891d05ca 0x188428f852b03c6)))) (q (q (q (w 0x1e343c7875d0c56 0x13b43c581631016 0x1a7c016880b02de 0x22a406381fb003a) (w 0x1f1c30f83628107 0xfac3e18796818f 0x25842ae8649075a 0x5e639986710d6e)) (q (w 0xb43c6864d02dd 0x2f406181fb0d3e 0x2a4041873302f2 0x5ca061c6710f16) (w 0xeca0b9c01f051a 0x3e446740c38186 0x258435b80c3070e 0x12f40b9878d018e))) (q (q (w 0x1e34180878b0ce2 0x19c43c584bd02e6 0x188410687968187 0x11cc061879309da) (w 0x7fc1d040c38f16 0x8ac11b40c791ea 0x3e435b41738132 0x1e343ea88cf014e)) (q (w 0x72c27684a90c3e 0x1e3c3ae832709de 0x8340e681fc814f 0x13b425486210f1a) (w 0x124c3c7875d0396 0x1dec24980a7097a 0xeec3c583bb0772 0x29e1dd84bd125e))))))) (q (q (q (q (q (q (w 0x18241e480910741 0xdfc03080650c6a 0x5e618a8319070e 0x20ec07c82d10e65) (w 0xfac0bc82ed05d2 0x202c3fe88cf0602 0x1dec370846108e6 0x6561dd878b0772)) (q (w 0x1ccc0fbc6e70d6d 0xbb4174883b01f2 0x233c1f587fd0dc2 0xa41e483a083fb) (w 0xe4402280690c6a 0xc640bc838706fe 0x233c18081fd062a 0x5ba034c4790ffa))) (q (q (w 0x188413d83190576 0x1e5c27686950052 0x1e2c1e489410742 0xd6c43e4029806a) (w 0x27409581630152 0x19432987970622 0x246c016869500a6 0x18d44d780a501da)) (q (w 0xeb2052c0350f16 0xee43bd80a50052 0x20f43bb40298776 0x13b4143861f04a2) (w 0x17c41f582f10666 0xe8430480911132 0x654034878d0866 0xee43bd80350f2e)))) (q (q (q (w 0x2461dd87330f16 0x191c3f382290ec5 0xbc4295883d077a 0x1e34315861f135e) (w 0x126c24e831d0632 0x904032806909da 0x1d7401a8091032a 0x1ccc47a816f0f16)) (q (w 0x2461dc83bb0ef6 0xf3c01a8195005d 0xe7c04a402f8122 0x18241d988c50796) (w 0xbb4174883b0762 0x1e5a048c8f50dc2 0x1dec3998091005e 0xca017c3bb0772))) (q (q (w 0xce3c7875d06ca 0xcc116839910c5 0x16d44b0815703aa 0xee427788750bb6) (w 0x1f2c1dd878f0eba 0x20f4020808f02d2 0x10cc2ae82270c3e 0x18840f1862b0a56)) (q (w 0x1b944a0403389da 0x9cc15d8950811f 0x18844b940a588e6 0x11620b4c473041a) (w 0x18820bcc3050316 0x1b54276809704da 0x73418087188317 0xfac07c81f683ab))))) (q (q (q (q (w 0xebc05e860881f3 0x65403441f7900a 0x7f601a87950f2e 0x1134017858d0c8d) (w 0xa404782f10d2a 0x202c3c7875d003a 0xbe3c5878d0866 0xfac35b895f0ffd)) (q (w 0x182405f88990d4e 0x1d7419883bd005e 0x14ac04888f50476 0x20f421981db0c56) (w 0x1f2c0ab861f0faa 0x1e3440584ed0c42 0x25620abc78b09de 0x18d4462837f0106))) (q (q (w 0x1ddc46340838dc2 0x2264454893d05e2 0x20c193802f0c12 0x14ac0ed883d02ae) (w 0x13b431586210c3e 0x8ec47a80910f2e 0x1e3421987951016 0xbc4019402f8f16)) (q (w 0xba41c38797062a 0x246061816f0f16 0x7dc31582bf0d6d 0x1e5c07cc0f909da) (w 0x18d4462837f005a 0x244061816f0dc2 0x1e34405802f0e66 0xd43a4879503fa)))) (q (q (q (w 0x3e417680288187 0xcc43cb803305e2 0xbc39980910186 0x1e540fe878d1016) (w 0xa601a87490f16 0x12a405383010f19 0x1e2c49784930396 0xbe3c9878f0eba)) (q (w 0xd401487970f2a 0x1dec1dc87948053 0x562014c0290067 0x6e407b81b102da) (w 0x19c2048c1cd0312 0x1c443cb40a78052 0x19c401a80a701a6 0x9cc0ca86d68187))) (q (q (w 0x1e540618797005e 0x19c40538035051a 0x5bc1bc80828187 0x1e2c03480a502ae) (w 0x29c01a802f032a 0x1e5406187330ce2 0xbe33880330f2e 0xa3442c80d112b9)) (q (w 0x9cc3cb4069844e 0x66c0334083814e 0x41c42586df0daa 0x20c03480d301ae) (w 0x1e540178671006a 0x1e5a034c0a7051a 0xd4053878b014a 0x9340d482508187)))))) (q (q (q (q (q (w 0x1ff440586d7050e 0x19c3048107017e 0xd4061808300ca 0xbc05380690e66) (w 0x41c0d040698f2a 0x17c0bb846d0ca6 0x1564399828d00c2 0x11418480490f1a)) (q (w 0x14c053879500d2 0xbe3388033005e 0xce0c481c90371 0x171a022c4730b8d) (w 0x126101847103e2 0xd7202fc26b1341 0x14343f387ff0906 0x1a627784330ec6))) (q (q (w 0x20e24e8167087d 0x29e13c849d1146 0x1840b781870359 0x5400781fa8187) (w 0xd64204800f8032 0x10b41ee817c802b 0xda42084019885e 0x10bc0af87d3002a)) (q (w 0x6f40a240d1937e 0x3dc0f681b881ef 0x3e60e781bd00ce 0x52416981bb059d) (w 0x2ee05d8250820f 0x7ea0a2c26b1085 0x3600b800d0026 0x1d42009c0b31011)))) (q (q (q (w 0x6bc4d440178602 0x134032834d0626 0xc043fe8319062a 0x5ca026c00d05d2) (w 0xef4007415782d6 0x1da4062865c82bf 0xb2c32581b1024e 0x1fdc33380cf01ee)) (q (w 0x2102067c669022e 0x8a413340f78d9e 0x1eac23187a0824f 0x69425d834e82d7) (w 0x94412681850356 0xb1c04f81ea82db 0x9cc1468859055e 0x7143ba4177826e))) (q (q (w 0x19f40bb873f11ea 0xf3c09486c31282 0x1a841ea87730f66 0x9320bbc7bf07ae) (w 0x18ca0c2c00d054e 0xba0c3c1631116 0x5de0bb81958036 0x66e41e87d500d1)) (q (w 0x126444281d30a81 0x260403285d08343 0x69600681890122 0x39c43d82a50225) (w 0x1eac44887fc81cf 0x1ecc19b83390d86 0x1eac0b5863e8227 0x44c39f81cf034a))))) (q (q (q (q (w 0x10544a087a10926 0x5dc3aa83cf083a 0x1efc27783d70d42 0x2f407341a98f76) (w 0x31a05ec00d027a 0x44c3d5873f060e 0x10544a087a10332 0x19f41e787bb0352)) (q (w 0x1e543df83d70d42 0x207c1d740e7801a 0x2f60068941017a 0x1db441485d106f1) (w 0x25040b78891017a 0x66609e81f48227 0xba44ac80eb0c81 0x31c44981e706fa))) (q (q (w 0x1b0c19b873f11ea 0x1d541e789410226 0x1efc1eb86a102ee 0x3ac46241a98f2a) (w 0x7c063873e81d7 0x1ff43b687ab05d2 0x1d541e78891017a 0xba407540bd82ee)) (q (w 0x224c1d981e706fa 0xcdc39f88f5018e 0x25043d080bd0d86 0xf3c07384bd0352) (w 0x1efc1eb86a10cfa 0x42a05ec00d0f2a 0x6c05e40c781ba 0x21e40d8896c817b)))) (q (q (q (w 0xf2c32040e7801a 0x1e82075c9590762 0x6c40c241778692 0x6160e78199018a) (w 0x1ecc05e83a302ed 0x5de3d587bb0ee6 0x7343b6840b0099 0xcdc3618199919e)) (q (w 0x1e543df81770cfa 0x73c0d281768353 0x1e543df81a90e7e 0x242401688fc82ef) (w 0x1a8411380de805b 0x6960e784c481bf 0x3841a0806b06f5 0xa6c07e80ff07e2))) (q (q (w 0xdd43ec85430faa 0x13bc1f9863d0c62 0x694361827b10b6 0x1eac06f873f0f7e) (w 0x12f43b987b3017a 0x2743ca812f02ee 0xaa035c67d0d42 0xcc015c1b3031a)) (q (w 0x160c39f81cf0312 0x9ec42d863d0a56 0x27403581c90f7e 0x70c3ca867d0d42) (w 0x214c2c1403382ee 0xf84462802c80d7 0x340b7811307d2 0x9ac13c8562805b)))))))) (q (q (q (q (q (q (q (w 0xcc016817681bf 0xb419b86c2805b 0xb63df87950cfa 0xc9c49e808f0569) (w 0xcc417d80ec81c3 0x3f6047806505da 0x1dd407580a30129 0x30c07080fd1126)) (q (w 0xcc016873f030a 0xa043df402d82ee 0x19f409b80bd0067 0x44e3ca802d0eaa) (w 0x16cc0ea81d10f55 0x141c31e8599056e 0x1efc39f82730926 0x2f41d187bb0226))) (q (q (w 0x1e8401687550f66 0x5b2089c00d0cfa 0x145c3b68133050e 0x6641d889590f7e) (w 0x2164361873f018a 0x1e540898137136e 0x274016875504e2 0x7140ef412f8cfa)) (q (w 0x233439f86c311ea 0x3f43df827310ae 0x2f4089812f0d42 0x1e540168755026e) (w 0x26e43df402d8cfa 0x1eec01686a10f42 0x1b0c09184208227 0x21741f5876d11ae)))) (q (q (q (w 0x25c04f88cf088a 0x18dc2bc87ab0bde 0x2f41d1888f0692 0x1e8424987730f66) (w 0x183c02480df0b3e 0x83433685570bbe 0x1e843b381630f7e 0x1e5433e87b30226)) (q (w 0x1efa089c7bb005a 0x1a843d081630a66 0x4be01687950cfa 0x23d448b808f03f5) (w 0x23c4484133838a 0x7c3d587fd122e 0x7e3d081330e7e 0xb9c4ac801d1125))) (q (q (w 0xef42cf86330c82 0x1ffc40080df090e 0x108424d829b06e2 0x179445084fd1082) (w 0x20940f187cb0faa 0x1ecc29b85350a76 0x9e413583f30ee6 0x2f40b184ef10aa)) (q (w 0xdf404a877482db 0x25640758865011e 0x3ae47a80e10762 0x14c32c816d01b5) (w 0xbec1bf831700c6 0x2a4449808f05da 0xcdc39f80e101d6 0x7c36181230f7e))))) (q (q (q (q (w 0xb43ca867d0f42 0x3860978113097a 0x2f409980330e7d 0x1b0c09487be8067) (w 0x384019c1370066 0x38609787950cfa 0x190c0cf815b02e9 0x151408541378aae)) (q (w 0x67c03b83c50aaa 0x5d40bd881d0b6a 0x1ee431982310936 0x20940f18205034e) (w 0x196421980a7026e 0x18c23080530f56 0xdfc18a80ed002e 0xbb4198835505f6))) (q (q (w 0x3ac0548893011e 0x48c1f983370e7e 0x58c00f84ef0d86 0x1ecc05e87a10f7e) (w 0x27c25e87950ee6 0x4bc07080330132 0x44c01687950cfa 0x7e006896c802f)) (q (w 0x41a016c00d10dd 0x3407c4033801a 0x23e00681d480c7 0x47a006c00d0121) (w 0x6c00b405d80ba 0x15742c983b2802f 0xa6418087c90c92 0x52407380328123)))) (q (q (q (w 0x2661f1800e8067 0x1e3439b84c10d75 0x9ec1508646817b 0xf441ea828481c3) (w 0x2aa073c4ef07de 0x68440040ab802e 0x3bc31e852b00be 0x20340f487de81d7)) (q (w 0x157c04e827b01d6 0x118c24984a909de 0xd0c19f854881d7 0x1ecc3b980ea81db) (w 0x124c231843301da 0xfe40a740eb8952 0x16d207cc4ef05e6 0xc2c32181e3045e))) (q (q (w 0x3ac1fa83c103c2 0x1e84249843301f2 0x3ae27780170f0e 0x16cc054812b01b5) (w 0x14ec006824f00a6 0x1cfc31e81cf0312 0x27413d82fd1072 0x41e3d0849309de)) (q (w 0x220436183df02f9 0x44e0a483eb07f6 0x3a408a804b06f9 0x25f43208575009e) (w 0xfc3618287101e 0x5c3c380b70e4e 0x12e28d814909de 0xdf41d0830f03b1)))))) (q (q (q (q (q (w 0x1cfc0e7800d00c2 0x157c19d81130096 0x5c3c387b30ee6 0x1a840e68795079e) (w 0x23542bf8802809f 0x24c08081b281d3 0xa8c00f82c10196 0x1744030824b049e)) (q (w 0x624019800d00ca 0x5240e68017039e 0x1f2c22a8080803f 0x190c14b82930a56) (w 0xfe43ff803f0c92 0x2dc027831f0956 0x41c350801f0e7e 0x5c3c387b30f42))) (q (q (w 0x3ac3d5879509de 0x1eec3df87550156 0x20c41be40338cfa 0x1cfc02582e90ee2) (w 0xfd40be86a1003e 0x73401983bd07a6 0x2ac3ca80eb0f56 0xf3c33e80170f0e)) (q (w 0xce3dd87bf0eaa 0x3b445a820301dd 0x3e40b183bf0cae 0x1e840b284930866) (w 0x1dcc3d5846b0952 0x1eec00b87870f66 0x15c33c403f89de 0xf4085404f85f2)))) (q (q (q (w 0x36406b8007033e 0xea427488a102c2 0x14ac058817301ca 0x236c02585f3053a) (w 0x1ecc3b985870676 0x1d541e780170f0e 0x15c2003c6a102c6 0xea406a80b7016a)) (q (w 0x1f0402780070782 0x16242d3853d07d6 0x6fc2b385750aa2 0x82c02486590a62) (w 0x155c2e2860f0c86 0x1a840b1820d0a8e 0x9e407387951372 0x1e1c249866d04d6))) (q (q (w 0x1e3b987b3002e 0x78c36689490c35 0x1ffc29086430b3a 0xc7c25583f90fde) (w 0x19b41358279000e 0x111c3d087670926 0x1efc2778033007e 0x1e1c3dd867d0f66)) (q (w 0x123c3ca4007802e 0x166415b8659076e 0xf3c3d088390c7a 0x1e1c139860d0d86) (w 0x19f41568515002e 0x1e3dd80070f7e 0x3a2019c97d0219 0xfe437a8863095a))))) (q (q (q (q (w 0x12a01ec27904d6 0x59c3b883e50dea 0x21b404b87950526 0x1ac0ae83b711aa) (w 0x5c3c387b30ee6 0x1e5201fc7a109de 0x1cfc00fc01f0156 0x19f408386a1007e)) (q (w 0x18f4295855d0c62 0x19b427787a11106 0x123408d403f8f42 0xf613c8961007a) (w 0x37a00fc01f0cf9 0x12404f82e70b3e 0x7c3b386170c36 0x9ec350803d0e7e))) (q (q (w 0x1f542f78611007e 0x18e42ae851f0a56 0x220c31e86310c6e 0x1ecc3b987a10926) (w 0x13bc00b87870cfa 0x1eac3df87bb000e 0xf94089804a807b 0x7c39f83b70f2a)) (q (w 0x5c3c381070d42 0x7e3df87bb0cfa 0x1e843dd866d0676 0xfac2ba404b8f7e) (w 0x2d41d483b70052 0x19642d2851d009e 0x82c103809f09ca 0x64430b843f02e6)))) (q (q (q (w 0x1a8400f876702c6 0x1e84025827b04d6 0x1e1c33e87b30ee6 0xcec18f87ab002e) (w 0x1f1431e852b0a3e 0x184431b85ef0c62 0xf424b84fd0c72 0x1efc27787bb0eaa)) (q (w 0xfc3aa401f800e 0x2b4071403d8642 0xdc17c83a90162 0x4142d2853f06fa) (w 0x5241f280df0ace 0xedc01481f301ba 0x18c43e287d50b5e 0x13bc3d987a11106))) (q (q (w 0xe541fa83230eaa 0x9ac13280170f0e 0xf413d86a104f2 0x1c33e87ab003e) (w 0x55200fc7bb0f7e 0xd2c49c84d5004e 0x1e842498433105e 0x111c27787b302d6)) (q (w 0x1f542f7871707f2 0x5c3c386310c6e 0xa644787a0804f 0x1c3df801f004e) (w 0x1f2c01440278f76 0x7c01381e10c86 0x1efc00380170f0e 0x25f400c401f8f76))))))) (q (q (q (q (q (q (w 0xedc3ca8141117e 0xadc32c80170f0e 0x1f6c31e86c30b32 0xab4139885f0a2a) (w 0x1e1c00387bf003e 0x1e3dd867d002e 0x34200fc0170191 0x10f2013c513071a)) (q (w 0x1fac28986dd1256 0x1c084801f0f2a 0xe743f840298eaa 0x12940e084bb06d2) (w 0x136c49a894305d2 0x1e54289838d0386 0x1c0b78755003e 0x6240d9403d802e))) (q (q (w 0x794296873f039e 0x1fc4208832b094a 0x24d401e8985087a 0xa4361816f0386) (w 0x1a8413d809d0a26 0x5c3c380070d4a 0x7c3ca87bf0cfa 0xdac21e403d8eaa)) (q (w 0x4e40a582250032 0x36c02e80530cb2 0x58c43e85770a72 0x1a8404e8119007a) (w 0x144c3df86a50f42 0x1b0c058801f0f2a 0x5c3c387550052 0x184a014c0070cfa)))) (q (q (q (w 0xfe442f818f04de 0x1f543e5827307ea 0x17c29c85970a6a 0xf629b8825013a) (w 0xf6431d852901fd 0x9cc1fa83f90b62 0x217c4dd84fe807f 0x1b401f404b89de)) (q (w 0x10f201fc51d064a 0x504019807500f6 0x624016404f8cb2 0xfd4291803e805b) (w 0x17e44c8403f87f2 0x224115877512b6 0x2740148271000e 0x16401f40578cfa))) (q (q (w 0x27401e83a700aa 0xbb43d08057009e 0x1b0c1d2872d05d2 0x14c277838d07f6) (w 0x1e543df803d074e 0x1dcc3d9800707de 0xa40a386a1013a 0xfe00b87870cfa)) (q (w 0x61c42a834302a9 0x1e843d5805b02c6 0xe9c01f847902de 0xfe43df84ef007a) (w 0x1e1c3d9877307ea 0x9c40a38007002e 0x19f4350809d0052 0xe3409f8880807b))))) (q (q (q (q (w 0xfbc1fd87950d86 0x1c01e83eb0f0e 0xbd41d4403d802e 0x126c1e980b51002) (w 0x165c3f2826f000a 0x20940c185270f8a 0x9c429b85350a72 0x11e43d5403f813a)) (q (w 0xf4c24884d70ec6 0x24a4253820107b2 0x1ffc446885f09be 0x14ac3ea85910c7a) (w 0xe343b9856f104a 0x1c3d0801f0f2a 0x1efc4c6828909de 0x2740148271028e))) (q (q (w 0x13e01e867d0d42 0x83c1d485c31119 0x15ac06d80550076 0x1afc0028521016a) (w 0xfc02787e50e46 0x1dcc4c6828f0512 0x51c01e84bd0f66 0x1a8404e802904e2)) (q (w 0x5c3c387a10f7e 0x92201dc0070cfa 0x2bc028816f032e 0x25e43ba897d05d2) (w 0x146c0e288810916 0x21644c6873f050e 0x1c1c68273055a 0xa401e80a1027e)))) (q (q (q (w 0x7c3ca803b0f7e 0x146c0e281fa807f 0x1e41be8770809f 0x4d432c83e50066) (w 0xa433e80a1007e 0x1e541c6803b007a 0x2202019c007003e 0x1efa01ec13f12fa)) (q (w 0x1dc401e86c30586 0x1e1c00f8795071a 0xec0148007002e 0x1e33e8033012e) (w 0x26a00bc1310135 0x7ea00fc6670cee 0x3a014c06500c2 0x138443640338916))) (q (q (w 0x19fa01dc227046a 0x4a01ec65d0252 0x8ec05c85630f06 0xf4445885868027) (w 0x223c249856707aa 0x18843e584ef04d6 0x1124021844a807f 0x14643d81fa8087)) (q (w 0x70c0e7802b0359 0x672015c1890392 0x14e2d486db0646 0x15613c849d10c1) (w 0x15e27989bb0289 0xc340eb802310d9 0x8e139828d019a 0x1fec400841904d1)))))) (q (q (q (q (q (w 0x16627783f107a2 0x16e00385db09d9 0x1a02ec433014d 0x7bc3714061876a) (w 0x147c455804503e2 0x13b430f87d50c56 0x3a022c4ef000e 0x1b6206840b10ba)) (q (w 0x23a03ac3bb0329 0x1d6418088a90052 0xa203cc0b90eca 0x3a006c00d1302) (w 0x233c206840b009a 0x1ee1dd8006809b 0xbda040c3b9000d 0x16ac021894f095e))) (q (q (w 0x10e29885510ace 0x52044c01b0eb1 0x193a00ac019117e 0x1ec3cb80070036) (w 0x23e0e6804c8033 0x26e34086990d26 0x26c2036c06d0cbd 0x14ac0c9409f87aa)) (q (w 0x28631087cb0c56 0x4a053c6a50e8d 0x16a4055c0010006 0x15a42b181510b6e) (w 0x1f1c3ea815d11de 0x14ac24c84bf07a6 0x38436a806b0ade 0x1c13d88f105fa)))) (q (q (q (w 0x197a056c22709de 0x1a6435d877f080e 0x2c600d877c815f 0x2cc404803901b5) (w 0x157429d85630026 0x13b40e5862b095a 0x2c4249846f09d6 0x1e402f858304f2)) (q (w 0x2c2009c007044e 0x1ec017800708de 0x1ad44a080508073 0x73422c83010d26) (w 0xdc0e583cf094e 0x604249888f02e2 0x45c06980b11012 0x5742b180130aa6))) (q (q (w 0x9ac2ae852b0f96 0x18ac310861f04ca 0xe427686d500b6 0x1e411380ad015e) (w 0xbc003801909de 0x1dfa009c4bd00f6 0x1d43be4039817a 0x1f042ee808480a3)) (q (w 0x9ac3ea81f90ad2 0x12d430f80a1095a 0x13b421181cb1162 0x4c028849308de) (w 0x1c00c84ef00f2 0xc03f401380f6 0x54c2a785b70736 0x11dc2ff85fd0b5a))))) (q (q (q (q (w 0x182c05580528007 0x15a42b181bf0b6e 0xa4c001849d086e 0x1f1c3ea815d0552) (w 0x15bc295834707a6 0x23c417e86d500d6 0x13bc003807904f6 0x29c04d4003844e)) (q (w 0x14603d802f0036 0x1d43a380090e61 0x11c028800300a7 0x1ec00c802f0026) (w 0x23c3bd4003800e 0x3a009c78d0d6e 0xf943b8880f07be 0x1a4c35a896300a3))) (q (q (w 0x25c04e80130036 0xba001c07b0006 0xb6c0e584930162 0x13b430f883d0952) (w 0x9a009c00708d2 0x1d1c35a816f0286 0x4c023802f0036 0x204001801900f6)) (q (w 0x4e00d87808007 0x1c001878f0772 0x40ab400380f6 0x5442a685b50b52) (w 0x15c23785690ac6 0x192444284ed0e9e 0xff441287cb0c3e 0x15f43e3855d07ee)))) (q (q (q (w 0xa644b0872700e6 0x62778007044e 0x1ccc0c481cf0019 0x363c687490ef6) (w 0x1c249846f0481 0x7340c4845680af 0x129c00d877f0e62 0x2c4249846f0396)) (q (w 0x64000800d000e 0x603c800300f6 0x1d1a02dc1c31089 0x16e02d806b8036) (w 0xbc23084a7071a 0x187c32484ed1006 0xa644b087c70aba 0x14c0064073800e))) (q (q (w 0x1c000804700e6 0x6001807b0032 0x221445b81a3112d 0x1ec43e5883d0faa) (w 0x71c27686210c3e 0x1c25e84a908d2 0x129c02d400d89de 0x25842ae86491006)) (q (w 0x14e1c6816f0532 0x16e03e800900d5 0x34023802f00a6 0x1ec00c80070002) (w 0x4c3c740018006 0x6040807b0002 0xa0c001c13f00a1 0x4e04b801b0d6a))))))))) (q (q (q (q (q (q (q (w 0x1f2c1fb83fd0095 0xa442c884850fe6 0x9cc09081110436 0x22400984ef013a) (w 0x6403d80010102 0x12a009c07b005e 0xfdc1fe87cb0112 0x86c1628591090a)) (q (w 0xca025c2730222 0x14540b7838d06f2 0x28c00a880f0052 0x1ad41f28003027e) (w 0x12c156801b0d26 0x64c21c81b48067 0x1f5441287cb0472 0x16441a3812707ee))) (q (q (w 0xb1408e88cd0b1e 0x9cc088821b0522 0x12e09684ef000e 0xf32028c0810161) (w 0xa1c0104053821e 0x14c0168251036e 0x4b42158189001e 0x204009803304e6)) (q (w 0x1c00c807b0002 0x3043678020805b 0xde422b8065099a 0x11740e68429005a) (w 0x14402b8785071a 0x6c35a80390312 0x4b442c807d0096 0x4c019808904e6)))) (q (q (q (w 0x1c00c807b0002 0x30412840218102 0x3c143837900ca 0xb61f584030fe6) (w 0xb401083dd0131 0x14402b878508ba 0x13bc01c81cd0312 0x9cc096885900fa)) (q (w 0xcc025801b0d6a 0x4c040808900f6 0x66a010c0190002 0xf4c1ec861f0512) (w 0x156c27686d700ba 0x13bc003827308ca 0x22400d80210efa 0xcc09688590062))) (q (q (w 0x4139801300f6 0x1ec01780810032 0x1c052877c8003 0x5a43be40138036) (w 0x144c016c0470043 0x1c35a8143002a 0x6400080130e8e 0x8402d40158036)) (q (w 0x4c00d800707da 0x5600a80190002 0x5434986a50059 0x6400d80130e8e) (w 0xba000c0070002 0x253439a40138776 0x5623985050d72 0x1143e087b903f1))))) (q (q (q (q (w 0xec434b83eb02c6 0x18ac29580c50266 0x1c00a861f0faa 0x1d7c47685868033) (w 0x1ee40fc85670936 0x860b18045034e 0x188427780190d72 0x187c3ea862b0a56)) (q (w 0x1cd200cc007002a 0x188427780190042 0x187c3ea862b0a56 0xfa00ac007002a) (w 0x18ac28f866d0092 0x221423a86270c22 0x13bc00386210f96 0x1c00080128033))) (q (q (w 0x162000c0070772 0x187c2cc87d503ba 0x13b402e83d50c56 0x19d44cb84330ab6) (w 0x19ac01e8673009a 0x13bc33d816f0cee 0x400d8671000e 0x1344cb84ec8027)) (q (w 0x86000816f000e 0x196c42d86371066 0x23401d402d8002 0x14ac41e80410c2a) (w 0x187c21986d50aba 0x8433a89970c56 0x199c1138673009a 0x5bc01680f1030a)))) (q (q (q (w 0x19c400384ef0cf6 0x400986690036 0x199c1138090805b 0x432e86710056) (w 0x1f5404380688057 0x126c14a87cb107a 0x12d419986210c3e 0x19d44cb84ed00ba)) (q (w 0x13bc33b866b0056 0x1c338865d07e6 0x6c33d80010ce6 0xb400080130cd2) (w 0xe1c1bf815e8027 0x124424d84d700d2 0x27c48f84fd094e 0x37c2b483f10b4a))) (q (q (w 0x10cc3e5883d0faa 0x265c310861f0276 0x13401086670cea 0x5bc33b866b030a) (w 0x9e4003866f09de 0x70c13d865b04d6 0x433982730cd2 0x28c06380948043)) (q (w 0x7ec32588e300ee 0x20f406180630086 0x33c143829b0a96 0xccc315861f0cce) (w 0x265c21984ed0dce 0x5bc33b802b0cea 0xfcc07e86730cd2 0x1c33786710cba)))))) (q (q (q (q (q (w 0x99433880210002 0x196c139826b04f2 0x19ec009800104f6 0x19fc000866f0036) (w 0x15c33940138002 0x196c33f80130002 0x20ac276401b8002 0x2a43e887c70c3e)) (q (w 0x1c92010c6670532 0x12f400d806d107e 0x6e000866f0026 0xa445480210ff9) (w 0x1bac180817d120a 0x4c25e8007039a 0x4337801b0cba 0x19d4006867e8043))) (q (q (w 0x4c33b8021001b 0x86000801b0cba 0xae00084470ff1 0x1f540b8897f0a21) (w 0x20ac276861f047a 0x734180802b0532 0x19c41f98013097a 0x19bc00d865d0042)) (q (w 0x19dc0068001000e 0x400d865d0026 0x17e417681fa801b 0x4e0b780290e5a) (w 0x6e0c480710175 0x19c1c08379001d 0x5c08b864b0916 0xe340b78677003e)))) (q (q (q (w 0x19fc009801b0cce 0x9a00bc001000e 0x28c001401b9022 0x6c33480170cb6) (w 0xe8c009816f0212 0x5e0008671001a 0x1bc03381590299 0x49404581030c96)) (q (w 0x8240658093022e 0x94414882730fe6 0x624038866908ba 0xfec34886670012) (w 0x2c00880170cba 0x1c1d186710026 0x3433f84ef097a 0x3400383b50002))) (q (q (w 0x17c07a82688017 0x19dc33583d300d2 0x25c00240118002 0x196c0278003006e) (w 0x24a432e849b0022 0x1894139818f10be 0x19dc33580090cd2 0x1f2c315852b0b32)) (q (w 0x20c30f87d5107a 0x10cc276862103c6 0x1c000867f09de 0x9cc186803a800b) (w 0x22cc020801b0cd2 0xcb40028667044e 0x19fc25e867709de 0x14ac2ae86730866))))) (q (q (q (q (w 0x20f431087cb0c56 0x5fc276861f0faa 0x1c00083a30ce2 0x2c33a816f001a) (w 0x1c00683b50002 0x9cc3fb824a800b 0x19cc4158493096a 0x1c33f80710476)) (q (w 0x62400080050cf6 0x72c24986728013 0x19ec33b866b0952 0x2435886750cfe) (w 0x260038001000a 0x129c00181790e49 0x1f5445981cb0cba 0x13b413d861f0cb6))) (q (q (w 0x19cc41584930316 0x19ec33b866b039a 0x34003867f000a 0xe00080090cce) (w 0x7842ed87b101e5 0x71c27784a90e2e 0x433f86770cd6 0x1c276861f0faa)) (q (w 0x199c00186750d62 0x1c00686710012 0x18400080050cf6 0x85415d4003801a) (w 0x13b433486210d4a 0xc3398473014a 0x433880070cfe 0x19ec0b48672800b)))) (q (q (q (w 0x1c33f8003000a 0xcf410840058002 0x147c24380fb04b6 0x14842b586290bc2) (w 0x15402285310aa2 0x14ac3dc86210f96 0x433b81630c56 0x1f5400283f30ffe)) (q (w 0xc23984ed0c3e 0x2fc07b4009800e 0x67c0fd88a102e2 0xb9c19a801d004a) (w 0x13ec1f980090c66 0x69c47a80150936 0x147c33580a50576 0x216c30f87d503c6))) (q (q (w 0x1142b485a3000a 0x18ac29587b90cee 0x18843e5805502c6 0xc339847309da) (w 0x2611d80070002 0x21743898917001d 0x994334865d027a 0x21b401187c9012e)) (q (w 0x196c0048667102e 0x58c002867710b6 0x1f2c315852b0aba 0x13b430f87d50c42) (w 0x19bc001867308e6 0x433f80070002 0x260028007076a 0x19dc33580190ce5))))))) (q (w 0xc004847509da 0x19fc0008007000a 0x350002 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h59 h63 h64 h76 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2517491 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1182,Z2409,Z3797⟩,⟨Z377,Z1540,(R (R Z2695 u114 114) u124 124),Z3940⟩,⟨Z718,(R u100 Z1799 100),(R (R Z3181 u58 58) u64 64),Z4024⟩,⟨Z959,(R u100 Z2044 100),Z3577,Z4127⟩⟩,⟨⟨(R u1 Z39 1),Z1227,(R Z2459 u64 64),Z3859⟩,⟨(R Z481 u42 42),Z1584,Z2795,(R Z3958 u124 124)⟩,⟨Z783,(R u37 Z1875 37),Z3325,(R Z4044 u90 90)⟩,⟨(R Z1014 u28 28),(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3639,(R (R Z4145 u114 114) u124 124)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1365 u28 28) u59 59),(R Z2565 u58 58),Z3881⟩,⟨Z555,Z1641,Z2863,Z3977⟩,⟨Z812,(R u37 Z1909 37),Z3456,(R Z4063 u126 126)⟩,⟨(R u85 Z1060 85),(R u37 Z2281 37),Z3703,(R u85 Z1060 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u85 Z1481 85),Z2647,(R Z3921 u76 76)⟩,⟨Z622,(R u101 (R u65 Z1692 65) 101),(R u57 Z2924 57),Z4000⟩,⟨Z897,(R u37 Z1972 37),Z3519,(R Z4087 u114 114)⟩,⟨(R u85 Z1107 85),(R u106 Z2362 106),Z3762,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1199,Z2417,Z3823⟩,⟨Z406,(R u63 Z1557 63),(R u37 (R u21 Z2719 21) 37),(R Z3944 u90 90)⟩,⟨Z724,Z1811,(R u63 Z3231 63),Z4029⟩,⟨Z971,(R u100 Z2050 100),Z3608,(R Z4131 u126 126)⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1242 57),(R Z2482 u108 108),Z3863⟩,⟨Z512,Z1596,(R u63 Z2811 63),Z3963⟩,⟨Z787,(R u101 Z1890 101),Z3337,(R (R Z4048 u90 90) u126 126)⟩,⟨Z1023,(R Z2196 u59 59),Z3645,Z4150⟩⟩,⟨⟨(R u65 Z118 65),(R Z1388 u89 89),(R Z2615 u59 59),Z3886⟩,⟨(R Z559 u76 76),Z1651,(R Z2885 u64 64),(R Z3983 u90 90)⟩,⟨Z819,Z1931,Z3465,Z4070⟩,⟨(R u85 Z1066 85),(R u101 Z2304 101),Z3724,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z188 u76 76),Z1504,Z2652,(R Z3925 u76 76)⟩,⟨Z648,(R u106 (R u100 Z1749 100) 106),(R u57 Z2928 57),Z4004⟩,⟨Z903,(R u101 Z1998 101),Z3525,Z4092⟩,⟨(R u21 Z1130 21),(R u106 Z2373 106),Z3774,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1206,(R Z2434 u127 127),Z3829⟩,⟨(R u65 Z434 65),(R u63 Z1563 63),Z2753,Z3948⟩,⟨Z763,(R u100 Z1854 100),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4034 u90 90)⟩,⟨Z984,(R u100 Z2056 100),Z3615,Z4136⟩⟩,⟨⟨(R u65 Z68 65),Z1294,(R Z2487 u108 108),Z3873⟩,⟨Z519,(R (R Z1628 u28 28) u64 64),(R u63 Z2824 63),Z3967⟩,⟨Z791,(R u101 Z1895 101),Z3410,Z4055⟩,⟨Z1036,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3665,Z4155⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1393 u89 89) u123 123),Z2630,Z3908⟩,⟨(R u44 Z569 44),Z1656,Z2903,Z3987⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1939 101),Z3500,Z4074⟩,⟨(R u21 Z1077 21),Z2332,Z3745,(R u21 Z1077 21)⟩⟩,⟨⟨Z288,Z1512,Z2660,(R Z3931 u76 76)⟩,⟨Z671,Z1765,(R u57 Z3111 57),Z4009⟩,⟨Z936,Z2020,Z3564,Z4096⟩,⟨(R u21 Z1142 21),(R u63 Z2390 63),Z3780,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1221,Z2439,Z3840⟩,⟨Z462,(R u63 Z1572 63),Z2768,Z3954⟩,⟨Z778,(R (R u100 Z1868 100) u108 108),Z3317,(R Z4040 u90 90)⟩,⟨Z990,(R u57 Z2083 57),Z3619,(R Z4141 u114 114)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1314 u28 28) u58 58),Z2554,Z3877⟩,⟨Z531,Z1634,(R Z2856 u127 127),(R Z3973 u114 114)⟩,⟨Z797,(R u101 (R Z1904 u69 69) 101),Z3437,Z4059⟩,⟨Z1040,(R u44 Z2233 44),Z3677,(R Z4159 u126 126)⟩⟩,⟨⟨Z152,(R u21 Z1449 21),(R Z2643 u113 113),(R Z3915 u124 124)⟩,⟨(R u44 Z580 44),(R u37 (R u1 Z1666 1) 37),Z2909,Z3992⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1960 37),Z3510,Z4083⟩,⟨(R u21 Z1083 21),Z2349,Z3753,(R u21 Z1083 21)⟩⟩,⟨⟨Z331,Z1518,(R u100 Z2679 100),(R Z3935 u76 76)⟩,⟨Z689,(R Z1788 u36 36),(R u57 Z3124 57),(R Z4013 u126 126)⟩,⟨Z946,(R Z2033 u36 36),Z3570,(R Z4100 u126 126)⟩,⟨(R u85 Z1166 85),(R u63 Z2399 63),Z3787,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1189,Z2412,Z3816⟩,⟨Z401,(R (R Z1548 u90 90) u126 126),Z2700,Z3941⟩,⟨Z719,(R u100 Z1800 100),(R Z3182 u64 64),Z4025⟩,⟨Z962,Z2045,Z3578,Z4128⟩⟩,⟨⟨(R u1 Z43 1),Z1228,Z2463,Z3860⟩,⟨(R u106 Z492 106),Z1585,(R (R Z2801 u114 114) u126 126),(R Z3959 u126 126)⟩,⟨Z784,(R u37 Z1879 37),Z3327,(R Z4045 u90 90)⟩,⟨(R Z1015 u28 28),Z2170,Z3641,(R (R Z4146 u114 114) u126 126)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1366 u28 28) u59 59),(R Z2566 u58 58),Z3882⟩,⟨Z556,Z1644,Z2866,(R Z3978 u124 124)⟩,⟨Z813,(R u37 Z1910 37),Z3458,Z4065⟩,⟨(R u85 Z1062 85),(R u37 Z2287 37),Z3716,(R u85 Z1062 85)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1496 u89 89) u125 125),Z2648,(R Z3922 u76 76)⟩,⟨(R Z639 u5 5),(R u101 (R u65 Z1698 65) 101),(R u57 Z2925 57),(R Z4001 u114 114)⟩,⟨Z898,(R u101 Z1987 101),Z3521,(R Z4088 u114 114)⟩,⟨(R u85 Z1108 85),(R u106 Z2366 106),Z3763,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1201,Z2421,Z3825⟩,⟨(R u1 Z408 1),Z1559,(R u37 (R u21 Z2720 21) 37),Z3945⟩,⟨Z746,Z1817,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4030⟩,⟨Z972,Z2051,Z3611,(R Z4133 u114 114)⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1245 57),(R Z2483 u108 108),Z3864⟩,⟨Z515,(R Z1603 u127 127),(R u63 Z2814 63),(R Z3964 u90 90)⟩,⟨Z788,(R u101 Z1891 101),Z3339,Z4050⟩,⟨Z1024,Z2214,Z3649,(R Z4151 u124 124)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1389 u89 89) u123 123),(R Z2616 u59 59),(R Z3895 u76 76)⟩,⟨(R Z560 u76 76),Z1653,Z2886,(R Z3984 u90 90)⟩,⟨Z823,(R u101 Z1932 101),Z3467,(R Z4071 u114 114)⟩,⟨(R u85 Z1068 85),(R u101 Z2317 101),Z3733,(R u85 Z1068 85)⟩⟩,⟨⟨Z261,Z1507,Z2654,(R Z3926 u76 76)⟩,⟨Z651,(R u100 Z1751 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4006⟩,⟨Z906,(R u101 Z1999 101),Z3545,Z4093⟩,⟨(R u21 Z1131 21),Z2382,Z3775,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1213,Z2435,Z3830⟩,⟨(R u65 Z443 65),(R u63 Z1566 63),Z2764,Z3951⟩,⟨Z773,(R u100 Z1857 100),Z3310,(R Z4035 u90 90)⟩,⟨Z985,Z2057,Z3616,Z4137⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1310 u28 28) u58 58),(R u57 Z2490 57),Z3874⟩,⟨Z520,(R (R Z1629 u28 28) u64 64),(R u63 Z2826 63),Z3968⟩,⟨Z793,(R u101 Z1896 101),Z3412,Z4056⟩,⟨Z1037,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3666,(R Z4156 u124 124)⟩⟩,⟨⟨Z141,Z1425,Z2639,Z3909⟩,⟨(R u44 Z572 44),Z1657,Z2906,Z3988⟩,⟨(R u21 (R u1 Z842 1) 21),Z1957,Z3501,Z4075⟩,⟨(R u21 Z1078 21),Z2339,Z3746,(R u21 Z1078 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1513,Z2662,(R (R Z3932 u76 76) u114 114)⟩,⟨Z672,Z1782,(R u57 Z3112 57),Z4010⟩,⟨Z941,Z2021,Z3566,(R Z4097 u124 124)⟩,⟨(R u21 Z1144 21),(R u63 Z2392 63),Z3783,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1223,(R u44 Z2442 44),Z3841⟩,⟨Z465,(R u63 Z1573 63),Z2770,Z3955⟩,⟨Z779,(R (R u100 Z1869 100) u108 108),Z3318,(R Z4041 u90 90)⟩,⟨Z1002,(R Z2086 u42 42),Z3620,(R Z4142 u114 114)⟩⟩,⟨⟨(R u1 Z92 1),Z1341,Z2560,Z3878⟩,⟨Z550,Z1637,(R Z2858 u127 127),Z3974⟩,⟨Z805,Z1905,Z3439,Z4060⟩,⟨Z1041,(R u44 Z2242 44),Z3689,(R Z4162 u124 124)⟩⟩,⟨⟨Z155,(R u21 Z1452 21),(R (R Z2644 u113 113) u123 123),(R Z3918 u76 76)⟩,⟨(R Z586 u28 28),(R u37 (R u1 Z1672 1) 37),Z2910,Z3997⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1961 37),Z3512,Z4084⟩,⟨(R u21 Z1085 21),(R Z2351 u42 42),Z3756,(R u21 Z1085 21)⟩⟩,⟨⟨Z335,Z1519,Z2680,(R Z3936 u76 76)⟩,⟨Z690,(R u100 Z1796 100),Z3178,(R Z4014 u126 126)⟩,⟨Z954,(R Z2034 u36 36),Z3572,Z4124⟩,⟨(R u85 Z1167 85),(R u63 Z2401 63),Z3789,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1194,Z2413,Z3817⟩,⟨Z402,(R (R Z1551 u90 90) u126 126),(R u37 (R u21 Z2710 21) 37),Z3942⟩,⟨Z720,(R u100 Z1801 100),(R Z3183 u58 58),(R Z4026 u114 114)⟩,⟨Z967,(R u100 Z2048 100),Z3579,Z4129⟩⟩,⟨⟨(R u1 Z44 1),Z1231,Z2464,Z3861⟩,⟨(R u106 Z503 106),Z1587,(R (R Z2804 u114 114) u126 126),Z3961⟩,⟨Z785,(R u37 (R Z1888 u5 5) 37),Z3328,(R Z4046 u90 90)⟩,⟨Z1020,(R u44 Z2171 44),Z3642,Z4148⟩⟩,⟨⟨(R u65 Z116 65),Z1373,(R Z2567 u58 58),Z3883⟩,⟨Z557,Z1646,(R Z2880 u64 64),(R Z3979 u126 126)⟩,⟨Z817,(R u37 Z1911 37),Z3460,Z4066⟩,⟨(R u85 Z1064 85),(R u37 Z2294 37),Z3718,(R u85 Z1064 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1500,Z2649,(R (R Z3923 u76 76) u90 90)⟩,⟨(R Z643 u5 5),Z1712,(R u57 Z2926 57),(R Z4002 u114 114)⟩,⟨Z899,(R u101 Z1995 101),Z3522,Z4089⟩,⟨(R u85 Z1109 85),(R u106 Z2368 106),Z3764,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1202,Z2426,Z3826⟩,⟨(R u1 Z415 1),(R u63 Z1560 63),(R u101 (R u85 Z2736 85) 101),Z3946⟩,⟨Z747,(R u100 Z1847 100),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z4031 u124 124)⟩,⟨Z982,(R u100 Z2054 100),Z3613,Z4134⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1251 57),(R Z2484 u108 108),Z3866⟩,⟨Z516,Z1606,(R u63 Z2815 63),Z3965⟩,⟨Z789,(R u101 Z1892 101),Z3341,Z4051⟩,⟨Z1029,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3661,(R Z4152 u126 126)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1390 u89 89) u123 123),(R Z2618 u59 59),Z3898⟩,⟨(R Z561 u76 76),Z1654,Z2894,Z3985⟩,⟨(R Z824 u76 76),(R u101 Z1933 101),Z3491,Z4072⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2325 u105 105) u125 125),Z3737,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z262,Z1510,Z2656,(R Z3927 u76 76)⟩,⟨(R Z665 u69 69),(R u106 (R u100 Z1753 100) 106),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4007⟩,⟨Z921,Z2009,Z3551,Z4094⟩,⟨(R u21 Z1133 21),(R u63 Z2385 63),Z3776,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1217,(R u44 Z2436 44),Z3833⟩,⟨(R (R Z455 u89 89) u105 105),(R u63 Z1569 63),Z2765,Z3952⟩,⟨Z774,(R (R u100 Z1865 100) u108 108),(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z4036 u90 90)⟩,⟨Z988,(R u57 Z2076 57),Z3617,(R Z4138 u124 124)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1311 u28 28) u58 58),Z2511,Z3875⟩,⟨Z521,(R (R Z1631 u28 28) u64 64),Z2829,Z3971⟩,⟨Z794,(R u101 Z1898 101),Z3432,(R Z4057 u114 114)⟩,⟨Z1038,(R u44 Z2229 44),Z3668,(R Z4157 u124 124)⟩⟩,⟨⟨Z146,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z2641 u113 113) u123 123),Z3911⟩,⟨(R u44 Z574 44),Z1658,Z2907,Z3990⟩,⟨(R u21 (R u1 Z847 1) 21),Z1958,Z3508,(R Z4076 u124 124)⟩,⟨(R u21 Z1080 21),Z2343,Z3749,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1515,Z2665,(R Z3933 u76 76)⟩,⟨Z684,Z1783,(R u63 (R u57 Z3117 57) 63),(R Z4011 u124 124)⟩,⟨Z943,Z2025,Z3568,(R Z4098 u124 124)⟩,⟨(R u21 Z1145 21),(R u63 Z2394 63),Z3784,(R u21 Z1145 21)⟩⟩⟩,⟨⟨⟨Z35,Z1225,(R u44 Z2446 44),Z3854⟩,⟨Z471,Z1574,Z2771,Z3956⟩,⟨Z780,(R (R u100 Z1870 100) u108 108),Z3321,(R (R Z4042 u90 90) u114 114)⟩,⟨(R Z1011 u28 28),(R u122 (R u106 Z2160 106) 122),Z3632,(R Z4143 u114 114)⟩⟩,⟨⟨(R u1 Z100 1),(R (R Z1363 u28 28) u59 59),(R Z2562 u58 58),Z3879⟩,⟨Z551,Z1638,Z2859,Z3975⟩,⟨Z806,(R u37 Z1906 37),Z3446,Z4061⟩,⟨(R u21 Z1044 21),Z2276,Z3690,(R Z4163 u126 126)⟩⟩,⟨⟨Z158,Z1470,(R Z2645 u123 123),(R Z3919 u76 76)⟩,⟨Z618,(R u37 (R u1 Z1677 1) 37),Z2911,Z3998⟩,⟨Z894,(R u37 Z1969 37),Z3515,Z4085⟩,⟨(R u85 Z1105 85),(R u106 Z2356 106),Z3757,(R u85 Z1105 85)⟩⟩,⟨⟨(R Z347 u69 69),Z1520,(R u100 Z2683 100),(R (R Z3937 u76 76) u124 124)⟩,⟨Z694,(R u100 Z1797 100),(R (R Z3179 u58 58) u64 64),Z4018⟩,⟨Z956,(R u100 Z2042 100),Z3574,(R Z4125 u114 114)⟩,⟨(R u85 Z1168 85),(R u63 Z2402 63),Z3793,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1195,Z2415,Z3820⟩,⟨Z404,Z1553,(R u37 (R u21 Z2716 21) 37),Z3943⟩,⟨Z723,Z1808,(R (R Z3184 u58 58) u64 64),Z4027⟩,⟨Z970,(R u100 Z2049 100),Z3596,(R Z4130 u124 124)⟩⟩,⟨⟨(R u1 Z45 1),(R u57 Z1239 57),Z2465,Z3862⟩,⟨(R (R Z506 u76 76) u90 90),Z1591,Z2806,Z3962⟩,⟨Z786,(R u101 Z1889 101),Z3331,(R (R Z4047 u90 90) u124 124)⟩,⟨Z1021,(R u44 Z2177 44),Z3644,Z4149⟩⟩,⟨⟨(R u65 Z117 65),Z1384,Z2594,Z3884⟩,⟨Z558,Z1649,(R Z2881 u64 64),Z3982⟩,⟨Z818,(R u37 Z1913 37),Z3462,Z4069⟩,⟨(R u85 Z1065 85),Z2299,Z3722,(R u85 Z1065 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1501,Z2651,(R Z3924 u76 76)⟩,⟨Z645,(R (R Z1734 u36 36) u42 42),(R u57 Z2927 57),Z4003⟩,⟨Z901,(R u101 Z1996 101),Z3524,Z4090⟩,⟨(R u85 Z1111 85),Z2370,Z3767,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1205,(R Z2432 u127 127),Z3827⟩,⟨Z429,(R u63 Z1562 63),(R u101 (R u85 Z2742 85) 101),Z3947⟩,⟨Z751,(R u100 Z1848 100),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z4032 u126 126)⟩,⟨Z983,(R u100 Z2055 100),Z3614,Z4135⟩⟩,⟨⟨(R u65 Z66 65),Z1293,(R Z2486 u108 108),Z3868⟩,⟨Z518,Z1608,(R u63 Z2823 63),Z3966⟩,⟨Z790,(R u101 Z1894 101),Z3395,Z4052⟩,⟨Z1032,(R (R Z2218 u105 105) u108 108),Z3663,Z4154⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1391 u89 89) u123 123),(R Z2619 u59 59),(R Z3901 u90 90)⟩,⟨(R Z563 u76 76),Z1655,Z2896,Z3986⟩,⟨Z830,(R u101 Z1934 101),Z3498,Z4073⟩,⟨Z1076,Z2329,Z3742,Z1076⟩⟩,⟨⟨Z287,Z1511,Z2658,(R Z3930 u76 76)⟩,⟨(R Z666 u69 69),(R u106 Z1756 106),(R u63 (R u57 Z3106 57) 63),Z4008⟩,⟨(R (R Z934 u90 90) u114 114),Z2011,Z3563,Z4095⟩,⟨(R u21 Z1140 21),(R u63 Z2388 63),Z3778,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1219,Z2437,Z3835⟩,⟨Z459,(R u63 Z1571 63),Z2767,(R Z3953 u114 114)⟩,⟨Z777,(R (R u100 Z1866 100) u108 108),(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z4037 u90 90)⟩,⟨Z989,(R u57 Z2080 57),Z3618,(R Z4139 u126 126)⟩⟩,⟨⟨Z88,(R (R Z1312 u28 28) u58 58),Z2542,Z3876⟩,⟨Z522,(R (R Z1632 u28 28) u64 64),Z2838,Z3972⟩,⟨Z796,(R u101 Z1901 101),Z3433,Z4058⟩,⟨Z1039,(R u44 Z2230 44),Z3670,(R Z4158 u126 126)⟩⟩,⟨⟨Z149,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R Z2642 u113 113) u123 123),Z3913⟩,⟨(R u44 Z578 44),Z1659,Z2908,Z3991⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1959 37),Z3509,(R Z4077 u126 126)⟩,⟨(R u21 Z1081 21),Z2345,Z3752,(R u21 Z1081 21)⟩⟩,⟨⟨Z305,Z1516,(R Z2670 u36 36),(R Z3934 u76 76)⟩,⟨Z687,(R Z1787 u36 36),(R u63 (R u57 Z3118 57) 63),(R Z4012 u124 124)⟩,⟨Z945,(R Z2032 u36 36),Z3569,(R Z4099 u126 126)⟩,⟨(R u85 Z1156 85),(R u63 Z2398 63),Z3786,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1226,(R u44 Z2448 44),Z3858⟩,⟨Z473,Z1580,Z2776,Z3957⟩,⟨Z782,(R u37 Z1873 37),Z3322,(R Z4043 u90 90)⟩,⟨(R Z1013 u28 28),(R u122 (R u106 Z2163 106) 122),Z3635,(R Z4144 u114 114)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1364 u28 28) u59 59),(R Z2563 u58 58),Z3880⟩,⟨Z554,Z1640,Z2860,Z3976⟩,⟨Z807,(R u37 Z1907 37),Z3447,(R Z4062 u124 124)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z2278 37),Z3701,(R (R Z4165 u124 124) u126 126)⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1475 85),(R (R Z2646 u113 113) u123 123),(R Z3920 u76 76)⟩,⟨Z621,(R u37 (R u1 Z1678 1) 37),(R u57 Z2923 57),Z3999⟩,⟨Z896,(R u37 Z1970 37),Z3517,Z4086⟩,⟨(R u85 Z1106 85),Z2359,Z3759,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1529,(R u100 Z2692 100),(R (R Z3938 u76 76) u126 126)⟩,⟨Z697,(R u100 Z1798 100),(R (R Z3180 u58 58) u64 64),Z4021⟩,⟨Z957,(R u100 Z2043 100),Z3575,Z4126⟩,⟨(R u85 Z1170 85),Z2404,Z3794,(R u85 Z1170 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
