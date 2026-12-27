import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100065222246416) (lf 57349) (lf 57349)) (lf 29140078338053) (lf 15503777927) (lf 1067481769849749676)) (node (node (lf 110510650499207) (lf 11275624488) (lf 110510650499207) (lf 110510650499207)) (lf 1433773) (lf 44535523123217) (lf 25502122044)) (node (node (lf 83417800140907063963435012) (lf 136351656640566) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030833297) (lf 1810525) (lf 3260711)) (node (node (lf 88521223397525) (lf 139654083887216) (lf 88521223397525) (lf 88521223397525)) (lf 103916332548268) (lf 128108608413863) (lf 3162463))) (node (node (node (lf 872488965) (lf 92369177608216) (lf 872488965) (lf 872488965)) (lf 8412526040113556504708) (lf 8560226109437932765320) (lf 140203773452463)) (node (node (lf 112710479126669) (lf 15435874339) (lf 112710479126669) (lf 112710479126669)) (lf 3020201997) (lf 123709085573265) (lf 141303956250849)) (node (node (lf 30238650343447) (lf 16107044931) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 1008927827197329612) (lf 3391797)) (node (lf 86441664234464075638292494) (lf 105015642808479) (lf 57731273269289) (lf 3506533))) (node (node (node (lf 2617368583) (lf 10469269532) (lf 2617368583) (lf 2617368583)) (lf 127005875298439) (lf 6241787981) (lf 141303419363505)) (node (node (lf 1187857) (lf 116559507521576) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 186923151433748) (lf 3514795)) (node (node (lf 10671546503) (lf 125358553464916) (lf 10671546503) (lf 10671546503)) (lf 136901614297241) (lf 140202833862863) (lf 3522881)) (node (lf 18144022470681) (lf 581699) (lf 136905372803303) (lf 3457393))) (node (node (node (lf 1122313) (lf 92369580261406) (lf 1122313) (lf 1122313)) (lf 128104984289447) (lf 7449747535) (lf 991335)) (node (node (lf 10134659219) (lf 126455917625396) (lf 10134659219) (lf 10134659219)) (lf 3288719401) (lf 1843353) (lf 3408153)) (node (node (lf 50029859676187) (lf 15772450916) (lf 50029859676187) (lf 50029859676187)) (lf 104466222637210) (lf 15101305041) (lf 3260747)) (node (lf 123705863954589) (lf 125907571875973) (lf 893035) (lf 3416479)))) (node (node (node (node (lf 9518817198302440767492) (lf 116557896908816) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88255274378863047984037892) (lf 44535120453641) (lf 62129856897071)) (node (node (lf 92918464454789) (lf 12215148598) (lf 92918464454789) (lf 92918464454789)) (lf 1433763) (lf 62127843418185) (lf 69826438225983)) (node (node (lf 99516339626131) (lf 14227767363) (lf 99516339626131) (lf 99516339626131)) (lf 1080961229026328720) (lf 53332555767885) (lf 3457321)) (node (lf 6936696433977169445004) (lf 4228341791) (lf 127558852591782) (lf 3318163))) (node (node (node (lf 2483200005) (lf 13087473688) (lf 2483200005) (lf 2483200005)) (lf 56628003282983) (lf 12175328519692063703106) (lf 62129856946257)) (node (node (lf 918828891648401540) (lf 1925283) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686309) (lf 123709085556881) (lf 3162371)) (node (node (lf 100615582834835) (lf 17046683715) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091735) (lf 69825498701903) (lf 3522869)) (node (lf 122606352326807) (lf 860289795624386718) (lf 66527500738633) (lf 3342697))) (node (node (node (lf 79187223900077411688054791) (lf 100066027552796) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1384489) (lf 7315497029) (lf 8892402629997261095088)) (node (node (lf 82209907429036952849072136) (lf 11275165736) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879702695) (lf 1745045) (lf 3293449)) (node (node (lf 1253401) (lf 131955623329876) (lf 1253401) (lf 1253401)) (lf 1116994424628740264) (lf 14967070879) (lf 3227973)) (node (lf 2214846481) (lf 46734412161093) (lf 128108608430249) (lf 3277175))) (node (node (node (lf 40134925950983) (lf 13087522846) (lf 40134925950983) (lf 40134925950983)) (lf 128105521160329) (lf 7449862223) (lf 843831)) (node (node (lf 15944596496403) (lf 136351522422836) (lf 15944596496403) (lf 15944596496403)) (lf 3288702993) (lf 15101239497) (lf 3522841)) (node (node (lf 120407194837147) (lf 15435915366) (lf 120407194837147) (lf 120407194837147)) (lf 499771) (lf 59930430971973) (lf 3211601)) (node (lf 1008894837821472912) (lf 7822338331541218279556) (lf 1941613) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 15771762704) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 57729796874249) (lf 110621361578709332567638062)) (node (node (lf 92919001391241) (lf 13422362659) (lf 92919001391241) (lf 92919001391241)) (lf 1925307) (lf 53331750363153) (lf 140754603065566)) (node (node (lf 99516071190661) (lf 15301640259) (lf 99516071190661) (lf 99516071190661)) (lf 169328817643556) (lf 6510321693) (lf 3195179)) (node (lf 8117414155484147122316) (lf 8523341879) (lf 62129454243941) (lf 3440993))) (node (node (node (lf 10000343173) (lf 125354526933016) (lf 10000343173) (lf 10000343173)) (lf 88859811120685952352403462) (lf 1695939) (lf 62129722499121)) (node (node (lf 87420906365063) (lf 16644333688) (lf 87420906365063) (lf 87420906365063)) (lf 12684992677) (lf 132505178546321) (lf 3252619)) (node (node (lf 10671562903) (lf 125357748158536) (lf 10671562903) (lf 10671562903)) (lf 101167352037526) (lf 69825364353055) (lf 3211583)) (node (lf 122606218076303) (lf 4094042145) (lf 66528037642281) (lf 3342701))) (node (node (node (lf 13355786375) (lf 123155772080156) (lf 13355786375) (lf 13355786375)) (lf 10920688686960707141640) (lf 15906513101) (lf 2040037)) (node (node (lf 7674566190327676371080) (lf 139649252048936) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226791) (lf 14966907031) (lf 3178773)) (node (node (lf 1261025489527685140) (lf 126458870415456) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1531963) (lf 17114587295) (lf 3342663)) (node (lf 2214830097) (lf 55530236715013) (lf 136905372803241) (lf 3424633))) (node (node (node (lf 40134925950981) (lf 125354929586206) (lf 40134925950981) (lf 40134925950981)) (lf 8560118005452542083208) (lf 16040714439) (lf 2105593)) (node (node (lf 15944596496389) (lf 109963377180726) (lf 15944596496389) (lf 15944596496389)) (lf 62125695639569) (lf 1117015867118911640) (lf 3359007)) (node (node (lf 102815008776339) (lf 139653412798566) (lf 102815008776339) (lf 102815008776339)) (lf 499765) (lf 1603340847951945764) (lf 3342673)) (node (lf 1351843) (lf 56629748359175) (lf 7584194605) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 85772107743256) (lf 1335443) (lf 1335443)) (lf 99517413499013) (lf 12101532530700077023240) (lf 132507192058031)) (node (node (lf 9887797121270329483268) (lf 15033172003) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094042157) (lf 101553901283135817486237712) (lf 140203706269886)) (node (node (lf 1237015) (lf 876611) (lf 1237015) (lf 1237015)) (lf 1387141674136010772) (lf 121510733455517) (lf 3326251)) (node (lf 52231030431771) (lf 96114251522628260181950494) (lf 66528037642343) (lf 3539297))) (node (node (node (lf 11074117765) (lf 131951596797976) (lf 11074117765) (lf 11074117765)) (lf 127005875314855) (lf 1925339) (lf 13577312605488242360368)) (node (node (lf 96217938911367) (lf 100066832859176) (lf 96217938911367) (lf 96217938911367)) (lf 15906218125) (lf 8855378520966094717072) (lf 3326211)) (node (node (lf 100615985488019) (lf 131954818023496) (lf 100615985488019) (lf 100615985488019)) (lf 101717107974297) (lf 140202833862875) (lf 3408193)) (node (lf 8191210140627843104910) (lf 175926021586976) (lf 132506789404901) (lf 3285391))) (node (node (node (lf 11208417415) (lf 131951865233436) (lf 11208417415) (lf 11208417415)) (lf 10920940892388331913224) (lf 15906480269) (lf 1876149)) (node (node (lf 7674638256168252833928) (lf 109963242962996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 2040021) (lf 3227927)) (node (node (lf 12416458905) (lf 136354475212896) (lf 12416458905) (lf 12416458905)) (lf 1414164371881811994) (lf 1585320401457348688) (lf 3490121)) (node (lf 6509830169) (lf 97926681079912863791333380) (lf 9150634525732254580904) (lf 3539321))) (node (node (node (lf 40134926082057) (lf 131951999451166) (lf 40134926082057) (lf 40134926082057)) (lf 483373) (lf 8781650092566125265038) (lf 16712016057)) (node (node (lf 46730922074117) (lf 126456051843126) (lf 46730922074117) (lf 46730922074117)) (lf 132503030849705) (lf 1558297154291458074) (lf 3309861)) (node (node (lf 1286173) (lf 16644923512) (lf 1286173) (lf 1286173)) (lf 4094074925) (lf 1892455) (lf 3473749)) (node (lf 55528357437477) (lf 15503794375) (lf 132507057823949) (lf 9663963152))))) (node (node (node (node (node (lf 155653) (lf 9664225296) (lf 155653) (lf 155653)) (lf 55528894341157) (lf 8486430125394151096454) (lf 1957999)) (node (node (lf 92919001325703) (lf 12080021539) (lf 92919001325703) (lf 92919001325703)) (lf 1417379) (lf 62128917192783) (lf 208914457788476)) (node (node (lf 83418980840616371454885892) (lf 139650191573046) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030800529) (lf 53332555817045) (lf 3309863)) (node (node (lf 86322065875085) (lf 139654620758136) (lf 86322065875085) (lf 86322065875085)) (lf 103916332482716) (lf 131407143297191) (lf 3211615))) (node (node (node (lf 1409359877) (lf 98966247473176) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 745549) (lf 140203773255855)) (node (node (lf 95118293049477) (lf 15436374118) (lf 95118293049477) (lf 95118293049477)) (lf 7315234853) (lf 132505178595473) (lf 141304291852528)) (node (node (lf 30238247673863) (lf 16107724912) (lf 30238247673863) (lf 30238247673863)) (lf 34638307581975) (lf 1826911) (lf 3424565)) (node (lf 86441664369572614550798358) (lf 140200551833775) (lf 66528037642341) (lf 3539301))) (node (node (node (lf 2617434119) (lf 10940022812) (lf 2617434119) (lf 2617434119)) (lf 6715398561535624495238) (lf 7315529805) (lf 141303419347177)) (node (node (lf 26939175837705) (lf 123156577386536) (lf 26939175837705) (lf 26939175837705)) (lf 4228243495) (lf 186922681532436) (lf 3547567)) (node (node (lf 12282224791) (lf 126458065109076) (lf 12282224791) (lf 12282224791)) (lf 101716973658265) (lf 123710025097375) (lf 3547567)) (node (lf 2214846493) (lf 1614019) (lf 132506789404873) (lf 3482023))) (node (node (node (lf 13745036271623) (lf 98966650126366) (lf 13745036271623) (lf 13745036271623)) (lf 101716168319113) (lf 5436465167) (lf 991287)) (node (node (lf 10403111059) (lf 12080472116) (lf 10403111059) (lf 10403111059)) (lf 3288719377) (lf 2040009) (lf 3424537)) (node (node (lf 10404224882845128286226) (lf 131956697071716) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1548349) (lf 17248821457) (lf 3293515)) (node (lf 88521357598865) (lf 117111747289221) (lf 909419) (lf 3441021)))) (node (node (node (node (lf 1106053) (lf 123154966773776) (lf 1106053) (lf 1106053)) (lf 88255274414894044026257412) (lf 57729796874309) (lf 69826572574767)) (node (node (lf 110510650499205) (lf 548899) (lf 110510650499205) (lf 110510650499205)) (lf 1532079) (lf 62128917192781) (lf 1720444884026638398)) (node (node (lf 117108525670547) (lf 14228676692) (lf 117108525670547) (lf 117108525670547)) (lf 1482805) (lf 6510321749) (lf 3506473)) (node (lf 8117288054694580748428) (lf 8523341883) (lf 1071984270166769830) (lf 3342687))) (node (node (node (lf 4630683653) (lf 109961363914776) (lf 4630683653) (lf 4630683653)) (lf 30239321546759) (lf 1695949) (lf 62129856716849)) (node (node (lf 918828892453707908) (lf 16107044899) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685025453) (lf 132505178579089) (lf 3187075)) (node (node (lf 10268893331) (lf 17047249022) (lf 10268893331) (lf 10268893331)) (lf 105015642742935) (lf 53332689936415) (lf 3359031)) (node (lf 87421577519247) (lf 1144019321196232862) (lf 66527500738601) (lf 3178861))) (node (node (node (lf 9597689991) (lf 13087506460) (lf 9597689991) (lf 9597689991)) (lf 26940786647049) (lf 7315628109) (lf 9445818464107209818288)) (node (node (lf 82209907429036952849055752) (lf 15771959336) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819243183) (lf 1827015) (lf 3326221)) (node (node (lf 18143619768341) (lf 136353669906516) (lf 18143619768341) (lf 18143619768341)) (lf 1116994424628740248) (lf 140202699612319) (lf 3293509)) (node (lf 6509830175) (lf 55530505183301) (lf 132506789388489) (lf 3309943))) (node (node (node (lf 13745036271621) (lf 109961766567966) (lf 13745036271621) (lf 13745036271621)) (lf 6789194545579406164104) (lf 14027448519) (lf 1684415537923014710)) (node (node (lf 29138736029715) (lf 139650057355316) (lf 29138736029715) (lf 29138736029715)) (lf 7583703085) (lf 16711950537) (lf 3293467)) (node (node (lf 102814874558611) (lf 15772467302) (lf 102814874558611) (lf 102814874558611)) (lf 4094124085) (lf 59930430971941) (lf 3244369)) (node (lf 1335331) (lf 1630279) (lf 7584194661) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 131951059927056) (lf 1204359) (lf 1204359)) (lf 99517145063557) (lf 12101532530700077023300) (lf 110621361574202983892762670)) (node (node (lf 110512261177481) (lf 13423108168) (lf 110512261177481) (lf 110512261177481)) (lf 1053944579064430754) (lf 62127843385361) (lf 140754603065534)) (node (node (lf 99516339626117) (lf 15302418532) (lf 99516339626117) (lf 99516339626117)) (lf 169328817643540) (lf 6241820749) (lf 3244331)) (node (lf 8117414157133615890572) (lf 4228243487) (lf 66527500755045) (lf 3473761))) (node (node (node (lf 11074084997) (lf 126454038577176) (lf 11074084997) (lf 11074084997)) (lf 100617059377319) (lf 1794255) (lf 13577312605488510992464)) (node (node (lf 113809185431687) (lf 17046683683) (lf 113809185431687) (lf 113809185431687)) (lf 11611185293) (lf 132506252353681) (lf 3260675)) (node (node (lf 100615582834823) (lf 126457259802696) (lf 100615582834823) (lf 100615582834823)) (lf 855785096552431766) (lf 12913288357932669026382) (lf 3277119)) (node (lf 122608365592731) (lf 175926021685296) (lf 62129453998121) (lf 3162479))) (node (node (node (lf 10134610055) (lf 125354795368476) (lf 10134610055) (lf 10134610055)) (lf 10920940892388331929636) (lf 14832738501) (lf 2040021)) (node (node (lf 7674638247921714299016) (lf 100067638165556) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11745419407) (lf 14899789974) (lf 3277077)) (node (node (lf 1261021641035644936) (lf 15033262176) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228358203) (lf 140202699514015) (lf 3408201)) (node (lf 6509830173) (lf 55531042086981) (lf 132506789159081) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 126454441230366) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034123400) (lf 13893165199) (lf 17249018041)) (node (node (lf 29139004497941) (lf 116560447045686) (lf 29139004497941) (lf 29139004497941)) (lf 7583703057) (lf 1794139) (lf 3522847)) (node (node (lf 981886983952629915) (lf 16107044971) (lf 981886983952629915) (lf 981886983952629915)) (lf 4094009373) (lf 1603338648727093284) (lf 3375445)) (node (lf 1368227) (lf 12027628456416746422278) (lf 7315693645) (lf 83572547584016)))) (node (node (node (node (lf 1597587) (lf 86871619387416) (lf 1597587) (lf 1597587)) (lf 125905692565637) (lf 12101532530700077006856) (lf 140203907735759)) (node (node (lf 86321394720901) (lf 15033720928) (lf 86321394720901) (lf 86321394720901)) (lf 3288702989) (lf 101553901350691461298487312) (lf 141304358969585)) (node (node (lf 17044108140563) (lf 1925187) (lf 17044108140563) (lf 17044108140563)) (lf 12685090997) (lf 123709890928797) (lf 3178801)) (node (lf 34636696838159) (lf 105015911309471) (lf 62129454243913) (lf 3391845))) (node (node (node (lf 7231862348606289805445) (lf 136349643374616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127004935774343) (lf 1053962173398220994) (lf 13577312604388730732592)) (node (node (lf 113810124955783) (lf 11274838056) (lf 113810124955783) (lf 113810124955783)) (lf 8707709976289488437388) (lf 1744981) (lf 3350935)) (node (node (lf 10671546515) (lf 136352864600136) (lf 10671546515) (lf 10671546515)) (lf 136901614297269) (lf 123710025195679) (lf 3440961)) (node (lf 8191210140627843072142) (lf 175925887369248) (lf 136904835916005) (lf 3342703))) (node (node (node (lf 13355901063) (lf 136349911810076) (lf 13355901063) (lf 13355901063)) (lf 101716168335525) (lf 8707854109071898083468) (lf 1745077)) (node (node (lf 1204243) (lf 116560312827956) (lf 1204243) (lf 1204243)) (lf 16040452239) (lf 1745049) (lf 3277079)) (node (node (lf 6789122479188201341064) (lf 139653010145376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819341499) (lf 1585320401457348640) (lf 3162443)) (node (lf 6509830161) (lf 97926681115943859833552900) (lf 9150666052579047833768) (lf 3187075))) (node (node (node (lf 79791760605864921497911300) (lf 136350046027806) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 876589) (lf 1712209) (lf 7315628093)) (node (node (lf 46732801155093) (lf 12214689846) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849681) (lf 14832853147) (lf 3326245)) (node (node (lf 85837127663781805736280084) (lf 17046683755) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4094074909) (lf 61029808136231) (lf 3490133)) (node (lf 29139809902597) (lf 127007083520135) (lf 132507057823917) (lf 10939924496))))) (node (node (node (node (node (lf 286725) (lf 13087408144) (lf 286725) (lf 286725)) (lf 55528894275589) (lf 1646665) (lf 69826572574823)) (node (node (lf 110512261111943) (lf 12080930868) (lf 110512261111943) (lf 110512261111943)) (lf 1532077) (lf 53331750412305) (lf 208914457788476)) (node (node (lf 86321931657363) (lf 13422362691) (lf 86321931657363) (lf 86321931657363)) (lf 797232803100295312) (lf 6510321755) (lf 3408169)) (node (lf 121506572230797) (lf 1564735) (lf 130857454854342) (lf 3277151))) (node (node (node (lf 2483101701) (lf 100065759117336) (lf 2483101701) (lf 2483101701)) (lf 30239724216359) (lf 876623) (lf 8855513644349823500462)) (node (node (lf 112710479093893) (lf 1925155) (lf 112710479093893) (lf 112710479093893)) (lf 4094009357) (lf 114912724066449) (lf 141304291852512)) (node (node (lf 10256632915856606773254) (lf 16643981379) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1396149973036613654) (lf 69825498701915) (lf 3473717)) (node (lf 86441664369572614550798350) (lf 140200551833759) (lf 62129454227529) (lf 3359079))) (node (node (node (lf 4764917767) (lf 92369446043676) (lf 4764917767) (lf 4764917767)) (lf 8486285992611741450374) (lf 5436448781) (lf 9445818464107210014928)) (node (node (lf 44531361882121) (lf 125355600674856) (lf 44531361882121) (lf 44531361882121)) (lf 7449468967) (lf 1531274456545656852) (lf 3358983)) (node (node (lf 12282159239) (lf 14227955796) (lf 12282159239) (lf 12282159239)) (lf 136901614280873) (lf 140202833862815) (lf 3178821)) (node (lf 2214846489) (lf 1630403) (lf 132506789404841) (lf 3539313))) (node (node (node (lf 22541666164743) (lf 100066161770526) (lf 22541666164743) (lf 22541666164743)) (lf 128105521160357) (lf 6375989319) (lf 1040487)) (node (node (lf 84672462880915) (lf 15772057652) (lf 84672462880915) (lf 84672462880915)) (lf 7583703087) (lf 1646745) (lf 3473689)) (node (node (lf 87421711769747) (lf 136354743648356) (lf 87421711769747) (lf 87421711769747)) (lf 4094124085) (lf 9445746397716005126304) (lf 3342667)) (node (lf 88521223381137) (lf 125907840311429) (lf 1941739) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 125353990062096) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 44535120437257) (lf 69826438094895)) (node (node (lf 92919001325701) (lf 1597475) (lf 92919001325701) (lf 92919001325701)) (lf 1925295) (lf 53331750395921) (lf 141304358756543)) (node (node (lf 86321931657349) (lf 15033172035) (lf 86321931657349) (lf 86321931657349)) (lf 33538661720085) (lf 53332555767837) (lf 3522857)) (node (lf 8117414157133615939732) (lf 4228309039) (lf 130857387475110) (lf 3375457))) (node (node (node (lf 4630814725) (lf 116558433779736) (lf 4630814725) (lf 4630814725)) (lf 56628540153895) (lf 1679555) (lf 62129722695761)) (node (node (lf 43433863667727) (lf 16107462768) (lf 43433863667727) (lf 43433863667727)) (lf 11879686285) (lf 132506252353737) (lf 3195139)) (node (node (lf 87421443301511) (lf 116561655005256) (lf 87421443301511) (lf 87421443301511)) (lf 104465954168998) (lf 69825498701855) (lf 3408183)) (node (lf 122606218076311) (lf 4228358193) (lf 57731139051561) (lf 3244397))) (node (node (node (lf 10134560903) (lf 109961632350236) (lf 10134560903) (lf 10134560903)) (lf 57727649128485) (lf 14027432133) (lf 9445818464106941382832)) (node (node (lf 97316511015053) (lf 131952670539816) (lf 97316511015053) (lf 97316511015053)) (lf 11879702671) (lf 1826967) (lf 3162383)) (node (node (lf 13745439023113) (lf 139652204838996) (lf 13745439023113) (lf 13745439023113)) (lf 1116994424628641944) (lf 17114587343) (lf 3162439)) (node (lf 2214830105) (lf 55531042054213) (lf 132506789388457) (lf 3375481))) (node (node (node (lf 22541666164741) (lf 116558836432926) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034123428) (lf 16040730831) (lf 2039929)) (node (node (lf 46730922074131) (lf 12214362166) (lf 46730922074131) (lf 46730922074131)) (lf 3288670225) (lf 16711950489) (lf 3440925)) (node (node (lf 120407060603027) (lf 131956831289446) (lf 120407060603027) (lf 120407060603027)) (lf 4094074925) (lf 59930162274341) (lf 3260753)) (node (lf 303139) (lf 56630151028807) (lf 62129722662957) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 136349106503696) (lf 1335431) (lf 1335431)) (lf 125906229469349) (lf 12101424440460528091144) (lf 140203907735783)) (node (node (lf 7379382255801213173892) (lf 14227767331) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1417261) (lf 62128917192721) (lf 140754602934462)) (node (node (lf 117108525670533) (lf 15435874371) (lf 117108525670533) (lf 117108525670533)) (lf 169328347742228) (lf 6241820701) (lf 3260715)) (node (lf 1302559) (lf 8523341871) (lf 57731273498697) (lf 3490145))) (node (node (node (lf 13221568645) (lf 10201423896) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 1925327) (lf 13577312605488510992432)) (node (node (lf 96217938927759) (lf 17046986878) (lf 96217938927759) (lf 96217938927759)) (lf 12684992653) (lf 8855446076609906966728) (lf 3293443)) (node (node (lf 10268893319) (lf 13422649416) (lf 10268893319) (lf 10268893319)) (lf 104465886920854) (lf 12913153249393756454942) (lf 3350935)) (node (lf 8191075032088930599054) (lf 175926021685280) (lf 66527500509225) (lf 3211631))) (node (node (node (lf 11208351879) (lf 126454307012636) (lf 11208351879) (lf 11208351879)) (lf 10920940888539839889416) (lf 15906611405) (lf 2039989)) (node (node (lf 7674638256168252850316) (lf 12080144436) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452263) (lf 1843413) (lf 3293461)) (node (node (lf 1261025489527685128) (lf 15772418144) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4094124059) (lf 1843297) (lf 3424585)) (node (lf 2214797329) (lf 55531042021381) (lf 136904835670185) (lf 3473785))) (node (node (node (lf 40133852274697) (lf 10604077086) (lf 40133852274697) (lf 40133852274697)) (lf 8560118009301034107016) (lf 14966972559) (lf 2039993)) (node (node (lf 46731190542357) (lf 123157516910646) (lf 46731190542357) (lf 46731190542357)) (lf 91882494582086001678942224) (lf 6376104027) (lf 3178789)) (node (node (lf 981886983818403986) (lf 16108052592) (lf 981886983818403986) (lf 981886983818403986)) (lf 499757) (lf 13134568226422339960868) (lf 3391829)) (node (lf 1351717) (lf 12027736546106338197510) (lf 7315693613) (lf 85771570872336)))) (node (node (node (node (lf 873787397950718084) (lf 10200834072) (lf 873787397950718084) (lf 873787397950718084)) (lf 6641602578041397330052) (lf 110514274869385) (lf 140203907735727)) (node (node (lf 95117487743109) (lf 15301640227) (lf 95117487743109) (lf 95117487743109)) (lf 7315267629) (lf 114912858284177) (lf 141304358969569)) (node (node (lf 30238247673875) (lf 1597547) (lf 30238247673875) (lf 30238247673875)) (lf 12416622741) (lf 123709890863261) (lf 3211569)) (node (lf 52231030431767) (lf 140200551866551) (lf 66527500755017) (lf 3424613))) (node (node (node (lf 1105927) (lf 139648178307096) (lf 1105927) (lf 1105927)) (lf 100617059360903) (lf 1679437) (lf 141303419363565)) (node (node (lf 927837190414786694) (lf 13087604776) (lf 927837190414786694) (lf 927837190414786694)) (lf 1433647) (lf 51132995510293) (lf 3416479)) (node (node (lf 12282159251) (lf 139651399532616) (lf 12282159251) (lf 12282159251)) (lf 101717107875993) (lf 17114603743) (lf 3473729)) (node (lf 8191210140077751713934) (lf 1597507) (lf 128108608659657) (lf 3408241))) (node (node (node (lf 13356032135) (lf 139648446742556) (lf 13356032135) (lf 13356032135)) (lf 92919941079177) (lf 5436465223) (lf 136354744402100)) (node (node (lf 1543675923) (lf 123157382692916) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715618958) (lf 1843401) (lf 3293463)) (node (node (lf 17044376608787) (lf 126459138850916) (lf 17044376608787) (lf 17044376608787)) (lf 12685107355) (lf 1585320401457250336) (lf 3195211)) (node (lf 88521357631641) (lf 125907840344261) (lf 9150666052578913616040) (lf 3219847))) (node (node (node (lf 84122371432583) (lf 139648580960286) (lf 84122371432583) (lf 84122371432583)) (lf 876591) (lf 53331750412361) (lf 25502253148)) (node (node (lf 46732801187861) (lf 15772074038) (lf 46732801187861) (lf 46732801187861)) (lf 97318390276241) (lf 14967070875) (lf 3211559)) (node (node (lf 85837127663781805736280076) (lf 17047576702) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 103916399665309) (lf 13208364209916567142438) (lf 3539285)) (node (lf 55528894308389) (lf 15503843527) (lf 132507057627309) (lf 92368640737296))))) (node (node (node (node (node (lf 286727) (lf 109960827043856) (lf 286727) (lf 286727)) (lf 88253503491431971867082756) (lf 44535120453701) (lf 62129856897103)) (node (node (lf 84122371432581) (lf 12214255651) (lf 84122371432581) (lf 84122371432581)) (lf 1925293) (lf 53331750395977) (lf 2089087)) (node (node (lf 99516071190675) (lf 13423370312) (lf 99516071190675) (lf 99516071190675)) (lf 1080961229026328744) (lf 6241869909) (lf 3424553)) (node (lf 121506572181645) (lf 4228341815) (lf 130857454854310) (lf 3293535))) (node (node (node (lf 4630585349) (lf 10201096216) (lf 4630585349) (lf 4630585349)) (lf 25841275035655) (lf 876635) (lf 1974385)) (node (node (lf 112711552966797) (lf 1335403) (lf 112711552966797) (lf 112711552966797)) (lf 7315365933) (lf 132506252353741) (lf 141303889133792)) (node (node (lf 87421443301523) (lf 16644595832) (lf 87421443301523) (lf 87421443301523)) (lf 105015777091751) (lf 53332690034719) (lf 3506485)) (node (lf 86441664369572614550765582) (lf 140200551768223) (lf 62129454227497) (lf 3408231))) (node (node (node (lf 4765048839) (lf 98966515908636) (lf 4765048839) (lf 4765048839)) (lf 8486322024707295297670) (lf 6241755205) (lf 9445818464107210014896)) (node (node (lf 44533509398541) (lf 126455112319016) (lf 44533509398541) (lf 44533509398541)) (lf 7449600047) (lf 1745093) (lf 3178761)) (node (node (lf 6715326495144419672198) (lf 15772319828) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 833265998702641304) (lf 17114587355) (lf 3195205)) (node (lf 53328528793625) (lf 1613893) (lf 136904835915945) (lf 3252619))) (node (node (node (lf 40133852209159) (lf 10603749406) (lf 40133852209159) (lf 40133852209159)) (lf 128105521225897) (lf 7449731143) (lf 1040439)) (node (node (lf 1220629) (lf 131953475846196) (lf 1220629) (lf 1220629)) (lf 3288703017) (lf 2039961) (lf 3490073)) (node (node (lf 102815008792731) (lf 139653278580836) (lf 102815008792731) (lf 102815008792731)) (lf 4094124061) (lf 1876069) (lf 3178833)) (node (lf 123705863938193) (lf 8412670172896167502018) (lf 1958123) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 126453501706256) (lf 1335429) (lf 1335429)) (lf 95119098552453) (lf 57729259970569) (lf 110620845065368920025317422)) (node (node (lf 110512261111941) (lf 1335363) (lf 110512261111941) (lf 110512261111941)) (lf 1532067) (lf 62128917192777) (lf 140203773386943)) (node (node (lf 99516339658901) (lf 15033983072) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674136010772) (lf 6510321741) (lf 3162411)) (node (lf 8117414157133615939724) (lf 4228309023) (lf 1908841) (lf 3408225))) (node (node (node (lf 9463472261) (lf 123155503644696) (lf 9463472261) (lf 9463472261)) (lf 56627600613383) (lf 1925325) (lf 62129722695729)) (node (node (lf 9961593105863934074886) (lf 16643981347) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906250925) (lf 123709085524113) (lf 3227907)) (node (node (lf 100615985504407) (lf 123158724870216) (lf 100615985504407) (lf 100615985504407)) (lf 104465954168982) (lf 69825364451359) (lf 3522875)) (node (lf 105014032031887) (lf 4228358177) (lf 66528037642313) (lf 3309933))) (node (node (node (lf 11208302727) (lf 116558702215196) (lf 11208302727) (lf 11208302727)) (lf 57727649128457) (lf 14832771277) (lf 9445818463007429755056)) (node (node (lf 6493974569610265067656) (lf 136350717116456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040468655) (lf 1630359) (lf 3522833)) (node (node (lf 10330320810210796666888) (lf 125359358771296) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1116994424494424216) (lf 14966972575) (lf 3211591)) (node (lf 53328528777241) (lf 46734143692805) (lf 128108474212521) (lf 3408249))) (node (node (node (lf 40133852209157) (lf 123155906297886) (lf 40133852209157) (lf 40133852209157)) (lf 8560081976655523119240) (lf 14027448463) (lf 25233924200)) (node (node (lf 46732801122323) (lf 13087719478) (lf 46732801122323) (lf 46732801122323)) (lf 7583703081) (lf 16711753881) (lf 3522845)) (node (node (lf 120409073885339) (lf 136354877866086) (lf 120409073885339) (lf 120409073885339)) (lf 4094074909) (lf 1603340847951945796) (lf 3293521)) (node (lf 319523) (lf 43435608825863) (lf 7584194637) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 139647641436176) (lf 1597575) (lf 1597575)) (lf 125905424130181) (lf 12101532526851584983048) (lf 132507192058063)) (node (node (lf 7379454317793297612932) (lf 14228414548) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3288703013) (lf 101553310987325458780586000) (lf 1153061708313116862)) (node (node (lf 117110136348821) (lf 15436636262) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674136010772) (lf 123709890977949) (lf 3309867)) (node (lf 34636696870935) (lf 8523341855) (lf 57731273498665) (lf 3514795))) (node (node (node (lf 10000375941) (lf 15771828248) (lf 10000375941) (lf 10000375941)) (lf 100616656707719) (lf 1794243) (lf 13577312605488510795824)) (node (node (lf 113810124972175) (lf 98967321215016) (lf 113810124972175) (lf 113810124972175)) (lf 15906349229) (lf 8265082710607389065360) (lf 3318163)) (node (node (lf 12282175639) (lf 15772221512) (lf 12282175639) (lf 12282175639)) (lf 101717107974313) (lf 12913288357382577569822) (lf 3375425)) (node (lf 8191210140627843104918) (lf 1441185969645944864) (lf 108807751488355205487820840) (lf 3244399))) (node (node (node (lf 13355835527) (lf 15771861020) (lf 13355835527) (lf 13355835527)) (lf 10920940892388331929608) (lf 14832738445) (lf 1876181)) (node (node (lf 7674638256168252850312) (lf 13087703092) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226767) (lf 1745097) (lf 3211543)) (node (node (lf 1261025489527668744) (lf 131956428636256) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4228341787) (lf 53332689952801) (lf 3457353)) (node (lf 53328528744465) (lf 97926090784102505085681668) (lf 9150666052579048063176) (lf 3506553))) (node (node (node (lf 40134926016521) (lf 15771877406) (lf 40134926016521) (lf 40134926016521)) (lf 385069) (lf 16040714383) (lf 17249018041)) (node (node (lf 29138736029701) (lf 125356540198966) (lf 29138736029701) (lf 29138736029701)) (lf 97318524493969) (lf 6376087579) (lf 3227941)) (node (node (lf 981886983952621714) (lf 16643981419) (lf 981886983952621714) (lf 981886983952621714)) (lf 499741) (lf 1062977070777794724) (lf 3424597)) (node (lf 29140078370853) (lf 127007486189767) (lf 110016382146554406048989228) (lf 86871082516496)))) (node (node (node (node (lf 1089541) (lf 10939990040) (lf 1089541) (lf 1089541)) (lf 8412490009117514285188) (lf 128106595147913) (lf 140203773452495)) (node (node (lf 95118293082253) (lf 15302156388) (lf 95118293082253) (lf 95118293082253)) (lf 4094009381) (lf 132506252353743) (lf 141304358904033)) (node (node (lf 17044108140551) (lf 1925315) (lf 17044108140551) (lf 17044108140551)) (lf 846777897163456660) (lf 121510330736797) (lf 3326257)) (node (lf 86440483642843358226989070) (lf 140200551866527) (lf 66527500754985) (lf 3457381))) (node (node (node (lf 1543577607) (lf 86871887822876) (lf 1543577607) (lf 1543577607)) (lf 127005875364007) (lf 5436448837) (lf 141303419363537)) (node (node (lf 927837191354310790) (lf 109962437656616) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288719399) (lf 186923151433796) (lf 3449251)) (node (node (lf 100615985488007) (lf 123159530176596) (lf 100615985488007) (lf 100615985488007)) (lf 136901614297257) (lf 15101321375) (lf 3506497)) (node (lf 1318945) (lf 565315) (lf 128108608659625) (lf 3441009))) (node (node (node (lf 7305658333200028598407) (lf 10940039198) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 101716705222823) (lf 6376005711) (lf 1040505)) (node (node (lf 1812111379) (lf 125356405981236) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 2040033) (lf 3375385)) (node (node (lf 32437673631771) (lf 15301697636) (lf 32437673631771) (lf 32437673631771)) (lf 12819325083) (lf 1585320401323032608) (lf 3244363)) (node (lf 88521357631633) (lf 117111478853765) (lf 1925227) (lf 3391869))) (node (node (node (lf 92918464454791) (lf 11274616867) (lf 92918464454791) (lf 92918464454791)) (lf 10994736881380318609442) (lf 62127843434569) (lf 25502253116)) (node (node (lf 46732801122309) (lf 131953610063926) (lf 46732801122309) (lf 46732801122309)) (lf 132503030833321) (lf 122060556427418) (lf 3227943)) (node (node (lf 85837127663781805736230924) (lf 136355548954736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 103915996946589) (lf 131407277777063) (lf 3391835)) (node (lf 55528088969221) (lf 127007486173319) (lf 130307497500845) (lf 98965710602256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x261637187d30f21 0x44c10c837f063d 0x44c109831e930f 0xac415981889313) (w 0x1afc3f1867c9317 0x1e6e3f0879a931b 0x1caa4c7c0fb0625 0x1f843ef472b8fda)) (q (w 0x19f44c9c78f1323 0x224cbc55b132b 0x5da4ccc06500da 0x266e0c5819306ba) (w 0x20c40a82ed119d 0x1fb43f5499d80fa 0xdbc0798312933f 0xb4419382469343))) (q (q (w 0x1c063dc87009347 0x5fc39187d30dd9 0x1f8439c430f861e 0x26963ee875c8ddb) (w 0x15743f587ed0f19 0x26a63e98722934f 0xcca4d5c7dd0e21 0xe9419749ad874a)) (q (w 0x26c63f08774935f 0x8e42c449b38f1e 0x16224dbc3f9136b 0x26dc41049b987f2) (w 0x26ee41288331056 0x1cfc3cac7970f29 0x1c824dfc55d137b 0x1c8418a49c18dda)))) (q (q (q (w 0x17244dd49c38d7a 0x26ee419882b1042 0x17a4e2c7d30eed 0x1fb439b49c78476) (w 0x272e2c9894e9393 0x1b724e6c1dd0369 0x1e243b146b78d6e 0x1b7613f84290e2e)) (q (w 0x273e2f3861d0525 0x23624e8c2370661 0xc7a4e9c93b0caa 0x1aec38c49d5841a) (w 0x1e3c2af471984fe 0x27661c283b893af 0x234a36cc7c70db1 0x22e24edc8b7067a))) (q (q (w 0x276e4ed83430672 0x1c824eec2a90525 0x249c00e49df8fc2 0xcf447d49279162) (w 0x1e5c39349e19192 0xc544f2c77b13c7 0x139c49d49e78986 0x1f0c3bc49e989ca)) (q (w 0x26cc2af49eb8f3e 0x27be11c858a93db 0x1faa4f8c39d0525 0x27041dd47eb9392) (w 0x27ce4f684c49393 0x1f424fac7970ef5 0x27e639d89f78fa6 0x9fa3d2c7ed0f49))))) (q (q (q (q (w 0x8ec13947178e2e 0x8e419849fb8b92 0x217c434801c93fb 0x4c409a812b10d3) (w 0x7cc198888893ff 0x26a64d487e29403 0x28163408a038626 0x281e079851106f6)) (q (w 0x1a02504c7d30fc5 0x27041894a0b9352 0xdc45058310941b 0x17ac3de863a9417) (w 0x1bb637687de941f 0x1f843824a11876a 0x169c18882530e42 0xc42509c1fd05de))) (q (q (w 0xbb440449a99352 0x1c1c3e9873a942b 0x28660e5881a942f 0x286e21489a50f69) (w 0x1e4450ec7d30ea9 0x1574510c419143f 0x289603b87f29447 0x1c4c513c7c70d5d)) (q (w 0x1f4c3834a298012 0x24513875e9457 0x17a433f4a278852 0x1af43ef8680945b) (w 0x28c64c98680945f 0xdc41884a338abe 0x1af43ef867e946b 0x1f8c1b88680946f)))) (q (q (q (w 0xf3425f87770d7e 0x208c418850b1473 0x194c41686550ca2 0x28f64d984be9477) (w 0x1ae251fc0a101a1 0x1dd425f46b98d76 0x29063a986bb8d7a 0x28ec521c3f91055)) (q (w 0x29160fe82529477 0x19444184a478b4e 0x292e0fa83149493 0x12fa4c9c9930abd) (w 0x1f8c526c6bf0eee 0x15ca528c681149f 0xed2529c1fd0b5a 0x263a52ac55b137a))) (q (q (w 0x1b043938a5786e2 0x142c2608a598ef6 0x7642ad4a5b81f6 0x297e1b8831294bb) (w 0x13043bd86c10e4e 0x17ac47f4a6181f6 0x28443404a6391ee 0x27064e083b49423)) (q (w 0x123c2af4a658626 0x11ac2fe843a94cf 0x29a61e2864d0c8e 0x1912535ca310ab5) (w 0x1a42536c64d055e 0x29c62c18a6f8996 0x18063228a6d0c01 0xeec539c6ed0cfd)))))) (q (q (q (q (q (w 0xbbc12b4a7586e2 0x10643ac86c10e16 0x29de03c85b3091e 0xdc453cc5f10cfd) (w 0x29f63cb875894f7 0x23ca53fc4190e16 0x1ba2540c2390cce 0x17a432346e98d86)) (q (w 0x1f8c1dd867f05be 0x1c8c35e86bf0e72 0x284c18889490e42 0x23040ec837103fa) (w 0x236c4a689411502 0x88c32a86530ca2 0x29c451d85830b02 0x2a0608c81549427))) (q (q (w 0x29fe2d68a7f04a9 0x17a42f5864711cd 0x2a161e684be9507 0x211a543c66711a5) (w 0x199c4754a8981ea 0x1f8a545c23911a6 0x19f42628a8d938a 0x195452d8a8a951f)) (q (w 0x1f9c4fa84c09517 0x22549c6811523 0x281254ac6b10d5e 0x296c51d4a9786e2) (w 0x105a54dca131533 0x17a433e4a9d8b5a 0x2a860b381b6953f 0x19f454182df04ad)))) (q (q (q (w 0x1af436087df0e16 0xf3420b87530eb2 0x22dc46f80790b5a 0x88c1f586550ca2) (w 0x2a2c28585830b02 0x2a6c51d8a711426 0x19b41fc89d28d83 0x24c42f589388eb3)) (q (w 0x2a6c360875893a7 0x1d6603c8a9c8d83 0xdc445b88d911be 0x1afc3a987e30d02) (w 0x12fc3ba87770d7a 0x23641e688de9427 0x2a2e28584be9507 0x2a6e47b83cd11e1))) (q (q (w 0x2a0a54ec4490cf9 0x142c53086510caa 0x1b0c3864aa387f2 0x2a8c1f58a128e1b) (w 0x284e285865107f2 0x29845098239150d 0x284e51d86550a16 0x2a1e24785b30831)) (q (w 0x3ec18a4aa380f2 0x2a9e0b38292954b 0x9fa554c6c30e51 0x287c2af4a299452) (w 0x2ab653088b69557 0x1dd635e87750981 0x123c2094aaf8f1e 0x1c4e389827e9563))))) (q (q (q (q (w 0x19f23bbc98d0eed 0x2a46285898d9522 0xa4a3afc75f0851 0x1a12559c37f06fa) (w 0x1f0c3e04ab58dda 0x18ec55bc7930f83 0x1f7c33e4ab98abe 0x287c2094abb8d7a)) (q (w 0x123c2d28a1f8abe 0x2a0c34d88e703b2 0x195446c88eb11be 0x142c3288a991426) (w 0xfe451d83eb0d82 0x152c0b484fe9427 0x2af61e684c29533 0x1b8255fc50d13e5))) (q (q (w 0x291a560c7210fc2 0x270c3704a4785de 0x1e6c38249c382ae 0x18ec36187c49587) (w 0xcc04b46c38e82 0x1d5e3e18756958b 0x3ec5444ac78dca 0x2b1e56381569513)) (q (w 0x2a1a564c73b0771 0x157a563c079158e 0x2662565c157130a 0xcba566c6b10d5e) (w 0xf1c2614acf8676 0x2b4e4d886e095a3 0x1aa635586a90011 0x6da355c1fd1385)))) (q (q (q (w 0x1dd437049c382ca 0x1c2256bc15715ab 0x2b6637287098f86 0x2b6e1dd8a2f0e71) (w 0x2b762608ad302a1 0x55256fc3770d01 0x26640048ae18246 0x1b8a357c6b10d5e)) (q (w 0x1b8e39d86b18fa6 0x199c4a6499982a2 0x29fe0fe8a7e95c7 0x1bd2572c06102a9) (w 0x1c841894ae78fb6 0x1b8c0aa47218d7a 0x2bae2478a3295d3 0x2502571c69b15c5))) (q (q (w 0xdc433f4aed8ca2 0x2bc61d2869895df 0x55a339c673065d 0xfac53b4af381ee) (w 0x29fc4a04a77925a 0xfac324865108f6 0x16b412a4a7f925a 0xe143394af583fa)) (q (w 0x1ce40aa83b50232 0x19fc3ef86bd0dc2 0x19ce1b880790bd2 0x1afc3838af515d9) (w 0x29fc16f83bb0e76 0xdc433388f30ce6 0x252434d894d03b2 0x1604111807914ee))))))) (q (q (q (q (q (q (w 0x195446d8a3b0b06 0x284c1fc892d0d82 0x9fc4d587828b03 0xe1c27a84690a6e) (w 0x15742af8633071e 0x1ce43c787bd076a 0xbac17287df0d7a 0x7641b88a750cfe)) (q (w 0x2b8c4a48945112a 0x25042f585a50cce 0x2b8c4a4848f0ca2 0x1604460823911e6) (w 0x236c36083f9125a 0x194c32a8a131476 0x19ce04f80d48b03 0x1b9c35ec9e30625))) (q (q (w 0xc0406a46bf82a2 0x1c1e0fa83108d83 0x3923efc07915e9 0x278e08589ab82ca) (w 0x157a509c39f0d31 0x5ac1d54a3b937a 0x3f45024a7782ca 0x39c2604a7f86f6)) (q (w 0x27064e0831095c7 0x17ac33e4af78396 0x1af635e877a95f3 0x1dee21489a50f05) (w 0xd741c049a58a6e 0x90c1ce869886bb 0xeea145c1f30516 0x4bc4d74afb85da)))) (q (q (q (w 0x1606273858095fb 0x29be53784ed12b5 0x19fa57fca590985 0x17ac07d83711406) (w 0x2c0e29e86909603 0x25341e680fb15fd 0x24f4328865312ce 0x19544754aff87f2)) (q (w 0x29c441e8aff160b 0x29be2c1858114de 0x1c8c3e987e30cfd 0x259c4a685eb131e) (w 0x1a844c086510ca6 0x29bc2c0895b06e2 0x1c8c276883c8e47 0x1c8e582858112b6))) (q (q (w 0x293e1e68a4f0d09 0xeea538c3710775 0x7341dd49999332 0x145453f4aff86ee) (w 0x1dde3bb84be94ff 0x2c1e2f58b05879a 0x14542f583cd151d 0x17ac33f4a8f81ea)) (q (w 0x1f4c3ce856e9613 0x19fc586c7e31617 0x24bc2d283cd161f 0x24fc1b885eb07f2) (w 0x255c328894f0ca6 0x1a7432a88dd0d36 0x1a762c08a6f0e46 0x1c8e3a187290629))))) (q (q (q (q (w 0x2a3434047298fd2 0x2a3628a8a9294df 0x114632684510c8d 0x55a588c2d3017d) (w 0x1e42d9825715b2 0x2c5603c82569627 0x3d44244b178b66 0x2c6e05a80d69633)) (q (w 0xeaa58ecad3029d 0x64a58fc281050a 0x28243ce4b21813e 0x82c573870e9647) (w 0x4f44934ae784fe 0x192c2bf864e964b 0x1e40398806964f 0x1d1e3ee87469653))) (q (q (w 0x3d45464b2b8ed2 0x16c02e8330965b 0x2cc60fa831e965f 0x1e72599c7d30f7d) (w 0x2c8c2b8479d8fa6 0x1f4e2fa81f90d06 0x5ea59ac9eb0add 0xfac2c6416182c2)) (q (w 0x2ce63018690966f 0x1a0a59dc40d0ae9 0x1e7a591c5751646 0x2ccc3aa479f8f86) (w 0x1f0e50487d08eab 0xc7a1b0c16706c1 0x2cc23e8c0310066 0x167c4994a0981ce)))) (q (q (q (w 0xb2c4ee4b318b6a 0x2cce05c81ba93bb 0x106a35cc6b90011 0x16ac4b14b3d80ee) (w 0x13c1984b3f8b62 0x2d0e12083309683 0x35a5a2c0b50375 0xe8c4f84b478162)) (q (w 0xcbc168833093e3 0xbbc17688129693 0x2d2e2f58a729027 0x18ea3a0c7430e81) (w 0x27c41974b4d8926 0x2d4625980d8969f 0x13125a9c2a9060d 0x1540674b1d963a))) (q (q (w 0xf1c01d4b55809e 0x1bce3a186f296af 0x21225acc9f90771 0xddc42a4b5b86ee) (w 0x2d7e1bb884c96bb 0x24e25b0c3850d29 0x1a525b1c5b50b62 0x87a5b2c293073e)) (q (w 0x2c425b3c0390566 0x7c45b34b1180aa 0x18962f3862496cf 0xf9a201c3c50805) (w 0xf0c1f443e78786 0x90e0f982428787 0x912123c1f3048d 0x7c410f424583e6)))))) (q (q (q (q (q (w 0x8760f8821c843f 0x268a110c1f10441 0xce457e43e983e6 0x27760f889dc9347) (w 0x8c22fbc5e10bed 0xefc1ed423183de 0xf661df83d887b7 0xfd21f9c3c107e5)) (q (w 0x7b410343f58782 0x18462f18610840f 0x184a1ebc3bf07ad 0x178c30746138bc6) (w 0x8260f682088c1f 0x27ea105c1ed0415 0xa1c53449fb810a 0x1ad635a800894d3))) (q (q (w 0x22356c6ad0011 0x1b1402440098d66 0x1ace387827e8093 0x9fa362c71104fd) (w 0x1cbc1ac427f8e2a 0x1c3e3ad842886b3 0x10a2388c75d0851 0x1d8c21447158ec2)) (q (w 0x10a63b284288e5f 0x19aa27cc77f09f1 0x1f2c335475b8f92 0x1bc63f686f08cd7) (w 0x13e2024c7ed0091 0x1e5c37344f98fc2 0x1bbe3a186ee8dcf 0xd62367c7430d9d)))) (q (q (q (w 0x1f6c36643598e86 0x1d0e3ed874c8d9b 0x1eca3a6c7db0f01 0x1f6c359475d8fb6) (w 0x1c3e3ed870e8d67 0x1b12356c7dd0d59 0x1f7438846c58fba 0x1bde3e386f68e23)) (q (w 0x1d2237fc7c70dfd 0x1ee43b647498f8e 0x263dc80088ec3 0x1c5213fc7b904fd) (w 0x1e2436447158f72 0x1b563c486d48d93 0x1d2a375c7890dd5 0x1e243b7474b8f12))) (q (q (w 0x1d963c487868ec7 0x1cba35ac7890d69 0x1cd437d472f8f12 0x1b2e39a86ca8df7) (w 0x7238fc7350e3d 0x10c400e4735923e 0x1db6446801c8863 0x723b7c91d0039)) (q (w 0xf1400e43bd877a 0x10b6216801c878b 0x7221bc4370039 0x244c00e477f917a) (w 0x1e1e483801c8f03 0x723c4c90b0039 0x248c00e47979256 0x1ee6477801c8f67))))) (q (q (q (q (w 0x723e3c9170039 0x243c00e47c99052 0x1f6e46b801c8f97 0x723eec8050039) (w 0x6c21d401d9096 0x46008843a8037 0x1cd200bc0170875 0x7ac3b6443b9152)) (q (w 0x1db6453876e8e6b 0x1dfa1dec88f0779 0x227c3c0476f9102 0x1e0644987868eff) (w 0x1e5a3c3c8970f11 0x22b43d94789916a 0x1ece44487b88f2f 0x1f223dcc8a30f8d))) (q (q (w 0x226c3e547c7903e 0x1f2e44287da8f93 0x723edc7fb0fb9 0x7f418a401d9086) (w 0x1f860fe83108fbb 0x1fb62da85ab1261 0x1f8210fc033043d 0x6c49347fb93be)) (q (w 0x20164bc8011002e 0x19fa414c79b0ae1 0x7f42f588439352 0x17e425386449097) (w 0x14e42a080169113 0x9c41548220911b 0x88611d85c913f6 0x2d32154c9f90769)))) (q (q (q (w 0x24f2454c2f30bd6 0x237a45ec967079a 0x260246bc8e70b46 0x23fa477c9670b46) (w 0x259a483c8f70b46 0x21aa485c93d0b52 0x24c2487c8710b52 0x23c2489c5a30b5e)) (q (w 0x252248bc8f70b52 0x25b248ec9410b46 0x211a48fc5930b46 0x237a491c37106ee) (w 0x2772495c8d90b52 0x9cc138832d073a 0x2c224fdc2390b8a 0x8e42c34b4d9322))) (q (q (w 0x17345b5c61516d3 0x27264e4831096db 0xeea5b7c1d914cd 0x64a5a5c2ef1696) (w 0x13025b8c31f16ce 0x13125b9c50d01ea 0x2b4c2624b7581ea 0x2aac20d4b7782ae)) (q (w 0x8a41178a289557 0x2de608e8a948453 0x2dee241848b0851 0x95a5bec5270ab5) (w 0xeea5bfc1550646 0x178c31a4b8185de 0x7b41294b838bc2 0x4ec0724b8583de)))))))) (q (q (q (q (q (q (q (w 0x2e260848165170f 0x2dfe38686e916fd 0x2e2e04d8b890efd 0x1b6e09280090db5) (w 0x95c07c80ed0086 0x2e14374815702aa 0x48c35c4b8d8e1a 0x55c0aa80f901da)) (q (w 0x4740768150971f 0x1b403286b89723 0x1ae25c7cb91171e 0x2e3407c80ed023e) (w 0x2e4e374815702aa 0x2e5633787090fa9 0x25925cbc8af170a 0x12fa5ccc5b10b4e))) (q (q (w 0x154434a4b9b8a06 0x2e7e2818b7c973b 0x2e86076811b02a1 0x2012557caaf0ab5) (w 0x5dc0c44ba38a8e 0x2e9e0908adc974b 0x1b40328ba11529 0x2e7c3af8b7b1726)) (q (w 0x2ea624584830dd2 0x260a5d5c2c90669 0x243694bad8cce 0x15c40ff83d68013) (w 0x197c42e4baf8ade 0x2dfc56687129763 0x1d5420d4acd871a 0x153c2a488049767)))) (q (q (q (w 0x2ede07486b4976b 0xeea5dcc66512dd 0x2eee33787d90e82 0x2ef603c83cd0835) (w 0x25f400880170f11 0x26c04580d8977f 0x2f0e0408b469783 0x134a5e2c48b0abd)) (q (w 0x47c0aa4bc78b06 0x15c444e4bc980ca 0x11a43194bcb83da 0x2de60918b78979b) (w 0x1e225e7c07902a9 0x17ac2b74bd1828a 0x157a5e9c3bf1222 0x17ac4144bd58a16))) (q (q (w 0x86422a82ba97af 0xa4c00881130326 0x5a40b3877f1716 0x6dc05880b7016a) (w 0x2e244b0889f0376 0x86610c82ba9717 0x10a431c84690ab9 0x2be25eccb8316f6)) (q (w 0x2f762858bdb9322 0x2d4c3bf80e716ad 0xb3405884c1097e 0x1845c581bb019a) (w 0x2e345c4814303be 0x92447b8ba910e2 0x20342ad85230c4e 0x2e145b98853092a))))) (q (q (q (q (w 0xeec1b1855f0e1a 0x3363a083b9070a 0xdd40668b911599 0x2f741dd83b906d2) (w 0x1ba43a0850b03b2 0x2f4c3eb87951362 0x1c345c287cf0f36 0x1f543e08b830fb2)) (q (w 0x14145ec40cd8cde 0x122c16387190cfa 0x18ec31a836906ea 0x17ac0ec83bb0772) (w 0x2e145c180cd1282 0x1f64386874105de 0x1f043eb87951322 0x1f3c3cd8bd30faa))) (q (q (w 0x2eba066cb990cde 0x196c0664acd8e8a 0x2f045e18926819b 0x1a2434b898296a7) (w 0x148c35383b9070a 0x1e5431a855b0c06 0x1f943f387410f82 0x15540ec8af90fd2)) (q (w 0x249a57cc5eb0c4e 0x2c9209dc13b0282 0x2e6457c4b25828a 0x2be617780cd12ca) (w 0x142c5abc65b1295 0x3360668af91753 0x95257cc3bf097d 0x1ba403281550086)))) (q (q (q (w 0xe9434a4bc38e1a 0x2f760a184d297b3 0x15d25efc6b30e35 0x1c3c3b34be18056) (w 0x2eba5f2c49917c7 0x1d1e24c87690e8e 0x55a5f3c6150d21 0xefc3ac4be98056)) (q (w 0x1c7c2144beb8782 0x2fb60ff82548e3f 0x9525f7c5e10cf9 0x1a125f8c1ef03da) (w 0x2fd62fa8bf38532 0x12625fbc3d30d75 0x12fc38b83cd0ec6 0x117c5f7868106d2))) (q (q (w 0x2fee1b4868097f3 0x19225fccbf90abd 0x15f445086150b86 0x1d0c3ae83f30c22) (w 0x1e424c88910ece 0x22ac5e58bf10bd2 0x2fe40f780071166 0x1f6438682df05c2)) (q (w 0x1f343d2879b1362 0x117c23d899117ea 0x2fdc3eb87950abe 0x1e176866f0f9e) (w 0x600086630249 0xfce47884d711e5 0x40a308c5f30cf9 0x149c34083770002)))))) (q (q (q (q (q (w 0x55c0aa86dd01ba 0x1d8c24c807917d6 0x1ba438b86d50d6e 0x117c5f78a7d0fb2) (w 0x1f5c3ca855f0c22 0x19bc3e7899117f6 0xf5c59584988003 0x7b45f8857300f2)) (q (w 0xc2c1708001000a 0x117c5fa87d90e1a 0x1e540ec855f0c22 0x1f3c3cd89910fae) (w 0x2408140058cde 0x1d0e26b893c8013 0x197c00382ed0009 0x1e5452e80cd03b2))) (q (q (w 0x55a002c66f0fae 0x1d9e036800781f2 0x25323d2c06d17d1 0x1ba43ec47438e86) (w 0x29761d28b9c8f9b 0x952595c43f07ad 0x7fc5f04b9d80f2 0x2f863e6866e9797)) (q (w 0x16125f4c6150d2d 0x18542e18beb87f2 0x2fd62a8886497e3 0xe241da83550349) (w 0x6965e48a950e26 0x15ca1aac5e90ae1 0x1e420c4bf98f4a 0x2ffe2f0857097fb)))) (q (q (q (w 0x30062fa82990cfd 0x2422601c38b0769 0x196c44a4c058cb6 0x2fd65fa8902980f) (w 0x302629b84990ab9 0x1a6426985831285 0x1d0c1f983350cb6 0x25c43528b268e87)) (q (w 0x196c4364c0b9302 0xcd46058551181b 0x148c5fa855d08f6 0x19fc1c285e90e86) (w 0x10943598369076a 0x141428785551812 0x1d363a6850b180e 0x1c3c604c65b1289))) (q (q (w 0x1d843a6841908fa 0x48c08f80450cc2 0x40c00486d10da6 0x5540ab811901ba) (w 0x7fc0ec82ed05c2 0xb7c18582970496 0x1ba43a085050a1e 0x197c3ca89910fb2)) (q (w 0x29f460287cf180e 0x142c288866f0fae 0x1d3606e80088da7 0x14ac0d284630ab9) (w 0x76435c86db0852 0x24cc26b8942834b 0xe143a147618482 0x15d23a1c369076a))))) (q (q (q (q (w 0xf5c1da8c0b8cf6 0x1acc39887450732 0xcd21ebcbff0d8a 0x25c4352847b164e) (w 0x2fd42a8855d1302 0xe142aa87430a46 0x1d0e6068369076a 0xda433f85e90cc2)) (q (w 0x3340d2811b07ae 0x1ba43a085050a1e 0x30143ca89910de6 0x2ffc2858c070fae) (w 0x7645e187cf0f36 0x69608c866f0fb2 0x694593c07902ad 0x1ba41858bf90e9a))) (q (q (w 0x1f3c3cd8c07180a 0x7645e1850b0a22 0x23ca0d2c66f0fb2 0x17a43a14c0f8cb6) (w 0x30341b481430cfe 0x142c603850f07ae 0xda41c483b487af 0x157423181a08e87)) (q (w 0x6863a186dd0a56 0x303c0d0866107ad 0x1e4036800901be 0xc2c0d2815502a2) (w 0x1d04282850f019a 0x1e544c886f30dd2 0x144460387d7180a 0x1f3c3cd8bff0a16)))) (q (q (q (w 0x19bc3ec81d91786 0xb7c17082e70cc6 0x33400286d30cbe 0x686248841a800b) (w 0x142c0d2c65b1281 0x197c4b343d7800a 0x1b4e0328ae088c7 0x2f0a570c0ed0981)) (q (w 0x1c4c35a86f70416 0x2b845fd8bc38e2e 0x244444e895f0616 0xb840ec86e90ece) (w 0x26c44c881a505ce 0x69633787d90f9e 0x4400d80170efd 0x2fce14e8bf29823))) (q (q (w 0x1600283d70349 0x696294819d0731 0x6942ae847d175d 0x1acc36287450e62) (w 0x1e543e7879b0dba 0xd4c3868b850fae 0x1f643a083bb0772 0x185435341a58cde)) (q (w 0x1a621ebc6950d32 0x1d8412287458c2a 0xfce2a883f3066a 0x25223b0c65b1299) (w 0x1d841f9893909ae 0x1e46068baf8cc2 0xe541c982c304ae 0x92408c81a5057a))))))) (q (q (q (q (q (q (w 0x1d041dc83850e1a 0x2b320d2c66f0fb2 0x19bc3e7879b0d66 0x30340a18bae959b) (w 0x2b3415e83950726 0x6940aa8079181e 0x1c345c286e90492 0xdd41dc8353070a)) (q (w 0x19bc3ec87410776 0x143c282867b1812 0x19bc3ec87410776 0x7fc0368258834b) (w 0x198c60281a4959b 0x69600280cd0a16 0x5540ab80430e99 0x9625d7cb8504ae))) (q (q (w 0x29f43eb4c0595b2 0x304e30a858a981f 0x19ba0d2c1d90349 0x50c19a49f993f2) (w 0x305e0a1886c982b 0x12640768a950ed5 0x2be403280730982 0x306e21f86ba9833)) (q (w 0x96425f856d0cf9 0x307622f87671832 0x1e542af855b1836 0x1ba438689b11322) (w 0x2e5c3ec87cf0fae 0x1aec3e74b978cde 0xfca60fc3cd0cde 0x24e443588f10286)))) (q (q (q (w 0x25241f9886c9843 0xd321f9cc2109ae 0x39c18f865b182e 0x1d841f9811902a2) (w 0xb0c330825303ea 0x1b1415e8395071a 0x2fec1b18375070a 0x9240a48bbb0772)) (q (w 0x1c345c286e90e82 0x1f3c4c88bef0fb2 0x12643b480050cde 0x117c3e789910c22) (w 0x1f5c3ca855f0ab6 0xfce06681a50cde 0xfca3b0c3771775 0xe4c1dc43f380e6))) (q (q (w 0x1d1c2fa8001182f 0x334185807307e6 0x1f643868b850e82 0x18442ad845f000a) (w 0x26443eb87950abe 0x69433787cf0f36 0x1c4c36c81248003 0xee45fd8b7f0586)) (q (w 0x10c5f78b850e82 0x55c06e870d04ae 0x1f641f9c6e902aa 0x1b6633787cf1322) (w 0x7e436c819d0771 0x1ba43a0815504b2 0x1e542ad87d90e1a 0x236cc66f0fae))))) (q (q (q (q (w 0x69400286d900f2 0x126436587708003 0x15ba04cc4450132 0x186c34846cb8bc2) (w 0x33460f8b968db3 0x600081a5000a 0x69605b84a301a9 0x2f0a000c1d90001)) (q (w 0x1ba43b38ba10726 0x2f040a0877e8e8f 0x1dc60ef8b891716 0x1dc434a86410d31) (w 0x21c41f98073101a 0x214c23d85230e8e 0x1d841ba855f0ab6 0x22744af830b0a16))) (q (q (w 0x1f3c4c883631222 0xd4c1c287d70f2a 0x19bc3ec87410772 0x196c4a081d91776) (w 0x46411183348c83 0x2dfc0aa825711ee 0x1d1e1c2870d0dd2 0x1d1c03c86411261)) (q (w 0x1d041dc80cd12c6 0x140ec866f0fb2 0xa7c57346418002 0xcd4036822304a6) (w 0x23dc43881430e8e 0x259c1c88397072a 0xee41c283530c82 0x19bc3ec87410e1a)))) (q (q (q (w 0x1418581d91776 0x6000889d12be 0x289a002c4430cf9 0x1d9c5cf8bc91742) (w 0x2f245d08a288c83 0x1d0437487430ece 0x1b723a3c2e705c2 0x2e7c5fd800508be)) (q (w 0x1e643f4855f0ab6 0x142c17382e10e8e 0x1d8630a85848e8f 0x25741fc8b3f08c6) (w 0x16ac2c787ed0b3e 0xe4c1ba8a2888c7 0x1d0c3b38bc91742 0x1d0437483b90776))) (q (q (w 0x1dc6285855b0f32 0x552000c4630001 0xe143494463930a 0x289e30a8586901b) (w 0x1c5a573c3691805 0x161a5c5c2e105ce 0x19943074b97847e 0x45d44bc38d16)) (q (w 0x2e240ef8b529807 0x196c4a5874710f6 0x24944bb88af0962 0x3086176881505be) (w 0x55c3d280dd0205 0x1e45de8aab02aa 0xc2c0bc8c211276 0x1e4450e87990dd2)))))) (q (q (q (q (q (w 0x26445fd8b8b0daa 0x22bc4bb855f0f1e 0x1e9456f885a8f4b 0x2b7e2af878f1322) (w 0x26945fd86ed0e85 0x2d545624c238dba 0xaea5b3cb6701b2 0xa4c402809f0bfa)) (q (w 0x59c05a80b716ce 0x77c0db83350376 0x149c43d8143074a 0x24ec2438c2309e6) (w 0x22c412481491842 0x24944bc8977115e 0x148c4c180cd12fe 0x205417382e105be))) (q (q (w 0x117c23d800105da 0x135c5b9894a96cf 0xddc34087e3138a 0x14dc3b28b8a984b) (w 0xed40be819906ae 0x1a143f487410dde 0x117c21185f3088a 0x2dcc5ab417d86ee)) (q (w 0x1a043f189c50333 0x2b7c5b3885b06ee 0x24044b280cd12fe 0xbec5534b678002) (w 0x77c5a981b70602 0x50c03988150962 0x22c443d83f31712 0xdd43c7899112f2)))) (q (q (q (w 0xddc42d83b9070a 0x309e3cc87410776 0x149c29583930db9 0x196c4a58bf7184e) (w 0x148c4928977115e 0x1e3c4c88bfb0772 0x1e643a083bb06ea 0x1e45de8bae9853)) (q (w 0x2b341bb8c291276 0x1ba43868a1d0776 0x157c3cc87910e82 0x308a615c9250616) (w 0xeec1dc83750726 0x269432086b10e76 0x1f8c5fd86c48c83 0x306424c89c50ed2))) (q (q (w 0xe6260cc06d00e6 0x9fc1dc87338e66 0x1fa43848bfb0e7a 0x30b660c8b8d04ae) (w 0x2d4c0db8301154d 0x2a9e4bc88b103be 0x5525a9c3f909a5 0x3e407686e70db6)) (q (w 0x1cc12b8ad70e16 0x2a9c1228815007a 0x50c49288af0492 0x30be111890110f6) (w 0xaf461683750fa5 0xcd41118b53185e 0x21ec5c48143074a 0x25dc45786410a4e))))) (q (q (q (q (w 0x117c23d8523124a 0x25fc4808c291856 0x24ec4c1865b1296 0x2a9c15e86c48fa7) (w 0x14dc5c481430f06 0x148c4bb88af10f6 0x28a23c1c45f08f6 0x1e0c5e48ba10726)) (q (w 0x1d9c1b48375070a 0x1ce437083bb0772 0x108c2468bf7102a 0x22bc32d894b0fa6) (w 0x2404615892512ee 0x2d5a3c1c93b12fe 0x1ac45158611183a 0x1ce439d89b11322))) (q (q (w 0x1e0c42d83770776 0x25fc4808c2b115e 0x17f418082188f07 0x249c40282930136) (w 0x2c405a80b702ce 0x77c27981bb036e 0x26945c48143074a 0x25e44bb88b110f6)) (q (w 0x8662918983124a 0x2d5c3208b930f31 0x22bc10c85270852 0x30ac22f892512ee) (w 0x26c40cc42199202 0x216c1bb83bb0e72 0x121c24888150432 0x2d9c615878300f2)))) (q (q (q (w 0x2404066897f12ca 0x2b7c61541998002 0x309442d42199202 0xc6c4d747839842) (w 0x308c293887b0286 0xb9c3c1893b090e 0x24944bb88af05c2 0x86422f89831202)) (q (w 0x25fc0cc836315b6 0x6660008965019a 0x3740b1c16309f1 0x40c0ff8bf88433) (w 0x1cbc06e82190e8e 0x1e423e815502ae 0x30843d2893b0c22 0x1bac535837710b6))) (q (q (w 0x22bc1858b8b0daa 0x3344bf892512ee 0x2fec3cd87990dd2 0x6642ad878f1322) (w 0x309a081c00112ca 0x252c3b8887b0aa2 0x24944bb88af0cb6 0x1dc45d742198ab6)) (q (w 0x86449d807907e6 0xeec566837706ea 0x1ba438689910206 0x156c3cc878f0e82) (w 0x22bc18589830332 0x3344bf892512ee 0x40e000890112ca 0x2fdc0cccae70db9))))))))) (q (q (q (q (q (q (q (q (w 0x8663cc878f0e82 0x2f942f9843f0eed 0x135c4a582190abe 0x24944bb88af1276) (w 0xf2c3a081988433 0x14a42af8aab0f32 0x1bb457341998a4a 0x121c0cc431b97f6)) (q (w 0xb9c10c86dd00f2 0x25dc45782ed05c2 0x1494294831b124a 0xee450b82568333) (w 0x1b741ca822709f3 0x3e43408a9506ea 0x2e3456b87e901da 0xc6c3af8be500e6))) (q (q (w 0xdd41ca82188dab 0x2fdc39c83bb0772 0x157c4a586d5091a 0x22bc49d8c2709ae) (w 0x148c4bf892512ee 0x14b40cc85250a52 0x196c27841999202 0x15540a48199080a)) (q (w 0x12c45fe893a8333 0x183c325846108ce 0x1a2c3dd86650c06 0xb841d688150e32) (w 0x25dc45782df05da 0x62210cc37512fe 0x2c40d889270226 0x77c5da80a101a2)))) (q (q (q (w 0x24ec40a8c270962 0x2e24030807900e6 0xee41cb887b07e6 0x216c33e85e90432) (w 0x1d044c8899f143a 0x1e441b1837706ea 0x29ac3cc878f0f1a 0x1a9418d81990ab6)) (q (w 0x240460181030d0e 0x2594066897f0aaa 0xddc51841038002 0x1fa41c383588333) (w 0x13dc3b486810d8a 0x117c0be8c230932 0x216c1bb81990abe 0x25dc457893b1842))) (q (q (w 0xb84176897f124a 0x2fb454a417d85ce 0xe1c08e83230e26 0x1c341da86d302aa) (w 0x1a043f487410dd2 0x3b437086ae8433 0xf345bb86bb01f2 0xc6e389865b1296)) (q (w 0x5f403c821906d2 0x25dc45782e105ce 0x40c5d480cd124a 0x1ad20bec00112ca) (w 0x196c38b894b1722 0x2b345fd838d06ea 0x26441dc83bb0da6 0x1e3c3a086e90e1a))))) (q (q (q (q (w 0x24944bb88af0f32 0xe3c3c585368433 0x1ce437083b9171e 0x157c22f864117ee) (w 0x7d460286d286b3 0x3b407c831f152a 0x1c4c60c8ad701ce 0x1ac45158c1c875b)) (q (w 0x1ce439d89b11322 0x108c1d6838d0772 0xdd432d894b06b2 0x117c56d836306d2) (w 0x25dc45782190abe 0x13e21accba9124a 0xdd418d8225071a 0xd6403c8adb06d2))) (q (q (w 0x25dc4578ba902fa 0xd344b280cd124a 0x52412481030642 0x4740b1417d8002) (w 0x11f40aa872f0242 0x216c610893b00f2 0x2e2c0cc86110dd6 0x24944bb88af15be)) (q (w 0x26445fd87990dd2 0x8645d4855b0f1e 0x25940be8ba90ab6 0x40c00080cd12fe) (w 0x1d82081c1030cce 0x2f7443d416387f2 0x148c0b189830a5a 0x58c4c1417d87f2)))) (q (q (q (w 0x193c25888148333 0x64a10cc2df05da 0x77c2108bb508a6 0x2054258809b154e) (w 0x249c03080730226 0x88c11f824104a2 0x21ec0a18b89066a 0x8641dc8385072e)) (q (w 0xddc2f4856b10b6 0x1a04352867d06c6 0x1c344c881990d0e 0x156c3cc878f0e82) (w 0x163c2aa890102fa 0x2ea42cb896f07f2 0x5f64b285ad1276 0x24ec0be81631759))) (q (q (w 0x163c2cb85ad12de 0x2594066897f0206 0x27c434a40018002 0x40e3a083b4819b) (w 0x2f0a0b1ca210abd 0x1c4436e87b50716 0x1ac439d83b482fb 0x86637181568333)) (q (w 0x1a2a128c99f0d15 0x21ea18dc3b90fd6 0x1d5c20d43598286 0xf4420b43ad8dca) (w 0xfce5d3887a87a3 0x2dca000c1d90001 0x15a433e44239362 0x12364d88991097e)))))) (q (q (q (q (q (w 0x1ce2000c6550001 0x165e1da84f78d76 0xee2307c11915d1 0x1d9c54a46418432) (w 0x2c8a357cbc91742 0x1b4e0fc83750bea 0x55436acad3097d 0x1d1e1d386948dd7)) (q (w 0x1dc628883771421 0x1cba3c1ca730769 0x2aba3d2c5290a4a 0x2efa3dac50d01ea) (w 0x1e323e9c97d0036 0x154443647eb84a2 0x15444354a21929a 0x15444334a29927a))) (q (q (w 0x50c4d748679252 0x2a9e56c815494e7 0xee2566c5eb0c75 0x142c2ad4ad796fe) (w 0x2b7e288855a95b3 0x2d5e2f3869112f9 0x4645b3c3eb09a5 0x55c4c2855c96e7)) (q (w 0x2e3628586ba96ff 0x157a5c7c2fb01a9 0x142c55d4b9196f6 0x2ad655a83ba9727) (w 0xeea5d3c3750be2 0xb5412146ed8dda 0x2b2216ac5890b0a 0x108c39c4ac98d62)))) (q (q (q (w 0x2ea633288548847 0x1a5434882d90c49 0x180630d860085b3 0x1a4a5d6c0b501a9) (w 0x33a5d7c61d074e 0x1d441fa4bbf8162 0x1c7e38f82f49787 0x15720d0c0750341)) (q (w 0x2f2623e841308ca 0x15ba5f6c2e3182d 0x1eba1e5c3cb0be6 0x17dc1ec8bf78e96) (w 0x300e4c8861097f3 0x1a5efcbdf05e9 0xbc06a400780d6 0x1854324402f81ae))) (q (q (w 0xba41dd406b8b8a 0x30662f98776980b 0x304a60ec52b0ab9 0x30862e983f90472) (w 0x2daa611c2a3040d 0x12343374b6b8b8a 0x30963c7879113ee 0x309e090838f0649)) (q (w 0x30a61ea80f90989 0x1a1c2c2869d0b0d 0x30b63ca87d69857 0x30be0eb84910ab9) (w 0x6dc0da82d70179 0x2aa618c4330a76 0xab401b8457030e 0x294201bc0d101ae))))) (q (q (q (q (w 0x2ecc45440ab879a 0x17cc34141878926 0x1a0e1e6841688af 0x1a12454c5e90aed) (w 0x30b42ae4bb3961a 0x23142d188cc9867 0x30de24a863a986b 0x2ae617984951571)) (q (w 0x1a2a61cc0870edd 0x2adc2af46058c0a 0x1bec5bd4ab78c72 0xf54103855f173e) (w 0x22fc2ce88c687ab 0x264e4c986849877 0x233261ec09f01b1 0x16042c34c3f8b5e))) (q (q (w 0x21c0ad45818b0a 0xf345ba4c41821a 0x1a54266832e96eb 0x311632988c09887) (w 0x16024cac5eb1329 0x1bdc3af4c478b76 0x193a625c2071893 0xf3426244ad895a)) (q (w 0x6a40d6818a989b 0xdd45f983ba8353 0x2fce27a84c0835b 0x2352425c3711095) (w 0x73c2af4c4f8caa 0x2be62858af898a3 0xee2629c1d902a1 0x187434b4c55871e)))) (q (q (q (w 0xf042d78ab098af 0x12cc2b24ab1877e 0x316e331892498b3 0xfde30f83f70b09) (w 0x31761a18215063d 0x1a5a62fcc0f082d 0xc4a630c61b0a82 0x12445554c6381fa)) (q (w 0xf042da84169557 0x303c3374c65877e 0x1e42da8c6518cf 0x31a6330891498cb) (w 0x193a635caa90f45 0x2440ad4c6d8956 0x1fa43404c6f83c6 0x31ce0e5855a98e3))) (q (q (w 0x1a5263ac2ed0771 0x72c1dc4c7786be 0x2aa452b4c79871e 0x31f6200858898f7) (w 0x130a63fc14109a5 0x552640c3bf01f6 0x39c1894c8380ea 0x2ac42d78c66990b)) (q (w 0x321e64089089563 0xed2644c1cd0769 0x41c0724c8b838a 0x7340a84c8d8256) (w 0x1af635e84c2991f 0x13fa648c3910765 0xdd453c4c938a72 0xbcc249863894f3))))))) (q (q (q (q (q (q (w 0x325e50e873a992b 0x1a1264cc2ef0c71 0x269c3454c9b86e2 0x12ac05080d8934f) (w 0x313e6408c4e993b 0x2aa432a8a5711a9 0x194c4848c4f0efa 0x2f7a627c4e7104e)) (q (w 0x1762445c9191116 0x313c62d49198492 0xe1419a48ed91da 0x8e419e833097bf) (w 0x16d448a88bb189f 0x2be262dc8ed0b3a 0x19bc3e78c9f9362 0xf0463384169943))) (q (q (w 0x8e41384c67877e 0x32964ec83349947 0x3282653c13711d9 0x136c4848ca718b6) (w 0x159262dc4e5120a 0x1f3c3374ca188f6 0x316c2738924994f 0x316c270890c98b7)) (q (w 0x1bfe37f823098b7 0xcd210ec2b30439 0x319441342b3874a 0x26c46434c6598b6) (w 0x19bc48687cf09aa 0x316c41385af1562 0xfe42e485889563 0x8e45588905190f)))) (q (q (q (w 0x2ac6330891511da 0x32a62e4808f04e1 0x1d413582fd1005 0x24142d78c6700c2) (w 0x4f410683bd1952 0xcb419889f1028a 0x8e455888d5066e 0x24a4476891b111e)) (q (w 0x209c33089150cbe 0x327c486480398b6 0x135c26e87cf1212 0x31942d889050cde) (w 0xed2401c8031176 0x2dac45d4ab186e2 0x200c49088ed18ca 0x198448a865f1252))) (q (q (w 0x319c5f8890498cf 0x24a448a88031242 0x319e32f88038cc2 0x1a7c215849f0c01) (w 0xd861cf83608c03 0xc0417d82931566 0xe0c1ad832c993f 0xe0e18f82ab1566)) (q (w 0x271e20080b1138d 0x32ae28e80a10315 0x32b622584f50851 0x1fda4cbc50b132d) (w 0x2862657c1db0396 0x3fc35c4a1983b2 0x16bc3374cb181de 0x5c00d87c69967))))) (q (q (q (q (w 0x25b265ac8370022 0xa4a65bc59d0b5e 0x11d42694cb986b6 0x9ba05ec0bd07fa) (w 0x11d6044820f05fa 0x189265dc5bf1369 0x28d265ec2db08ee 0xbbc5c24a3583da)) (q (w 0x6660cc8150997f 0x1902660c3c70aed 0x2e72320c07305da 0x27425cec1ed03de) (w 0x198445049d1828a 0x2e72662c2411987 0x170c6614b9d972a 0x1c345c282ef1156))) (q (q (w 0x22bc2c7866f0fb2 0x17246614cc78caa 0x19544578cc710fe 0x33261e68572998f) (w 0x196444e4ccb83da 0x19bc3e7879b1996 0x22bc66388910b1e 0x22ca603cc070caa)) (q (w 0x44439a4cc78cbe 0x8e46614ccb820e 0x22bc19b83311987 0xc41384ccd8caa) (w 0x27c46634ccf8426 0x1cd40268271041a 0x22940f5832b199e 0xcdc6038655115e)))) (q (q (q (w 0x330c1964ccf81c2 0x19544578ccd199e 0x84c1364ccd866e 0xcb409e82cb0e6a) (w 0x274460382331692 0xe0c1364ccf866e 0xcc409e87350426 0x333460388a503d6)) (q (w 0x330c667833713a2 0x5420f5c655115e 0x2fc4459438397c2 0x22442cf88a10cbe) (w 0x21fc2d888ab0b6a 0x1cd632a88af03d6 0x19544578cc51995 0xed2452c3390662))) (q (q (w 0x6fc0f2884106ee 0x210417687f89083 0xcbc1c288a502b6 0x9540308b850e82) (w 0x22bc33787d90e1a 0x1cd40f681ef0caa 0x4dc19c81eb10fe 0x426e889883db)) (q (w 0x20745ce88910cb2 0x21fc32a88af03da 0x55a0f5c73503d6 0x16c465f41ed80e6) (w 0x7ac331888683df 0xd36124834c83d7 0x271a0f5c1eb115d 0x142c260473580fe)))))) (q (q (q (q (q (w 0x207634f8be88ff3 0x157a0f5c65503d5 0x180c31948418922 0x7ac51a8882914b) (w 0x271e30a8c2a9167 0x2a125c2c5091789 0x11ec2ae4b9d93d6 0x271e2e089c6978b)) (q (w 0x22624f2c9e50981 0x1fa4340850b09be 0x194c44a8a351552 0x7ae0f5888306e2) (w 0x2282441c50b1409 0x308443f4895936e 0x16a42d588ab1122 0x22660f588af0b46))) (q (q (w 0x224251ac9df194d 0x2db45f8887f0b6a 0x221c4508899113a 0x22bc33786630cc2) (w 0x277c3e78cc703d6 0x22660f588af1166 0x288a44eca350621 0x225444348a180c2)) (q (w 0x198c330858f1122 0x7bc3378cb310fe 0x1c944ef87090f9e 0x22bc44c88ab1166) (w 0x316c41341eb83d6 0x1cd2413cc8103df 0x79c65547358282 0x221e2f08cac90ff)))) (q (q (q (w 0x300a448c5bf136d 0x7245f648958a26 0x180621a86009133 0x2ef2110c00b0441) (w 0x74c3b848ab8b5a 0x19060ea86408ee3 0x61a457c2eb174d 0x73c3da41878b4a)) (q (w 0x2160428220839f 0x1842110c4411835 0x144c00246118882 0x167c2d5895c800b) (w 0x233c04988148f6b 0x7ac0788bb69167 0x26de5988c3a81e3 0x28965948a251055))) (q (q (w 0x3162594c2050629 0x1d8c3d74ba78d3e 0x123c2f589928f5f 0x2ede4b08c109327) (w 0x2ef6041823704e1 0x6ec0de81dd02e9 0x2fa628384be82eb 0x26c42898a9d097d)) (q (w 0xb143094bed9322 0x1aa436881009807 0x198c481410183d6 0x24e2603c65f0da3) (w 0x244e48989630b52 0x1a62608c6210b15 0x14f42694c1b8c42 0x129c28e85649877))))) (q (q (q (q (w 0xafc162863898b3 0x32061ba868098b7 0x32e2602c1d51809 0x62c0c682d7056a) (w 0xeca15ac1b7139a 0x42655c7e90e82 0x552656c4a90942 0x11042ad4cb9838a)) (q (w 0x7ac1144cbf8aba 0x1aa60f586a88453 0x1ae2356c1eb0d59 0x7ac54a46b983d6) (w 0x1ad60f586b4952b 0x1c6238bc1eb0e2d 0x7ac389471983d6 0x1ace0f586b28e27))) (q (q (w 0x9fa362c1eb0d89 0x7ac36d427f83d6 0x5f60f5817c8db7 0x2e2a36ec1eb0db9) (w 0x7ac3574b8b83d6 0x260f580088d5f 0x2de23a6c1eb0e99 0x7ac6584b7983d6)) (q (w 0x32c623e86dc83d7 0x20ea645c3971915 0x20b2661c4d909b6 0x4344934cc589ce) (w 0x16f45f54cc7820a 0x333635a87169997 0x68e06e80df0345 0xba65f282e90db9)))) (q (q (q (w 0x19b4667ccc31989 0x313e09b8c4e99a3 0x24b257bc39715ed 0xfac1fc8061082e) (w 0x171c50e858b04e2 0x15b42b5833f0472 0xed43c188c10e76 0x250457b81f503fa)) (q (w 0x194c4798943188e 0x19941cb868b0c06 0x334e0e5852d0cce 0x25942e28b0912fd) (w 0x335611c86570b0e 0x7f466bc65712c9 0x1ce44c88cd5119e 0x24044a58af7076a))) (q (q (w 0x180c0e58cd312de 0x199429683970d16 0x299257bc6670cbe 0x1e5456c4cd381f6) (w 0x14b457b83b50e7e 0x161a57bc3970396 0x1fc266ac2390b7e 0x72c1cb8af70206)) (q (w 0x1ec35486c68207 0x1fc635a86f88d8f 0x123c31c4af78412 0x4400b87c899b3) (w 0x10a266dc9550036 0x74c56f4cdd8d72 0x197c330897095bf 0xae415b819299bf)))))))) (q (q (q (q (q (q (q (w 0x338619c8b488573 0xc44189802915ed 0x86e10d857695ef 0x1a6263ec23b18f9) (w 0xdbc6314ce393e2 0x33761e48cdc98c7 0x2cda672c50b18e5 0x8e42c64b378446)) (q (w 0x1c8e39187d899cf 0x161a674c2230b19 0x7f412c4ceb8b72 0x161c02e858499db) (w 0x20da678c5e719df 0x100463f4cf3821e 0x33d609b833098ff 0x33de09481330875))) (q (q (w 0x1b7267cc5210325 0x179c5f54cfb8be2 0x33de67b832e99fb 0x4c02c805502e9) (w 0x33fe1e6896082eb 0xa1c2e185c9060d 0x12cc3224d01851a 0x179c2c089550d42)) (q (w 0x197c4be46a18bca 0x1914682c69f1a07 0x25e42f285e70966 0xa1c18283070d42) (w 0x340c4bc4645851a 0xa1c18283070d42 0x72c43b4d07851a 0xe141d287410772)))) (q (q (q (w 0x132c33786990fb2 0xb7c2f389370b6a 0x33c41218d0717d6 0x25e446585e70b0e) (w 0xa1c18283070d42 0xc163228955051a 0x25f2322c5e70b09 0x197c4bc46a18cce)) (q (w 0xc16182864499e3 0x962322cb590cdd 0x447281fd172a 0x1d62683c96105be) (w 0x135441b8947079a 0x1e46834d0989c2 0x2a2e1e68a8a9a0f 0x341c41b84db128e))) (q (q (w 0x26c453e8d0912aa 0xfac33787cf0fae 0x340449b858f1196 0x17044bc85b912c2) (w 0xa341438307060a 0x34261e68b8c9a0f 0x7f4472865b128e 0x1f643e7870d04a6)) (q (w 0x342e4b082df0cde 0x88c68584e112a9 0x25e42f38d070b1a 0x16e468089370b82) (w 0x163c1468287060e 0x95a685c8cb060a 0x20dc5cac079172a 0x341c2c682231a16))))) (q (q (q (q (w 0x163c46582df0bce 0x17044bc8d01126e 0xa341438307060a 0x340633188fc860b) (w 0x171c683c66f12f1 0x198c4bc4d0b8b1e 0x343e2e38cf09a1b 0x344634c83a51a01)) (q (w 0x215a5b4c5e716d1 0x2da46804cf399e6 0x171c61586a09a27 0xc142f3866312f2) (w 0xe5c0e283b88d43 0xc146878b689a2b 0x342c1c28b589a1f 0x20dc4be81c50d32))) (q (q (w 0x50c09b8d0f10ee 0x23f45b482df0bce 0x99c4fe83050d42 0xc1435088fd16d2) (w 0xc142e38d0c8d43 0x132e26586a096b3 0x162a350c5e719cd 0x1a8447e85e716b2)) (q (w 0x9842c246a1860a 0x132c18285e70d42 0xc16330896a84c3 0x154434c44cb84c2) (w 0x179c29e86988d43 0x339e32c896096b3 0x2c0a685c029040d 0x6cc0c64b038bce)))) (q (q (q (w 0x156c0738877037e 0x14842858a0519ca 0x155421c842f128e 0x148c56f885706e2) (w 0xecc39f87950ca6 0x23941c0838506e2 0xa1c32a86930d22 0x6ce16f82910bce)) (q (w 0x142c530865511c9 0x6ca687c653128e 0x6ce26589790ce2 0x6cc338c4df12a9) (w 0x25f20d9c4cb12f2 0x9844b581b30cca 0xd941b687188367 0x132e1ba86dc84c3))) (q (q (w 0x25e268bc1d90771 0x74c6794d198cc2 0x346e082843a99e7 0x2cac68ec5070cf9) (w 0x347e2a286989657 0x962406c5e71019 0x1c643dd4d2180f2 0x349602e84029a47)) (q (w 0x33ca304c6090db9 0xc341dd4cf383b2 0x34a62a286909a4f 0x19c42738d0f106d) (w 0x29061e68a408ce3 0x343e247850b0ab1 0xeea695c0fb0e41 0xf345854d2d8432)))))) (q (q (q (q (q (w 0xeec50b82589a5f 0x34c602b8402942f 0x10d42178b03096d 0x2c0e08e8150896f) (w 0x308e2b98c230add 0x1d32678c67119e1 0x19c468c474d8056 0x25e42e28d129a33)) (q (w 0xfac5fe4d138ce2 0x179c324858508f6 0x25e42da81b30bca 0xdc43f04d338ce2) (w 0x16d433787d91552 0x23923f0c67112f2 0x16e44b087e10002 0x19bc3eb8a7d1a66))) (q (q (w 0x25ac68988cb0b6a 0x19c44bc89751a32 0x300466647e1906e 0x312e2fa8c4a9a27) (w 0x1eaa699c3cd17d1 0x1ad45c54d358d66 0x34e65c583ba9a6f 0x7e60fc82e704b1)) (q (w 0x25525f1cbe30935 0x25e44ba87e11a0a 0x2fc44b547e18ce2 0x19c42aa86a51a32) (w 0x278a682c975126e 0x33c44be49e38272 0x34144aa869f1a77 0x20423f0c9750fc2)))) (q (q (q (w 0x7640ea89550966 0x34f668c896a9a0b 0x179c32389370b86 0xee269fc1b30bca) (w 0x20444be82ed101a 0x192c68284b319e2 0x1d040d985e50bce 0x11943af480d8fb2)) (q (w 0x157c2ae85050a1e 0xac54a880d12aa 0x5540ab804501ba 0x34fc5fe80790836) (w 0x1f5c3748a7d0f2a 0x246c2ef866f0fb2 0x191c2c7867112f2 0x179c3258d0508f6))) (q (q (w 0x34ea406c1b30bca 0x232c2e984b3096e 0x6cc323864b101a 0x12de4ba85e50bce) (w 0x15742918cf116ad 0x1f5c3ca84b712aa 0x163c23d8d050cde 0x179c3f086470c96)) (q (w 0x20dc4ba81b30bca 0x157a25bc67112f2 0x1f86243841b088e 0x1bc03386ad0e39) (w 0x2b8436d471d85ea 0x246e03c841a901b 0x2d5e389822b1529 0xeca5fec2ef0c75))))) (q (q (q (q (w 0xe9468f4d0585de 0x25541c28b589a3f 0x344269fccf112fa 0xee40e288770a8a) (w 0x1f643a085e71a7e 0x25e425b85b10cde 0x33c44be89550ce2 0x232c17788371196)) (q (w 0x13d433e4d11896e 0x179c35386929a83 0x1554678897d0c4e 0xe1425b86711a22) (w 0x19bc3ec87411a2e 0x344446585b1106e 0x1a4e25b867112f2 0x1a4a688c36b0cfd))) (q (q (w 0x1a4e25b88cb05de 0x163c2cc8b6912d5 0x1a4c25b867112f2 0x351619b832e9a87) (w 0x100a68fc5e71a3d 0x4f426e8c3b13fa 0xcdc4c489d10876 0xdc41bb88e510ae)) (q (w 0x1f643a083b506c6 0x347c43b81c50cde 0x20dc21a865f12fa 0x19c44bc89550d26) (w 0x33f221acd3f1a86 0x19c46864cfd8b92 0xbac1d948fd91fa 0x10d46804d0d86ea)))) (q (q (q (w 0x34f221ac67112f2 0x1574247893719fa 0x19bc3eb879503b2 0x25e421a84b70d26) (w 0x23f46a188370ce2 0x23f60ec8ab0886b 0x1b72284c5090abd 0x17ac6734d3f85ca)) (q (w 0x339e25b84351a82 0x19c44bc8d1f1a05 0x20dc0e288771a02 0x350e4aa867112f2) (w 0x117c23485eb0c65 0x1e2c32c853312c2 0x1d0c67382e50e32 0x26443e083b91a1a))) (q (q (w 0x1f643e787d50e82 0x177c68f88770cde 0x19c44bc84b7086a 0x25f45ac83851a86) (w 0x25e4680895519e2 0x27e44bc45df8ce2 0x347c680478b8ce2 0x1e2c1da81c510ee)) (q (w 0x25f45ac838506e2 0x25542ef88e519e2 0x177e3388979106e 0x33c44be86a70d21) (w 0x10d429186270bce 0x19c425b85df0aaa 0xe541c58716886b 0x25ac67e89368bbf))))))) (q (q (q (q (q (q (w 0x1a4c21a85990b5e 0x10d63388979096e 0x107620f841d0aed 0x107e34f84b30c95) (w 0xeca25bc4e10869 0x12dc4aa469393f2 0x21c5c4843a896f 0x21dc42b8811009e)) (q (w 0x74c0ed8cf302b6 0x12dc21a81bf0396 0xaa6154866e8f17 0xcbc19883850f16) (w 0x4dc33889790672 0x1a943234837886a 0x19c40d985e50bce 0x251a2f2c4b70aaa))) (q (q (w 0x31cc285864789b6 0x34ec34c855110ee 0x1e541c284350bce 0x25e425b866f0fae) (w 0x15441eb49558ce2 0x19c42dc85e516b3 0x258469e84b70aaa 0x21dc554831103fa)) (q (w 0xbbc4ba82a90396 0x19bc3ec87410766 0x20dc4728955096e 0x31ce465867112f2) (w 0x179468c85b912d5 0xe9418881fd12c2 0xecc177897518e6 0x72c3a08aa910ee)))) (q (q (q (w 0x12dc33782a90fb2 0x19c44bc883711ca 0x31ba2f2c8cb12aa 0x2aa443b8811190a) (w 0xaa43ec81cb03b6 0x25e409b84b70cde 0x25d621a833d0ce2 0x20dc47289550bca)) (q (w 0x179633889791a02 0x124432c8cff0835 0x10d403080911022 0x1e2c56c4837896e) (w 0x196c19c89470662 0x340425b8435026e 0x25e447287d70f2a 0x19c44bc866f0ce2))) (q (q (w 0x251e3388d068f17 0x17924aac3cd14a5 0x9aa2f2c78b06e2 0x6cc19e82371496) (w 0x1b723c5c4350106 0x18ea525c899090a 0x139421a4a53854e 0x31ce1e686ba98df)) (q (w 0x24dc32c8d0912c1 0x25e433787cf18de 0x23944b0c4b70ce2 0xa440ba833498df) (w 0x14b443b84350872 0x179c291869912fa 0x340a0bac4b70bca 0x148c2f383850d32))))) (q (q (q (q (w 0x321633889790bca 0x339e21a810d1a35 0x72c678c3710551 0x33ce3388979096e) (w 0x33e267ec1db18e9 0x339c4d5843b0136 0x12dc2aa8439085e 0xc1221cc43503ba)) (q (w 0x56c193805f0802 0x5d40da80cf0306 0x6cc21c807d0162 0x77425d85e50a46) (w 0x204421a8cf310ee 0x1d046378c8519fa 0x19c44bc866f0fb2 0xa1c1c084b71196))) (q (q (w 0x3404637830b0522 0x2aa46378c6310ae 0x19c44bc866f0fb2 0x148c2f3869882eb) (w 0x5d432341838bca 0x12445ea4175886a 0x6ce0df81e51022 0x29f43ca883702b6)) (q (w 0x43c27287d7126e 0x5d421a8343128e 0x1e2c6734327896e 0x14042af438181ce) (w 0x20440c981db0922 0x56c04680910152 0x12dc21a842f050e 0x12dc0d984348153)))) (q (q (q (w 0x25d41c28cf68367 0x56c054808d06c6 0xe0427289370366 0x2aa40ba8435067a) (w 0x19bc3eb87950fb2 0x25f2054c67112f2 0x21dc1d4852d0306 0x179425b8291051a)) (q (w 0x23940548d0082eb 0x2a63388979064e 0x19bc3ec8aa918c5 0x2a442b896111ca) (w 0x10d4323867112f2 0x4c409b81748153 0x24da054c4350152 0x167c2da896b17d6))) (q (q (w 0x2a42c785e71196 0xc120bac67112f2 0x25e4054858f16d2 0x2a52054c1750ce2) (w 0x2a4680417581fe 0x18e2054c67112f2 0x9120c1c46908be 0xe940dd805505a6)) (q (w 0x20fa0d9c1e10566 0xa1e424885d0566 0x1a5a0d9c5450365 0x1514146c3a50d3e) (w 0x17d433f42918c2a 0x96415f8230860b 0x1cc12c432784aa 0x218c4d788ea8703)))))) (q (q (q (q (q (w 0x10d62f08aee885f 0x21ba182c3750609 0x7cc5a744399346 0x10ee05483390662) (w 0x12de47889a310d5 0x23d22f2c37f16e1 0xce419844398872 0x191e10582528bcf)) (q (w 0x2e0a338c3690cfd 0x1bfc389478b85de 0x20de12085889023 0x215e011802904b1) (w 0x18ca193c6fd064d 0xc6237ec45d08ce 0x96243bc1f706da 0x2c402f48cb853a))) (q (q (w 0x24de2dc876091cb 0x251e28985070ebd 0x1c4a4b0c36b0621 0x9124b5c3890726) (w 0x11dc34c497580aa 0x29dc07249798376 0x87601c821c92fb 0x33aa53bc1f30659)) (q (w 0x10e44174b698c2a 0x23845b488e68873 0xa4a5b8c8df11d6 0x2a455942938152) (w 0x277605489dc9567 0x2d924f8c0a913e1 0x2a45a74b658152 0x27ee05489fa969f)))) (q (q (q (w 0x5a008c0a90021 0x2a400d40178152 0x2236054888c8037 0x327a066c0a90199) (w 0x2a46564c638152 0xad605482b498df 0x82a054c0a919c5 0x2da44514c858546)) (q (w 0x7cc44f88b5115a 0x237421c895a993f 0x32b600887ca8873 0x304a671c38d0e2d) (w 0x117c2094c138b8a 0x5c656446588ca 0x17ec2bb4cad8036 0x1dba673c5cd0422))) (q (q (w 0x2d92675c0110036 0xe9c62b4baf975e 0x33ce1d3829298af 0x1c5a67bc09b0075) (w 0x237267cc36506da 0x1fd267fc82f01f6 0x3f44114d0183aa 0x306a07eca891032)) (q (w 0x180c34b4d03874e 0xa4c1d38b329a0f 0x34661b482a89667 0x179268dc5eb0ae9) (w 0x2acc4ea45e58cb2 0x33a4eac3a313e2 0x18c0aa4d1f816a 0xbe417f829280c7))))) (q (q (q (q (w 0x34f62e9826f1a77 0xa4a6a1c6f50411 0x721cdc3a10736 0x351e008801b002e) (w 0xad258ccb191049 0x44c3e34d4982ca 0x2f9a6a5c8190212 0x5c6754d4d8d3e)) (q (w 0x353e286885c99d7 0x3372093c1271a91 0x3e435c4cdd879e 0x640934d4981da) (w 0x354624f8564824f 0x354e1cd8aa10525 0x104a305c60b0c69 0x2ffc4af4d558882))) (q (q (w 0x22c26abc1f5042a 0x249a6acc8850caa 0x20ea6adc13f0272 0x23826aec85b01ea) (w 0xaac4f84d5f8cca 0x61a6b0c32d04d6 0x2a320c3c3cd00ea 0x18642c34d639246)) (q (w 0x359628b88048c33 0x359e25084a91009 0xa4a1b0c3610525 0x76c4204d6982d6) (w 0x35ae08489aa9083 0x27b26b6c5431009 0x74c4f6ca85091e 0x43c559831e9adf)))) (q (q (w 0x35be2868d6e9ae3 0x2a123e2c7410f89 0x17bc67d49b39366 0x145c28e801a99f7) (w 0x17ac59a84be9ae7 0x18ec2308634966b 0x35de01384c29aeb 0x552564cac902a9)) (w 0x1d1c5b243ad875a 0x359628e8d648e8f 0x5546bcc0750ffd 0x6bdc1bf03ce))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1026920227352682521),(2,208912914194509),(3,10330559504839539302405),(4,207993875794555023565875363844),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(23,7674638256168252850309),(27,66800826099900788803485832),(36,124824173590529663033212935),(49,10330320810210796642311),(53,77077913394052657503928489),(66,69823878703367138647023751),(76,277323052425788736680382013444),(84,9408911456361258516642),(85,454914145604149308),(94,8523179470862012244102),(102,9445881505702342918306),(120,14942159953224739758086),(126,810733705034899477),(128,163423802254450952530827460612),(129,572010483016966175),(147,549711874266461908909560070291),(157,1116980128896811128),(176,703177750965524787600768081940),(177,257520848017045989606123896840),(186,119989023840511190087385094),(190,519972560421519405021911862392804667146284),(193,13577312602189103489072),(195,4169419070954866417681),(204,2287666498711490576404),(208,99135754568056224505602065),(209,86441664369572614550757395),(210,72845418376549429549342860),(212,67405731727066671241920652),(214,1711543786435616800),(217,631418941572030865646854316182),(231,436900846605934617),(245,15089819494550180372486),(246,10330361346455935025169),(247,548888),(252,10920940921525658525704),(259,10773132750418941878276),(260,10773348923201055662084),(261,10773348927599370608644),(268,1445673074249859080),(269,8707908163811694452869),(270,98967322140813),(271,1026915284316102793),(272,229253879308365),(276,2150190453584585897409895756611588),(280,10847144912193109417990),(289,819750800968704134),(290,1035923583082487942),(291,1035927981531652230),(296,1860056472475123774),(304,1842030525804879918),(319,1806001728584532012),(323,50176177573767325092659228),(325,77077802650513628523192454),(326,77077913403056559163367583),(328,9408924972110761615519),(329,102266259734690),(340,544992733677715488),(345,1148518521434792086),(346,36890539414285154468593473806165786772),(348,8744747577974843482260),(362,8560329690579020873862),(364,9445881515601102094542),(372,152464114477142015958780081212700852887598),(386,25502195757),(391,227799103071321209012989624332),(397,4685968442362444513312),(403,7951437456570546440298380358909958),(422,1116994424628510761),(426,1603411766451937316),(428,1116993323036246046),(430,103915929829531),(432,77075957759925228714320029),(448,89464347790445215033270289),(449,4464580457792821968916),(461,860288145685758111),(470,257515709381282286892631638024),(478,80273342496835),(481,954875284611965060),(482,896305396087570564),(485,1603338648727167049),(488,99135754586070623149162501),(490,2157838287861475596282392047636698875659506828739548020767),(491,9408956497308086419646),(492,11953940561512800755716),(493,11953940565911115702276),(499,1026937276964864197),(500,1035932930072174726),(505,5030428807029197617490431284813844),(506,1468229558850871302),(507,1148545463832142025),(513,1035941177416278150),(526,8707894637619850805385),(527,77077913403062606678589585),(529,1445708812404367385),(532,15053020595190753755202),(534,923326993851793540),(535,55617340021334324487290910),(536,932334193106534532),(538,25502244917),(539,986377388634980484),(540,67704494910301063121977368),(541,9408663735841026416790),(552,9445818464106941358256),(555,1711423389912637500),(561,1589788262325731336),(562,12101532538946816909380),(570,8560068465856640852101),(582,1878058775752704085),(598,77380144848956865694474416),(603,77076400513297743734030366),(613,262470492037476332793393266734),(635,176477790969924),(636,31434358922440823179313160),(644,12986944723789992796192),(704,1121527164670107745),(715,3394583752918440575008),(751,1819524075560099884),(754,544749234551770163685759361172),(755,824258248752439446),(763,13429734148748914294828),(768,9408924972660719100111),(770,14093884491596093440062),(772,18777597050402363529304283675741339692),(773,111225861386506744799559727),(775,1445738495661514760),(776,208913987936333),(777,13503584176538181550126),(780,1085495069048692902),(786,1080995317645164718),(800,279245718563225617),(802,544992733677617184),(803,49187358565167906820731697376048496644),(821,1819523526744129590),(824,25502253115),(825,62870636653085369849487502),(833,99135754586077220420763656),(841,544992733677715504),(846,1121523314164293758),(848,140203706007711),(852,1751936540138848260),(853,30527332484806378459922440),(854,1769950938648330244),(855,983009019136208714960300400665),(856,3449113),(857,1751958533056086060),(858,1823994134176776196),(859,3318039),(860,1842008532686258180),(861,229254349103172),(862,382843355748802580),(863,2213847997219260776468),(864,72845455256526777146785932),(865,11843318661460032880688),(866,1769972931565568044),(867,178283314408939000453610389508),(868,3318025),(869,1603340298196131908),(870,3186959),(871,3547409),(872,139650191573113),(873,3837377681476049805353),(874,154487558414404),(876,1153061708514443471),(877,19949268407121976427069444),(878,262470492037476332793191841836),(881,2629913),(883,3514649),(884,3547417),(885,27808430103891370167156744),(886,209460992016416),(887,3547421),(888,3383583),(889,3547423),(891,3252517),(893,3350821),(894,13577312604388730724423),(895,14647174191377277050886),(896,3285287),(899,169335864131637),(900,3481897),(902,3547433),(903,14352044320389790793794),(904,14499618272979467206722),(905,1783483730447679532),(906,14794766178158820032578),(907,1819512527466643500),(908,1842030525603495980),(910,152458630924802334858062705820768063848457),(911,152464114477134587713712420648475194359824),(912,229252201357332),(913,207261498900500),(916,209460522156052),(917,3383607),(919,14942340130748496445506),(921,120897230824728158263427102),(922,1040424433326628999),(928,3547457),(929,175925820129311),(930,1148550411634589886),(931,9445881505701604638879),(932,3252549),(933,3318085),(934,207994783005536658841307095046),(938,3023177),(939,3481929),(940,99135643779503741924089881),(941,1801509128234647606),(942,3187055),(943,14610298737421724516418),(944,1148550411701772486),(945,3318097),(946,3318111),(947,10330559509787811454981),(950,80273342496875),(951,756685010740740136),(952,6510067741),(954,229254349103124),(955,59379802611780),(957,12950091770787864870978),(959,1026900988382969956),(960,900800198816596040),(961,59377789141024),(963,954843394345042004),(964,1143994578694602878),(965,1657386792460812329),(970,3514721),(971,1080944183911415920),(973,3416421),(974,3449189),(975,3481957),(978,122408425186410819356295234),(983,2990417),(985,819735405523927094),(986,1035953266741813289),(988,1035908187637710950),(992,3481969),(993,3121529),(994,3023169),(995,684627416702812184),(996,1008886589873487968),(997,810728206269186100),(998,3088665),(1000,846777897163235461),(1001,1144034165945630846),(1005,657604719426961424),(1006,1387164214124421140),(1007,89464237222577360865640473),(1008,871608923411475771952847912968),(1013,1589840494832894014),(1014,1026930674324283433),(1016,1319590975911280644),(1020,186923486978068),(1021,1878056573977665577),(1025,8456708163),(1026,1117012568181407864),(1030,56494056013012216499012573018158317572),(1032,262474118076966323544475885574),(1033,131951059410985),(1038,9408924972110761935038),(1043,186922681524277),(1044,1878060425221546020),(1051,1044962120432017543),(1056,1585320401322975249),(1057,59377654865956),(1061,62129185398825),(1067,10920940892388331790341),(1075,122604002762782),(1076,711649014467035166),(1083,1387137825308483604),(1087,8301958157414907936913),(1089,436895897126084628),(1091,15053034108739421585474),(1092,77380144857964065217847501),(1093,277318820447446740839849852944),(1094,1148541615004549255),(1096,1040457421494345897),(1098,229254953082957),(1100,175925014814737),(1102,544992733543440420),(1104,339227006414595908330892869664),(1106,13577880060690827116624),(1108,1044961020786016365),(1109,99135643833552435346219033),(1111,62128581353504),(1113,9150490359409638965264),(1118,9371972920119111884869),(1125,89464532510089730620424200),(1131,8855464075059792781364),(1138,59847953106111429574983815),(1142,1491011),(1143,9372026978707803414633),(1150,1441205211233689625),(1155,8855464076159304409142),(1157,9371972920119112179817),(1159,8412616104406569263134),(1161,1080989268317249641),(1163,8412616117600708796470),(1164,9150634525732254580777),(1165,99135754491495030840434713),(1166,8855464092651978825812),(1167,1080990362527146085),(1169,12080873533),(1171,1116972980930379896),(1173,8412616116501197168692),(1179,1148550411634647238),(1187,14610298739071461736514),(1194,13134536690777708732457),(1200,169328750534692),(1205,1783483730783207455),(1210,1035923583082487951),(1212,77077212287150924137488534),(1214,76773836985477766535348371),(1218,2892057),(1219,828761848849604741),(1220,6936804533563372576901),(1221,6383316631413488566420),(1222,59379802611732),(1223,1387155418501259289),(1224,3416445),(1225,34155881083315909804130336),(1226,194071386431580),(1227,486442092378890272),(1228,2213825479221123923988),(1229,544759509646406076895413289100),(1230,9150274186628532469809),(1231,3383679),(1232,169328347684889),(1233,1148518522441425049),(1234,311992929939422357805041467422),(1235,38387453493361538668937248),(1236,209460992057380),(1237,716158662482231443),(1238,9408668240539762811030),(1239,1148519072331456662),(1240,3416405),(1241,1589826199973699657),(1242,1044962120432017577),(1243,1035937876733272169),(1244,127558852616358),(1245,5608269605155738288152),(1246,2892097),(1247,1445708813008764960),(1248,279256165802868768),(1249,67102393472023290916814995),(1250,3449173),(1251,140204444623079),(1252,270245117921886240),(1253,8412724170455587283040),(1254,67101249760377172994998414),(1255,9408924976506190790818),(1256,101167352062087),(1257,1080989268317151304),(1258,5172487397643522999219932435292308),(1259,1873550777474744352),(1260,175934678630432),(1261,833250047327371304),(1262,105015844151461),(1263,3416373),(1264,833250050884157480),(1265,959367336615452819),(1266,169880721203220),(1267,382843355278901268),(1268,10268639304),(1269,2924885),(1270,34155881083315910609543200),(1271,8781695141206178586793),(1272,1148522920622260386),(1273,29319845709414273399390228),(1274,3514709),(1275,3449209),(1276,21542936680),(1277,77077913371508819166044296),(1278,1040432681274646678),(1279,84122774044702),(1280,101166009729078),(1281,209460992057364),(1282,50581561843732),(1283,53329870954521),(1284,846777897162416149),(1285,6174449700),(1286,176475643224084),(1287,15348200033265623105584),(1288,50581696118816),(1289,1148548761762881695),(1290,954842291477291049),(1291,31434285135464528206888968),(1292,86871619936289),(1293,13540387581146570522690),(1294,3449161),(1295,257520848017045989606124191776),(1296,1004419273592569886),(1297,257520848090832965900962103304),(1298,900803498021822473),(1299,1148550411701772454),(1300,1004412676522704926),(1301,3449129),(1302,25503309884),(1303,27985150012),(1304,23690182716),(1305,436899746759016480),(1306,20737630312),(1307,27985281084),(1308,454914145604149301),(1309,1445708812874547232),(1310,194069977014340),(1311,62871706505693199774892168),(1312,1481739808916807753),(1313,1040440925530685464),(1314,89464348029142593159110694),(1315,10920981453922841731110),(1316,136899399024664),(1317,435579043897361968613270922093486078681105),(1318,231453372358724),(1319,3984951634066867298364),(1320,50583239688252),(1321,111225344837124888237309997),(1322,3579091739246321958944),(1323,169330495365145),(1324,187472437223449),(1325,53332018634777),(1326,140754602614943),(1327,20669964308),(1328,50583239565337),(1329,1080989267109191734),(1330,279256165802835988),(1331,12987016787981905764384),(1332,633898146676441616215547707565),(1333,436900847075950624),(1334,9445818464106941382829),(1335,22884876348),(1336,175925417607200),(1337,140200082071711),(1338,59377185062944),(1339,104465954168995),(1340,25502294061),(1341,208914793013293),(1342,3514697),(1343,5704687645),(1344,1261090910939324424),(1345,8412616116498780954676),(1346,1531279404817883209),(1347,99136086609449551411879944),(1348,810733700538114069),(1349,1531279405153427529),(1350,46733270949908),(1351,4169419070954866450457),(1352,59380138156052),(1353,50583239622676),(1354,1787965337157812228),(1355,6174449684),(1356,1148538865956675741),(1357,8412616117598292582454),(1358,208913383923781),(1359,25503309916),(1360,67102393593621030745907350),(1361,99136086609449551411879961),(1362,1387155418031357977),(1363,1337586683192983560),(1364,3547445),(1365,257520848017014461657402974216),(1366,6641584521856076283929),(1367,3579091739247865233428),(1368,175926021627936),(1369,851279847053607069),(1370,486439341317816352),(1371,279807698175895011507852148768),(1372,34156139369260889183354897),(1373,27985281116),(1374,1531279404348022804),(1375,29319587432472643843104788),(1376,2531609),(1377,2924841),(1378,7379454324941129851014),(1379,279803768023161506162335227924),(1380,2287612455515962130440),(1381,29319845686869884097691656),(1382,13577312602189506150448),(1383,1121500773102297238),(1384,186930197864468),(1385,2793753),(1386,154487558414356),(1387,8783075671440416604968886089228296),(1388,1585320401457291296),(1389,50581561802784),(1390,3394583733124747935764),(1391,193520556818461),(1392,1531274456545304595),(1393,186926976696405),(1394,1261083214357930006),(1395,175930383753248),(1396,1445673074249875464),(1397,4169401060404647919648),(1398,136903425556564),(1399,25502253109),(1400,1148548761762848927),(1401,10330415389651463372805),(1402,89464237222577360865640456),(1403,6247229765882061438275931940732934),(1404,186923486978115),(1405,1441184868859117585),(1406,1148519072331456665),(1407,175925081907225),(1408,508962288934756377),(1409,10330424396850718212115),(1410,486444291267928137),(1411,508962289404780617),(1412,208914793406524),(1413,1896074823731028036),(1414,1715930838636208196),(1415,486445941139210300),(1416,113260906135695),(1417,279796513545776008663348224020),(1418,89464347903039054343880729),(1419,89464679944432381115809817),(1420,6715317487940734992405),(1421,62870636662092569238446216),(1422,227806659411078104409348145160),(1423,139650795937950),(1424,66497856833787026402869393),(1425,32644834507276463766994980),(1426,1116993323036344440),(1427,10330505466592283009044),(1428,1387164214124249093),(1429,940932356833184385908892803076),(1430,46733270949913),(1431,109413756493959),(1432,1035937873579024425),(1433,5172564150530015688661328234463367),(1434,4169432590551117111364),(1435,130857386434599),(1436,140754602934383),(1437,881445952805698026144964837385),(1438,99135754491495030840434705),(1439,1080989263015518249),(1440,828762946817564807),(1441,1040432681274491015),(1442,67102393539577835217404049),(1443,62870636594538024132477063),(1444,101167352111254),(1445,508962287256936480),(1446,229255758520380),(1447,9408668240540165488790),(1448,72846082459336082153635976),(1449,127008492822678),(1450,6494006103054195196039),(1451,17613609726801645310645872814238875652),(1452,9408956497308086157471),(1453,100066027610166),(1454,126454307012669),(1455,109961632350269),(1456,140754602934335),(1457,1080973869852729385),(1458,77380661294708645384437919),(1459,14899396679),(1460,1148550411634647206),(1461,1148550411634270377),(1462,9408924972111030050985),(1463,12987016787981905764377),(1464,54407786769205916978675764),(1465,14898749463),(1466,102762421323924269040902169),(1467,27808430103891370167140360),(1468,14647012062339038109700),(1469,123314603042287727034376258),(1470,12986944727639021322271),(1471,29319919473846178935898120),(1472,1441214007192395808),(1473,1657386792460812336),(1474,12987016787981436035104),(1475,87421510385811),(1476,99516473909395),(1477,1819512527466668073),(1478,229254684647492),(1479,72845455265533976401526924),(1480,8276094662233603991440655548694560),(1481,229255422943317),(1482,36573843294899027950485529),(1483,1071984270166646959),(1484,1117018059497611305),(1485,1531277205727518788),(1486,1607840598483181641),(1487,12986944727088862855199),(1488,10330559504839942021139),(1489,9408956492908831801464),(1490,4422030815271789737242769252040844),(1491,77077913344508114605703313),(1492,126454307217436),(1493,855784546394038422),(1494,62870636662092569238446220),(1495,77380661380303426583543967),(1496,139648446701596),(1497,3984965149814021455932),(1498,1117015316825890936),(1499,1026940575633997924),(1500,136354877923448),(1501,544992733543399456),(1502,70124486763719268796407943),(1503,53198639737299335484866695),(1504,62871559003799854209179781),(1505,1837524728295251974),(1506,1585381974309847072),(1507,1076487319434092694),(1508,871608923411475773052359835680),(1509,107598382910851807147368453),(1510,111225344855152483168288847),(1511,10330505466592283009046),(1512,9371770231199187894398),(1513,1603406819253616707),(1514,1585320400853270560),(1515,1878063174000615460),(1516,1153061707239055519),(1517,229255758520412),(1518,122059079737503),(1519,100616455241791),(1520,18858582120),(1521,2271892347914856037619194541916176),(1522,2271892346101135253292025345753104),(1523,1153061708514517214),(1524,186923084324932),(1525,130857454854345),(1526,27985092685),(1527,25502244956),(1528,140203907670217),(1529,1531276106215890964),(1530,1004402780917907486),(1531,2990405),(1532,277331515718200808123054522372),(1533,25502122043),(1534,13577312604388730732585),(1535,1603340298196131876),(1536,208913987674157),(1537,13503584176538181550119),(1538,1441184869127495697),(1539,17047142521),(1540,12147581012),(1541,107598235323384022354599972),(1542,99516406202398),(1543,3088713),(1544,9408884439712303276198),(1545,9408924972108949561510),(1546,104465886920863),(1547,1441178272192004127),(1548,454914145604182084),(1549,1148544913472209071),(1550,12986944721041146249247),(1551,4464580495730469937225),(1552,9408924972109151002793),(1553,881501563393400291938766487556),(1554,1589837195694014549),(1555,1396146123605008409),(1556,12544240884268098854917),(1557,1148554810150944999),(1558,3088737),(1559,12986944728737324933137),(1560,557139212270719285252192338054),(1561,1697910392141512736),(1562,8855464068462723014696),(1563,111225344855152483302244369),(1564,50780529785106249844572200),(1565,140202833658006),(1566,62870636653085369849487496),(1567,8855193826645483528232),(1568,55616491367525793297211525),(1569,1153061705091580087),(1570,136900472635432),(1571,1121527164602982497),(1572,10810269458237556883522),(1573,148380726297219542958095070402592029057028),(1574,12544240884268099248148),(1575,127005875314841),(1576,12986944727638283100185),(1577,1261061223655587860),(1578,1441182120549810207),(1579,9445881516150320652447),(1580,77380144799411770892746909),(1581,13577312602188096593959),(1582,8449455562006065258644),(1583,13909313446075121041416),(1584,9445881516150522241214),(1585,631422264494694302494345109649),(1586,66525352976425),(1587,991299),(1588,15436030019),(1589,2924853),(1590,77380144848956864352092305),(1591,1013429776952729733),(1592,28991782972),(1593,1878056576125411401),(1594,1441185968370745361),(1595,1153061707239088283),(1596,1441205210763886623),(1597,238049972101145),(1598,127558852354183),(1599,127008492478599),(1600,25502122029),(1601,10330505461644010897425),(1602,10773389486384832880644),(1603,127007083274406),(1604,1441185969645789209),(1605,1441221703773708313),(1606,99516138332307),(1607,1261023840260243476),(1608,1441221703773904944),(1609,1148541614803345562),(1610,13577312605488242302993),(1611,2695489),(1612,13577312605488242360361),(1613,208914457788469),(1614,72845344589573134576918664),(1615,734156016010969188),(1616,9445746397716004733009),(1617,70126220762173494038659208),(1618,11806740457175453663264),(1619,27918278760),(1620,69822882502617717389164677),(1621,209461126332464),(1622,981897982156111924),(1623,86871083065377),(1624,17614238560735380151456110419145769004),(1625,206716307120201),(1626,981897982155882520),(1627,1080990362527146057),(1628,1261024939771871240),(1629,1040457421293019305),(1630,131957436235919),(1631,1585320401457225760),(1632,1062977070777532485),(1633,14295171096),(1634,136903425425432),(1635,9150292209824074612856),(1636,13134550210373489336356),(1637,130857387729097),(1638,262463237744553761983627837444),(1639,136897251409944),(1640,16710795288),(1641,3136225748696426610713),(1642,1071983720276615337),(1643,136353737015396),(1644,111225344864159682557190192),(1645,1008926177124515936),(1646,2150158272886700121074969509773318),(1647,17047535737),(1648,824258249356419222),(1649,14905446627756328017964),(1650,1585320401457291295),(1651,1085493417432424617),(1652,130857387474983),(1653,981897982156013608),(1654,89464348029142593159110664),(1655,130857454854279),(1656,544992733677658144),(1657,9408699767386824523935),(1658,101167352037529),(1659,59243416400319521383055493),(1660,1819512527668027438),(1661,279807396018195551250484248622),(1662,1441205211233591313),(1663,8264952076524132671509),(1664,702640708921819161),(1665,1148544913472086175),(1666,1441214007326769193),(1667,1153061707239112815),(1668,1878056576460955721),(1669,10773132750418941878293),(1670,175929444253741),(1671,12987016787982040080457),(1672,208914457518133),(1673,63140479985285328391709244904983019524),(1674,1441221702968401945),(1675,1441205211233648665),(1676,544992733677707296),(1677,13134590744420476813348),(1678,208914457780309),(1679,53199193144132843315757192),(1680,89464347903039054343864345),(1681,1652879341253935148),(1682,1035941177416278183),(1683,11806154924345126027285),(1684,1153061708313141407),(1685,1878047777884643353),(1686,2213825479221123907592),(1687,15532644956004581810249),(1688,1035941177416278159),(1689,1531279404750774345),(1690,1643872141999194156),(1691,262463237744567271133242507268),(1692,122113314174699270501113888),(1693,1085469776657326242),(1694,596747854320938922644857962632),(1695,2292174755704676234238832587186220),(1696,208914457813083),(1697,14315123785353289572356),(1698,855784546662424726),(1699,981897982155915292),(1700,15089819494548301324294),(1701,6678405983748827086872),(1702,1148550411634614494),(1703,9371648620262064889941),(1704,77380144799411771899764896),(1705,4503148070659668846165739286274198),(1706,99135754550044025355288644),(1707,13134897024933561196648),(1708,10939727924),(1709,9150409306713055330424),(1710,9150287705672744869909),(1711,126455917830196),(1712,5172482445883365803653988177166472),(1713,810733700538146836),(1714,9150598491985956544632),(1715,9150598490336890331256),(1716,6420241645857810899091),(1717,815238954265788563),(1718,74961702855362755492569208),(1719,4169419077552741883933),(1720,55617266207344130883035289),(1721,1013431426018943123),(1722,13577312604388730724400),(1723,1531270603892400133),(1724,6641476425017444212745),(1725,5679631816447748581184259464830998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22a2305c2e50c15 0x35f657788a9878e 0x32f60dd8cbd0d31 0x173c10b83e10aed) (w 0x2ae60ed8ab88b9f 0xcb2597cb2f0789 0x16fc6514d7f93e2 0x144c28386dc9947)) (q (w 0x2cd61e68b349b03 0x157a69acd350bed 0x2a826c1c1d7092a 0x2a544b54aa1873e) (w 0x1d41798d2c9b0b 0xe8419a4d2d83aa 0x362669586e09b0f 0x1af210cc2190769))) (q (q (w 0x2c3458446bd879a 0x1af2586c5eb079a 0x7cc13646bd81f6 0xbcc1dc4d8b83e2) (w 0xe346664d8d83b6 0xb9431a4ccd870e 0x30de1798c369b1f 0x1812671c38719c5)) (q (w 0xd8c0c94605872e 0x364e1cd83349b23 0x279a6cac33f13f9 0x15626cbc1fd079a) (w 0x124459e4d999366 0x7b60eb81ec967b 0xa4a1dfc3bf19b9 0x16944bf40b98172)))) (q (q (q (w 0x1642c44cdd92ca 0x30d659f8c349b37 0x20c26cecb63117d 0x16c445b4d9f8b56) (w 0x15dc4b24da191ce 0x1f764ef87dc9b47 0x6c00880170f01 0x369e56083189b4b)) (q (w 0x36a64b1859912b9 0x36ae23d83030c9d 0xc6a58dc2fb1635 0x29c402460d8c1a) (w 0x36b60c6819302d2 0x21420b7c16f09fd 0xe7c6794daf839a 0x33ce1cd81ba873f))) (q (q (w 0x33aa6d8c7390765 0x1940aa4db38a96 0x2b1e0ec8ac69b6b 0x2a1a6c3c23f1b0d) (w 0xb9467c4db780d2 0xe4c37f896a9b73 0x181c30446ff871e 0x36ee4df83ba8c13)) (q (w 0x5da6dec1f70621 0x1a412b44fd89fa 0x370603e89269b7f 0x27f26e1c54709a5) (w 0xcf45de4dc5866e 0x1e2e2d8878a977b 0xd82080c1ef0201 0xcdc4ea43619566))))) (q (q (q (q (w 0x33ee2f08cfa93ab 0xad22f1c5e30c11 0x41409342b583ba 0x75403a8156824f) (w 0x35b629d8d6c8c13 0x2d161cd8b451aa5 0x6da691cd230c25 0x76440c4dc782d2)) (q (w 0x7545644dc983a6 0x28ec6c64ac980e6 0x372e0ed84951b1b 0x1ce2523cac3148d) (w 0x7842b24ac398e6 0x373e25085649b9b 0x3d641980f510a9 0x25ba6e8cdcb1029))) (q (q (w 0xb9438c4dd38cd2 0x1fb445f4dd585d6 0x21842d588709baf 0x367e6cf88209bb3) (w 0x1fb46eb85a91189 0x2d8c61f8d9c9baf 0x23242d88972987f 0x272e4e589509b3b)) (q (w 0x376e44f85931145 0x37762d485931265 0x3774498859d12b9 0x377600d88689263) (w 0x377e0f98a271169 0x35fa48fc91f1b51 0xd9457b4d7f8472 0x1664499427984f2)))) (q (q (q (w 0x1e43554af79272 0x36a617086dc8d57 0x2dfa4c2c98502a1 0x55a5bfc079091e) (w 0x1e42da8be197c2 0x378e1b28b8a9bc3 0xee26f2c1f30661 0x36e41dc4de79716)) (q (w 0x37a62ef8db9876a 0x5a40d58c6f01a1 0x37ae05b81ba8357 0x544373873f1a2d) (w 0x9fe13f87329bdb 0x2992165c2cb0525 0x194c4794733872e 0x177e17585de9bdf))) (q (q (w 0x6aa4dac3c51369 0x1c5a0d5c09b03c2 0xeea1b3c36706e6 0x15ca1b9c3b50bbe) (w 0x9dc67c45df804e 0x345a1b9cde906e6 0x27c419a4de985c6 0x37ce08587ca9be3)) (q (w 0xdb418c82970775 0x37d60ec82a88633 0x5546fbc0670d69 0xc9e35683269bf3) (w 0x30ce659848f1865 0x320a693cd2704b1 0xe2c5c54dfb83aa 0x349a6fec3bb076a)))))) (q (q (q (q (q (w 0x2dba693c7410e1a 0x36ea6ffccb3185a 0x27f26ddc48f05de 0x342700c33d0252) (w 0x7f42b84e038162 0x205403a893a9c0b 0x369e6d381569c0f 0x2092704c53917cd)) (q (w 0x32dc57b4e0b8cc6 0x32de02b81ba95ef 0x3836243847d0851 0x1cba707c72f1715) (w 0xb841dc4e1188fa 0x384a70ac38d1c27 0xbec1494e13872a 0xbbc2d88bba85f7))) (q (q (w 0x386633289509c2f 0xeec1da82eb19c5 0x387603e815a9c37 0x2bca608c23f1821) (w 0x1e2c4b94e1f80da 0x388632f893c8f17 0xf6a25bc4b711b1 0x388e20c8413004e)) (q (w 0x2172712cc2d0cdd 0x8142ef4e2783a6 0x33e45dd45df95e6 0x9401385749c53) (w 0x2f163ca8bc48aeb 0x23c2715c5af1279 0x2602716c8ff0b5e 0x167449e4e2b9c56)))) (q (q (q (w 0x96c19a4e2f92e2 0x38c609f833484b7 0xf42719c6651079 0xbc41c043d180de) (w 0xe061208e3085e3 0x38c644f85a91125 0x260a71ac65f12b5 0x76c3fa4e378cca)) (q (w 0x199c48047f583a6 0x158427d85209c73 0x3640c98189089e 0x25cc61089348ac3) (w 0x232447d897b12d2 0x198432f85ab0b46 0x22444af4e3b8cc6 0x36742d785a3126a))) (q (q (w 0x30244714d9d92e6 0x17845f78aef0a16 0x2bbc32c88e29c7b 0x16d449a4e3f8bc2) (w 0x18545b68ccb1192 0x16a471d4d9d9b3a 0x38f26cecd9d12be 0x25a23e1c66f0f86)) (q (w 0x38ee4bd853d1a9a 0x355e6ab833704d9 0x16fc6ab8aef11c5 0x15926abc2390bc2) (w 0x2bbc1034e3d83ce 0x257c3658571005a 0x2e0c46482df1aae 0x1f0471d89730f16))))) (q (q (q (q (w 0x1f3c3ea879b1322 0x17843e189530cde 0x36744b488fb04f6 0x25ec47d86f90cd6) (w 0x38ec3c5427b92d2 0x19ae33787d50f82 0x19bc3e7899115dd 0xcdc13546cb8bc2)) (q (w 0x232416f82390426 0x1844b9878b1706 0x1ba43e081551c76 0x25a433787d90faa) (w 0xcdc6b0831e8f87 0x24d26abc2390426 0x1e400086151996 0x1846ab88c90f16))) (q (q (w 0x1f040a8815501ce 0x19bc3ec87d50dd2 0x1b2c47187c312a6 0x21d441a876d038a) (w 0x50c09b813d028a 0x25a46ce88a70232 0x3022365c8fb12f6 0x1f3c4c88bef0a16)) (q (w 0x232433589530cde 0x257a335c9691b8a 0x1e6c4c88e3f1c0a 0x1e2e2f0866f0f9e) (w 0x23ec46482390669 0x20d40e28cf08f87 0xe1446489fd13c2 0x23ec3e183a510ea)))) (q (q (q (w 0x134c347858a8f87 0x238c3c587c28b17 0x23ec6ce86cb0cd6 0x69a335c96912f6) (w 0x1b7c08f80410de2 0x2b1c0ab82310a66 0xfe449a80791626 0x25cc26982ef07d6)) (q (w 0x9f421286150d1e 0x1c0413d8765084e 0xe146ca88c90eb6 0xcd41598875038a) (w 0x25a41988341106a 0x19ac4bb88fb12f6 0x194c4a280fb1856 0x25a41988341106a))) (q (q (w 0x19ac4bb88fb12f6 0x2a9432989448083 0x69e464895f03fa 0x69c41a83410661) (w 0x7f45ff87a31552 0x232402085bb12be 0x25a433589771b2a 0x291c5ff41a791f6)) (q (w 0x17044af897303fa 0x9ee11188c90b76 0x134c3478675065d 0x1a7413d83419856) (w 0x25ec47d8d95034e 0x69e335897712d2 0x254a13dc0fb1521 0x3ec26f898d0a16))))))) (q (q (q (q (q (q (w 0x20d42f08653128a 0x23ec0d38425826e 0x238a0d3c66b12ee 0x25dc0d384278caa) (w 0x1a741a041a78cd6 0x195447184250082 0x19ac4bb81a70b1e 0x1064b4897b11f6)) (q (w 0x25120d3c2ef0c69 0x1021a0c65314b6 0xd0421344258cc2 0x10944bb84df12a6) (w 0x1f3c4c88434884b 0x14ce3308976884f 0x14ca212c4251069 0x106020842509ce))) (q (q (w 0x139c212c65f12ed 0x19ae32f80408a67 0x109234ec6170b09 0x1092365c04109be) (w 0xd0447144258caa 0x3ec0a8434192ee 0x109433583408de3 0x14cc41a86cb12a6)) (q (w 0x8945ab40418082 0xd062f48aee844b 0xcd2212c5b319b1 0x11242fb4533826e) (w 0x1b2e0ed855c8cd7 0x1c062f585a70c69 0x1d6e2c484cf0661 0xde453d82031351)))) (q (q (q (w 0x18de3e286368ecb 0x10623c5ce391305 0x1ba453e815516e6 0x1ae23d1c7d90fae) (w 0x1f0e214811b023e 0x1fda3e2c65f1299 0xcd23fbc1d5038a 0xafc12c487580ba)) (q (w 0xafe0fe807915ea 0x192a47dc3cd0add 0x14fc2b2495f88e2 0x118e03c8462931b) (w 0x1a54236863f0969 0x9c262446d8d32 0x1e6437480f902ae 0x2a62013c78f1362))) (q (q (w 0xff42c245198a32 0x8c0a849a98c3e 0xdd450b402382aa 0x1c4a4f0c1d905ce) (w 0x36250bc1ad17f6 0xcba523c4b10602 0xe6c0a1833504be 0x29ee5c1897284bf)) (q (w 0x2da22ddc5bb0b09 0x36f202ec93700ba 0xb945f24a9986f2 0x196c3c342e385c6) (w 0x1a943274aa58a16 0x1eca035c5c500d6 0x212c4a04ac78cc6 0x2d5e1b881029627))))) (q (q (q (q (w 0x2bea5b9c3710765 0x2344da4b8383aa 0xcf411c8271177a 0x7cc2c44bbd9c02) (w 0x151c6564bff87f2 0x7cc2c64c098a9a 0x30ae33387b28b1b 0x22c2635cc6b1991)) (q (w 0x33c640f8ccb89ce 0x14ce1c28533158d 0x18cc20988a9113d 0x226c0f8848f1a12) (w 0x1f542708a7d0f82 0xfac33787cf0fae 0x197c6ef88ad0b12 0x7cc2c38603112e))) (q (q (w 0x197c6ef88ad0b5e 0x54007878109b6 0x2212454c8a30032 0x111c6aa4d578cb6) (w 0x22b46008d3e9aab 0x22042df85c50efe 0x5400780191716 0x3006453888f0e5e)) (q (w 0x18c62f586311c45 0x1e1a6b0c1cb0551 0x5400c800f09b6 0x3c0f985329b2b) (w 0x2b1a299c019002a 0x540f987890566 0x3c4ff885f0032 0x14d63bd85349b3b)))) (q (q (q (w 0x22123bdc65f1b39 0x138444d4d9d8cb2 0x1f5c3ca8ce51b7b 0xaa2700c58f0cde) (w 0x146004e0586ee 0x14ac5fd83b90abe 0x36f428581cb0a4e 0x1f5c3a089910f2a)) (q (w 0x380433787d90f9e 0x228c6ca85330ef6 0x14ce27288a90b1e 0xe3c532477b8cc2) (w 0x5d607781749153 0x300640f877b19e1 0x100a678c40309a5 0x14ac2ac4d9588d6))) (q (q (w 0x380602386da9b7b 0x180c34486991169 0x227a344c3850a46 0x142c2f587870cae) (w 0x30cc24786890c66 0x1f543e08dff03b2 0x249c2d78c010cde 0x1a2600a8019001e)) (q (w 0x143c33d8bcd0db9 0xaa4453888f1a32 0x1f543e084f503b2 0x1d0468b82e505d6) (w 0x37fc600866f0fb2 0x76424785af1866 0x19544424bcd9802 0x1e643a088fd1c47)))))) (q (q (q (q (q (w 0x38ee5e688b11802 0x142c71fc6530f0d 0x2f344588e3b14ce 0x76400a800f0032) (w 0x296c7114bcd9802 0x1a246008653112e 0x142c6cc4689979a 0x3ec6cb4bcd891e)) (q (w 0x38ee2f7867c9b2f 0x19bc44b8b930f9d 0x249c2d188850cb6 0x17ac00a8019001e) (w 0x20a41868b089727 0x2e4c33787cf1322 0x3c49385a30bd6 0x19f2186c0150032))) (q (q (w 0x195c3c348298a0a 0x54007801901f6 0x3004186889f1b3a 0x2e4e33087b8861b) (w 0x1f2c32b8a5b112d 0x5400c800f0cb2 0x329a44fcc01113e 0x444247dd8fba)) (q (w 0x30042b3876f0fba 0x249c186889f0b46 0x1f7600a8019001e 0x643d983371401) (w 0x23f2653c015001e 0x329c19a87cb070a 0x30dc363811d0f66 0x55c08c803f0aea)))) (q (q (q (w 0x1ba43cd87c102a2 0x1f643e787d50e82 0x223c0f981d90cde 0x227c2d185eb1802) (w 0x640078927061a 0x1f741248689002a 0xc222bac655061b 0xc261388d8b0126)) (q (w 0xdc410287290cfd 0x1dfc2ba87cb01ee 0x5400780190ca2 0x17ac3bf4205861a) (w 0x5400780190ca2 0xa0c1844575861a 0xc2614481f303e2 0x388a102c5750409))) (q (q (w 0xcfc184472986e2 0x1ca45a588810baa 0x224c18686510efe 0x3c00c86270d12) (w 0x2b9413747dd802a 0x1c4c16f86e916f2 0x29d41c683870fd2 0x7c43c1867f0eca)) (q (w 0x1f2c453888f03e6 0x22042ea8309068a 0x1dfc2ba82051696 0x1a24449830d0ca2) (w 0x7643ee87b30c4e 0x1ca400c8015001e 0x226a102cc01061a 0x1ee2184c20509be))))) (q (q (q (q (w 0x50c159430d8cca 0x1964584877e8aeb 0x249c33787cf1322 0x5400c800f0612) (w 0xbcc0ea83ba8bab 0x1ca633189268d13 0x5400c800f0612 0xc2456389268ecb)) (q (w 0x1f7600a800f0032 0x7cc26e85dd0b0d 0xbbc38086031726 0x189c3ee83370ede) (w 0x1f043bf82051136 0xc24493866f0faa 0x177600a800f0032 0x50c0a881c510d1))) (q (q (w 0x1d943d98a010232 0x7c42ee831f01ce 0x19bc3ec86e906c6 0x640078309124e) (w 0x7c62ea8659002a 0x228c4498c871101 0x7cc2cc85af0b62 0x640078309124e)) (q (w 0x30040f885d5802a 0x1f645548a5e83e3 0x30042eec0fb0cde 0x1f2c1848927112e) (w 0x6400785d503e2 0x135444d41f1802a 0x7c60f882050613 0x249a102c1431689)))) (q (q (q (w 0x50c56345d58cbe 0x1d960f883c51876 0x1d943eec65f0f11 0x13843e381c510d2) (w 0x1e223b2c4df124e 0x15442eac4e70baa 0x27fc0f883c509a6 0x7640e58cb510d2)) (q (w 0x10c421b876519b6 0x134a3b2c1f1085a 0x141c340488f8aa2 0x229e2f588fa913f) (w 0x3ec3e586590efe 0xe0c65987cf0f36 0x1e042d78c3b0232 0x1d9426f892709ba))) (q (q (w 0x13543c384e10f8e 0x13c24ffc1f1078a 0x2b962028a758cda 0x135c5a5cc330f01) (w 0x7c41e284d30a46 0x168c32b8bb6986f 0x10b421884370cde 0x13945a54ca783e2)) (q (w 0xf1409b84d30a46 0x19645db4b4b83e2 0x296c4ca87cb1b17 0x148c3c38ad90a16) (w 0x1d941e284d3186e 0x10b421889ff19b6 0x362a61bc1f1086e 0x1d94552855b132a)))))))) (q (q (q (q (q (q (q (w 0x7c421b842d0862 0x1cec4fb8ca69b17 0x336c52d88fd0f0e 0x10dc216843113fe) (w 0x18b433e4ca783e2 0x27dc3ca866f0abe 0x1ce439d873f1322 0x2e144ca877e8c5b)) (q (w 0x1d0c17286dd0cb2 0x135c3c3862d0772 0x22bc293852b1b4a 0x1f2c5528d8b1bfe) (w 0x30dc0a18869194e 0xef43b68b4b0f8e 0x10c44ff8cdb0eca 0x2b1c0f88437085a))) (q (q (w 0x18b432a88048c5b 0x7c421684370862 0x1f1c52d8786994f 0x1f2c6c5c4e709b2) (w 0x20144ff8cdb194e 0x10b421b84310c5a 0x3b46fb462d83e2 0x1ba46718c5302aa)) (q (w 0x299c0138799115e 0x138c26c87810f0e 0x336c3b283bd0eda 0x10dc216843113fe) (w 0x134c09887c70232 0x21a40f883c50aa2 0x2a94394862d071e 0x10b421889ff19b6)))) (q (q (q (w 0x2e42653c1f1086e 0x38ec1ec4b91973e 0x265451e80271322 0x1c643a48b910f1e) (w 0x21a41c4839312d6 0x2a944578c370286 0x1f1c31683bd0eda 0x329c3d98b4b15ca)) (q (w 0x10dc216843119b6 0x1e1c0f8876513fe 0x37e21ecc9270cb6 0xe4c37487171742) (w 0x1e6401388af0712 0x4643e38a6710d2 0x139c3c0878714e6 0x138c26c833b159e))) (q (q (w 0x1d941de876d07b2 0x1ecc552862d070a 0x10c44ff8cdb194e 0xf660f88437085a) (w 0x1f1c61b84cd0d29 0x362c49386a71696 0x10c44ff8cdb0eca 0x189c0f88437085a)) (q (w 0xf643e5862d070a 0x1ecc6c587288c5b 0x10c44ff8cdb0c5a 0x1f2c0f88437085a) (w 0x22ac3b743d987b2 0x16042dd85c70efe 0x181434587b90c06 0x1e343c8899f143a))))) (q (q (q (q (w 0x1e043c3848f0aba 0xf1429684e309b2 0x21a41cb876503e2 0x26d22ddc3d90f12) (w 0x336a186c30d0b8e 0x10c421b85bb09be 0xc322ddc1f1085a 0x3b4700430d83e2)) (q (w 0x16cc5518b1502aa 0xbbc3b3807916fe 0x1c3450e830d0ede 0x15743cc87910dd2) (w 0x336c3c08787091e 0x137c29184e309b2 0x16ec0ca814309a6 0xf1421b83bd0642))) (q (q (w 0x1d940f8842d0862 0x1e2461583d90f12 0xf643ee430d87b2 0x1752186c30d124e) (w 0x10b41868cb507b2 0xc360f884370862 0xf6607680f90d69 0x2af22ddc09f0311)) (q (w 0x1d340ab45d595a6 0x3ec35f460582aa 0x1afe25284208c5b 0x2bea394c0811c05) (w 0x7241dd474d83b6 0xb041cc476585da 0x121c287855e8733 0x1a761fe869c932b)))) (q (q (q (w 0x27fe4a686531305 0x33a533c371145d 0x2702237c0d908de 0x28ec3a649c186e2) (w 0xbbc5b94a3b8922 0x2b4e32b894c954b 0x55255dcabb0f9d 0x1e8a572c0670086)) (q (w 0x4f45e84afb80f2 0xb566cd82d49697 0x2a9e03c8aa715e9 0x227257ac4d71215) (w 0x7d432d88eb06e2 0x25344ff8ad315ea 0x3840718188913b 0x27fe27d817681c3))) (q (q (w 0x126257ac5b51a41 0x2dfe2af855b08be 0x64a093c1dd024d 0xf6a1aec18b06ba) (w 0x72463a4b91887e 0x1b745c58c1697a3 0x2e7c243847d0e5e 0x1e645fd81ad0abe)) (q (w 0x1b9c37489910e7e 0x17da615c50b0dc2 0x1d7c699867d1902 0x142c243848f08fa) (w 0x30de4c889b10f5a 0x6b463ac96b0771 0x30dc2af87990e82 0x142c4c88bfb1716)))))) (q (q (q (q (q (w 0x157c5cf8e0c986f 0x1ad435c8c370f1e 0x2e843b38bcf023e 0x142c0ec8c2b0d5e) (w 0x157c54e8a3c9857 0x237a54ec50b000a 0x32065428c378ca2 0x329e70987a50e2d)) (q (w 0x157265ac4d711b1 0x19a4469446388c6 0xb6e16d80be99b7 0x362e1bb83971421) (w 0x1f2a6cdcd490c11 0x37e60a28df7827a 0x32823aac75517f9 0x2f3461b4ca18a02))) (q (q (w 0x17a45ce88fa9c03 0x15ba706c5950c9e 0x1562711c5eb0b22 0x269271dc50b1462) (w 0x26c46994e418906 0x380670088da9c87 0x23824c2c9850abd 0x198c4694e458cc2)) (q (w 0x392632f88ea9c8f 0x392e26b86571255 0x2a5216dc47705b5 0x239a23bc06f00ce) (w 0x157a726c8d90b5e 0x13944114e259c4a 0x39460ec8e249c9f 0x237a729cb6f11b9)))) (q (q (q (w 0x2f6c3e74e558cae 0x2a4e07e8a929caf 0x23a272cc6af116d 0x194c4744e5b9c92) (w 0x130427280fc9cbb 0x14541bb817914de 0x5e42708a9294df 0x28ca549c3770a2a)) (q (w 0x2a4c46e848f03a6 0xddc28a8a6f11b2 0x2a4e5f88e4894df 0x218a724c65f11d1) (w 0x235472c425f84be 0x116a72cc823038e 0x16e434e4e5f814a 0x398603e8e028d3b))) (q (q (w 0x1562102c1df0409 0x31f2731c52908fa 0x18140d04c7d8b7e 0xf446a86e714fa) (w 0x14c2694e6580ea 0x4f4198405380ae 0x194c33188e89ccf 0x149c36e4e6991a6)) (q (w 0x37ce08a8df29cd7 0x39220b8c171170d 0x11d46c94b878ca6 0x320a724c2390b8a) (w 0x2f246254c8383ae 0x15bc2b9875907a2 0x1ba43cd87570f32 0x1b962ca86e10dca))))) (q (q (q (q (w 0x345c1dd83930995 0x39a2265c1d90e86 0x22dc61988e716d6 0x11f439784cb1716) (w 0x148c3eb87950aba 0x141446a843d196a 0x1f643a0874311c6 0x218c7258c090cde)) (q (w 0x14f446e81d90aa2 0x194c4748b8711d6 0x23a472284db1046 0xc0c45b4c098ca6) (w 0x14402b875901a6 0x5147234c4b87d6 0x1ffc6258e6989a6 0x392c26d88230342))) (q (q (w 0x312e604865311d2 0xd7c14982d10b0d 0x116c0c885fd0c86 0x1ac67e88b68323) (w 0x64405084590ffe 0x37d41dc836305be 0x18545f383d7070a 0x23ac26984c70806)) (q (w 0x37cc26b842b170e 0x392c33787d90e82 0x1404604865311d2 0x135446e81d9110a) (w 0x2a2035c4db1046 0x2fc0a382db0502 0x2406c80db03be 0x19c050830301a6)))) (q (q (q (w 0x5543ff88b700c2 0x5446418bcf0046 0x12ec46a806b0232 0x5e42158b8711d6) (w 0x32d433787d90dd2 0x302432988e91c96 0x135446e81d9110a 0x1e8a035c4db1046)) (q (w 0x1ac23d84ab1af2 0x19bc26a88dd03b2 0x392c26d8823196a 0x1ae604865311d2) (w 0x1a9c24788a50d21 0x13540c8c8e711ba 0x1f0403588e70bd6 0x23ac65a866f0faa))) (q (q (w 0x194c4748e4b170e 0x1ae32b88df1812 0x211c28884d511b9 0x239c2f5819088b3) (w 0xc0c02980d28323 0x18140308079116e 0x2840c884ab1896 0x1f040ec8e650ffe)) (q (w 0x1f5446e86e914fa 0x19bc26a87d90fae 0x5e465a806b007a 0x235432b88df08b2) (w 0x392c5c388eb0976 0x208c604865311d2 0x1004722405389b6 0x23a4734865311d2))))))) (q (q (q (q (q (q (w 0x34a035cc090ca6 0x2a44f882db08da 0x83c1ae81df028e 0x36c3e5809b0076) (w 0x18403383030012 0x8c0aa87ff116e 0x4641c18c83179e 0x7640bc888511aa)) (q (w 0x237433787d90dd2 0xcba011c82311b2 0x83c72389f104b6 0x36c3e5809b0076) (w 0x22dc03080670012 0x320c5e781550ffe 0x23ac25d88d50706 0x1ba40ec8179170e))) (q (q (w 0x135c46c866f0fb2 0x23a472584db1046 0x3072004c8850ca6 0x2a543af814788fa) (w 0x2354004811b023e 0x1f5c3ca81d911c6 0x208c26b88d90cde 0x194c4748e4b09b6)) (q (w 0x11c45788e468013 0x244318519195a 0x8c26983eb07a2 0x23ac25d84c9098e) (w 0x1f5c53e8053170e 0x208c26b88d90cde 0x194c4748e4b09b6 0x141428785011812)))) (q (q (q (w 0x2a2004c8dd00d6 0x2472a4023939e 0x64446f400989aa 0x13543ea87c10cae) (w 0x392c00488e71966 0x2e1c475865311d2 0x2660484d711b2 0x24423851111b9)) (q (w 0x26b4431400989aa 0x2de454a88d3023e 0x1ef2029c11911aa 0x17ac2d28633146e) (w 0x6462d28c9480d7 0xb2a12dc9b11579 0x29e2165c35b0556 0x1ca21e8c7cf1322))) (q (q (w 0x16d43374459894a 0xfac674825688db 0x16cc48d84170c56 0x180c674447180f2) (w 0x18161778c9904ae 0x15b43358bf71721 0x3612016c02d0546 0xb9c315c11b023e)) (q (w 0x1d0437483bb02aa 0x71423682a90fb2 0x47c54a46438b6a 0xe2435948a58236) (w 0xfec41b49cf8726 0x28de1bb884e87f7 0x1e5a53cc65f1161 0x317c2364797861a))))) (q (q (q (q (w 0x20da5c8c0790b6a 0x7c445648378802 0x2fde32f898097cf 0x2342604c65f1079) (w 0x2ba45c04c4b8cbe 0x317e0e68e0495d3 0x20e2641c2e104fd 0x20fa0d3c821034e)) (q (w 0x5145a14ce9838a 0x42408987969af3 0x289440982569b0b 0x202c0e4886e9be7) (w 0x39963d8866a9cab 0x1b7251aca350625 0x110c36e4e699a82 0xeec1da86850582))) (q (q (w 0x3872736c1ad17f6 0x170c6ef412d825a 0x355a70ec1f1115a 0x19844514d5791fa) (w 0x327a70ec6871c3a 0x39be0f885a90b3a 0x17141f58b911101 0x377c30a858d079a)) (q (w 0x22b434388a3193e 0x12cc71e458d83e2 0x22b607d8d9c9147 0x16326cec1e7174d) (w 0xc222c6c8930cc2 0xe142c688971aae 0x39bc33787d90e82 0x300470e88930d0e)))) (q (q (q (w 0x15742828cb08613 0x218a2c6ccbf0ab6 0x197c43e4897981a 0x1be41ec8abc981b) (w 0x18144704cb180ce 0x106464c83eb0af6 0x18161778b1500f2 0x180c238857b11c1)) (q (w 0x1c4c11383d888e3 0x1c3c2838bfb0982 0x321437a86f90dee 0x89e46a88e30546) (w 0x1bd43ae865f0c25 0x35243dd420b8416 0x8ac1918c0302a6 0x211c10288d31922))) (q (q (w 0xecc43181cd0a7e 0xa5414f86431702 0x89c31a82c50416 0x1d0446a88e3110a) (w 0x1f3c4c889b10dd2 0x348458a87d50f82 0x1a0c17787d90e1a 0x11fc20b83cf0792)) (q (w 0x124c3ff8aa311ba 0x19bc3eb8a7d0832 0x82e33080790b5e 0x18d431d840708e1) (w 0xa8e3148604844f 0xc8e3a88d490985 0x101c191866107e9 0x89c151863908fe)))))) (q (q (q (q (q (w 0x1f0458a820b008e 0x1f5438689b114fa 0x19bc3ec87cf0fae 0x208c2d788d505de) (w 0x7c60f88c9e808f 0x332a105cddf17cd 0x1dec66542278a66 0xc8e2d486828547)) (q (w 0x2d121e7c55312f1 0x168c586440783be 0x14ce0078e4888e3 0xb8a2d1c2ed1591) (w 0x76c51d427d84fa 0x9f613e82e885c7 0x18c2174cbef142d 0x1e432146058c5e))) (q (q (w 0x18be5f78e6c8c53 0x36406882cd017d 0x21cc2c98870859b 0x23c42ce88f88b27) (w 0xdc425e8a2e8c63 0xd741588192897b 0xf1449b421d843a 0x1f4c00d80170022)) (q (w 0x190e34f8e088c73 0x1a0e28b853b1b99 0x27c237cc3751809 0x16a45db475d8612) (w 0x127c2538da50c72 0x163c30a864314da 0xa0e141869f0d0e 0x9bc13a83e90d29)))) (q (q (q (w 0x2c00880350a72 0x193c24f84a70786 0xbfc2fd8ce70422 0x163c14189b71262) (w 0x39bc44942838d3e 0x11e624f847887d3 0x594253c0110f2d 0x196446c463982d2)) (q (w 0x16d432c88b68ef7 0x16a4697477b8ef6 0x1f4e27a86808f77 0x55c0aa81231a91) (w 0x142624385089127 0x19c35c8d491605 0x116a449c89300de 0xea4bcc0a70bfa))) (q (q (w 0x11341ae81930562 0xa5c2b8444d889e 0x4c09e8cf0852f 0x340098096936f) (w 0x26e62de89b8942f 0x2e3a22cc0a108b1 0x4ac0724a3b8966 0x7746e3416d82da)) (q (w 0x33b2564c54b14db 0x1d544554b038b5a 0x2c361c2832e8eab 0x13fe0b4851709fd) (w 0x16025a2c2390eb5 0xf7435f4b8f8c2a 0x1afe17684f887bb 0x1ae25dbc54b0d29))))) (q (q (q (q (w 0x2f7416a41fb83f6 0x4b216ac54909a6 0x14ac397412d83c6 0x27ce20489f28a93) (w 0x27d438887e71a39 0x15ec1fa8abd0e9e 0x1d64244847f0086 0x18ec58a863502a6)) (q (w 0x1b8438287530f7a 0x16b412d85eb05de 0x2f8a2bdc079079a 0x2c223a7c5070a26) (w 0x2c525f7c79f0fca 0x2f0a112cb8b044a 0x2a4c4704bc39a92 0x36842da859f11b2))) (q (q (w 0x39642174a938492 0x2a7468c82e9194e 0xb9c170850b15b2 0x1d0446a88e30772) (w 0x1f3c4c887d90dd2 0x2a4c33787d70f2a 0x7641248149069e 0x5241a78b0d11d2)) (q (w 0xda473442e98492 0xb9c170802d0d0a 0x1e458a87e104aa 0xfac46c8aa31722) (w 0x148c22f84d309ae 0x236c0048e510ab6 0x2354471822305d2 0x1f3c4c887d90e1a)))) (q (q (q (w 0x19bc3eb879514fa 0xb647481d91526 0x14c44b85270ebd 0x2354471802d135a) (w 0x117c1248149069e 0x29f403c87e11ca2 0x134c1f58b910056 0x135c46c8de101ba)) (q (w 0x1f5c3ca855b0a46 0x4640048e4b0cde 0x23a446d8b8711d6 0x1ad4112405383b2) (w 0x37402988d30246 0x23645c88de10056 0x148c26984d707d6 0x1e540d68bfb0ab6))) (q (q (w 0x1f5c3a0870d1322 0x392c33787d90f9e 0x76446a88e311d2 0x194c46d80090232) (w 0x17d455a402b91b6 0x393a029c2e706ea 0x19ba112c8d9038e 0x32ac33f42e99b42)) (q (w 0x32d2217c3690716 0x208c26a88dd1bfe 0x17d646d84db0012 0x142c44bc4e111b9) (w 0x26b62d38c1f008e 0x2a4e28584dd11b9 0x19ba551cce510c5 0x26b446c8a931cae))))))))) (q (q (q (q (q (q (q (q (w 0x39742fac5a70bea 0x13b441149ad91b6 0x342450e88dd1156 0x169c31d87bd0f7e) (w 0x35a43e547bf8bd6 0xf404d809f057a 0x2a540c681930e32 0x10a41b1836906ea)) (q (w 0x2f2c0768501128e 0x1aec699867f01ce 0x26c43cd899104b6 0x169c46a88e3110a) (w 0x360425f403d8bd6 0x2fbc4fa83691527 0x1c04162856f0f42 0x1c143de8b1503f2))) (q (q (w 0x1e417785eb0b4e 0x2a240f3803c8f43 0x13b441187a104b6 0x11fc24988dd0ffe) (w 0x2a0c3df848f0912 0x159c46a88e311b2 0x148c5b0403d85de 0x26b4271803c8913)) (q (w 0x2f5201ec5f511d2 0x1abc63a45f583b2 0x1efe357896a8f43 0x1c5c36e874b1655) (w 0x2446d443f887e 0x34cc6d4474b8a16 0x211c07e8d62935b 0x2a261ec84c081fb)))) (q (q (q (w 0x364217dc30105f5 0x72c4cb4ab581ce 0x2e1e29586dc9657 0x157c3c78d09186d) (w 0x1d2c46e4bcb891e 0x26cc672474b89be 0x10ac219852097df 0xb9c37683048857)) (q (w 0x1c64732430586ea 0x1a2c1ca8a85097e 0x26c44cf85810c06 0x1e341b483750b82) (w 0x265c53588e70f1e 0x7644718e0115b2 0xe5646d84df11ba 0x32022c0c78f0a11))) (q (q (w 0x136446d874b1362 0xaec4fe8ac48ddb 0x193c340867706c6 0x2c144fa85e90fce) (w 0x36432888df150a 0x8140ef8301013e 0x12442e087ff106e 0x2dbc2fa88e708f6)) (q (w 0x234c0a186ed0f1e 0x236c442866701fa 0xe5429688630a46 0x236441184d90e96) (w 0x3f647584df11ba 0x3f44e38bcb11cd 0x236426c874b11b6 0x137c46e882303b2))))) (q (q (q (q (w 0x1d2c4f688da81fb 0x137c46e81d909b2 0x3f627380fc872b 0x357a2c0c8950b01) (w 0x36ac3ff46ed81fa 0x1e3c2f481a10bea 0x1de44d88b050eae 0x19e426f88dd1a66)) (q (w 0xfb450f46778cee 0xfc436d467988fa 0x2f3c3ac8b7701ba 0x1e461583210ece) (w 0x22dc1a386e90eae 0x34cc33b877d0ef2 0x208c0ec88d511c6 0xd1e2ca84df11ba))) (q (q (w 0xfc46a489f316ed 0x1d5c3c98ad88cef 0x22dc61587590a6e 0x1b9444988d3067e) (w 0x10a438a87850cee 0x2a0c2c08679068e 0x1d2c1ca88db11ce 0x76446a88e309b2)) (q (w 0x137c46e84e71046 0x238446c88df0b2a 0x28f42fa434781fa 0x17441818e0c8a6f) (w 0x218c5398cda8cef 0x1ffc33b88b71856 0x1a6c29b847b0922 0xe5446d88e71506)))) (q (q (q (w 0x23ac1a384d90e96 0x208c46a88e30dda 0x237c26f88dd09ce 0x194407e88e111b2) (w 0x10a42fb8d1c81fb 0x83c65443478f62 0x3f627180fc872b 0x136642389231911)) (q (w 0x236229bc09f0d81 0x3f472d4677808e 0x16fc1088bbc8cf3 0x86e01a821a8d83) (w 0xbf4157841d012a 0x844360826d1946 0x32ec2df805b1afe 0x1f346fd40958472))) (q (q (w 0x1b06473841d9966 0x1b9607e88e905fe 0x1b9413685c50d81 0x23404488230ffe) (w 0x46411c80fd11d2 0x208a360c8d913fa 0xbf43ff86e5026e 0x27f408c823904d6)) (q (w 0x1343608df68dcb 0x1b064fe88d90dca 0xc32372c04d1bed 0x27ec4738e67028a) (w 0x8e4360820f0dca 0x22146bf867913fa 0xe546fb46c18cf2 0x25436080851afe)))))) (q (q (q (q (q (w 0x8e433c888513fa 0x2561fc858a810b 0x8e433c813d066a 0x17241fd43958b92) (w 0x118454988da87f7 0x18ec1e383df058e 0xec1dc86710c6a 0x1d044d889910f82)) (q (w 0x1f643e787d501ce 0x2354471866f0706 0xf7e0ea80fd11d2 0x1f6408c87411949) (w 0x235c2f5866f07be 0x239c0ea85cf11be 0x1ffc16f82ad055e 0x23c23a826f1a7a))) (q (q (w 0xe541fd87cb041e 0x8e44428285052a 0x208c07e88e90b92 0x924190808513b6) (w 0x19e41fc8c10855b 0x2a426889ee872b 0x8e42e4833507bf 0x19e444282ad13e2)) (q (w 0xbac172843e87f7 0x18d4319856f0906 0x237c26e85eb11ba 0x180c30a88e71122) (w 0xe54149835107f6 0x1f543cd89910f82 0x2354471866f0f9e 0x172407e88e9080a)))) (q (q (q (w 0x7c33c8885055a 0xfee6108678872b 0x224418688d70729 0xfec4738145027a) (w 0x221415689f1066a 0x8e433c80fd11d2 0x35ec0048e52855b 0x3c406788db108e)) (q (w 0x9bc38b803907b2 0x238c16f82eb05ca 0x1e543ec86e911aa 0x3f44748cb30fae) (w 0x3c62f586348073 0xb6c14983510072 0x1f0444286030c42 0x1841c1800b0faa))) (q (q (w 0x218c0e2815500ce 0x23a465987d90dd2 0x10743ff83df01fa 0x27c460a83350232) (w 0x19e407e88e9110a 0xc844ed88230472 0xab446c80850492 0x66e0cd827e8073)) (q (w 0x3241dc82c706a6 0xbcc0ea81910d12 0x1ffc249841d00ea 0x238c01c829508ea) (w 0x1d0411c86790d0e 0x1f543e087d90d9e 0xc844ed88231966 0x21407e88e90492))))) (q (q (q (q (w 0x66a01cc2ad11b2 0xee41638353054a 0x64434480cb0192 0x107403a82f303aa) (w 0x1f6436787410926 0x32665987d50f82 0x18ea065c3a50d41 0xe4c30985ed08fe)) (q (w 0x22941dc87b712d6 0x180c0658863038a 0x1a1c2bc88d511c6 0x1f043ec87410cf2) (w 0x276c4118cb30faa 0x3f447482490642 0x3c415688d9010a 0x23a465987d50f82))) (q (q (w 0x32e15688d901fa 0x8e444282bb1be1 0x19e4042826504ce 0xd9c423809b06aa) (w 0x1bd4154820706c6 0x229435486b512d6 0x23540e2811f0236 0x1ffc65987cf0f36)) (q (w 0x208c15688d90192 0x19e4343824913b6 0x238c07e88e90642 0xb9417581190072) (w 0x21446f801f0196 0x464159886311ce 0x394a065c2390cf2 0x308a004c00909aa)))) (q (q (q (w 0x236c54180f19962 0x218c0e281550012 0x1ba411c88d50566 0x1f3c3cd89b10fb2) (w 0x236465987d70f2a 0x9244ed8823055a 0x3f447483210cf2 0x21446f88e7003e)) (q (w 0xa7c59d41918196 0xbac2f683bb0c76 0x67c23280ae8337 0xee406f81a305ca) (w 0x2be36689cf0d52 0x2bc37a82071a35 0x29f437988d511c6 0x66c03383830fae))) (q (q (w 0x1f040e286e902aa 0x1d043e7879b0faa 0x3f44748cb30fb2 0x25ac26c40af91be) (w 0x26c42380e908ee 0x66c05783c70076 0x7141c1815501ce 0x32c0c8814310c6)) (q (w 0x7c01c826504d2 0x1f64374874111aa 0x1f543e087cf0f36 0x239c06487ff1966) (w 0x208c15688d911be 0x1a1c042824913b6 0x3f447483210cf2 0x11741fa403991c6))))))) (q (q (q (q (q (q (w 0x352420b841b0ea2 0x552057c11f029a 0x15e453e80af01e2 0x1e6c5418abd01f2) (w 0x1f6437487cf1362 0x1e5400488db11aa 0x236446f8cb30fae 0x3f447488e7055a)) (q (w 0x2144ed8823038a 0x218a004c2490642 0xe46fc80090566 0x19e45b582390cf2) (w 0xe66fc83348013 0x2e841dc847712d5 0x17c412f81c502aa 0xb7c19a86350232))) (q (q (w 0x85c23a808904de 0x235447188850072 0x1d0432b88db0b7e 0x32543ff87d90dd2) (w 0x208c65987d50f82 0x23a4124832113b6 0x3354301808501fa 0x1a1c004856716e2)) (q (w 0x23642bc82390cf2 0x2ad45f04039855a 0x18415481e71ae6 0x1f2c13781c509e2) (w 0x11d417e809f10c6 0xe143ae83a50422 0x16fc53788470072 0x195c46d861f18fa)))) (q (q (q (w 0x1f543e08c950ffe 0xc844ed88231966 0x21407e88e90492 0x159c5b88cd50c06) (w 0x8e433c86870012 0x2615688d90af2 0x23a47268b691255 0x8e4156800901fa)) (q (w 0x144462840098cf2 0x7640158bce8073 0x208c25d84d511ba 0x1f34236402b89b6) (w 0xae07e88e90056 0x239c0158bf111b1 0x22dc32b88df007a 0x2165f886788057))) (q (q (w 0xb54712822510c5 0xf742108cad08f6 0x208c6c187ff0116 0x237433c83f707c2) (w 0xf446f85bd09ba 0x23641fc8009116e 0xba461680fd11d2 0x137446e850b09ca)) (q (w 0x236404288e71b42 0x236c00480fd11d2 0x3f44748047007b 0x239c33c802b11b6) (w 0x1a62023c009116e 0x218a057c4d30b06 0x148c2a8855d0396 0x1f0464c86030d32))))) (q (q (q (q (w 0x11b43eb87d50f2a 0xac01e85b5091e 0x2445b88e70cf2 0x11c44b80fd11d2) (w 0x11b2023c6790e8a 0x23744318ce5185a 0x11c291853d0aa2 0x23a401588db007a)) (q (w 0x2445b867901fa 0x154455188dc807b 0x1a64023c5230a7a 0x236423687d70f2a) (w 0x22dc33c8615010a 0x32607e88e90012 0x32e07e85550d4d 0x237427084dd0ced))) (q (q (w 0x22dc33c86950196 0x239c07e88e90012 0x1e5402340cb8192 0x19e4065866f0fae) (w 0x3f447480c91b42 0xb419a40478012 0x136c26a882311ba 0xf46fc804711b6)) (q (w 0xb600488b701fa 0x3392015c02b11b5 0x2e7c3a18a9d170e 0x1e541dc82e10396) (w 0x1f3c3eb87411322 0xa5446a88e30fb2 0x2146d0403d8396 0x11e236866f11b2)))) (q (q (q (w 0x218c01588b7007a 0xb41c2875d074a 0x3f447486790012 0x23a402388b68057) (w 0x353201ec00901fa 0x237433c80478a7a 0x138441140858056 0xb41d28863038a)) (q (w 0xae01588dd0cf2 0xee4177808511cd 0x22dc01e87d90e82 0xac004802d070a) (w 0xae17087128013 0x55c0aa811f1a91 0x2e84214875f08ee 0xb65cf8509028e))) (q (q (w 0x3f447480091c89 0xf6317855e8013 0xb2042c38d0d65 0x10cc16c402d838e) (w 0x23a40048e468193 0x11cc698400981fa 0x37e2a08d508197 0x2492074c6150519)) (q (w 0x26c06940f198ce 0x5362a68ba281fb 0x1e5a0c8c5470191 0x220a085c1150216) (w 0x14b4557411581f6 0x67e29d84fe8337 0x2fe20d1c36b0625 0x25b2112c56d0892)))))) (q (q (q (q (q (w 0x4f43cb425f8cc2 0x14f40664265828a 0x9a607d872284cf 0xcca146c5cb0959) (w 0x17da026c04f009a 0xa9622184990f5e 0xab62858511109d 0x2d6c4248b191519)) (q (w 0xb5652d88248577 0x18dc1dd42d989de 0xc361b2898e85d3 0xd467098cf91bf9) (w 0x28143de84bd0d75 0xbbc1b8882b084a 0x25221aac82d0a16 0x421b3c83914b6))) (q (q (w 0x171c5a2439587ca 0x142c6f743dd867e 0x2c1c16c88f087bf 0x194447b8def0012) (w 0x23fc47a865507be 0x195400442d987ba 0xb6626f82d887bb 0x1d521efc50b160d)) (q (w 0x212c1ee43e18b4e 0x27d43f3867e87cb 0xd9a1fac5eb157a 0x27d454543f78ca6) (w 0x139c1b343fb8e4e 0x195400489570ca6 0xdc43fd441d89be 0x10ce52d8c448843)))) (q (q (q (w 0x134a21fc84b0011 0x2c4a221c3fd0a9e 0x142c4f6446594b6 0x10ce21983dc88eb) (w 0x331427183df117d 0x194446284330ca6 0x20c2219c41d05b2 0x194c662849387be)) (q (w 0x107432884e71056 0x4004449989c6 0x107432984650003 0x10ce21986510932) (w 0x107446183e5129d 0x10cc26f865105b2 0xf964ff818885b3 0x24ba20ec653127d))) (q (q (w 0x11966cb843389c6 0x107423284e7105d 0x26d2232c651129e 0x202c39a81430a66) (w 0x1b84645860910de 0x20bc67f8d2b0e72 0x24ba24cc30b1136 0x24fc6278499190e)) (q (w 0x8e42e086531cce 0xcfc4e3895b06e2 0x119446188f505b2 0x145c008446587ba) (w 0xcfc5a244998a3a 0x24f46cb883c895b 0x1192268c8d112ce 0x714399446589be))))) (q (q (q (q (w 0x13be559819289b3 0x1f9c340837107b9 0x119428584bf13ea 0x194447b88f3079a) (w 0x138c47844ff8ca6 0x170425684ff89fe 0x258469b44ad85b2 0x25842f989ac8a67)) (q (w 0x2c8c4e28a451cc6 0x1c143c783fb0da6 0x16b40fe83cd0fc6 0x20c441586810ff6) (w 0x296c1b881ef1042 0x1e921fdc50b09a2 0xd44709858d0fc2 0x258403c81d913c2))) (q (q (w 0x277c53e87950e7a 0x954382870b0e12 0x24b42d6807903fa 0x2504484894d1182) (w 0x1d6c11183fb198a 0x119432884e309ce 0x170427f86550012 0xb644e38653095a)) (q (w 0xc9a12ac6750082 0x194c4a642d995ca 0xfee52d8000864f 0x1b72232c2ef0e01) (w 0xdc41fa44ad800a 0x137c4ad43f581f6 0x296c273883c89a3 0xc9e19383dd09a2)))) (q (q (q (w 0xc9a268c6531059 0x9544e384ff8cce 0x160e4d988408a83 0x33422c5c4ff04a9) (w 0x137c41745a78a16 0x20aa2d3c5a70b7b 0x137441885eb149e 0x33444e386511072)) (q (w 0x195400483710b4e 0x20aa27fc25509fe 0x17ac52445c189c6 0x33441e685c08b97) (w 0x326c3f189c5097e 0xc9c5c788390b96 0x20bc12a8cd10cce 0x242d385c709fe))) (q (q (w 0x13fe2738a490caa 0x19544ab843f129d 0x10fe46189c70ca2 0x10fa2d3c651129d) (w 0x16f4276858b09fe 0x13b632d8008887f 0x39822c5ca411679 0x7f44e045bd83c6)) (q (w 0x194c30183548b83 0x212c2718831188e 0x13fc00484e71042 0x20e21aac655087e) (w 0xd562a0835509ce 0x10fe45f83cd1181 0x6e227fc1d3157d 0x16ea2a0c0b5074e)))))))) (q (q (q (q (q (q (q (w 0x5942a083611566 0x27c1b045bb8212 0x2cb22e5c5410312 0x5c25345cf86ee) (w 0x14746b98517094f 0x129e00d84a68bdb 0x1d4c23f86fd0825 0x26c25c45f18f7a)) (q (w 0x12e600586390316 0x306231bc1211971 0xd8c504463987a6 0x1e6c5a6825b1a36) (w 0x314a2d2c5a5079a 0x1fac2ad465b823a 0x2bcc5608b288ceb 0x2a9a33bc0f700de))) (q (q (w 0x299233cc1230456 0x143c22b436586ca 0x19fe32b894e88af 0x1a861ee8a5b06a9) (w 0x19e407589e11999 0x16b435581fd0b82 0x19dc19088ed00f2 0xdc442145c183b2)) (q (w 0x55407584768cf3 0x1fa43748c530d57 0x80c3898b791612 0x2e3c4a485eb0cf2) (w 0xe1c1c8838d064e 0x19dc1b8832111da 0x138c4a2892d03b2 0x80e12a835507ba)))) (q (q (q (w 0x1ae45bc8ae50649 0x14145e484290ebe 0x1e0c22b86810ada 0x19dc4a2832111da) (w 0x3ac4e084e3125a 0x9540ec837114ca 0x1ce44c887370e56 0x1e5439d86b1143a)) (q (w 0xf741aa88fd0e7e 0xc9c2b58782864f 0xdc41aa81d91382 0x171c101432787ba) (w 0x25042e088c1064e 0xd5412a8945125a 0x194432984e307ba 0x1af41aa42038d42))) (q (q (w 0xdc44a784e3125e 0x194426f841d07ba 0x11dc0aa42038406 0xc9e1a2800884ab) (w 0x20ca1a2ce331065 0x25b21aac2030cca 0x34021c8c2030cca 0xe1c042441d839a)) (q (w 0x80c33288c6810b 0xb3e167802e88af 0x29a432585fb0bb1 0x192a2e3c46b07fa) (w 0x154c6d94679953e 0x154e2a98dea8d43 0x1ae606b802f012d 0x19cc06780511b29))))) (q (q (q (q (w 0x18ba35ec0cb013e 0x1984463462f8fa6 0x231c10188ce8d83 0x115e22b88ce8d9b) (w 0x2082367c1170011 0x142c32a8aad09ce 0x312461146559182 0x1b962a887468da7)) (q (w 0x2bca32ac6530ca9 0x43c00446ed88ee 0x1bce4d887f8821f 0x6ea37ecacf0011) (w 0x29aa0c0c1bd0302 0x45c27741bd8a0a 0x13be3308942822f 0x1ad2380c3771a8d))) (q (q (w 0x5fc091811d0042 0x1bbc70d815102ae 0x1c2e0e687410dd2 0xb941ab819704fd) (w 0x1c2c57f83b5191e 0x5ec3748741115e 0x65e1bb81cd0dde 0x145463886ef02fd)) (q (w 0xdfe1bf800886af 0x22106c20d0011 0xcec004470b930e 0xc7e18f80088677) (w 0x2238ac9890011 0x42400441138226 0x41e08380088213 0x1972088c1110011)))) (q (q (q (w 0x1964004465d8616 0xc7618e80088cb3 0x221a1c3430011 0xcdc00442138426) (w 0xce619c8008866f 0x221bec37d0011 0xc2c1a74215842a 0xd2e185834a869f)) (q (w 0x221a4c30b0691 0x1f4400447239566 0x1cd64d180088e67 0x223a2cb890011) (w 0x3234004474798ba 0x1d4663180088e97 0x223aacce10011 0x10ec004475b9a8a))) (q (q (w 0x179e2f380088877 0x223c2c30b19fd 0x3714004478d9a96 0xd861b080088f5f) (w 0x223d8cd6b0011 0x275400445e58bca 0x1ef66b880088f6f 0x8721aec30b06b9)) (q (w 0xc2c226421d8616 0x11366c280088617 0x222ddc5bb0011 0x169400445cb8b96) (w 0x2608b80088b4b 0x250a08bc4ab01b1 0x1c823e5c94b0406 0x10623e6c7cf01fe)))))) (q (q (q (q (q (w 0x33da3e8c257166e 0x13f406447e1821a 0x47435a47eb82ee 0x5c0088ddc823b) (w 0x118430886dc8ff3 0x17ac2328bfd058e 0x11966c08bda858f 0x1ffe3918b2106c1)) (q (w 0x1e5a411c08b01a1 0xcb438a80e300b2 0x2f9c3db83370eb6 0x1c56334890081c7) (w 0x210e37a815d0d51 0x1c8a423cb271275 0x36722e5c5cb0a82 0x1a6229cc5390a2e))) (q (q (w 0xce4197461f8c3e 0x21ec26c883a9097 0x38dc4b744d99306 0x220e4ef8a5e90c7) (w 0x3162442c66311f1 0xa7414b489183c2 0x224e2a38690852f 0x52c54a8cbf0ebd)) (q (w 0x1964000414b81ee 0x22de1f28192912f 0x232a35cc4b30d71 0x302c63948cb83ee) (w 0x96438288d38f36 0xf342d6807103fe 0x7fe1e688d280e3 0x1a04577844b0bed)))) (q (q (q (w 0x1e942c6425986e2 0x234e2cd8b348bef 0x234a042c0851a85 0x7d466448d58a16) (w 0x2a5c25e8b8c91af 0x198442a48d98a16 0x2376330883291b7 0x249a46fc66112a1)) (q (w 0x198447c48e19726 0x16e02d887491c7 0xe7c5d7863d0d31 0x1a8646888610d42) (w 0x76447e83990775 0x195c6eb439986e2 0x239e33188b890eb 0x1b2a474c69f18c1))) (q (q (w 0x21c18546cb8922 0x135c43a430b8142 0x23ae3e788758cde 0x2bbc2b586571189) (w 0x277c1b8866f0622 0xa7457748eb91d6 0x221a14ec3710776 0x2bbc3408399028e)) (q (w 0x1cc40ec83710cc6 0x23242c687190d8a 0xdc41dd82c11176 0x230c0ec829d11fa) (w 0x218453988b88733 0x22fa362c743070e 0x23f4362839909ae 0x136c410834f03b2))))) (q (q (q (q (w 0x1f643eb87410f2a 0x230c33688d111d6 0xe66276865f09aa 0x6863378c0f0341) (w 0xe643f189f710e9 0x1b1608c84d28733 0xe661cc8653119d 0x16f62de8c3901b1)) (q (w 0x26c04f8b330edd 0x49c55082fb0b7a 0x16f644085510262 0x1cc63308651119d) (w 0x18223b7c661119d 0xdc4695487581f6 0x22e663d87d8910f 0xe6446088eb9966))) (q (q (w 0x233410188cf0cb2 0x233a491c8bf1042 0x24ae46382030cbe 0x25b61018c4b119d) (w 0x261e3988923118d 0x262604d81130325 0x142c4d1ca610cb1 0x33aa4d6c3991182)) (q (w 0x1854321869f1112 0x25b4444c69d0b72 0x20844c389ad1186 0x24aa4b6c731118e) (w 0x23643bd492b8e62 0x1b2c248878f1c4a 0x80c46788bf03b6 0x1dee1cc88c10a16)))) (q (q (q (w 0x794430847b0b79 0x1e3c4228ce50ab2 0x1ff432c88d914fe 0x2224461850b0ef6) (w 0x1cc4463892b11a2 0x15664b683991182 0x1e5468784e11185 0x22fc4668cb30fae)) (q (w 0x233c2ac896d1182 0xe6439888c70406 0x13944d688208ab3 0x15642dec4dd1186) (w 0x80c47388ce8ab3 0x30fc30a88d08ef7 0x23643e7866f0cbe 0x230410188cf0cb2))) (q (q (w 0x330425f492b8732 0x1f8c14989c50bf6 0x794340828b043a 0x197c3fe8c3f11a2) (w 0x211407388410cde 0x2a5c410878f0f9e 0x296c46c8a7f06e2 0x148c4408659172e)) (q (w 0x80c46788bf0ab2 0x33bc1cc88c10a16 0x16f4473892b0b0e 0x18ca10ec203119e) (w 0x2224625428b88fe 0x87446184e11246 0x8762de8203119e 0x16e42de84e11245))))))) (q (q (q (q (w 0x4d40ad47fd843a 0x2bf4430484580fa 0xdc42fa8d611042 0x230433787d70f2a) (w 0x230c24788cf0732 0x222632c8203119a 0xe1434c857f0659 0x156429187fd1112)) (q (w 0x16e42c785bd117e 0x15fe3bd88d1043a 0x80c2bf84e1069d 0xe94430457f8cb2) (w 0x1a9c2af86950396 0x15fc461848f0a16 0x16e446685590a46 0x23443bd87d70f2a))) (q (q (w 0x22fc10e858f0cde 0x230410188cf0b7a 0x80c467865f0732 0xf242438412843b) (w 0x9f613e84ca8793 0x87610e8731118d 0x20820cbc19718e1 0xe6446085011346)) (q (w 0x4f42694559843a 0x156627085588aff 0x72c22a85fb0d41 0x102c1e38a330aee) (w 0x12fc0fa858f187e 0x27dc4e283110cde 0x1a043f487e31552 0x22fc1b8865f1102)))) (q (q (w 0x195446783991182 0x87428085591186 0x5d4260421d8cb2 0x156632a88ce88ab) (w 0x18ba10ec5bd0439 0xf522dec45f06e2 0x2e345eb88af1936 0x72c4c885eb0a16)) (w 0x7ab 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1026874044844417049),(2,208912914194509),(3,10330559504839539302405),(4,544757999005658408721193205812),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(17,77077913330977522031362210),(19,13023815693936053395461),(21,14610298719827592052777),(22,7140101458947501073167453675315225),(23,7674638256168252850309),(27,66800826099900788803485832),(28,1585320400517308441),(30,63145470000274934339295371903099174944),(32,876598),(35,140203907670241),(36,124824173590529663033212935),(38,855785096552194183),(41,454914142919532576),(45,109414159147143),(46,1148550411634647175),(49,10330320810210796642311),(53,4169459612148075929660),(56,30528513220558228409360389),(66,262473513798528459466831339524),(74,77077581330124838779797654),(76,277323052425788736680382013444),(84,9408911456361258516642),(85,454914145604149308),(87,9408879931164336644246),(92,6862963503626974257287),(94,8523179470862012244102),(100,9445881515601102094555),(101,126457260597391),(102,9445881505702342918306),(111,77380661380305079072579744),(112,6936696433976968110220),(113,5172608716976298732051708656123956),(116,77077913371531361771774111),(120,2031683),(122,8486204919017993052181),(126,62870636581019528467644549),(128,15717068780756244143063044),(129,572010483016966175),(131,84122639949876),(132,86321663205428),(133,1080981019094589574),(135,86321931657268),(136,84122639835188),(137,86321663090740),(138,436895897126084633),(139,72845344589573133771571336),(142,122406174453910658544091140),(147,8191345248066774179987),(150,6789117975588439728263),(157,1116980128896811128),(163,12986944720490987782175),(165,32154218092820564943392167222132992806042644660230),(166,1148554259388268664),(176,703177750965524787600768081940),(177,257520848017045989606123896840),(182,986374640325787795),(183,999920078253678749),(184,102815008718995),(186,14647097636781151133702),(190,519972560421519405021911862392804667146284),(192,67102393467518591308046478),(193,13577312602189103489072),(195,4169419070954866417681),(200,1153061708447400155),(203,2555863416548917687327279252971540),(204,2287666498711490576404),(205,38386973855492673059938324),(207,123709756268701),(208,36573843402999164714557457),(209,169328750534676),(210,72845418376549429549342860),(211,911196410662007376466395594776),(212,67405731727066671241920652),(213,557121078272726585324201902213),(214,1711543786435616800),(217,631418941572030865646854316182),(222,436900847008841760),(231,436900846605934617),(245,15089819494550180372486),(246,10330613552982870097937),(247,548888),(248,89618654216292),(252,10920940921525658525704),(253,123615100264526885496700934),(255,126034354072502719557902372),(257,2040039),(258,67102135271651103913255057),(259,10773132750418941878276),(260,10773348923201055662084),(261,127558852305022),(262,95119098552372),(265,92919806599220),(266,125905424130100),(268,2287666498711490560008),(269,8707908163810150654085),(270,15369306152),(271,1026915284316102793),(272,229253879308365),(274,33853944663714794848952324),(275,10939998310),(276,2150190453584585897409895756611588),(280,10847144912193109417990),(289,819750800968704134),(290,1035923583082487942),(291,1035927981531652230),(296,1860056472475123774),(298,983009018693486852242999001106),(300,14021164867862984564780),(301,1878056575655550996),(303,131956831363184),(304,1842030525804879918),(306,131953677492356),(307,9445881507351610359970),(308,1697903792319922201),(316,762601289780520574314646487046),(317,486442091774648345),(318,29231281732645018368513857459851002552758586040345),(319,311992928758686608703401328670),(321,631422266118165427859403776105),(323,50176177573767325092659228),(325,111225344864161882050256969),(326,77380144848955216427032752),(328,9408924972110761615519),(329,102266259734690),(331,1603338648726937645),(334,1711543783818371104),(337,1335449),(338,277331515718223329419927584784),(340,544992733677715488),(342,116558702321757),(345,1148518521434792086),(346,4503239674595318867594980774559892),(348,8744747577974843482260),(349,819740904289640502),(351,732891939054826197901163962393),(355,4237642502142421651711985210072113431353589801),(357,105016045478050),(358,515045321926098099812703469702),(359,72240992355726661814173829),(362,6715299443305655746613),(364,1814684250760838246568048957738652370049526488246761095172),(365,131402243891334),(369,3579082721601572380689),(372,34156213174242234534854688),(376,89464680084040120937947153),(381,1085469776657268881),(386,55528357437472),(388,140200551669881),(389,4239531210942131875874112527179829),(390,1387155418434150425),(391,227799103071321209012989624332),(396,11807303344999421444116),(397,4685968442362444513312),(398,12416360500),(399,846777896022474804),(401,99136381775375726545518600),(403,136901614182452),(411,101717107875892),(412,101717107744820),(413,136901614297140),(416,25503309877),(417,101716168220724),(418,139653413011480),(419,67798335378010706176731892876610912300),(420,1116994424628641845),(421,1116994424628510773),(422,1116994424628510761),(423,1116994423688986677),(424,122113314269300151107788832),(426,136899399245848),(427,3136216726102398369804),(428,1116993323036246046),(430,66497266479428222669914165),(432,77075441242078467832651828),(434,279255616047022100),(435,8855392002071988019253),(441,122113314269304002955354144),(446,103916399468596),(447,103915459944500),(448,1040435979809448071),(449,4464580457792821968916),(456,136905304825968),(458,1031444175261311109),(460,14295564328),(461,860288145685758111),(463,1148522919883980959),(470,257515709381282286892631638024),(478,80273342496835),(479,262470492295739760873408970758),(481,954875284611965060),(482,896305396087570564),(484,99135754568062822179741766),(485,1603338648727167049),(487,9408771827179080376470),(488,25300967469),(490,567649476348114653292081860410305121943583),(491,9408956497308086419646),(492,14942245541958624911366),(493,11953940565911115702276),(494,2039860),(495,508962289740324937),(496,279807093602250689957939453977),(498,4482878044082744748514611005898892),(499,1026937276964864197),(500,900809544128471145),(505,5030428807029197617490431284813844),(506,4169419070954866647065),(507,9187559496188326322229),(509,1026874047059009561),(513,1035941177416278150),(515,549700692145365843257385468049),(526,85771570913305),(527,77077913403062606678589585),(528,229254952820777),(529,1445708812404367385),(530,111225344864155832655675433),(531,25300918325),(532,15053020595190753755202),(533,123160135106767),(534,923326993851793540),(535,69826236604464),(536,932334193106534532),(537,136904230830152),(538,25502244917),(539,986377388634980484),(540,67704494910301063121977368),(541,9408663730891948998708),(543,7822320299544079278120),(545,127007485845654),(550,1080950232232017972),(552,9445818464106941358256),(554,119998431797099967476572166),(555,92367500541992),(556,61964864567030738534408327),(561,240188780329932554224498057238),(562,69288301455047769355612546311119028268),(566,206716306792489),(567,7637744768020833730696),(568,4464621028126646411324),(570,4169419077552741883936),(571,14647043593583743614985),(572,72846562295392469364818062),(580,140754601893951),(582,1878058775752704085),(585,68914380037192360573607960),(588,1013431426018943109),(595,131956026753228),(598,63140479958056390773754891123416219692),(603,77076400387152422738755614),(604,326707630253518710233325391745822972084357),(606,1878047778488623125),(613,53171270007002193323556708664186495001),(616,136899398893592),(620,628948499187645027067890147348),(630,1744948),(631,126458065264724),(635,176477790969924),(636,31434358922440823179313160),(638,1004404982089474194),(639,3579051200253008257044),(644,12986944723789791436832),(652,1148538315798208669),(665,51177427936561353444607186953354395652),(666,262472306053458110236139733022),(667,72845455256526777952116878),(668,9408924968811823866001),(672,77077212143019243320066193),(676,1002763471934474052088797610015),(681,77076658808251026444042385),(684,92367030591528),(688,4300336354627565161153965176488072),(698,140200014823583),(701,2292174759029480479085294728192020),(703,122059079737491),(704,3726679198787596525600),(705,3726679202636424093713),(709,2109620691987555080316468865605649),(710,58488181990143065556479070402932736032),(713,8486529181490973843486),(715,3394583752918440575008),(721,279245718563242001),(722,126037305605606505513033780),(723,136904230862944),(733,5172564143276018035603335202086964),(734,940931147427753928962494341152),(736,262473817284443030977853595673),(739,348490354683560358811403051084283351769256),(741,42373645461717139747662525823989194804),(743,5704491033),(746,1265567026333163540),(750,544992735221162009),(751,881497936615941439803562860549),(753,279808000370424893023302664236),(754,544749234256599736110021771316),(755,824250001542791220),(758,1080987620459790493),(760,125732454690528032190963780),(762,1585320400853270553),(763,4516380041378720476204405846529788135864631328),(768,9408924972660719100111),(770,6653432569299380998138330962509873),(772,1261048029516038161),(773,13577375657532561621039),(774,38386863116468792336965664),(775,1445738495661514760),(776,208913987936333),(777,13503584176538181550126),(780,1085495069048692902),(783,1148544913472348350),(786,1080995317645164718),(788,2454434027395512070339127830323204),(789,262463237929012188375112933380),(790,3136216737647471829014),(792,8486403093895547002934),(795,1261038134314082312),(796,55531511914573),(800,279245718563225617),(801,1148550411634614491),(802,544992733677617184),(803,49187358565167906820731697376048496644),(810,136900472741928),(812,1876020),(813,10330613560679451492371),(814,136354744401973),(821,13429734148748914237484),(824,25502253115),(825,62870636653085369849487502),(826,38387453493361539474243616),(827,3726571094801333297157),(828,114857398681853876927594588),(831,123159597318240),(833,9445746396065931976861),(836,1441214007192264721),(841,544992733677715504),(846,132506655170767),(852,1751936540138848260),(853,8052809881137044388154088483897365),(854,1769950938648330244),(855,983009019136208714960300400665),(856,3449113),(857,1751958533056086060),(858,1823994134176776196),(859,3318039),(860,40047557410410626946114397745225777286),(861,229254349103172),(862,569512871704852527901645709457),(863,31434358890913976117501960),(864,126455112474664),(865,11843318661460032880688),(866,14899789847),(867,178283314408939000453610389508),(868,3318025),(869,1585320401457192977),(870,92367030632488),(871,117108525670452),(872,139650191573113),(873,3969676942344038088528525418889584890446413828),(874,154487558414404),(876,1153061708514443471),(877,19949268407121976427069444),(878,262470492037476332793191841836),(881,2629913),(882,1153061703883440287),(883,3514649),(884,3547417),(885,27808430103891370167156744),(886,8052809881137044388154088483864581),(887,3547421),(888,10330559516384881221654),(889,229254684647444),(891,3252517),(892,175924880547857),(893,3350821),(894,1121500773102043188),(895,32040297639329678275895302),(896,981897982155915325),(899,169335864131637),(900,3481897),(901,828757449729155124),(902,3547433),(903,14352044320389790793794),(904,14499618272979467206722),(905,1783483730447679532),(906,136351656640615),(907,1819512527466643500),(908,1842030525603495980),(910,152458630924802334858062705820768063848457),(911,152464114477134587713712420648475194359824),(912,229252201357332),(913,851275997957562420),(916,62871558931741709610090631),(917,3383607),(919,14942340130748496445506),(921,846777894210412596),(922,1148518520964980788),(928,3547457),(929,175925820129311),(930,87421711704116),(931,8449455555407921709108),(932,3252549),(933,84672664199220),(934,1441205211099373585),(935,2271892347914966736099684710367248),(936,631422264347052794260856381492),(938,824254949345116212),(939,3481929),(940,99135643779503741924089881),(941,855784545856962612),(942,1148522920622260345),(943,14610298737421724516418),(944,1148550411701772486),(945,3318097),(946,1441184868859109393),(947,10330559509787811454981),(950,80273342496875),(951,136350716977192),(952,6510067741),(954,229254349103124),(955,59379802611780),(959,1026900988382969956),(960,900800198816596040),(961,59377789141024),(962,8264825944947502260245),(963,954843394345042004),(964,1143994578694602878),(965,139654621216888),(966,5608481308422950846488),(970,3514721),(971,131951194325124),(973,3416421),(974,3449189),(975,3481957),(976,435607954788799593031473819598297850175513),(977,933473888841448434629234335752),(978,122408425186410819356295234),(983,1040432130579152948),(984,716158662482223156),(985,819735405523927094),(986,1035953266741813289),(987,631407152995700067127346233396),(988,1035908187637710950),(989,15532703504998760882249),(990,55617007907890002828402740),(991,46525129998359798907724407845826060313),(992,3481969),(993,2150158270771006118226982751887364),(994,139652204798036),(995,684627416702812184),(996,1008886589873487968),(997,116556286443604),(998,1697903792789823493),(1000,54504352009753509686708428981869551624),(1001,208913585365052),(1005,657604719426961424),(1006,1143994578694602873),(1007,89464237222577360865640473),(1008,59243416400322270162124933),(1013,633902377990588218918304964754),(1014,1026930674324283433),(1016,1319590975911280644),(1018,85771571437601),(1019,86871082541081),(1020,981897982155931678),(1021,1878056573977665577),(1023,42373604926609097886983108837594243124),(1025,8456708163),(1026,1117012568181407864),(1030,56494056013012216499012573018158317572),(1032,262474118076966323544475885574),(1033,131951059410985),(1038,9408924972110761935038),(1041,62871558931734012827369605),(1043,186922681524277),(1044,208914457829467),(1051,127558852468871),(1056,1585320401322975249),(1057,88556251396616849887117316),(1058,6789122479188067098759),(1059,693321382779867144933582512148),(1061,855784544783220788),(1067,10920940892388331790341),(1073,139654621610104),(1075,122604002762782),(1076,711649014467035166),(1082,10330559527381406785553),(1083,1387137825308483604),(1087,8301958157414907936913),(1089,27984830484),(1090,126456051998822),(1091,229253879078937),(1093,277318820447446740839849852944),(1094,1148541615004549255),(1095,140201021399190),(1096,77380144799411770892738717),(1097,140754603065563),(1098,229254953082957),(1099,53329803943961),(1100,175925014814737),(1102,139649050722388),(1103,208913316880444),(1104,339227006414595908330892869664),(1105,77380144799411771899355281),(1106,14647012049144898576388),(1107,13134590744420476952649),(1108,2213857015963857444884),(1109,99135643833552435346219033),(1110,1031413930569965589),(1113,9150490359409638965264),(1115,465521675725584822268471689356),(1116,207263646523417),(1118,9371972920119111884869),(1125,89464532510094128935411720),(1129,4169428086951489740873),(1130,4169428086951825285193),(1131,13134824931601100218441),(1132,229254684647477),(1133,126454307168284),(1134,126454038732824),(1135,126458870571104),(1136,1117019161224069252),(1137,126456051998774),(1138,59847953106111429574983815),(1140,1148550411231813822),(1141,4464621019329747918873),(1142,1491011),(1143,9372026978707803414633),(1149,13134568226422340100169),(1150,1441205211233689625),(1155,8855464076159304409142),(1157,9371972920119112179817),(1159,8412616104406569263134),(1161,1080989268317249641),(1163,8412616117600708796470),(1164,9150634525732254580777),(1165,99135754491495030840434713),(1166,8855464092651978825812),(1167,1080990369707925609),(1171,1116972980930379896),(1176,1035953272043544681),(1179,1148550411634647238),(1187,14610298739071461736514),(1194,13134536690777708732457),(1199,77380144848943670346965168),(1200,169328750534692),(1205,1783483730783207455),(1210,1035923583082487951),(1212,72845898136035275568423069),(1214,76773836985477766535348371),(1218,29319845686869884097708052),(1220,66497856775238581174181940),(1221,6383316631413488566420),(1222,9445746396615687798943),(1223,1387155418501259289),(1224,3416445),(1225,34155881083315909804130336),(1226,1585320400316342304),(1227,486442092378890272),(1228,2213825479221123923988),(1229,544759509646406076895413289100),(1230,9150274186628532469809),(1231,3383679),(1232,169328347684889),(1234,311992929939422357805041467422),(1235,38387453493361538668937248),(1236,140203303690447),(1237,716158662482231443),(1239,1148519072331456662),(1240,3416405),(1243,8486502186286790926483),(1244,127008962584742),(1245,5608269605155738288152),(1246,2892097),(1247,1445708813008764960),(1248,34088417525792),(1249,67102393472023290916814995),(1250,3449173),(1252,270245117921886240),(1253,8486529217774857560160),(1254,67101249760377172994998414),(1255,1751958533391613983),(1256,101167352062087),(1257,1080989268317151304),(1259,1873550777474744352),(1260,175934678630432),(1262,105015844151461),(1263,3416373),(1264,31435650181015183831539720),(1265,959367336615452819),(1266,169880721203220),(1267,382843355278901268),(1268,10268639304),(1269,2924885),(1272,1148522920622260386),(1274,3514709),(1276,21542936680),(1279,995397782834733202),(1280,101166009729078),(1281,209460992057364),(1282,50581561843732),(1283,53329870954521),(1285,6174449700),(1286,176475643224084),(1287,15348200033265623105584),(1288,50581696118816),(1289,1148548761762881695),(1290,954842291477291049),(1291,900812294652584073),(1292,86871619936289),(1293,13540387581146570522690),(1294,3449161),(1296,1004419273592569886),(1297,257520848090832965900962103304),(1298,900803498021822473),(1299,1148550411701772454),(1300,1004412676522704926),(1301,3449129),(1302,25503309884),(1303,27985150012),(1304,23690182716),(1305,436899746759016480),(1306,544992733543440404),(1307,116558702215229),(1308,454914145604149301),(1309,72846082454832482526281868),(1311,62871706505693199774892168),(1313,1040440925530685464),(1315,72845197002109745213046920),(1317,435579043897361968613270922093486078681105),(1318,231453372358724),(1320,50583239688252),(1321,111225344837124888237309997),(1322,3579091739246321958944),(1323,169330495365145),(1324,187472437223449),(1325,53332018634777),(1326,140754602614943),(1327,20669964308),(1328,50583239565337),(1329,1080989267109191734),(1331,27985150005),(1333,436900847075950624),(1334,67103463518287554891948182),(1336,175925417607200),(1337,140200082071711),(1338,1008922878186553465),(1339,104465954168995),(1340,16644333695),(1341,1657456611449176112),(1342,3514697),(1343,5704687645),(1344,1261090910939324424),(1346,1531279404817883209),(1347,99136086609449551411879944),(1348,122416283436329225825755142),(1351,4169419070954866450457),(1352,59380138156052),(1354,1787965337157812228),(1355,6174449684),(1356,169328347815977),(1357,8412616117598292582454),(1358,1711421190419619872),(1360,77077212197062438848536726),(1362,1441214007326711849),(1364,3547445),(1365,257520848017014461657402974216),(1367,3579091739247865233428),(1368,175926021627936),(1371,279807698175895011507852148768),(1372,4169450606599229636625),(1373,25300926556),(1374,1531279404348022804),(1377,1445711011897843785),(1379,819735405523927161),(1380,77077101530108245583274134),(1381,29319845686869884097691656),(1382,13577312602189506150448),(1384,186930197864468),(1385,139653345689684),(1386,154487558414356),(1387,8783075671440416604968886089228296),(1388,1585320401457291296),(1389,50581561802784),(1390,3394583733124747935764),(1391,193520556818461),(1392,1531274456545304595),(1393,186926976696405),(1394,10330505465492771381255),(1395,175930383753248),(1396,34154368198067297917779976),(1397,4169401060404647919648),(1398,136903425556564),(1399,25502253109),(1400,1148548761762848927),(1401,10330415389651463372805),(1402,89464975092337560468619289),(1403,1080990367828877417),(1404,186923486978115),(1405,933473888841448434629838372889),(1406,1148519072331456665),(1407,175925081907225),(1408,508962288934756377),(1409,89464237222577361335427080),(1411,508962289404780617),(1412,208914793406524),(1413,1896074823731028036),(1414,101167351906367),(1415,486445941139210300),(1416,113260906135695),(1418,89464347903039054343880729),(1419,89464679944432381115809817),(1421,72845455265533977341075592),(1422,227806659411078104409348145160),(1423,139650795937950),(1424,66497856833787026402869393),(1426,1116993323036344440),(1429,486442092378890271),(1431,7342632904284024488068),(1432,1035937873579024425),(1436,140754602934383),(1438,99135754568056224505733137),(1439,1080989263015518249),(1440,828762946817564807),(1441,1040432681274491015),(1443,62870636594538024132477063),(1444,101167352111254),(1445,1144014920800567422),(1446,229255758520380),(1447,9408668240540165488790),(1448,72846082459336082153635976),(1449,127008492822678),(1450,6494006103054195196039),(1451,69825498357791),(1452,9408956497308086157471),(1453,100066027610166),(1454,126454307012669),(1455,109961632350269),(1456,140754602934335),(1457,1080973869852729385),(1458,77380661294708645384437919),(1459,14899396679),(1460,1148550411634647206),(1462,9408924972111030050985),(1463,12987016787981905764377),(1465,175926021627952),(1466,102762421323924269040902169),(1467,27808430103891370167140360),(1468,14647012062339038109700),(1469,123314603042287727034376258),(1470,12986944727639021322271),(1471,7140240110045289796707033200984080),(1472,1441214007192395808),(1473,1441184868859060241),(1474,12987016787981436035104),(1477,1819512527466668073),(1478,229254684647492),(1480,4464440867097980248089),(1481,1035908187637710969),(1482,36573843294899027950485529),(1484,1117018059497611305),(1485,1531277205727518788),(1486,1607840598483181641),(1487,12986944727088862855199),(1488,10330559504839942021139),(1490,4422030815271789737242769252040844),(1491,77077913344508114605703313),(1492,126454307217436),(1493,855784546394038422),(1494,62870636662092569238446220),(1496,139648446701596),(1497,3984965149814021455932),(1498,1117015316825890936),(1499,1153061707037786271),(1500,136354877923448),(1501,544992733543399456),(1503,53198639737299335484866695),(1504,62871559003799854209179781),(1505,252565460565896254307178815494),(1506,1932159145617375264),(1507,1076487319434092694),(1508,871608923411475773052359835680),(1510,4169419077553345962057),(1511,10330505466592283009046),(1512,1441185968370737169),(1513,1603406819253616707),(1514,1585320400853270560),(1516,1153061707239055519),(1517,229255758520412),(1518,122059079737503),(1519,100616455241791),(1520,4464580457792821952520),(1521,2271892347914856037619194541916176),(1522,2271892346101135253292025345753104),(1523,1966243),(1524,186923084324932),(1525,130857454854345),(1526,27985092685),(1527,30528956037008634526900255),(1528,140203907670217),(1529,1531276106215890964),(1530,1004402780917907486),(1531,139654083846256),(1533,25502122043),(1534,13577312604388730732585),(1535,127558852616355),(1536,1335320),(1539,17047142521),(1540,139648178266136),(1542,139648580919326),(1545,9408924972108949561510),(1546,104465886920863),(1547,1441178272192004127),(1549,1148544913472209071),(1550,12986944721041146249247),(1551,4464580495730469937225),(1553,881501563393400291938766487556),(1554,1589837195694014549),(1555,1396146123605008409),(1556,12544240884268098854917),(1559,12986944728737324933137),(1560,557139212270719285252192338054),(1561,4464621025928227135520),(1562,1080989266169765993),(1565,140202833658006),(1566,62870636653085369849487496),(1568,55616491367525793297211525),(1569,1153061705091580087),(1573,139649252007976),(1574,12544240884268099248148),(1578,1441182120549810207),(1579,9445881516150320652447),(1580,77380144799411770892746909),(1581,13577312602188096593959),(1583,544992733677461529),(1586,66525352976425),(1588,15436030019),(1589,11400556267444791484452),(1590,77380144848956864352092305),(1591,1013429776952729733),(1592,28991782972),(1593,1878056576125411401),(1595,1153061707239088283),(1596,1441205210763886623),(1597,238049972101145),(1598,127008962322567),(1599,127008492478599),(1601,2555846072391160698499912951996446),(1609,1148541614803345562),(1611,2695489),(1612,13577312605488242360361),(1613,208914457788469),(1614,72845344589573134576918664),(1616,9445746397711977652305),(1623,86871083065377),(1624,841887784256970507512711421961),(1625,206716307120201),(1627,67102725648525156399890567),(1629,1040457421293019305),(1630,631421964071222995437049077910),(1631,1585320401457225760),(1633,14295171096),(1634,136903425425432),(1635,9150292209824074612856),(1639,136897251409944),(1640,16710795288),(1641,3136225748696426610713),(1642,1071983720276615337),(1643,136353737015396),(1644,111225344864159682557190192),(1646,9150666049822886010953),(1647,17047535737),(1649,1819512527802261548),(1650,1585320401457291295),(1652,711654505246326809),(1657,549700692145365843807275499662),(1658,101167352037529),(1659,59243416400319521383055493),(1661,34156176199688194714189870),(1662,1441205211233591313),(1665,1148544913472086175),(1666,1441214007326769193),(1667,1153061707239112815),(1668,1878056576460955721),(1669,10773132750418941878293),(1670,175929444253741),(1671,12987016787982040080457),(1672,208914457518133),(1673,63140479985285328391709244904983019524),(1674,1441221702968401945),(1675,1441205211233648665),(1678,208914457780309),(1679,53199193144132843315757192),(1681,311994441502579288907440308268),(1682,1035941177416278183),(1683,1072087508048020365558646218760),(1684,1153061708313141407),(1685,1878047777884643353),(1686,4169292956418183430161),(1689,1531279404750774345),(1690,277331515939669825596911108140),(1692,122113314174699270501113888),(1693,1085469776657326242),(1695,2292174755704676234238832587186220),(1696,208914457813083),(1700,15089819494548301324294),(1703,9371648620262064889941),(1705,4503148070659668846165739286274198),(1706,12101532537847171063878),(1708,10939727924),(1709,9150409306713055330424),(1710,9150287705672744869909),(1712,4464580493529433210911),(1714,9150598491985956544632),(1715,9150598490336890331256),(1718,9150598493085333971064),(1719,4169419077552741883933),(1722,13577312604388730724400),(1723,1531270603892400133),(1724,127005942538375),(1726,14020570457037896982581),(1728,262471398990104467996261335084),(1729,12987016787981905371153),(1731,1040432130981879958),(1732,1265558228562255897),(1733,572007732358668317),(1734,34155733486838724182671377),(1735,13577312605488510992431),(1737,6752283041383941660822),(1738,1035942826683719814),(1739,3726625148993387438105),(1740,30528956037008634526957641),(1741,1012719580079089380498696445958),(1742,77077913344508114605678737),(1743,8412471985919958523928),(1745,74962108724252676436459620),(1747,18135842811238431282331656),(1750,41210530509533317509903960959219826808),(1751,1008892084880678937),(1752,228702579818544),(1754,10330361346455935041543),(1755,99136086609449551411879943),(1756,122113314206249756928679968),(1757,34155733495842075012571168),(1758,12986944727638283509791),(1759,89464347903039054343880711),(1760,74959046177398833338679416),(1761,140202431004822),(1764,85772108308513),(1765,508960090381336593),(1767,77379554490089513927573649),(1768,74958714018894321384390718),(1769,136354877866039),(1770,1842034377115516977),(1771,1026930677478531177),(1772,8412471989218493407262),(1773,1035953269560516713),(1776,4464440851152645595156),(1777,14905446626656480796713),(1778,101167352012950),(1779,122113314174700370012741664),(1780,11806353090425982754833),(1782,29318738738110273448755220),(1785,732933046185504256289761730598),(1786,4464580493529433210905),(1789,1261048029516054545),(1791,4464621025928092917785),(1793,62870046294216368882516103),(1794,544992733677486109),(1795,9150485859658302169097),(1797,100065759666200),(1799,262470492037476332793191866409),(1800,1002763471934451529142858489922),(1801,1441221702901375008),(1802,1441182120482775072),(1803,544997681345667104),(1804,126458870620256),(1805,122113314206249756794478624),(1807,10330415394599735599109),(1808,139651399491656),(1809,1603343596663906372),(1810,4464580493531446640672),(1811,1144000075715584033),(1812,1000292125659808751778978447392),(1813,9372026963314640625769),(1814,8855337975369738035254),(1815,9371981927318366920809),(1816,1026930677142986857),(1818,139653010104416),(1820,136351656697976),(1821,436900846606352444),(1823,1121476580557750356),(1824,20937633108370245921905882781511598110),(1825,1878056576058302537),(1834,1008893187614048289),(1839,71334740861516989099909253),(1841,12987079838376689000521),(1843,101167352037523),(1845,17614238573113873849913672600012554271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197c4688bf10d81 0x137446145598ab2 0x195446145598ab2 0x20a4720462f89ba) (w 0x17ac2fa8ad907aa 0x1e545c287cf1322 0x30d40ec866f0fae 0x1374461862f119e)) (q (w 0x231445d88c90d0e 0x20841cc88c1043a 0xf562ac88cd09ca 0xf5446884571896) (w 0x19bc5c687ce87ab 0x19544678dd708af 0xf5410e88c5087e 0x230a2acc3991182))) (q (q (w 0x31ca317c55909be 0xf5445f88c10896 0x1f3c10e88c50732 0x15bc31788cf0cde) (w 0x233c33787cf0f36 0xe641ea843f0c5e 0x1b32225c21d118a 0x8744628dd70b2a)) (q (w 0xf542258655917e 0x18be317876e8897 0x106e20d845d0645 0x32c4350c4e11041) (w 0x10fc3cd88bb1846 0x2af42ac88c30052 0x1f3c4d8821d118a 0xe6446086550cde)))) (q (q (q (w 0x80c46783d5117e 0x1b4a360c62f118e 0xa45f486c10836 0x112c21f88bb1192) (w 0x2af43eb8a7d0f36 0x1f3c4d8821d118a 0x231c10188cf0cde 0xe6446086550c5e)) (q (w 0x10fc2b983d5117e 0x1e6c10e88c50732 0x80c467866f0f9e 0xf5432a862f118e) (w 0xdc469586a0843b 0x156446183991182 0x80c467866f0f9e 0xf5432a862f118e))) (q (q (w 0x19ec262421d843a 0xf562da8dbe8733 0x249a21fc5431b9d 0xdc45c04127824e) (w 0x255c0ec8a708897 0x16a441545599072 0x70c3c1462f9062 0x1354417465586ee)) (q (w 0xe141b887831432 0x13b432f883d074a 0x19ee41885eb105a 0x1132350c3711699) (w 0x1b063db87af028a 0x95c24b840d0add 0x348c38882c50ed2 0xee46ba86111432))))) (q (q (q (q (w 0x69c1778bd117fa 0x347435086c1043a 0x1e6c4c887c10ce2 0x1f3c3ea87410e1a) (w 0xa5441a81ef0fb2 0x15e4313881f13e2 0x20c42f586551032 0x197c41e83a51036)) (q (w 0x69e337867b070a 0x11ec53f86731031 0xb6c1f580610832 0x32ec1088c7d04de) (w 0x26ec11c85bf19aa 0x2dcc55282df043a 0x7243a08a7d0fe6 0xaa43ec87d7037e))) (q (q (w 0x15e440d83210cde 0x20b22b7c65906e2 0x207c4f8856f0cae 0xe1432f883d074a) (w 0x1f3a0d3c8dd034e 0x16bc4dd456f91b2 0xc840d385b10b32 0x8e45218c12834f)) (q (w 0x16664188d9f0b52 0x8745f885b51055 0x20f446e859916da 0x16660d388390cbe) (w 0x64c308c5010cf1 0x364025878d05b6 0x12cc0f3869f0ce6 0x39aa338c819013e)))) (q (q (q (w 0xf2c2c6c58d028e 0x1edc4e8878c8cf7 0x1a8640c881f066e 0x1e541dc82e10cf5) (w 0x1f3c3eb87410f36 0x72c1b4866f0fb2 0x17a43dd467b9ac2 0x13b432587e3105a)) (q (w 0x20bc259869f0ce2 0x7bc350821d0cf6 0xe9440d8385106a 0x18542cc89f1052a) (w 0xbec46e86591062 0x20e432f883d073a 0x20ba338c81f034e 0x19543b885e9083e))) (q (q (w 0x19c45f8882a883f 0xbec20f88190e46 0x207c1ce83a3070a 0x237430a83a51036) (w 0x69c41c865f107a 0x195603b86be883f 0x19c61118239043a 0x9b233dc9f917a1)) (q (w 0x171469d820d066e 0x20ac338867b043a 0x107c3f981c917e2 0xe9440d839d070a) (w 0x207c32f883d13e2 0x23742cc81a71072 0x3584023882e883f 0x166446e841f06e2)))))) (q (q (q (q (q (w 0xe9440d81a71072 0x69e1c2865f107a 0x26ea20fc59511f5 0x20ea2ccc4050cc6) (w 0x142c47946719812 0x7ae0f587a88cf7 0x1a862bc850b0f95 0x23ca35fca5b1299)) (q (w 0x35f426146c18cc6 0x1c9c55489f50fd2 0x1b361b880fb0626 0xf2369c9e5131d) (w 0x1f3c4c887d90e82 0x87201ec7d70f2a 0x85410e427584ea 0x1c4609b8754842b))) (q (q (w 0x4ae0958135124d 0x162e2d683cd0b15 0x374a398c37714a9 0x33f440a47698802) (w 0x1e6442d874103ca 0xe3c0df8ce50e62 0x123c4df8c788edf 0x1dee0e5897f05de)) (q (w 0xb7c4ce8c9d1029 0x216c3a08c7919fa 0x1dbc67287310f32 0x72c1c7877b0a16) (w 0xf7c228897e8e63 0xc7c346868f13ba 0xe746bc89650bb2 0x240432c8339065e)))) (q (q (q (w 0x148c09a82490e62 0xf7e2a8887b029a 0x1d1c4b2850b17dd 0x154443d83df043a) (w 0x1c544b743df8a46 0xce459784d28bb3 0x2c00981491802 0x1da4269468d826a)) (q (w 0xf7c3468901026a 0x13844ac84db1296 0xd8209ac4e513d2 0xf7e58d8751187a) (w 0x252a346c66311e9 0x20c10e468f998a 0xdec28886848107 0x1d1e2fd864a8e63))) (q (q (w 0x2d3a138c2710439 0x249a3b4c1370672 0x31040878745108a 0xb9c38c476f8262) (w 0x9841da83bb0716 0x1cd4439438b9c26 0xf7443d477b9066 0x1dee3bd87350cc2)) (q (w 0x6ec14080b10489 0x1e361d28551040a 0x50c1d28c01066a 0x1fcc6e48a73066e) (w 0x72c0ed877b1432 0x198441d477b837e 0x1eee1ee883a8f53 0x12a4312888d0d31))))) (q (q (q (q (w 0x2d5406883010942 0x189602a804f013e 0x23a42598a3f002d 0x27c07088b68ffb) (w 0x1ea2070c28506fe 0x21423d4c83307ba 0x1384437481f89c2 0x1ef440f88218386)) (q (w 0x1da419c8281041a 0x1ea439a877b1802 0x218609b815a9053 0x1ea439a877b1041) (w 0x220609b87a89043 0x13c0ad810f103d 0x22043aa85e7048a 0x1ea419c88291042))) (q (q (w 0x25d23d4c1bf0ef6 0xe940dd875b016a 0x107441f82870a8a 0x71434381bf0642) (w 0x21ea143c7a9039a 0x9141d186fd0cc2 0x113220ec1b310e6 0x2e9237ec1931b3a)) (q (w 0x354180844d142e 0x207e04f837f01a2 0x137440f84731875 0x145c28e87f90942) (w 0xdfc04f853d0dfa 0x107419a89f1073a 0x217c3fb8149037e 0x1ea40e282870366)))) (q (q (q (w 0x234c2bb8870883b 0xf0c1ee88790bb6 0x2774157830110d6 0x2cc01b80d50102) (w 0x5c43681890942 0x145c28e851b13fe 0x2c00988730a02 0x34201bc09f06fe)) (q (w 0x370c2b1805100ae 0x13f40bb8d9d0192 0xdfc04f8037031e 0x6cc42f89f1073a) (w 0xc1c06b40138026 0x370c34a85630ffa 0x15411e86250a7a 0x4c19a805b009e))) (q (q (w 0x6fc0d987f7083a 0x4e14387a9038a 0x8dc385810910d1 0x37941988b4f0f6e) (w 0x4c19b875b135e 0x4e3d481c5050e 0xe94159875b0f19 0x214444d880b10de)) (q (w 0x7640ea81bf0026 0x4e3d481cd038a 0x4a01bc14310dd 0xb6c167404f8286) (w 0xdf43f586990ac6 0x26246ce818b0e46 0x14604d81130a7a 0x217c29e86230151))))))) (q (q (q (q (q (q (w 0xb6c183802e80ab 0x1c8c0c4869901c6 0x126463788e900aa 0x3844f880510a2e) (w 0x51443481130136 0x1fdc42f853d027a 0x7140098037009e 0xde0df87a903b2)) (q (w 0x4c01b8143107d 0x4e3d481c5039a 0xde0e681c31035 0xde01b8ce91031) (w 0x13e4c4861f0931 0x1460278c1b0e45 0x20ec3e387f3034e 0x6fc0e281c91802))) (q (q (w 0x4f429e80130406 0x50c09b8037028a 0x3844f8805080ab 0x217c43487f70226) (w 0x51401b80551036 0x50c09b853d027a 0x20ba028c013037e 0x15650c886f038a)) (q (w 0x14602881370286 0x763e481d30039 0x15e0e981cb107d 0x15c21c81c310a1) (w 0x37246d7882e80af 0x20b4238882a80b7 0x80c41d84d509ba 0x20c41bb80819072)))) (q (q (q (w 0x15140748659039a 0x2a6009803700b6 0xbbc26e8b951099 0x206442d8859167e) (w 0x16c2a280e90152 0x80c01b82b30446 0x1443d7821d0cb2 0xf3c24c40378026)) (q (w 0x5943cb80a30326 0x6dc6a98723089a 0xacc2a281f301d2 0x16e1d283811b0e) (w 0x26c4c4839d07c9 0x13e2268797009e 0x21b460f84dd10d5 0x21ec054c5010a36))) (q (q (w 0x5ac43440b38406 0x64c04f82931312 0x113439180b3031a 0x21c442f8241047e) (w 0x1964101887b1bb2 0x21c405481928167 0x1964101887b1bb2 0x27c4391809f063a)) (q (w 0x2cc19883350746 0x16c42f87f70f5e 0x4c0e281bf00a2 0x30ec2e387f88153) (w 0x99c5f88c590602 0x185442f82030a7a 0x1fdc054869f0c86 0x14402d87af038a))))) (q (q (q (q (w 0x402054c1bf0026 0x96c06d807107aa 0x20e4040804f05de 0x14f4111883100b6) (w 0x11b43ec870d0f9e 0x13b441684dd1056 0x904600823f0e46 0x87432c81a7066a)) (q (w 0x1ebc101883b02f2 0x69c3f9853d103a 0x2a441d881b0392 0x14410181bf00b6) (w 0x2d6201bc0370026 0xe9402a804f8406 0xde009803700aa 0x32bc40581c90871))) (q (q (w 0x2c44290844f0ce6 0x27744c5842b09f6 0x43c27687bd0bca 0x1a1c0df832100ae) (w 0x1d5439a81490f5e 0xce419785e7044e 0x14401b843b050a 0xdc27080130af2)) (q (w 0x2c7c12e821e806f 0xcbc19886590f7a 0x52460083390eaa 0x15e6578e5480a3) (w 0x1fd440581d110a1 0x21c01987550f7a 0xce40df811102b6 0x4dc27081491802)))) (q (q (q (w 0x2061ee895880e3 0x138401b895b0cbe 0xce45a188da8153 0x139c42d40b3821e) (w 0x43c083801d0166 0x74c038813709c2 0xf745d8885a803b 0x2ce05481d3006e)) (q (w 0x32643d876f1029 0x1d54197897d0fb9 0x1f619c815b00fa 0x15c5a089ab0fb5) (w 0xf7405980c900fa 0x2a40ed801d02b6 0x138419c8037037e 0x56a00ec071026e))) (q (q (w 0x72c428810f00a2 0x4dc00e81950386 0xdc0df833909c2 0x14601b8c08803b) (w 0x303202bc1c5003a 0x62202bc057006e 0x1c604d87330356 0xe6c3858b2f17b9)) (q (w 0x14fc3a28de5065e 0x38d202bc0570286 0x50c19781a703b2 0x7402b8055006e) (w 0x2040ec87ba80af 0x12e203ec01d00ae 0x128425484af0bda 0x44c04d802f1476)))))) (q (q (q (q (q (w 0x13ac35c402f816a 0xb240178d5b0f2e 0x2d409c813f0466 0x1c2017c3a1065a) (w 0xf746ad40718226 0xbc6ac872300e2 0x21ec0e2883a805f 0xdc332887c80e3)) (q (w 0x1c40e2820310e6 0x15c0df807d005e 0xd540384081803a 0x1f40178081107a) (w 0x6fc01b801d00ae 0x7240a1881a805f 0x1f6017801d0fe6 0xbc03e81430fed))) (q (q (w 0x1f61aa883c805f 0x15c00e80371076 0x35b40508e028103 0x14dc1cd8407009a) (w 0x13625988b10162 0xe6c38587b1124d 0x2ee2054c32f1162 0x21ec4c180a91686)) (q (w 0xbc04081c507ba 0x20ea017c03700ae 0x2ec202bc85b039a 0xdc0178081839a) (w 0x20601b80808153 0x7401b80a91811 0x15c01b807c8153 0x1f600e802f0152)))) (q (q (q (w 0x73442e82031751 0xbc054805700fa 0x15a017c01d006e 0x74017833b0102) (w 0xbc19d805700a2 0xdc3384051803a 0x1f6017833b003a 0x62a040ca791169)) (q (w 0x30c40898205013e 0x50c28b8169086e 0x2622054c53f0e8a 0x69405880970932) (w 0xc041bf853701b2 0x14fc102809f0966 0x197c40a40b389ba 0x20405980c9902e))) (q (q (w 0xcec00e8037037e 0x754028802f066e 0xca40da408180fa 0x29c00440b38372) (w 0x35206dc3a10736 0x240d481b11756 0x129c050887f01b6 0x1b3c5f385650d06)) (q (w 0x1440df851b087e 0xbc19d80370d46 0x2c405940098102 0x129c3cb81690a76) (w 0x10fc00484a90972 0x146c36789e309d2 0x2043518051037e 0x2601b802f0676))))) (q (q (q (q (w 0x14ec05980b10151 0x12a44c640a982d2 0x2f9c2f680a9094e 0x2594469894a8153) (w 0x337c4bf893b12de 0x140432c8bdd07fa 0x6fc0548543087e 0x20401b86a300a2)) (q (w 0x26004802f0676 0x344394808b0861 0x10fc0598165030a 0x22e2578543016e) (w 0x5940d888230859 0x28422c844d0316 0x22c2f684a70aca 0x6fc00484af0d06))) (q (q (w 0x2043518be700a2 0x32401b802f0676 0x754017833b006e 0xdc71a400980fa) (w 0xbc19d800912b2 0x3032004c07d03b2 0x24038807d038a 0xdc00e802f0676)) (q (w 0x7633088728013 0xa2453b83090755 0xde6328904805f 0x129a028c6af0e25) (w 0x307203ec5470a9a 0xdb413086dd16f6 0x2e7c36e40818396 0x120c24583890f2a)))) (q (q (q (w 0x19bc71282a90fae 0x22e17582e50396 0x2a6480867b1bfd 0x1944059c661124d) (w 0x1d3c6cd84288193 0x376a06dc4bf17d2 0x38e2c78e3117fe 0x1572074c7d30379)) (q (w 0x174c10e4101881a 0x4f6098888e8273 0x37a09fc1e51881 0x21c3f040df8d3e) (w 0x5e62d682be82ef 0x34d20c2c69f04cd 0x71462a41898bc2 0xbe147802e831b))) (q (q (w 0x307a0d4c20307ad 0xf045e141b18b52 0x6d600c85ba8367 0x172a0dcc50b0e9d) (w 0x77c3ff41c383be 0x7462d4841a839b 0x37b20eac5ef0c09 0x3e46bb41f383b2)) (q (w 0xc845008b4e843f 0x8f62e8821c844f 0x872120c2fd0439 0x83c10e425d85fe) (w 0x836106821c841f 0x872133c5cd0439 0x171410e42878b7e 0xa3e2e4821c8513)))))))) (q (q (q (q (q (q (q (w 0x872157c33f0439 0xbe410e42bf8606 0xb3e17b821c8593 0x872048c0910439) (w 0x23410e40938126 0x226044821c811b 0x87203fc07f0439 0xcf410e42138426)) (q (w 0xbde19b821c85b7 0x872119c2330439 0x8ec10e4235846a 0x8e611c821c8477) (w 0x872108c2110439 0x23c10e4217842e 0x98e131821c811f 0x87211bc2370439))) (q (q (w 0xc9c10e42f98686 0x9b6136821c85fb 0x872135c26b0439 0x9bc10e427384e6) (w 0x90e1248242843b 0x25a122c2490489 0x9241a740978492 0x926124834884df)) (q (w 0x1f7217fc50516f9 0x2e4c1e28797126e 0xc1e2b7866e8607 0xc261818651124d) (w 0x2f5218ec2390b11 0x1eca193c50b184a 0x198433187b9063a 0xf143c087970272)))) (q (q (q (w 0x19843b087b8866f 0xa243ee83c50f2e 0xcee15187971726 0x16ac19ec6570efd) (w 0x90e1688242867f 0xf342d48b9d0ae5 0x7d410a877f066e 0xd8c380810f063e)) (q (w 0x10dc21682f90862 0x136c3c381491802 0x3004202833685a3 0x2ac3c043438292) (w 0x136c3c382d10686 0x1f22168c6590efe 0x1e1c168850b09c2 0x13943c042d189b6))) (q (q (w 0x1f2433787cf1a12 0x136c3c385ab09c2 0xc0c3bf42d185a2 0xb460a48c0105a2) (w 0x1dfc0a48c010611 0x197c29e87888607 0x138418387c88687 0x136c3c383030b56)) (q (w 0x249a168c33b05a2 0x1e02168c2d109ce 0x1f1c6cb80b309c6 0x3243bf40b385a2) (w 0x197c0f840b38166 0x80c49385670612 0x9a433740c98f72 0x249c0f8c1fd0b56))))) (q (q (q (q (w 0x1f1c05987b90406 0x3243bf426985a2 0xcda059c0b304d2 0x3263bf85a901c6) (w 0x38e11c8289144d 0x198c33087b30f72 0x9a63cb865f0f12 0xf142c240b38166)) (q (w 0x1e243cb86150416 0x107c1cc8d2a8417 0x1e6c4d880fb079a 0xb4452d87c68607) (w 0xc2426f87c88613 0x38fc059c0b3124e 0x25840218d128613 0x7f43ef81791606))) (q (q (w 0x3ac19e817980f2 0x1db41de8de1179e 0x1f3c4c88aa90e1a 0x19bc3ec86e91c3e) (w 0x249c0598787067e 0xcde16887c70612 0x1e1c19b84d70f01 0xa2410543378166)) (q (w 0xcdc134420b8f2e 0x1f1c184892703b2 0xc24470433785a2 0x1fec32f820a8677) (w 0x1dfc2d4866f0f9e 0x249c1b8833b0cae 0x1f2426e87810612 0x2ce0598787066e)))) (q (q (q (w 0xd0c184c92707ba 0x1964064433789a6 0xc24059866f08da 0xc8c456877e8193) (w 0x13541f583c50f0e 0x55c0aa8119066e 0x1f643eb86e914fa 0x1f1c26e87810192)) (q (w 0xc2219bc30905a2 0x1f1c19b807904d2 0x13743c0426985a2 0x24563426984d2) (w 0x9a613483090166 0x1f3c4c887d30079 0x1f5c3ca855f08be 0x1ee444b820a866f))) (q (q (w 0x2cc184865f0cc2 0x9a43e482d10f8e 0xcee0f38b5085a3 0xcea19ec1d91775) (w 0x87219fc09b057e 0xb421a1c2390512 0xce01982631cce 0x1d74194820f04e1)) (q (w 0x33d204ac08f012a 0x22406c426385b6 0x2ba194c09d0482 0x45a159c2b3074a) (w 0xddc0cb4117857e 0x20ec4bb885b1aba 0x216c6ae8160832f 0x94010830e82c3)))))) (q (q (q (q (q (w 0x13a448d893a861f 0x1b744a584470882 0xd2649289771b02 0xd3e12e82c90525) (w 0xc44392879f12a9 0x32f21aac37103fa 0xdf60ee81310aa2 0x386a1bfc50b1935)) (q (w 0xf345d94399941a 0x14540cb439d8a2a 0xa2a0cbc85b124a 0xb3c5d6428b8c0e) (w 0x36402580d48743 0xc601880968097 0xcca06ac0290411 0xc521dec237028a))) (q (q (w 0x4a4168431581d6 0x5ac07241298266 0x4ce11c826281cb 0xc7a0b5c2bf04e9) (w 0x9d21e0c1110426 0x165463543c384ba 0x8441b8894f0622 0xc221e2c1f5041a)) (q (w 0x6ec0b281670172 0x2440ad40b9836e 0x25840fd842882cf 0xf6a0fdccfb0bde) (w 0x2da44a743d78e92 0xf96143858887b7 0x9b220dc07f177d 0x5aa20ec32d0596)))) (q (q (q (w 0x3ac189416b8112 0x10ae235895e883f 0x10b614482350c31 0x2462218c6611265) (w 0x127c30d864d0e8e 0x5c00882d0886f 0x5405940118036 0x2ca00bc019001e)) (q (w 0x209200dc083011a 0x23d447888ff0152 0xe9465e40838cda 0xb443940a98aa2) (w 0x245449989431066 0x1f5c37487950cc2 0x10ee57b866f0fb2 0xcc221fc3eb1aa9))) (q (q (w 0x51617b8237028a 0x3892220c66d0d4d 0xf2223c48f0a16 0xdc444f850b028e) (w 0x1f3c4c8844710f2 0x111e33787d70f2a 0xdc4285808b0775 0x1d04223893910d6)) (q (w 0x72045c66f0fb2 0x7bc57b808b0396 0x265469f408b8292 0x51c1dd80e90e86) (w 0x252443683710396 0x5240f7808b125a 0xb6c09b8b4f052a 0x26443ec874117ce))))) (q (q (q (q (w 0x19bc3eb87950f9e 0x238c16d8afd15ee 0x9d2045c8df0082 0xb4404683c10556) (w 0x1ef42eb81730e96 0x514142820d0cb2 0x2f9c39a87690e22 0x19b40c888e305f2)) (q (w 0x10ea045c08b0882 0x110402088df14ba 0x10a2045c08b0106 0x64626581739baa) (w 0x22a14cc29914a5 0x24413a408b8cc6 0x20041338215057e 0xcdc535421591ee))) (q (q (w 0x7bc33783710a16 0x1ef442942678292 0x1da43888659041a 0x342417c82a3042a) (w 0xddc218850b1082 0x99c285855b066e 0x19bc3e787d70f2a 0x22e0a481ef0116)) (q (w 0x82610486f70f59 0x22c183877b11c5 0x102c526408b8292 0x1a0451989330fc6) (w 0x196428583710cc2 0x4dc0b342159262 0x2a5c33080e7101e 0x8540df81db0a16)))) (q (q (q (w 0x24c431882db0cb2 0x22e53a86630116 0x20920b3c2f714e5 0x2e3210ac1d90012) (w 0x296c46e4267878e 0x28dc19b855a84eb 0x1f5c3ca8909055a 0x22e04584ee8547)) (q (w 0x237a155c47d1b79 0xab6270808b8116 0x1f3c33088871065 0x2bdc156c2ad0cde) (w 0x10ee33188e28817 0x1be175806f0c55 0x2d3432c866112b9 0x97c57b866f0f9e))) (q (q (w 0x19642d2895c84bf 0x1f3c33088f905ee 0xc7a220caf70cde 0x1964226896311ae) (w 0x23fc42c814505ee 0x19bc3e7879b0882 0x198c1bb836315ee 0x13bc218840b04be)) (q (w 0x826104825884bf 0xa0c2ce81851109 0x5c12f808b055a 0x2edc00840178862) (w 0x42156c69f11d2 0x1a7c34a440b816e 0x31dc1d444418a7a 0x145c4498c930c3a))))))) (q (q (q (q (q (q (w 0x11021d4c53d0d3e 0x9a2223c2a9070a 0x2d7418f870b0212 0x834330844706c6) (w 0x240b3802f030a 0x22c471814505ee 0x18c200bc01704be 0x5c14183e9030a)) (q (w 0x5e12f808b0d0e 0x37a017c61b0cf1 0x4424f861b0c22 0x1a7c0f08891033e) (w 0x198c00b408b8a7a 0x1ba4016401789de 0xb63eb87950fb2 0x307212fc4e5002d))) (q (q (w 0x5cc1dd42698906 0x36e41c983890102 0x1d045c282690e5e 0x1f3c4d888270fb2) (w 0x2063eb8795173e 0xb52141c1df101d 0x1c4a1f4c6a714ba 0x47c45286c71132)) (q (w 0xc34413821f1742 0x237a186c0fb0632 0x5a12fc25f04ea 0x137412f444789ba) (w 0x20212fc4ef002e 0xb0413f44598396 0x2b242a9801088d7 0x74c151447183c6)))) (q (q (q (w 0x1c6c17a42a3909e 0x834571831e88e7 0x148c19b80cd06c6 0x2f9c57c850b0ab6) (w 0x1e543e789b10c4e 0x122e00482f70fae 0x19ba24fc5cf10a1 0x23e4353848b8916)) (q (w 0x19b4313866112a2 0x8341e144a784be 0x2e7c22f827c8787 0x2fb43ca874315b2) (w 0x1f643e787d70e82 0x21cc285866f1c4a 0x13940b380091066 0x19844a8891511f2))) (q (q (w 0x97c00b8405094e 0x18ea253c6630082 0x12b668e8d75095a 0x129a257c66311fd) (w 0x196448f44a7888e 0x12e6253825f0c4e 0x13ae00b84e511b9 0x1ce43a1863904f9)) (q (w 0x2e7c672845f091a 0x24544ae8c25064e 0x164c4e5850b0cc2 0x59c00486590082) (w 0x12e4202843b0642 0x13ac00b825f094e 0x3c00a82d0802f 0x111c00b400f8032))))) (q (q (q (q (w 0x1b74287803c802b 0x76419e80e9052e 0x19bc3e789910f36 0xcac165826a802f) (w 0x5600a84ee8033 0x23d401ec56f1965 0x59e33188f111fe 0x4cc415803d1071)) (q (w 0x98c417403d802a 0x59c00a8239007a 0x24bc4758956807b 0x23c201ec03d14b6) (w 0x138470541678cc6 0x198c716425f807a 0x97e12f85dd04c7 0x69c26782390669))) (q (q (w 0x8e414385890266 0x9943ae833484d7 0xa1c36682170422 0x97c00a826b0472) (w 0x2d342708830842f 0x20e433787cf06e2 0x1f6463d891309c2 0xf410b89130cde)) (q (w 0x85e52d868c807b 0xc742bc84e50b32 0x5401e83f9051e 0x97c26e803c84bf) (w 0x33dc0b680c8807b 0x32740fa83c70022 0xafc0f28311097e 0x200455489c50122)))) (q (q (q (w 0x39c42087e90fc6 0x2a5c3c787cf0d02 0x23d4424867b11b2 0x198c1b88a7f11e2) (w 0x2da411c869d00ba 0x8e47058015007a 0x32601e801516d2 0x23d454d867b14a1)) (q (w 0x97e11c858682db 0x3241b8866302da 0x5401e82890c2a 0x2da411c82168193) (w 0x19b4064865d002a 0xb5447a40c9807a 0xf45f880c882db 0x185412f40c9802a))) (q (q (w 0xf402380c8842f 0x124c41c403d802a 0x19ec3bb40c99056 0x196447a8a631536) (w 0x173c42c426b8266 0x69c385849f0916 0xcb4489820b13e2 0x8e432c8e67028a)) (q (w 0x1a1c135808305ee 0x1a9c01e8015001e 0x2aec337426b8cda 0x19ec32c890714c6) (w 0x254105427d91ea 0x8e47338145065a 0x9ac147827d05ee 0x25601e80150d0e)))))) (q (q (q (q (q (w 0x196448b8a9b08ad 0xa2412f8bf111ea 0xf400a80950c2a 0x9ae50d8612812b) (w 0x77c04f824101b1 0xb2411a827284fb 0x198c04a42978512 0xb2601e8658812b)) (q (w 0x8ec03f814111c9 0x74438741418802 0xa410386f51962 0x7fc4d8825b14fa) (w 0x2c3c3e787d706ea 0x144c27088250cde 0x2c2c3f18d1d0cfa 0x2a6c4788a6311ee))) (q (q (w 0xb2e489804111da 0x214c42c85a50f9d 0x1c2c2e7866f109a 0xcb410589f1034e) (w 0x8e473381450266 0x244c34382cb05ee 0x25401e82c909ba 0x11c331800f002a)) (q (w 0xc7201ec095002a 0x5ca04ac3f9051e 0xe2427a852b0a1e 0x35846198e251776) (w 0x82e0e5848f0b5e 0x1f5c00b879504d1 0x37d433783890726 0x26e44168941123a)))) (q (q (q (w 0x72c105892d09ca 0x5411c8a5d10da 0xf44a48909128a 0x19b41b886a70d82) (w 0x54071803d127e 0x138400bc03d0d82 0xc4c58480d48593 0xaa44b586f70622)) (q (w 0x16bc1b881c5053a 0x26443ec8aa90e82 0x21b206accb30f9e 0x137449680d50aea) (w 0x8e44a48017128a 0xf4164882d002a 0x34a2164c03d0d82 0xb22165c69f0c2a))) (q (q (w 0x5e00a8017008e 0xe9c05a82cf05b9 0x213a11ac621046a 0x994416870b18be) (w 0xe1432c891d0266 0x27c417b8239065a 0xbdc11c832d0662 0xf400b8015001e)) (q (w 0x1b0200bc03d0d82 0x5c144861504be 0xaa200ac03d002a 0x38a200bc6451bc6) (w 0x5c1c483931716 0x2e7c28481470e5e 0xdc22c81cb1272 0xf633787d70f2a))))) (q (q (q (q (w 0xc4a117c22f07a9 0xb264b5817582ea 0x72c2d880810cdd 0x65402a87a08103) (w 0x296c272881a85ab 0xc461f88db685bb 0xc4e2918d0f1451 0x784054c1430151)) (q (w 0x2be0578334863b 0x2d82193c2b310d5 0x1d043368aa50d4e 0xcae2d8866f0fb2) (w 0x1e5404082dd0625 0x1042d8866f0fae 0x1a41f7841885bb 0x1394497831388fe))) (q (q (w 0xe244b586dd02ea 0x227c16e886f0726 0x1d041b883d1154a 0x29f44c887d91552) (w 0x1f3c4d888270fae 0x10f402085b10cde 0x15342a885470022 0x198c00a86870656)) (q (w 0x104040801485bb 0xe1468b881a8103 0x30ca195c69915e2 0xcac291855100aa) (w 0x101421280830c06 0xc9a041c01505de 0xc9e5a988f10286 0x20452d83e91035)))) (q (q (q (w 0xb52040c2dd0cda 0x21ba195c2ef10ee 0x19b4137832b14e6 0x1f6455486e90e82) (w 0x19bc3e789b1104e 0x23d402080150b62 0xb740408785105e 0xb763538a5c8103)) (q (w 0xf2040c6630101 0x25cc00a84e516c6 0x5a01ec08112ae 0x2a5435a831912d6) (w 0x47c03687411552 0xe0c5f087d90236 0x12ba00bc1c70cde 0x19b401e887905ba))) (q (q (w 0x2044ab83670102 0x20aa036c4e1007b 0x5d467d84dd0626 0xe244b581c5095a) (w 0x2e04413889f0726 0x264453e87c116e6 0xf443a08aa91362 0x1f643e787d70faa)) (q (w 0xdc417785b10cde 0x16c401e866f084e 0x2092040c06d002a 0x263c40d4175931e) (w 0x1f64554817514e6 0x19b41b8826f0cde 0x20403680150b62 0x13745b140818cc6))))))))) (q (q (q (q (q (q (q (q (w 0x177441c4175802a 0xf4040817500da 0x4dc4ec832e807b 0x125a036c3390012) (w 0x1dac1788af51aea 0x1abc14c829f054e 0x2434417886f05aa 0x1f0438686e905de)) (q (w 0x1d0402a8b810faa 0x10f42d8866f0fb2 0x1f64a9855100fa 0xbbc1dc84890ab5) (w 0x1f5c3ca87d90e82 0x20628585b10cde 0xa6600a866d0d4e 0x13944788b3919b1))) (q (q (w 0x1f0433182ef0012 0x19b4353866f0faa 0xa6400a85b1007a 0x198c01e8299042a) (w 0x240e58bf48533 0x1a9c0408663054f 0xf414c86870cda 0xb544374081802a)) (q (w 0x2e04353837514ba 0x254c486866d05de 0x1f643748741105e 0xbc604088de8533) (w 0x1a9c1988bc70d21 0x19ba189c339026e 0x20400a85b10532 0xf433683130012)))) (q (q (q (w 0xa66040868d05e2 0x1f643a0806d0d19 0xbc62d882ef0cde 0x1f2166c0970599) (w 0xf4040829905e2 0x206270807d802a 0x2e041dc837512d5 0xa6617781c50d5e)) (q (w 0x1ba43a0804111ba 0xbc62d8866f0fb2 0xc4e0408015006e 0x17ac1ba83930959) (w 0x20c45c083b90e86 0xa6441286590012 0xff461d432b85de 0x26443e0832a874f))) (q (q (w 0x1f3c3ea87410dd2 0x16c401b866f0fb2 0xf40208081002a 0x20c21e8c07d09ba) (w 0x206432c85150362 0x2a400e41b19056 0x23da1f4c3d10876 0xd342d283ef8cb2)) (q (w 0x16c433787cf0cda 0x23c40408015007a 0xdd469982c687f3 0xb1e1a9886b10e2) (w 0x21c202dc14300b5 0x196402d886b114e 0x19bc3e7879b07f2 0xfa41e880150b62))))) (q (q (q (q (w 0x1f426e803d00fa 0xfa604082bb00b7 0xb1c58a82230ae9 0x241dc8b8116be) (w 0xfa432c82c785de 0x1c344d889910f82 0x1f643e787d50e82 0x16c401b81b10cde)) (q (w 0xf440208081002a 0x1f426e805b007a 0x173c426405b8cc6 0x206c1c7832a8363) (w 0xee41bb881903c2 0x6fc41a82ef1702 0x1f643748741006e 0x1f543e087cf1322))) (q (q (w 0x492195c5b10cde 0x1b5c56b803705e2 0x55c06e80430d5a 0x37cc4098a2502aa) (w 0x1c343a0803703ce 0x1ba40df832b0ece 0xbc62d8866f0fb2 0x3b436d82ef045d)) (q (w 0x1e46f0815501ea 0x1ba43b3870d006e 0x6c42d8866f0fb2 0x6fc17886630626) (w 0x1f4040805b0656 0x1bfa0d8c015007a 0x8c409283b904ee 0x1b5c56b80430af2)))) (q (q (q (w 0x10c1ec86ad0e06 0x29ec0aa815701ba 0x79c6f98813144a 0x6fc3b3870d0e82) (w 0xa6416340dd8dd2 0x1045c08b5b0cb2 0x1c343748741006e 0x1f3c4c889b10fb2)) (q (w 0x16c433787d50f82 0xcac0d880dd0cc6 0xdc02d81bf007a 0x19bc3ea87c10fb2) (w 0x5403e85b10102 0x24e202dc07d09ba 0x1f3c41c84e51a12 0x196459f89630cde))) (q (q (w 0x16c4ab803d112e 0x11406d407d802a 0x22ac0aa832303a2 0x24e2040c079079a) (w 0x225453e808109ba 0x1f3c3eb86e91362 0x5d44b1866f0fb2 0x25cc49080090cb2)) (q (w 0x138441c80150aaa 0x12bc02d803d00fa 0x14135403d80b6 0xbbc5fe8d750c6a) (w 0x10642338c98800b 0x32f202dc07908fe 0xe144368a21015e 0x385c68281bf0396)))))) (q (q (q (q (q (w 0x1f643a0893f0d0e 0xf44a485b10cde 0xf4277407d802a 0x30cc272892c81b7) (w 0xe141d780af0a46 0x1f401e8949127e 0x2884159407d826e 0x1f432281cb10da)) (q (w 0x24fc343813701b6 0xf44a485b105de 0x19454a407d802a 0x5c4b580eb1a4e) (w 0x76470f87411a2e 0xdb433787d90dd2 0x50c1934065867a 0x1944368a210106))) (q (q (w 0x1a1c03e882d01b6 0x24fc4798909128a 0x1f043ec874105de 0x25242d8866f0faa) (w 0x20b2032c015007a 0x1d04032806d112e 0x23cc2d8866f0fb2 0x544a482ef127e)) (q (w 0x26542c64065807a 0x714539886c80fb 0x19b413783711702 0x23cc03284e1105a) (w 0x20e01e80151292 0x2c54057c4dd1259 0x2ba06dc3350446 0x36c08c815500f2)))) (q (q (q (w 0x20c00483b9070a 0x20b438686e905de 0x19bc3ec874109c2 0x252447980650b62) (w 0xf6331803d002a 0x1962a581690385 0x2e7c28481470e5d 0x4f427280ca8107)) (q (w 0x8bc272892e815f 0x2c0c11183da81b7 0x1394497806907aa 0x2a6416480db12a2) (w 0xeec41381cb00aa 0x1d043868aa91362 0xf433787d90f9e 0x1040ca8371002a))) (q (q (w 0x72c2858ada81b7 0x2fc449740dd86e2 0x167c2da895102eb 0x5406e803d01b6) (w 0x20cc2728b3081b7 0x139443540dd8b3e 0x16d406e804f1036 0x296c06d8385060e)) (q (w 0x6a446f404f802a 0x36c4378551070a 0xbfc2a4404f809e 0x1c5c57c8a9d19ca) (w 0xdd44d889910f2a 0x19bc5dd87cf0fae 0x19643da40db8396 0x19645f887ec81bb))))) (q (q (q (q (w 0x37600a803d01ba 0x1041c4839301b6 0x12dc68483ee81b7 0x2094098843b16a6) (w 0x2fd4432866f0f9e 0x1bec32341b18d0e 0x117c13f83470586 0x2b642b38375153a)) (q (w 0xcf40ec876717aa 0x1c34374804107f6 0x2be43eb87950fb2 0x1f3c4c88bfb1362) (w 0x892117c50b0cde 0x2e6c68e8025081a 0xb0c4d2825304ae 0x2a742ad827f08be))) (q (q (w 0x6c40048e25035a 0x1e5457c8bfb045e 0x1d0438689b11322 0x19bc3ec87cf0fae) (w 0x5401e86270d0e 0x13c06d80410a16 0xb52012c04f01ba 0x1b41dd882f06ea)) (q (w 0x254c48687410dd2 0x19644a740db8012 0x89633781b18b56 0xbec0ef809f0095) (w 0x2d4c40582450962 0x2c5412b892f00e6 0xd8414282230aa2 0x9fc0a18575057a)))) (q (q (q (w 0x6c406d886f0872 0xddc1ba836910a2 0x1f643a0870d0776 0x254c47a8009044a) (w 0x3c343804f004a 0x212a012c03d002a 0x11240c4404f826e 0x2e34335868480e7)) (q (w 0x9206dc50b1322 0xe1401e84410cc6 0x2c404382d0804b 0x6d40dd8471193a) (w 0x200443281310ea2 0x33f40e582a7042a 0xddc004884911ea 0xee41d981bf06e2))) (q (q (w 0x1a1c33787d90e82 0x9401e8015001e 0xe7c43241b18cc6 0x113c29b41b58eba) (w 0xa040e68521035e 0x219408780650386 0x8541538801036a 0x212447a8cfd0396)) (q (w 0x6fc1b883770012 0x1f643a083b90766 0x5400786870cde 0x1a41df41b5807a) (w 0x6c401281b48387 0x2da402e82428363 0x6c633181b080bb 0xea20dac3710d25))))))) (q (q (q (q (q (q (w 0x1b6400841cd833e 0x2d6c62c8441039a 0xee41d981bf0012 0xf434f87d90e82) (w 0x6c40da866f0a7a 0x36c20d8c663004a 0x940dac8d906e2 0x540d8859f12a2)) (q (w 0x3720e6c1b101ba 0x940e68175036a 0xf400a81b10b6a 0x5426e8b30804b) (w 0xf402380250362 0x2fec0394025804a 0x2644285837f171a 0x79405781ba80e7))) (q (q (w 0x237a057c551026e 0xb842b3862700e6 0xf433787cf05ce 0xb42039c015004a) (w 0x81429b8bc10162 0x376258874503be 0x157c5bf847d068d 0x1eac06d83b1153a)) (q (w 0x1c5c35987190ec6 0x26c457c850b17f6 0x37427840db9322 0x1420d8c00f0aa2) (w 0x6c443780518e86 0x19620d8c82f093e 0xdac340407380e6 0x85427288f0839b)))) (q (q (q (w 0x2e2c3b18b7f0012 0x2fec46c88951a12 0xbb4020850b01b6 0x1f3c4c882e705c2) (w 0x36e33787d70f2a 0x6c210ac421129d 0xb7c01e866d009e 0x1ba43a082e705c2)) (q (w 0x202c486866f0fb2 0x4c012801505da 0x179c42282448363 0x4dc087833903ca) (w 0x21bc4288051105e 0xe141d283a31c0a 0x202c10a80130362 0x1ba406d890d11ea))) (q (q (w 0x19bc3ec87cf0e82 0x5417682e105ce 0x104012803d0c4e 0x139413a407380e6) (w 0x2fec0c4867c8363 0x21ca10ac99117da 0x20cc07a805101ba 0x148c15284e51522)) (q (w 0x1e3c2af855b08be 0x189c00787390dc2 0x24544b482df007a 0xbb440782e705c2) (w 0x4c2858025002a 0x856285821481eb 0xb9c10a81b101e9 0x2cc44a888f905c2))))) (q (q (q (q (w 0x1cc2cf85b50b56 0x9401e8627002a 0x1ad41ec865a80e7 0x1ca07ac32111da) (w 0x36c00a40738cc6 0x198c012803d0c4e 0x92c034853281b7 0x220c07784bd082e)) (q (w 0x5d41f583710f9a 0x254c48689370cb2 0x29f43ec8aa90f9e 0x1c8c59041b18fae) (w 0x1c443b4810f03ca 0x21bc2a880dc842b 0x20bc0408051125e 0x140428a8851042a))) (q (q (w 0x254c48682df001e 0xbb440582e705c2 0x29f44d886e90e82 0x108400488950fae) (w 0x1f6401281b1129e 0x189c00a866f0f9e 0x37606d8073007a 0x253c06e8c1f02e9)) (q (w 0xf433780250362 0x1a3400a80db00e6 0x139441840db81b6 0x282c32c88970fda) (w 0x9406d824d0b56 0x16d40ba850b002a 0xf400a807301b6 0x12c24c82cc80e7)))) (q (q (q (w 0x79c451808b013e 0x2134025c4e10966 0x543368807086e 0xf434f802505be) (w 0x215206dc0730a7a 0x10dc330880f0096 0xf434f82df0cda 0x264429e802505da)) (q (w 0x54039866f0f9e 0x17ec146404b94fe 0x61426e804a81bb 0x1cc01e800f0876) (w 0x140401780108097 0xaec45185390a3a 0x1a7c40084e10966 0x173c415402f8a7a))) (q (q (w 0x9400a82ed01b6 0x5d6025865881b7 0x144429808b10e1 0x5d448888310b9e) (w 0x12c01784e10026 0x1f3c3a086e91322 0xb7c01e866f0fb2 0x9417382e105da)) (q (w 0x12e0398041002a 0x14543f98d9d1031 0x319460f80810a02 0xbb42aa803d0c4e) (w 0x26c43ec86e9004a 0x1f5c53e87cf112a 0x14600a80730cde 0x4c02884dd01b5)))))) (q (q (q (q (q (w 0x1084017818509c2 0x3c33787cf1322 0x54176803d05be 0x1cc020853d004a) (w 0x11c03940138096 0x612009c013007a 0x23e4499895d01ba 0x167c2da85ab008e)) (q (w 0xb7c00a800f0026 0xf4039869f004a 0x1d0c03e40138cc6 0xbe00984ee804b) (w 0x59406c80870165 0x29c25582fb0162 0x2a840dd8407036e 0x12e0ef812f08e2))) (q (q (w 0x9ba028c3890b19 0x1444368a730096 0x2fc4340892d0a1e 0xaa45dd838505c2) (w 0x2514007866d053a 0xa8c3e789911212 0x1e541b8874d1012 0x24fc01e802f0fae)) (q (w 0x5433787d90e82 0xe9402540738026 0x72c0ec886d105a 0xdc43a6880900e6) (w 0x1f643a082a3001e 0x5449f866f007a 0x9449640738026 0x139414a886d05c2)))) (q (q (q (w 0x20b43b4873500da 0x3c03988970012 0x1f5c3ca8909128a 0x24fc33787d90e82) (w 0x1922012c013002a 0x1f449685c30682 0x2eec255839305be 0x1d0c008829d0552)) (q (w 0x28842a685470396 0x185448489450d0e 0x1f3c4c8803d005e 0x1d3440487d70f2a) (w 0x1f643a0893f06e2 0x9400980150cde 0x2852039c01311e6 0x225c416806d042a))) (q (q (w 0x140400a8013001e 0x148c03980090ab6 0x1d043ca82a3004a 0x24fc33787d90fae) (w 0x96331801311e6 0x14e462c84370021 0xc0434f84dd03ce 0xc041a0864a80db)) (q (w 0x12cc29e8615019a 0x1a7c1b887651012 0x1f3c4c887d90e82 0xa4443680150cde) (w 0xf401288f3005e 0x3672039c013001e 0x28dc16f84b30c22 0x2f4415483b91012))))) (q (q (q (q (w 0x1d0434f8697070a 0x19bc3e789910fb2 0xa444368615002a 0x2401e8025005e) (w 0x14f400988f300e6 0xf2012c663004a 0x250c2da892d17e2 0x4c00a80250b3e)) (q (w 0x51c4ca87c28027 0xbfc3ec86e9179e 0x563eb8795038e 0x2294269843f0ebd) (w 0x2a0426940258232 0x1c72017c3eb0812 0x2243cb403d80ea 0xbfc0c8407380fe))) (q (q (w 0x136c00940818e86 0x24140408a288117 0x157465f8c330906 0x4a040c1d90a46) (w 0x59405940a789ae 0x28403f80890316 0x2ce15f8c9d0a3e 0xddc56f8511066d)) (q (w 0xf2066c7d70f2a 0x1f6455487a3083e 0x16426940db88fa 0x74c06640599a4a) (w 0x107c5848278819b 0x1e8c172806704fe 0xdc40ec833d053a 0x23c424780d511fa)))) (q (q (q (w 0x1d04476868711fe 0x135c70587d91552 0x1f3c4c884350026 0x1a34331808b0cde) (w 0x135400984d704c6 0x195c48940dd8026 0x82c52e881a825f 0x10433683710d4e)) (q (w 0x20bc41c81ef0642 0x136c26b81759056 0x21c20c8c01301ba 0x2c245e989d30416) (w 0x135c1b8865715de 0x26443cd83210082 0x2974009866f0f9e 0x6c606e866d0d4e))) (q (q (w 0x1d0c105c29d00f9 0x21e40ec88fd0582 0x6c449089390ab2 0x1d04190804109ae) (w 0x1e543e789910fb2 0x136c0c8866f0fae 0x19b43538a5d0026 0x35443741b181ba)) (q (w 0x29740d88957125e 0x10426b866d0d4e 0x4c0c880dd0642 0x135c097801309aa) (w 0x37600984ed0026 0x82a08bc0a1022d 0xe4c3a089910f2a 0x1f643e787d70712)))))))) (q (q (q (q (q (w 0xdc40e5866f1ac2 0x23b402088f110ca 0x4c26b86630323 0x1b2c23941b18d1a) (w 0xb0406d89a50e1e 0x23f419e80e9132a 0x23c4412837103b2 0x1d0447686270d0e)) (q (w 0x10d43eb87950fb2 0x37433787cf1322 0x136c0ca84d70cc6 0x284c14982950026) (w 0x3740d8842d0c2a 0x13b4346800f0876 0x195c48b40db8026 0x4c26b80db0363))) (q (q (w 0x14400e40db8cc6 0xa745dd82a90582 0x1f3c4c887d90e82 0x1f5c3ca899506e2) (w 0x10c419080410cde 0x4c26d805518d2 0xa0a00ec8df01b6 0x24cc41988550342)) (q (w 0xa4104856d0cc2 0x9fc4b081a31a22 0x1d045548991053a 0xaa43ec87cf0582) (w 0xdc433780cd1776 0x6fc0ca83210d0e 0x10426d80dd0c4e 0x6ec33680f10642)))) (q (q (q (w 0xe940098bdd0196 0x36c00e88df0286 0x374071801309ae 0x186c692401d81b6) (w 0x29c32b89308053 0x163c10b801d0026 0x13b406d80dd003a 0x7600984d50026)) (q (w 0x29e03c8d271bc1 0xf5a066c08b1c15 0x11f45c8875f02f2 0xbc4ca80e901d6) (w 0x2f3c6f08e1f15f6 0x4c25d837103b2 0x2aa438686e90b6a 0x1e543e789910fb2))) (q (q (w 0xbe00e846d0fae 0x11b43e78991086a 0x3340b388ed003a 0x2eea066c01309ae) (w 0xbfc3a189951c1e 0xdc440d8055028e 0xdc190804114e6 0x1d042da866d04de)) (q (w 0x11b43eb87950fb2 0x4c06684db003a 0xdc1908041005e 0x2a52017c01d019a) (w 0x3ac37488a51b6a 0x1f64173896b01ee 0x19bc19e8df5002e 0x195c3f6401783b2))))) (q (q (q (q (w 0x37600e801301b7 0x37400b8a7310d5 0x9bc017882b06e2 0xdc19080410cda) (w 0x7400980cd09b6 0x18a2017c01309ae 0x254c43780551c3e 0x11b43ec86e9121a)) (q (w 0x136c1378a73105e 0x19b41b8866311ea 0x76009802f003a 0x74066c4d7125d) (w 0x4c2768013005e 0xcca00ec01309aa 0x6c40c8402f8472 0x14f4009866311ea))) (q (q (w 0x376202801d0aa2 0x14f400984db02e9 0x3c606e8405003a 0x26443ca829d0b19) (w 0x1f5c1c983890e82 0x19bc6b087d90f9e 0x4bc009417586e2 0x30cc4908174825f)) (q (w 0x20443c4191838e 0x1f5c3a087950322 0x1a1c097866f0fb2 0x4421e85510a46) (w 0x104202854d0a8e 0x7407880dd0642 0x21bc06a89568103 0x154429e80f10102)))) (q (w 0x3741908041003a 0x3c602a81748103 0x136c07886570c5d 0x10f42a8853d0026) (w 0x742a685470022 0x3741908041080a 0xf183de 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1026874044844417049),(2,34714767395246564406351716789963214982360317935657),(3,10330559504839539302405),(4,12281348129),(7,163),(8,14631420108),(9,17114497145),(10,7646730893184152897996028905725956),(11,20106723629185686712460234978993889305),(12,3874408231249658874001166062125096),(13,689131016530862120),(14,17114579065),(17,77077913330977522031362210),(18,29963259092297552147254307873654371165153374953476),(19,13023815693936053395461),(20,77077913407562906093543591),(21,14610298719827592052777),(22,933438829734447711351652737049),(23,8523251547150365147176),(24,7379382258549992243241),(25,6752256019234743697448),(27,109959283499049),(28,1585320400517308441),(30,18610672720312785016853357644136726537),(32,876598),(35,140203907670241),(36,124824173590529663033212935),(37,347128061755895657863246313996675294830645),(38,2765620474207778852181455869713069750225002616),(39,104465886814260),(40,479135186863207427197262293568926741954591),(41,454914142919532576),(42,123155906756641),(43,1116978479696379937),(44,8486502186286790795399),(45,911223005000680860373295112217),(46,77077913371533558714646569),(49,10330320810210796642311),(50,631415614701629079690111230004),(53,4169459612148075929660),(54,42374172999982519535289850048545955881),(55,18777495556639119118030821365003771913),(56,1116979579208007713),(57,1080944184649654312),(62,58488181990136718437635641173608759327),(63,79723788034088),(64,9408920408027793104936),(65,8215247431306696700396243467370527),(66,262473513798528459466831339524),(68,79723788017704),(69,17114013817),(70,84121834528808),(71,110510113595432),(72,84122371432488),(73,110510650499112),(74,127007083388968),(75,7379382251952721133609),(76,277323052425788736680382013444),(83,8782582971305445128927976813232153),(84,9408920467958559670431),(85,454914145604149308),(87,631418940280758775539249127569),(89,40047314033869947483589748285824737320),(92,36889930966756450204000665196936855672),(94,8523179470862012244102),(100,72543961792978856905973784),(101,126457260597391),(102,123159597285448),(106,299615645572504675338739245081),(109,959376679913725993),(110,1148517968658374709),(111,9408924968811891384480),(112,428375616455404435738861903924),(113,1148550411634270248),(114,842259452048605331),(116,1711421190822133792),(120,77073485549387747185385496),(122,1002816060207582233216747094020),(126,62870636581019528467644549),(128,106389051217816168805171209),(129,572010483016966175),(131,84122639949876),(132,86321663205428),(133,1080981019094589574),(135,86321931657268),(136,84122639835188),(137,86321663090740),(138,436895897126084633),(139,72845344517513890466168872),(142,122406174453910658544091140),(147,5030587293579843824550280906702968),(148,100615582834820),(149,1116976830361927800),(150,6789117975588439728263),(151,1148549859797573737),(153,127005875183656),(154,631424380373024951038085365812),(156,132506789158952),(157,1116980128896811128),(158,140201021399193),(159,6789108968389319204997),(160,1040418934828884008),(162,100614374064168),(163,12986944720490987782175),(165,32154218092820564943392167222132992806042644660230),(166,1148554259388268664),(176,386601978054487695099226113023435073650719),(177,257520848017045989606123896840),(179,109963377582152),(181,72846340749784110129520680),(182,8264961083722648961077),(183,999920078253678749),(184,102815008718995),(185,279806488733480985624857493553),(186,20106723629185687081453670395971633183),(187,7231862353554964619397),(188,34714098604281454777340731317363161720595004145668),(190,519972560421519405021911862392804667146284),(192,67102393467518591308046478),(193,13577312602189103489072),(194,9408924968809408069794),(195,4169419070954866417681),(196,33853944789819433645621292),(198,1441182120549802009),(203,74959156884874426858741845),(204,2287666498711490576404),(205,38386973855492673059938324),(207,123709756268701),(210,72845418376549429549342860),(211,860288144343244824),(212,1148544913606688958),(213,557121078272726585324201902213),(214,1711543786435616800),(217,30830744697985379854360582),(218,436895897260302384),(220,277330608765622217464292589584),(222,436900847008841760),(225,2150158272886700121074967832051721),(230,208913383776309),(231,436900846605934617),(232,812125239503877955159625072648),(234,812186592932053344499106627633),(245,13318932063474063417350),(246,10330613552982870097937),(248,4464566976132877197337),(249,3578947599866506952724),(252,10920940921525658525704),(253,3434468586316445828822235464749584988288204806),(255,126034354072502719557902372),(257,2040039),(258,67102135271651103913255057),(259,10773132750418941878276),(262,95118829191208),(263,95118829854760),(264,125905692565544),(265,90718635196456),(267,9408924972660920082472),(268,2287666498711490560008),(269,8707908163810150654085),(270,8560081975006121230376),(271,1531270604227944453),(272,229253879308365),(275,1148519072331563158),(276,2150190453584585897409895756611588),(281,100617059360808),(282,9408879905323732836392),(283,100616522227752),(284,127005875298344),(285,127004801294376),(286,136905372803112),(288,97318390079528),(291,1035927981531652230),(292,1116994424627699753),(296,1860056472475123774),(298,983009018693486852242999001106),(300,14021164867862984564780),(301,1878056575655550996),(302,132503030833192),(303,1071984270166646824),(304,1842030525804879918),(306,131953677492356),(307,229261395632213),(308,12987016787981033013279),(310,8560118009300832780328),(311,1116994422614433833),(312,8560118003803140194344),(313,8560118009300832550952),(317,486442091774648345),(318,62870525909568882736169000),(323,128108608659496),(324,132506789404712),(325,111225344855152483705151561),(327,128108608430120),(329,102266259734690),(331,8892371076208741384232),(334,1711543783818371104),(338,277331515718223329419927584784),(340,544992733677715488),(341,12986944727638216351775),(342,9408924968810817503391),(343,136901614297128),(346,4503239674595318867594980774559892),(348,8744747577974843482260),(351,132503030603816),(357,1148550411634614431),(359,97318524297256),(360,9798992004),(364,1814684250760838246568048957738652370049526488246761095172),(365,101717107744808),(366,9408956502255888425119),(369,3579082721601572380689),(372,34156213174242234534854688),(379,101717106917416),(380,101715093651496),(381,1085469776657268881),(382,136901613223976),(383,1585320401255530527),(385,126034317179014572138733593),(386,55528357437472),(387,544992736026730549),(388,80273342496888),(389,4239531210942131875874112527179829),(390,254447438494006092497924071497315575320059724110684169),(391,227799103071303192964608630789),(392,99136086636484343516962823),(394,1387137824704372755),(396,11807303344999421444116),(397,4685968442362444513312),(398,77077876473539612107858077),(399,846777896022474804),(401,99136381775375726545518600),(404,7674624745369370665000),(412,101717107744820),(413,72846082459334432886194312),(414,4464580493529298894873),(415,72846082373759442292351016),(417,72846303851798961427906600),(418,139653413011480),(420,29963549163962198378827363185670013554639554027545),(421,1116994424628510773),(422,1116994424628510761),(423,1085469776657268776),(424,122113314269300151107788832),(426,454910296507981865),(427,3136216726102398369804),(428,1116993323036246046),(430,66497266479428222669914165),(432,77075441242078467832651828),(434,279255616047022100),(435,8855392002071988019253),(441,122113314269304002955354144),(446,77077876473520369043742873),(448,1040435979809448071),(449,4464580457792821968916),(453,123624471543818437576171552),(456,136905304825968),(458,1031444175261311109),(460,1000289707807971365236871790612),(461,860288145685758111),(462,32644834507272615811842077),(463,1148522919883980959),(464,62870599701049876713406504),(467,1148544913673674902),(470,257515709381282286892631638024),(478,855785096552177704),(480,6936804518167793008680),(481,72846340749789057327202344),(482,554649429729438163734647873576),(484,99135754568062822179741766),(485,1603338648727167049),(487,9408771827179080376470),(494,2039860),(495,42374030941390697243467870422810296372),(496,279807093602250689957939453977),(498,1040457421292879912),(499,1026937276964864197),(505,5030428807029197617490431284813844),(506,4169419070954866647065),(507,9187559496188326322229),(509,1026874047059009561),(513,1035941177416278150),(515,549700692145365843257385468049),(517,981896879624298639),(525,53198639737299335484858408),(526,574461306762619307909094588456),(529,1445708812404367385),(532,15053020595190753755202),(533,9445818463005751959728),(534,132506654728232),(535,69826236604464),(536,126457259958344),(537,136904230830152),(538,25502244917),(541,15436529785),(544,140203907621054),(545,127007485845654),(549,1441214006722633760),(550,1080950232232017972),(552,9445818464106941358256),(554,119998431797099967476572166),(561,240188780329932554224498057238),(562,69288301455047769355612546311119028268),(565,311992928758686608703602655262),(566,206716306792489),(567,7637744768020833730696),(568,631411082262823192958776557713),(570,4169419077552741883936),(571,14647043593583743614985),(572,72846562295392469364818062),(598,4237642502142462221483859180451749910788030508),(613,53171270007002193323556708664186495001),(616,136899398893592),(620,628948499187645027067890147348),(630,1744948),(635,176477790969924),(636,31434358922440823179313160),(639,3579051200253008257044),(644,12986944723789791436832),(652,1148538315798208669),(666,262472306053458110236139733022),(667,72845455256526777952116878),(672,77077212143019243320066193),(688,4300336354627565161153965176488072),(698,140200014823583),(701,2292174759029480479085294728192020),(703,122059079737491),(704,3726679198787596525600),(705,3726679202636424093713),(709,30528956027997586175893521),(715,3394583752918440575008),(721,279245718563242001),(722,126037305605606505513033780),(723,136904230862944),(734,940931147427753928962494341152),(736,262473817284443030977853595673),(746,1265567026333163540),(748,136354878374008),(751,881497936615941439803562860549),(753,279808000370424893023302664236),(758,1080987620459790493),(760,125732454690528032190963780),(762,1585320400853270553),(763,4516380041378720476204405846529788135864631328),(768,9408924972660719100111),(772,1261048029516038161),(773,13577375657532561621039),(774,38386863116468792336965664),(775,1445738495661514760),(789,262463237929012188375112933380),(790,3136216737647471829014),(795,1261038134314082312),(800,279245718563225617),(810,31434764813860839572635665),(812,1876020),(825,62870636653085369849487502),(826,38387453493361539474243616),(827,3726571094801333297157),(829,954863183070994486),(831,123159597318240),(836,1441214007192264721),(839,116556286296088),(846,132506655170767),(848,1040448070208987229),(852,1751936540138848260),(853,8052809881137044388154088483897365),(855,983009019136208714960300400665),(856,3449113),(857,1751958533056086060),(858,1823994134176776196),(859,3318039),(861,229254349103172),(862,569512871704852527901645709457),(863,9371900821841197309977),(865,11843318661460032880688),(866,14899789847),(868,3318025),(870,8560320664681557958681),(872,139650191573113),(873,3394583748519789797396),(874,154487558414404),(877,19949268407121976427069444),(878,262470492037476332793191841836),(881,2629913),(882,1153061703883440287),(883,3514649),(884,3547417),(885,27808430103891370167156744),(886,8052809881137044388154088483864581),(887,3547421),(888,10330559516384881221654),(889,229254684647444),(891,3252517),(892,175924880547857),(899,169335864131637),(900,3481897),(901,828757449729155124),(902,3547433),(903,14352044320389790793794),(904,100617059246132),(905,1783483730447679532),(906,136351656640615),(907,1819512527466643500),(908,1842030525603495980),(911,152464114477134587713712420648475194359824),(912,229252201357332),(913,851275997957562420),(917,3383607),(919,14942340130748496445506),(920,1711427238538682397),(921,846777894210412596),(922,1148518520964980788),(928,3547457),(929,175925820129311),(930,87421711704116),(932,3252549),(933,84672664199220),(936,631422264347052794260856381492),(939,3481929),(940,99135643779503741924089881),(943,14610298737421724516418),(947,10330559509787811454981),(952,6510067741),(954,229254349103124),(961,59377789141024),(962,8264825944947502260245),(964,1143994578694602878),(965,139654621216888),(970,3514721),(973,3416421),(974,3449189),(975,3481957),(977,933473888841448434629234335752),(978,122408425186410819356295234),(991,46525129998359798907724407845826060313),(992,3481969),(993,2150158270771006118226982751887364),(994,139652204798036),(997,116556286443604),(1000,54504352009753509686708428981869551624),(1007,89464237222577360865640473),(1016,1319590975911280644),(1021,1878056573977665577),(1025,8456708163),(1026,1117012568181407864),(1030,56494056013012216499012573018158317572),(1032,262474118076966323544475885574),(1043,186922681524277),(1051,127558852468871),(1056,1585320401322975249),(1057,88556251396616849887117316),(1058,6789122479188067098759),(1059,693321382779867144933582512148),(1067,10920940892388331790341),(1072,6789226065828122886280),(1073,139654621610104),(1075,122604002762782),(1082,10330559527381406785553),(1089,27984830484),(1093,277318820447446740839849852944),(1096,77380144799411770892738717),(1098,229254953082957),(1100,175925014814737),(1102,139649050722388),(1104,339227006414595908330892869664),(1105,77380144799411771899355281),(1106,14647012049144898576388),(1108,2213857015963857444884),(1109,99135643833552435346219033),(1113,9150490359409638965264),(1116,207263646523417),(1118,9371972920119111884869),(1125,89464532510094128935411720),(1130,4169428086951825285193),(1132,229254684647477),(1142,1491011),(1143,9372026978707803414633),(1150,1441205211233689625),(1157,9371972920119112179817),(1159,8412616104406569263134),(1164,9150634525732254580777),(1171,1116972980930379896),(1187,14610298739071461736514),(1200,169328750534692),(1205,1783483730783207455),(1212,72845898136035275568423069),(1214,76773836985477766535348371),(1218,29319845686869884097708052),(1221,6383316631413488566420),(1224,3416445),(1225,34155881083315909804130336),(1226,1585320400316342304),(1227,486442092378890272),(1228,2213825479221123923988),(1229,544759509646406076895413289100),(1231,3383679),(1232,169328347684889),(1234,311992929939422357805041467422),(1235,38387453493361538668937248),(1236,140203303690447),(1240,3416405),(1243,8486502186286790926483),(1246,2892097),(1248,34088417525792),(1249,67102393472023290916814995),(1252,270245117921886240),(1254,67101249760377172994998414),(1255,1751958533391613983),(1259,1873550777474744352),(1263,3416373),(1264,31435650181015183831539720),(1265,959367336615452819),(1267,382843355278901268),(1268,10268639304),(1269,2924885),(1272,1148522920622260386),(1274,3514709),(1281,209460992057364),(1282,50581561843732),(1283,53329870954521),(1287,15348200033265623105584),(1288,50581696118816),(1289,1148548761762881695),(1294,3449161),(1296,1004419273592569886),(1297,257520848090832965900962103304),(1300,1004412676522704926),(1301,3449129),(1302,25503309884),(1303,27985150012),(1304,23690182716),(1305,436899746759016480),(1306,544992733543440404),(1308,454914145604149301),(1315,72845197002109745213046920),(1317,435579043897361968613270922093486078681105),(1323,169330495365145),(1324,187472437223449),(1325,53332018634777),(1327,20669964308),(1328,50583239565337),(1331,27985150005),(1333,436900847075950624),(1334,67103463518287554891948182),(1337,140200082071711),(1342,3514697),(1343,5704687645),(1346,1531279404817883209),(1347,99136086609449551411879944),(1348,122416283436329225825755142),(1351,4169419070954866450457),(1354,1787965337157812228),(1355,6174449684),(1360,77077212197062438848536726),(1362,1441214007326711849),(1364,3547445),(1365,257520848017014461657402974216),(1367,3579091739247865233428),(1368,175926021627936),(1371,279807698175895011507852148768),(1372,4169450606599229636625),(1377,1445711011897843785),(1381,29319845686869884097691656),(1382,13577312602189506150448),(1384,186930197864468),(1385,139653345689684),(1386,154487558414356),(1390,3394583733124747935764),(1392,1531274456545304595),(1393,186926976696405),(1394,10330505465492771381255),(1395,175930383753248),(1396,34154368198067297917779976),(1397,4169401060404647919648),(1398,136903425556564),(1399,25502253109),(1400,1148548761762848927),(1401,10330415389651463372805),(1402,89464975092337560468619289),(1407,175925081907225),(1408,508962288934756377),(1411,508962289404780617),(1414,101167351906367),(1418,89464347903039054343880729),(1419,89464679944432381115809817),(1422,227806659411078104409348145160),(1426,1116993323036344440),(1429,486442092378890271),(1438,99135754568056224505733137),(1443,62870636594538024132477063),(1444,101167352111254),(1445,1144014920800567422),(1446,229255758520380),(1451,69825498357791),(1458,77380661294708645384437919),(1459,14899396679),(1460,1148550411634647206),(1463,12987016787981905764377),(1466,102762421323924269040902169),(1467,27808430103891370167140360),(1468,14647012062339038109700),(1469,123314603042287727034376258),(1472,1441214007192395808),(1473,1441184868859060241),(1474,12987016787981436035104),(1477,1819512527466668073),(1484,1117018059497611305),(1487,12986944727088862855199),(1488,10330559504839942021139),(1491,77077913344508114605703313),(1497,3984965149814021455932),(1498,1117015316825890936),(1500,136354877923448),(1501,544992733543399456),(1506,1932159145617375264),(1508,871608923411475773052359835680),(1510,4169419077553345962057),(1511,10330505466592283009046),(1512,1441185968370737169),(1514,1585320400853270560),(1516,1153061707239055519),(1517,229255758520412),(1518,122059079737503),(1519,100616455241791),(1520,4464580457792821952520),(1521,2271892347914856037619194541916176),(1522,2271892346101135253292025345753104),(1524,186923084324932),(1525,130857454854345),(1528,140203907670217),(1529,1531276106215890964),(1531,139654083846256),(1539,17047142521),(1540,139648178266136),(1546,104465886920863),(1547,1441178272192004127),(1553,881501563393400291938766487556),(1555,1396146123605008409),(1556,12544240884268098854917),(1559,12986944728737324933137),(1561,4464621025928227135520),(1565,140202833658006),(1569,1153061705091580087),(1574,12544240884268099248148),(1579,9445881516150320652447),(1581,13577312602188096593959),(1590,77380144848956864352092305),(1592,28991782972),(1599,127008492478599),(1601,2555846072391160698499912951996446),(1611,2695489),(1614,72845344589573134576918664),(1616,9445746397711977652305),(1625,206716307120201),(1627,67102725648525156399890567),(1633,14295171096),(1635,9150292209824074612856),(1639,136897251409944),(1640,16710795288),(1641,3136225748696426610713),(1643,136353737015396),(1646,9150666049822886010953),(1647,17047535737),(1649,1819512527802261548),(1650,1585320401457291295),(1657,549700692145365843807275499662),(1661,34156176199688194714189870),(1665,1148544913472086175),(1667,1153061707239112815),(1668,1878056576460955721),(1669,10773132750418941878293),(1670,175929444253741),(1672,208914457518133),(1674,1441221702968401945),(1679,53199193144132843315757192),(1683,1072087508048020365558646218760),(1685,1878047777884643353),(1686,4169292956418183430161),(1692,122113314174699270501113888),(1696,208914457813083),(1700,15089819494548301324294),(1703,9371648620262064889941),(1705,4503148070659668846165739286274198),(1710,9150287705672744869909),(1712,4464580493529433210911),(1714,9150598491985956544632),(1715,9150598490336890331256),(1719,4169419077552741883933),(1728,262471398990104467996261335084),(1729,12987016787981905371153),(1731,1040432130981879958),(1732,1265558228562255897),(1733,572007732358668317),(1734,34155733486838724182671377),(1735,13577312605488510992431),(1737,6752283041383941660822),(1738,1035942826683719814),(1739,3726625148993387438105),(1740,30528956037008634526957641),(1742,77077913344508114605678737),(1745,74962108724252676436459620),(1747,18135842811238431282331656),(1750,41210530509533317509903960959219826808),(1756,122113314206249756928679968),(1757,34155733495842075012571168),(1760,74959046177398833338679416),(1761,140202431004822),(1765,508960090381336593),(1768,74958714018894321384390718),(1769,136354877866039),(1776,4464440851152645595156),(1779,122113314174700370012741664),(1780,11806353090425982754833),(1786,4464580493529433210905),(1789,1261048029516054545),(1791,4464621025928092917785),(1795,9150485859658302169097),(1800,1002763471934451529142858489922),(1801,1441221702901375008),(1802,1441182120482775072),(1803,544997681345667104),(1804,126458870620256),(1807,10330415394599735599109),(1808,139651399491656),(1809,1603343596663906372),(1811,1144000075715584033),(1813,9372026963314640625769),(1815,9371981927318366920809),(1818,139653010104416),(1820,136351656697976),(1821,436900846606352444),(1825,1878056576058302537),(1839,71334740861516989099909253),(1841,12987079838376689000521),(1843,101167352037523)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c07884db1035 0x222a078c01d0aa2 0x2eec3a1829d0726 0x1d041b881751ac2) (w 0x19bc3e789910fb2 0xb0423e871e82eb 0x2eec14e855d037a 0x219c1b880551bea)) (q (w 0x10f42a8853d0d0e 0x1042a685470022 0x20431380dd0642 0x26443ec87410292) (w 0x1f5c3ca8c2f0f9e 0x3c400e85230cde 0x3ac08f814a8323 0x52e0e3815702aa))) (q (q (w 0x1f5c3ca8c2f02e9 0x9620bac1c70cde 0x1b9c4c8873f053a 0x1c3c0a587ab0dc2) (w 0x16a42ae81470822 0x52e0e38371037a 0xa7457783930311 0x1d044c888fd0e86)) (q (w 0x6260e387990f1e 0x52a0d0c6571221 0x16a40d085a90312 0x189c008843d02ea) (w 0x64432b890e8297 0x148c00980f10296 0x742a685470aa2 0x3741908041080a)))) (q (q (q (w 0x136c417414b8102 0x5d600e853d0026 0x18246fd80f71149 0x25ac4e7871b05ea) (w 0x1ba44c883bb053a 0x1f643e783930e82 0x7141b8866f0552 0x6242d4867e8313)) (q (w 0x52c486886f02ea 0x742a8853d0026 0x189c06e83210082 0x20600984ed0102) (w 0x13b206ec6570001 0x21c2078c01301e2 0x154421a801502f2 0x2aa43868405006e))) (q (q (w 0x387c5e787cf1322 0x195c07587d90dd2 0x16d4078866f1bc2 0x374009801d0102) (w 0x20400980f103b2 0xdc43fd867e802b 0x4c276866f0f9e 0x14f400a80810b6a)) (q (w 0x8a44084015803a 0x215c1a9829f0586 0x2e0458a8af50772 0x2066f085b505de) (w 0x1c6438d8b7b05e9 0x2eec1548393139e 0xdc43a1829d1496 0x1f3c4c887d90e82))))) (q (q (q (q (w 0x19bc3eb879505fe 0x3c626b8a2881bb 0x4c04584d71055 0x3742ae408b802a) (w 0x148c33787d70f2a 0x15342a38011087a 0x241400e86871452 0x10c206ec015126a)) (q (w 0x163c0978167042e 0x4c26b801501ba 0x5e1b8801681bb 0x28a406d8935120a) (w 0x7404580150d0e 0x4c06e84d70026 0x1a1c0e380f081b7 0x37406d84ec81bb))) (q (q (w 0x5400e80130116 0x4c00a80cc8117 0x56045801d0a7a 0x337a00ecd4f1299) (w 0x4cc603408b802a 0x30240458015019b 0x4343c440db802a 0x545fb40dd820a)) (q (w 0x41616d886081e3 0x2f5206bc40b01ad 0x2694080410d88fa 0x43426085030986) (w 0x209c00a897b005a 0x142407d87cf1362 0x2f8432f87d70f2a 0x35a016c66f01f6)))) (q (q (q (w 0x1f1206bc1df193a 0xb600a80db005a 0x388206dc0150f89 0x1af2016c015005a) (w 0x8dc02f839b0482 0x3740a080b1077a 0x24409882db020a 0x128c008405f801e)) (q (w 0xafc64e80d701bb 0x205c02f86d08203 0x6fc0e581db10fa 0xb432f8015107a) (w 0x389a02fc02d03b2 0xb402f865f002a 0x240c099883c805b 0xb432f80151c5e))) (q (q (w 0xb606d866314b6 0x2dc29b854f19e5 0x3c0ef81430946 0x155c1c5842880bf) (w 0x106206dc525090e 0x2d9c082c4130386 0x4dc291852501b6 0x4be11c8c14821b)) (q (w 0x55a0a5c39112fd 0x22944d886b1043e 0x36e40f987390e76 0xd94397875f02e6) (w 0xc5a0b3c0fb03b2 0x1ce445289df0402 0x1b7413083bb1332 0x120c5bd875f02e6)))))) (q (q (q (q (q (w 0x338a0bac1d901f6 0x1ba455480f50632 0x3d46dc41798e82 0x2e20c8c7410dd2) (w 0x3c04d809f073e 0x1840ef81008137 0x2e63048157102a 0x2c05f80fd03d1)) (q (w 0x2fe0ec8cd08017 0x259a07ec6650f95 0x164466b41a18cae 0x330c4a541a392de) (w 0xb4c16b83348363 0x12ac04480d30016 0x2944cd81e9057e 0x2f1439f400b801a))) (q (q (w 0xe144f888fd12f2 0x1b72052c00f03b2 0x1d041f687431132 0x205470387991446) (w 0x25e423d84ab0aba 0xb440728293052a 0x29419a8233046e 0x131c4b285950016)) (q (w 0x25dc2aa86570992 0x24ec0ec8149124a 0x151c0a6852310f6 0x25bc00784cd0a9a) (w 0x29635581988017 0x177c0a3875f004a 0x1e6c50e86b10f2a 0x23f439c873b0e7e)))) (q (q (q (w 0x764282850f06e2 0xfb429588a0804b 0x83c36e803b08fa 0x5bc01182950146) (w 0x24944bb8e5f100a 0x16419a4023801e 0x26dc0118b250612 0x1a6430d863d0c7e)) (q (w 0xe141c983890d2a 0x131c4b28595004a 0x24944bb86570992 0x21ec49d896f03b2) (w 0x216c0d885d90016 0x1414285894b0a22 0x2292005c5010a1e 0x1d7c052811b0dda))) (q (q (w 0x1cfc3588795028e 0x7641b888fd0e76 0x2bc401485748047 0x260c2a88bdd0aa2) (w 0x2e4c185d90016 0x8c1c7825f1201 0xa2449d892512ee 0x15b45e440258c2a)) (q (w 0x2de43c1875f0ad6 0x1e541368223064a 0x1cfc0fa872b143a 0x2ac44e087370e76) (w 0xa60ec867706e2 0xd2c01483850351 0x24944bb85551202 0x15d2014c2890292))))) (q (q (q (q (w 0x195c4b280290472 0x21ec2a88a13069e 0x24ec0058615004a 0x143c4c181b109ae) (w 0x3c285894b0a0a 0x11ec5ef89a68017 0x17f4228864f0c06 0x960a18523176a)) (q (w 0x287420a85690831 0xe1447e87830e76 0x22440a8491182a 0xc24107834300c2) (w 0x942698c7f07d6 0x364c32b825d12ca 0x240411c89e30286 0xa2466181d90cce))) (q (q (w 0x21ec1b8893b1772 0x135c012c00f16ae 0x155400586870d4a 0x142c4a5851110b6) (w 0xa2c3a481d48017 0xbac0b9896b07da 0x1d0450e87c10776 0xe243cc87910f26)) (q (w 0x148c68382e88053 0x9a42ae8cfb02e6 0x25bc0d1802880b3 0x2964a5892512ee) (w 0x8e434a84cd0669 0xe244808059014a 0x260c1c2838f0726 0x24944bb81030046)))) (q (q (q (w 0x7644bf848f06e2 0x1664a5893b1986 0x180c32b806b12c9 0x11a40b9406b8d2e) (w 0x3444566855d0c66 0x26443e087950bd6 0x1cf439f896519ba 0xe1455886570e72)) (q (w 0xdc4492897700d6 0x330c0ec897f091e 0x335a035c5511276 0x4bc1c287830bd6) (w 0x260c33389011772 0x76402c887b00d6 0x25fc4a583711986 0x252c00586a709ae))) (q (q (w 0x1554285850f0a0a 0x8c014855c8017 0xa62cd848f06e2 0x132a02cc6690cf5) (w 0xe240b98cfb0d86 0xa4011852b0726 0x143c347859b091e 0x24244a287cb0a0a)) (q (w 0xabc53940298a16 0x21b43e5894d00b2 0x252405f892d0052 0x199400586530a16) (w 0x2c329850b0f96 0xa4271800a8053 0x18b408e83988053 0x1ae316812301f6))))))) (q (q (q (q (q (q (w 0x21b401183851885 0x24244a282af14e6 0x143c02c80a58d36 0x194c4a6892d0a0a) (w 0x194c3e58cd10a16 0xa6285800b0052 0x2c014865301f9 0x2e00584e30a16)) (q (w 0x104c23b83ed0ebd 0x1b843a98ba102ae 0x316c07581fa8053 0x55c31d8183008a) (w 0x1ac43e08a87162a 0x1cf44ef8a1d1456 0x2e046dd87390e76 0x16cc177848f15d2))) (q (q (w 0x1660ec807906e2 0x1ba42318e1f0c55 0x1b743cc847d0a56 0xe241c981d900a2) (w 0x7dc4e440518046 0x25dc1b8805105ce 0x278205fc1d9124a 0x170466b40d383ee)) (q (w 0x21ec07eca731202 0x25dc0a4826f017e 0x2b943ef8cd6817f 0x2f3c0ab80eb0db6) (w 0x249451586b11c3e 0xb9c2fb410380f2 0x2b9c1dd83511c26 0x199c081873b0f22)))) (q (q (q (w 0x76405f898316ae 0x24ec492897706e2 0x2fe4a584d71986 0x168403c80d300a1) (w 0x2514484892d10da 0x2f62028c6530f96 0x170457640d38d36 0x253451080d30cf6)) (q (w 0x24b402c8367032a 0x52428589451212 0x1f2c33285050ca6 0x141405f80510ca6) (w 0x138c005850b0a1e 0x142c2878505017e 0x141405f8ccf0016 0x2e005850b0a1e))) (q (q (w 0xb42028c5511a05 0x5d202cc12d027e 0x120c0b383930712 0x34e2a880d2817f) (w 0x40e32984df127d 0x1b8c5c1411d8016 0x365c2d3412f90ea 0x51e41784e3125e)) (q (w 0x54a0a6c2031c31 0xf1410e80610d8a 0x80c4a8892f0d7a 0x297c39386e7105e) (w 0x24c52341538f0a 0x27c20d824702a6 0x97411e820303be 0x202c43a843282a7))))) (q (q (q (q (w 0x297c39386e702a6 0x15443728c5701a6 0x3c34d882f0f0a 0xcc4111857c82a7) (w 0x6e422e811908c2 0x1e9c01481510c12 0xc0c2ca83cd0dc2 0x19444a784e3125e)) (q (w 0x15433488f5055e 0x5344ad815310de 0x144c2838957028e 0x80c4a8890d12a6) (w 0x602014c82f0f0a 0xd74149839f016a 0x15600781df1542 0x20bc0148b010b4d))) (q (q (w 0xa6273800b023a 0x2d625084a90021 0xa208ec39719a5 0x1454428402989be) (w 0xa4005810309be 0x40e26a894a8053 0x51e014800b12b2 0x5361dc86e3108d)) (q (w 0x9f435e857f00e5 0x54e00782050482 0x2f720b3c0291771 0x1374026805f0806) (w 0x1360f0853f0286 0xcec2dc821b012d 0x27c02685fb0162 0x12cc10285370602)))) (q (q (q (w 0x259433388151202 0x137449d8d97025e 0x2c4ac853f03c2 0x9bc1b881471076) (w 0x3ec26c800f0052 0x51c1b886871076 0x67c6b3404d8052 0x24ec09780b1902a)) (q (w 0x14fc0f0856509ba 0x13740a6412f86e2 0x4bc43d8071072e 0x1344bf86a305de) (w 0x3ec00589590a02 0xa4343883b028e 0x1fe03f82d0809b 0xdc440a8d8910e9))) (q (q (w 0x117c0dc412f9276 0x1d4c3f784150d16 0x368a0a6c3711a56 0x180c0a683c7079a) (w 0x63c1c282b70c92 0xb441f58165182a 0x27c269803300c2 0x81411c827d0652)) (q (w 0x14fc49289770286 0xafc25980c11276 0x4bc0b381410512 0x2c4ac81e109ba) (w 0x20ec0a386270a02 0x38e4007804d0052 0x20ec07d84d90052 0xa40a383710d0e)))))) (q (q (q (q (q (w 0x24ec69680b08067 0x14fc0f084dd0aca 0x3ec00589590a02 0x25fc1b8883b028e) (w 0x1a1c01480330d46 0x21ec038811c8067 0x20ec0a383710066 0x224400840338052)) (q (w 0x1360f080df0d3e 0x7844b780a90e29 0xd2446580048153 0x24ec03c85b300b6) (w 0x15e4492897709ba 0x1f043ab87090a0e 0xe1c55487e90e4a 0x277c39c8aa5071a))) (q (q (w 0x29cc480897f14ae 0x14040cf804d0152 0x14f4137883b028e 0xcc4c1800b12b2) (w 0x54c38a40058052 0x24ec69688151ace 0x25fc0f0883b01f6 0x14f40cf804d06e2)) (q (w 0x28b422d405b92de 0x2a6008813b072a 0x8442ff8ad10aed 0x27d43f480a900aa) (w 0x28452b87271552 0xa1c6b389a90022 0x3ec02d8d2d102a 0x24ec1fa896506e2)))) (q (q (q (w 0x67c026897f09ba 0x1404002883b0a7a 0x25640198983028e 0x4ba002c00b0052) (w 0x14f441d84dd1b3a 0x5440378156809b 0x1ce437083b50776 0x24944bb893b1106)) (q (w 0x13741b8883b01f6 0x21ec038804d12fe 0x51c0198983000a 0xa400589590a02) (w 0xce0488116800b 0xa44ac84e10009 0x145408140058016 0x1442d800b12b2))) (q (q (w 0x365406840058052 0xb3c68f400b8196 0x136285894c8053 0x1f4202accb717b9) (w 0x1cc202dc7090eae 0x195c4b285eb1406 0x2b2a037c37b01e6 0x24ec40a8e070922)) (q (w 0x1b841878af28153 0x3cc1b7877500d6 0x2c4037894a8163 0x7644928977000a) (w 0x2baa058c97f1076 0x764002893b06e2 0x5e2060c95912fe 0x26143cc80270246))))) (q (q (q (q (w 0x7646e584951b06 0xe8414940d181f6 0x26c550847b04fa 0x7c013813b0abe) (w 0x37e00781df0aa2 0x2b743be81230321 0x157c24189a517e6 0x3ec0ec8b850ab6)) (q (w 0x1bc409180f48207 0x1e643a086e91b72 0x2b72081c1d90206 0xe341b6871316f2) (w 0x37c081806b070e 0x3ec0ec8925032a 0x25fc06888151306 0x22cc1f9800512ee))) (q (q (w 0x252c07d866701a2 0x2c442d80c109ae 0x20ec0ec8977000a 0x1e3a035c95912fe) (w 0x20ea058cb6f14ce 0x252a037c97f00de 0xdbc079806f0da6 0x156a037c83b000a)) (q (w 0x1e641b98b850f4a 0x34637386e90e7e 0x1ec4d8878f1b05 0x1adc092800315c2) (w 0x2032001c03f0d92 0xdcc39c89b1043e 0x55c378803f0006 0x66c07d81d901a2)))) (q (q (q (w 0x2032001c0fb03b2 0x9e3c780271362 0x205423d827d080d 0x1840138d830abe) (w 0x2b543788157007e 0x140ca81430aa2 0x260c07d8901124a 0x2e7c05f4027801e)) (q (w 0x1ee0ec8b850abe 0x26c4378830d02ad 0x1e3c3a086e91552 0x9c43d807b0f32) (w 0x135c4a580fb0006 0x304202806f10b6 0x25dc002897f00d6 0x256441d81d9124a))) (q (q (w 0xdbc0028a048007 0x9e41d885b01e6 0x2e2035ca5b1295 0x22a4370887b0a32) (w 0x157a037c3710e42 0x1cfc3cc855b0b7a 0x1b8437386e91322 0x4ec04d81a480f7)) (q (w 0x35c05980890022 0x2ce15f851903be 0x21ec1c785270045 0x2054291847b0166) (w 0x21042ad855f132a 0x7644928977000a 0xdc403780e71462 0x76400286671306)))))))) (q (q (q (q (q (q (q (w 0x24ec4ac806b12b2 0x1a1c352802480df 0x9f4102402592b2 0x674291847b10f6) (w 0x18447e855b0abe 0x5440ab87390f1e 0x1ec1b880a90e42 0x3c002892503b2)) (q (w 0x205423d80b28153 0x154400288410abe 0x7340d6846a8167 0x1d044c888fd0776) (w 0x65405987990f1e 0xdc40ec8977000a 0x67412a40b39306 0xaac17f80230ebe))) (q (q (w 0x76403d855b132a 0xf431581548047 0x23f41dd81ad0726 0x1e643c787411322) (w 0x3ac059887b0046 0x1ec05480e701ee 0x25dc002802506e2 0x189c4ac81d9124a)) (q (w 0x1ac03789011276 0x20ec001802712b2 0xc26b806a8007 0x55a001c9591076) (w 0x1449d807900f6 0x20ec26b81d9124a 0x36a012c00312b2 0x29ac3f4847d0e82)))) (q (q (q (w 0x9e1b886811466 0x1401380fd1305 0x24ec0ec892512ee 0xf63a18d38804f) (w 0x1e6408f87410d6a 0x1ec1b88023179e 0x1449d802710f6 0x135c0ec892512ee)) (q (w 0x9407b80eb04de 0xe00189591076 0x1aa012c0fb0ee9 0xe4ac883b0006) (w 0x2f2013c0cb17b9 0xa4a02ac1bb00aa 0x3c391406b801e 0x2a600789f080df))) (q (q (w 0x1d42059c00f16c9 0x3c15a40b9801e 0x2fe007839a817b 0x354a060c00f06c1) (w 0x3c6c940d1801e 0x36e007840681af 0xe7a06fc00f0409 0x3c17d40f3801e)) (q (w 0x40e007818481fb 0xf7a08bc00f0dc9 0x3c00c411d801e 0x48e007834e8033) (w 0x192092c00f0839 0x3c0254065801e 0x1354530894a801f 0xe41d8003000a))))) (q (q (q (q (w 0xa013c0270375 0x1394001404b89b6 0x51e0a48cc2825f 0x32c2278dc31009) (w 0x252a06cc0cf01b2 0x53642d804b14fe 0x54e00181331c71 0x59426980cb1399)) (q (w 0x26c457140cb8262 0x136c4a580050f1e 0x59e001809102b6 0x33c66381af0179) (w 0x904237841b01b2 0x6c6e588150136 0x15441c280f30196 0x140ee837d0262))) (q (q (w 0x2f64bf814d0006 0x59a067c48f1b19 0x366001814d03ca 0x25fc0028b0d019d) (w 0xc09b82db12b2 0x4dc16d80d9102a 0x142af86691202 0x25fc247896f0006)) (q (w 0x2f443d81cb1276 0x1c5205ec95910c6 0x25bc0a6837d074a 0x11544b540cf8006) (w 0x2e041dc831106da 0x1e443a089b1143a 0x72c2af87990f1e 0x136c4a580cf10f6)))) (q (q (q (w 0xc4bb8925000a 0xbbc49d848f12de 0x256443180bd12fe 0x2ed45368804817b) (w 0x1e3c6938774819f 0xbb40ed88410f32 0x2a06cc5a100ee 0x40404d8dc30836)) (q (w 0x2e2a88aa10246 0x3ce24881db1465 0x6c1b8800b102a 0x77409885510196) (w 0x218c49d814d000a 0x1244519400b8006 0x201200dc3710396 0x27c64e8dc308de))) (q (q (w 0x205404881e50d7a 0xb6c113825d0036 0x21ec3348901026e 0x25bc0a680050016) (w 0x2e00188631276 0x6e096813f124d 0x6c12483a5015d 0x2a5c06c80e7102a)) (q (w 0x1409885510196 0x218c49d896f029a 0x2c00184db1296 0x28bc39c803c815f) (w 0x384201ec3710396 0x28741e4816301d2 0x1e441f880691322 0xf404186b50f1e)))))) (q (q (q (q (q (w 0xdc454b80ef01fe 0x1684057887b0396 0x1426d894b0016 0x25bc0018977124a) (w 0x13944ac80bd1276 0x2e00184e10006 0x2592034c40109a5 0x1a42918bcd07ca)) (q (w 0x2a034c4010476 0x3742057c98302a6 0x140a6800303ca 0xe3c0178900817b) (w 0x56443d80bd070a 0x2c0a6800303ba 0xc2c2278126805f 0x26c13e846f096a))) (q (q (w 0x272205eccc70482 0xbcc6e58993010a 0x2f2042c37103b6 0x3fc04288150122) (w 0x2cc4808295152e 0x14028855105ba 0xbc057814d12ee 0x136c4a580690d4e)) (q (w 0x24ec4ac897f0006 0x72c519402f8016 0x141b8802f10f6 0x256449d897f091e) (w 0x1e643a08ab0805f 0x24040e5838f0abe 0xbc098813710f6 0xc002897f091e)))) (q (q (q (w 0x3ca017c9591276 0xfc0f5405186e2 0xc9420984150b6e 0x99c2b3872d0ea6) (w 0xfac11183c707ce 0xac423d8b690aee 0x9f44b28dc3056e 0x28e404881010ac2)) (q (w 0xcc04d8471070a 0x2a5c0738051102a 0x2a84216812300d6 0x140ee80af0aa2) (w 0x189c2bc814d124a 0x240449d89590512 0x252c005802f0266 0x2ac2017c00309b6))) (q (q (w 0x72c1c788d90e72 0x136c4a5802f10f6 0xc099890112b2 0xe3c508402f8016) (w 0x4c443d83710396 0x140998901005e 0xbe4ac800b0006 0x2adc3c9860300b5)) (q (w 0x123c03b81db1082 0x2a92019c2ef0b66 0xfac1c28419192e 0x1840b2813d036e) (w 0x260c0ad801b0aa2 0x123c19086670492 0x4c40a681dd0b66 0x2874086403f8006))))) (q (q (q (q (w 0x1fa43f185290e82 0xb744c186811c76 0x39c077803f1202 0x25dc4928371152e) (w 0x136c4a585b3091e 0x25fc0018033102a 0xce002800b12b2 0x157c3cc87410895)) (q (w 0x14019887b0396 0x24ec4bf8959091e 0x4c40674033805e 0x24ec1aa802e807f) (w 0x154402e89c280a3 0x199c12489830036 0x5340ee800b0642 0x105200dc0030262))) (q (q (w 0xf1c23d8105049e 0x134c2bb864f07d6 0x13cc0b485fb1316 0x25dc5da880501b6) (w 0x17e4636405b85be 0x5da02dc2df00b6 0xd7449384530e0e 0x193c07e830102e2)) (q (w 0xfc2fc84ab0142 0x2aa402d81b5070a 0x1a0473186a50fd2 0x3bc09881dd0d0e) (w 0x23643c787530d3a 0x205400d8901106e 0x2a5c073837105c6 0x51c4a5800512b2)))) (q (q (q (w 0x2c2dc8003029a 0x15441d2800e8017 0x6c480800b1306 0xb8c4b280e7102a) (w 0x51c4a58051152e 0x534001800506e2 0xcc01789591276 0x23643c780828017)) (q (w 0x24ec4bb8925007a 0x14025894b0396 0x2c43d802f12b2 0xe097800309c2) (w 0x388a005c143004d 0x3e1e684c513d6 0x2c200dc6510005 0x9e00183f7000a))) (q (q (w 0x9c00d80c909a1 0x2984496401b8006 0xc41580050ca6 0x1e14626401b8036) (w 0x194c0014027927e 0xce5308942805f 0xcc3328a611299 0x80c00283450406)) (q (w 0x3a019c02f0006 0x254449f894f0f0a 0xf6101865109be 0x258c1e68a590989) (w 0x20e44a4865101f6 0xc002802f007a 0x137c497402f8036 0x6e00d8003005e))))))) (q (q (q (q (q (q (w 0x6e00d84e70005 0x6e00d84e30005 0x23ca017ca5b1285 0x296c496403d82da) (w 0x1554334803c807f 0x1e3c08d8022807b 0x1ec1b8872102a2 0x3a4052404b83b2)) (q (w 0x1e3c3cd89910796 0xdc402580eb0046 0x24244a0886d0b2a 0x34c101802f03b2) (w 0xf452d83210082 0x80c328803f005e 0x1d0c5c540518ca6 0x1e6435a87411a4e))) (q (q (w 0x3ac5e78023023e 0x21b4025807b01ee 0x251403c81d91212 0x168401e83fb01a6) (w 0x144328803f005e 0x6c01986530406 0x9a00dc0050006 0x24fc4a7892f14b2)) (q (w 0x6c328865309be 0x20c200dc003000a 0x20b441586511472 0xc002801b0ca6) (w 0xc273800309c6 0x160eb80628007 0x1a7c1d288910559 0x5a472f88048037)))) (q (q (q (w 0x25c15c818b006a 0x2dc19d8d650062 0x7841808673013e 0x8e406b40238966) (w 0xbe0438dc0804f 0x11bc01d83e30969 0x904194809d041e 0xce2f68dac8063)) (q (w 0x4200dc5450035 0x22403f4035893a 0xf633180028077 0xfe61785230f45) (w 0xc2025c65f0005 0x37c03982d10216 0x205c63f89e303be 0x354026868910fa))) (q (q (w 0x30cc42e852306e2 0x2aa40ec8dff1342 0x240c33787d90e82 0x38ac4c0897112f6) (w 0xc01e84050096 0xc71a80030cc2 0x2fda018c0031812 0x1f640ec80a705de)) (q (w 0xc01885b508da 0xa018c0031c6a 0xc00a80311812 0x14645c894c8063) (w 0x32cc01884d50096 0x8cc19640318006 0xc00a803080b7 0xc407880028063))))) (q (q (q (q (w 0x17600a8c088063 0xa018c0030062 0x124401f406180ba 0xb449f403f83ae) (w 0xc1c4ad402d8006 0x18e0018013129a 0x25c2034c0151205 0x387c16c407b802a)) (q (w 0x1e420280370b6a 0xc5438687df0dd2 0x11b43ec8aa903fa 0x5443e40378006) (w 0x1e5403a803e80ff 0xec40b403f8fae 0x19bc12e803f0686 0x2274485802713c6))) (q (q (w 0x101400a814310ba 0xb401e80690cae 0x1ec2028a0714b6 0x544ad402d8006) (w 0xb6001802d0077 0x28d201fc2110d99 0x9c07d803f1216 0x1a426a8143129a)) (q (w 0x101401682cb007a 0xc03d828906e2 0x369c20789e6804f 0x2b4c07d86cd03ea) (w 0x24a44bd81891216 0x9c03f81c5002a 0x1ec31384050512 0x682013c3710006)))) (q (q (q (w 0x18c4ad81d9006e 0xc01e80150b6a 0xb426a8050805b 0xc013846d002a) (w 0x25ea013c04b0062 0x1984013402d802a 0x9e001805d0006 0x259a018c7c30a69)) (q (w 0x71460b4037802a 0xd62528034807f 0x2532028c0151279 0x296c001801509ae) (w 0xc025802700a2 0x1d6009894c80bb 0x198c034809519bd 0x14401d84e90026))) (q (q (w 0xc013805d0096 0x1a626e805080bb 0x1fe013804b0006 0xcf401e829d1905) (w 0x1d041b881d911fa 0x2aa44b087cf1322 0xc2d5866f0fb2 0xb432b803703fa)) (q (w 0x7c4001403d8006 0xf400986be810b 0x5c001403d8006 0xb432b80370b56) (w 0x5e01e80031006 0x7b45ea852b0549 0x94370878f155e 0x45413d808506f2)))))) (q (q (q (q (q (w 0x4c4a6804d01f6 0xc01e81c7002e 0xdc40ec8e16802f 0x1fc01d80170006) (w 0x12c02e8003004e 0x1ec066801780c2 0x15e40258003002a 0xeaa012c0030116)) (q (w 0x399c072832f0466 0x136c32f8062804f 0x5c2708003002e 0x139432f8050805b) (w 0x9401685b5002e 0x5e27680038006 0x1962012c00307b9 0x198c6e9402d8006))) (q (q (w 0xf6603878a806f 0x12e00181df0239 0xc7a026c0030e15 0xc08340518006) (w 0x186001811080bb 0x1ba031c003040d 0xc399406f8006 0x216001873480ff)) (q (w 0x2043c0030e89 0xc3a540018006 0x25600180b88117 0x308a04bc0030181) (w 0xc084409d8006 0x2860018338813f 0x1132052c003021d 0xc2d240a78006)))) (q (q (q (w 0x2c60018112815f 0xbe2059c00305f9 0xc07040b78006 0x2f600182128173) (w 0x22060c0030269 0xc17b40098006 0x32e001820c8193 0xf02066c0030e21)) (q (w 0xc1e140cf8006 0x3560018d0a81a7 0x19206bc0030289 0xc02740658006) (w 0x13e0e486548007 0x185c05d83ff08f1 0x2c416840bb8a86 0x226044833e8163))) (q (q (w 0x256203ac0751295 0xa404b403b8076 0x1cc05a809b04fa 0x6ac2a0402983c2) (w 0xa413e813b012e 0x21c29e8073016a 0x20f2014c19f03c2 0x3452039c83b0026)) (q (w 0xd64197409b85de 0xee205ac385072e 0x1efc35787430056 0x36632f8e388057) (w 0x197c06dc0171295 0x4c4043805881c3 0x72c0ed887b102a 0x14342c14059814a))))) (q (q (q (q (w 0xb4423d8b4681d3 0x39c02e806109fe 0xafc04881e302b6 0xd7c065806a80c3) (w 0xb4402e808b00a2 0x13405f405d819e 0x50c043832f05a2 0xb42045c0d70192)) (q (w 0x79409f884512fa 0xc09b80a1014a 0x1844bf40bf819a 0xeac07488d5102a) (w 0x1bc1ad83cd10b6 0x139402e896f1276 0x2844b280d70266 0x20ec0668003026e))) (q (q (w 0x162c4f44061805a 0x259405f88150a16 0x18601680611076 0xe14030877110b5) (w 0x186343883b0006 0x2a141448beb1275 0x17ac4d8896f12fe 0x265c3c786650c06)) (q (w 0x14b4672850b0cea 0x24045887b072e 0x2ee2050c02d12ca 0x21ec0a183310472) (w 0x28442d81cf0a5a 0x256403080010192 0xb407080d90cbe 0xb4405e805080c3)))) (q (q (q (w 0x27c05840a1814e 0x29e1bb80aa813f 0x862030c02500c1 0x360421483691a92) (w 0xaa055c5130a0e 0x944b2402b8dc2 0x182058c02d0cbe 0x9441d40cd89c2)) (q (w 0x182066c65f019a 0x1b5431b40e189ba 0x3ae1e68b7681d3 0x324592802705a1) (w 0x2d22013c0d7013e 0xd8c03783b50c1e 0x2f404480511c0e 0x38405a809f004e))) (q (q (w 0x18434380c901ae 0x3be24088aa8113 0x47c6a48a1d0852 0x2f442d186410e76) (w 0x141c28988a3102a 0x2f42078c9250a02 0x5f2079c3cd09ee 0xb144cf8a1d01de)) (q (w 0x2f4418d87370e76 0xe5c05882ed009e 0x24ec2ea8846809f 0x3e4298803081df) (w 0x15542d18641009e 0x13e1cb80cd00c2 0x287434584611155 0x2b9c39b873b133e))))))))) (q (q (q (q (q (q (q (w 0x47c45280ab0e26 0x2ae1cb830500f2 0x1b7c0dc846104a1 0x2c41e68155075a) (w 0x251c170860c81ef 0x2c407b88a50156 0xeb2055c39700f2 0x2ac29881b90062)) (q (w 0x144c02780ef01f2 0x249403085550a0e 0x24ec1e680cd00f2 0xc605883050cbe) (w 0x2e2c27c82c50635 0x47c45286b50e26 0x3b407c86eb072e 0x1ce4709404f96ee))) (q (q (w 0xc1445286bb0e26 0x2ae1cb8a1106d2 0xeb4370889517c5 0x14c429780ab02aa) (w 0x3cc1b480f9009e 0xe5c0188a1116ee 0x24940308555060a 0x24ec1e680cd00f2)) (q (w 0x22407080b10cbe 0x52400b894b00e2 0x199c4808041019a 0x36a018c65f10f6) (w 0x3aa027cd8b0a2a 0x5244a58d5d0a2a 0x70402740ab90b6 0x33443d803110b6)))) (q (q (q (w 0xb42018c0250cbe 0x36b40c980bb0146 0x25bc6c3806f01a2 0x784077866501ce) (w 0x14fc280800900c2 0x21c26a894b0286 0x13e03084dd0116 0x19542d180430db5)) (q (w 0x37c6b28dac8087 0xd8c021881500be 0x24492853f1422 0x24ec04581e1032a) (w 0x10e030890109ba 0x8fc068802300a9 0xe1460a800b0702 0x39c07c80ed0086))) (q (q (w 0x1e41e6804f16ee 0x78404584dd1276 0x252c0a1853f0292 0x2404004806109aa) (w 0x1ba426e88468017 0x1a0405a87e90192 0xddc011c5151422 0x24005885b1aba)) (q (w 0x52448084d51296 0x199c018802500c2 0x2e058865f019a 0x16b4018c4dd1275) (w 0x52403880d90112 0x184058800b019a 0x22c06c40438cbe 0x10c26e893b0b5a))))) (q (q (q (q (w 0x197c00580b100c2 0x252c6ae80228017 0x15c1bb80d909aa 0x524030800b10b6) (w 0x2e012865f019a 0x2e005865f0295 0x357428a83cd1639 0x8e42d81491296)) (q (w 0x22c013800d0141 0x1e0c1b1837710b6 0x1a1c06480d7016a 0x25942f580090c4e) (w 0x12b2006c02d0016 0x26443e0894b0c16 0x26c39c873d002e 0x241828b99124a))) (q (q (w 0x17ac00682ef085e 0x9e016800b12ca 0xf8458381e11941 0x135429f894b0156) (w 0x24ec03c802710f6 0x25942f5800d01c2 0x2402086a30cbe 0x18434380d90642)) (q (w 0xb4066800b0c4e 0x1bd4031400b804a 0x2f400c400d8d66 0x2cc05b883a804f) (w 0x1c542bc843a8083 0xda41c383b48087 0x2fa42b48d40809f 0x22544c889b1134a)))) (q (q (q (w 0xe346f440558016 0x17d4242805480bf 0x1437487990ab6 0x26c46148a8916f2) (w 0x17c38987170a16 0x15637c81d9009e 0x1c07a8b790009 0x1c5c38980550dc2)) (q (w 0x76437c804f00be 0x8422f8098800b 0xe42ad829b0186 0x1b843c78aff02ae) (w 0x1bcc1ab8423032e 0xddc0a48d5d00ae 0x2c03a885b0a2a 0x3241d1805a800f))) (q (q (w 0x142c1e685968043 0xe1401d893b06c6 0xc27084e500ba 0x1d44b280091076) (w 0x8406480d7002e 0x2c33080431306 0x2c941134039805a 0x260c06480cb017a)) (q (w 0x1bc02840558016 0x5cc5f2405b813e 0x14ac22280c702be 0x33945cf85f502f6) (w 0x1ce43c786ef076e 0xddc3798c7106ae 0x137401d405f8a2a 0x17e005840500be)))))) (q (q (q (q (q (w 0x1a7c12e842b136d 0x17a44bf853d1876 0x16541ce800f09e2 0x89c1c2805f1276) (w 0x2459282d1065e 0x21ec4b2892512ee 0xe40a48d5d14e6 0x16c42d851506ee)) (q (w 0x8406480d700aa 0x19844c1801700ea 0xb400585790086 0x25dc004805e801f) (w 0x3574539887b124a 0x216c01c814900ea 0x5c06b805500b6 0x32419783850042))) (q (q (w 0x2c02186611306 0x47c033804880bf 0x1c3c35480ad07da 0x57c37a86f70e26) (w 0x5840bd809d02ba 0x1de42f986ef0f3e 0x2dd41ce877d0ee6 0x17c49d8595079a)) (q (w 0xcc41138223052a 0x259449289770012 0x5246ae8a7310f6 0x216c28a83770072) (w 0x32406b805500b6 0x260c00b80750042 0x3c00f80430cc2 0x363a024c02d0016)))) (q (q (q (w 0x57c150800d0bc6 0x5840bd817f0ae2 0xf4c377879d0f82 0x2ecc3f487e30fca) (w 0x25fc2c885eb0d0a 0x259449289770012 0x5246ae8a7310f6 0x216c28a83770072)) (q (w 0x32406b805500b6 0x260c00b80750042 0x3c00f80430cc2 0x2f52006c02d0016) (w 0x1b843c7814f018a 0x40c01d86f306ae 0x4e40b580d3102a 0x1d46ae8009011e))) (q (q (w 0x216c1bb80390292 0x32406b805500b6 0x10c4c18021002e 0x12408c800f0cc2) (w 0x272006c00b001a 0x1bbc3cf817b1086 0x8c3be877900ce 0x24ec2ca83cd16ea)) (q (w 0x7c0248119001a 0x35741bb8515001e 0x52402a805b10b6 0x29cc06b887b0072) (w 0x8449280090192 0x10c4c1801700ea 0xb4005866112ca 0x8d413e8096801b))))) (q (q (q (q (w 0x301a007c093006a 0x394035401f802a 0x4ac16880cb085a 0x260c06080cf00a2) (w 0x2c41d80a50082 0x24442088148047 0x1bc35d82970f1e 0x1f2c35083cd0046)) (q (w 0x24ec0208965002e 0x11c01d883b17e2 0x2c006896f1306 0xd6c02e4023805a) (w 0x9cc03581a90476 0x24415f829701a6 0x21042ad88150a46 0x1f2c1e686bb0f1e))) (q (q (w 0x216c0e98511002e 0x2fc401d893b0046 0x25bc4b28289008e 0x20ec0208983001a) (w 0x275a011c02d0016 0x259402c86a11a12 0x1f2c4bf848f0082 0x25bc01184e51276)) (q (w 0xd6016883b001a 0x1f2c01a8d6f10b5 0x24ec4bf8965002e 0x8c41d800d09ca) (w 0xea011c02d003e 0x7c41d802309c2 0x2fc427840238016 0x11c00b80230292)))) (q (q (q (w 0x7c4c1800d12de 0x22543c740358016 0x5cc0c64039970a 0x1ce2020c1d9009e) (w 0x149c295804117b6 0x10628585eb1656 0x142c2f580051571 0x50404f8064800b)) (q (w 0x26f4002400f801e 0x21ec00788151b06 0x23b428580390082 0x25bc480896512ee) (w 0x76400687cb1306 0x5c00f803512fe 0x16016800b0046 0x76400284751275))) (q (q (w 0xd44bf802312ca 0x3400f80170f96 0x36045834005805a 0x3b423b400f85ca) (w 0x11fc2f883ad04b6 0x34341728713001e 0xf342f5804f031a 0x1fc2007c38f0242)) (q (w 0x3e407680d515ca 0x7fc3588c2706ea 0x1cec3958b4d04b6 0x1c400787370e72) (w 0x61c40a802910f6 0xec26e893b19ba 0x23b400b87cb000a 0x24044c1896512ee))))))) (q (q (q (q (q (q (w 0x25fc0118149001a 0x2c016801f006a 0x24ec26b8006800b 0x1a143f3879516de) (w 0xddc4b285eb0a22 0x1f2a003c02d10b6 0x137400b893b151e 0x1442d80070076)) (q (w 0x2594011803512fe 0xb4005800d003e 0x25c0378032800b 0x1e00581e11306) (w 0x33a007c00b00f5 0x69c094808d004e 0x3c11c8331065a 0x49403f401f8192))) (q (q (w 0x8e406480bd04e2 0x38c1448b4b0047 0xd8c02840278016 0xe0c15480bd01ce) (w 0x46400480c91696 0xcb41c288ef0016 0x32411c8331004e 0x14006801f001e)) (q (w 0x3e00a802d0016 0x4a40468019019d 0x2a3c49d40158192 0x16c011885b051e) (w 0x5c06b82650f96 0x38c4bf802112ca 0x2a406580151076 0x8e4198832d1306)))) (q (q (q (w 0xb400580c912de 0x94006800f000a 0x12c64e80dc800b 0x1d2006c1df012a) (w 0x3e0058017004a 0xea00ace150009 0x14016800b0002 0x2c272883c8003)) (q (w 0x2fc00e84be8033 0x22f459e8817180e 0x26c453e8019127a 0x20f433787cf0fae) (w 0x259c2d580010076 0x2c00b800f1306 0x138400cc02d000a 0x7e0058068803b))) (q (q (w 0x1efc3b58bd10935 0x11436d8a950102 0x7e40aa81d101da 0xf346f082210646) (w 0x1d9c00f88ab00f2 0x29f401e83210012 0x1f5c3a086e90e1a 0x1cc33787d90f9e)) (q (w 0x16ac00c8555003a 0x25ec49489671306 0x2c00b800f000a 0x139441d400b805a) (w 0x5c00580131276 0x390c3c740198002 0x1d0c00a807d0dba 0x3c28581cb00a6))))) (q (q (q (q (w 0x1dc5554015800a 0x11f46cc401d800a 0x72c2c080150a56 0xdc3508ac3001e) (w 0x4c4b2892512ee 0xb400b800f0016 0x194017800c802b 0x3600b80a50026)) (q (w 0x3440a81db0039 0x5443d80870a16 0x20ec4b285ad079a 0x5c007800b0026) (w 0x29a006c005005a 0x2404006885b0a1a 0x3c005801312ca 0x283a006c017005a))) (q (q (w 0x3c24785ad1a12 0x344bf82ef000a 0x14005801312ca 0x2564000802d002e) (w 0x5c00c800b0026 0x143a18de6801b 0x1aec39c878f0106 0x2449289770a16)) (q (w 0x21ec4ac8965079a 0x20ec0018385010a 0x5c00780130002 0x2c00c800d005a) (w 0x5c00980308003 0x3a2001c00b0002 0xf344bb838f01e2 0x14007807912ca)))) (q (q (q (w 0x110c48c400d805a 0x4402686010276 0x21ec0cf81171122 0x138441d834d001a) (w 0x1a7c29e8003080a 0x2c00989010002 0x3600b802d000a 0x20ec02b80790155)) (q (w 0x2594001800d09c2 0x5c00580010026 0x3ca006c02d000a 0x3c4b2897701e2) (w 0x3592008c02d000a 0x2e9c03680b9074e 0x2ddc40a80e703ce 0x11041c280f10022))) (q (q (w 0x1e4055801b10f6 0x2427081031076 0xf344bb869f001a 0x14f400989650006) (w 0x3c002800b0002 0x6ca006c02d002e 0x2c5c3ac822b045a 0x2bc2f887050ea6)) (q (w 0x138441d834d0af6 0xf3449289771202 0x17ac17780030b5a 0x2594006897f0002) (w 0x14007800b0026 0x251a008c017005a 0x1cec5ed86b10d5e 0x56002800f0e72)))))) (q (q (q (w 0x2e041ba84650055 0xbbc00a803f0e86 0x1a00ac00f000a 0x50c18e83cf1b0e) (w 0x79c00a887b074a 0xf8440a80e708fe 0x138441d81870af6 0x25dc2f580110012)) (q (w 0x25940018001124a 0x2c009800d12fe 0xb400b800f000a 0x2a3c270883a800b) (w 0x25fc000800312ca 0x4c002885b001a 0xb400b800f0016 0x4a))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h58 h59 h62 h64 h107 h108 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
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
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3902,(R u1 Z3 1),(R u1 Z3 1)⟩,Z900,(R u107 Z1811 107),(R Z2804 u126 126)⟩,⟨⟨Z174,Z3982,Z174,Z174⟩,(R u85 Z1060 85),Z2018,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z480,Z4062,Z480,Z480⟩,Z1224,Z2329,Z3503⟩,⟨⟨Z698,Z4164,Z698,Z698⟩,(R (R Z1548 u96 96) u126 126),Z2630,Z3750⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3922,(R u1 Z36 1),(R u1 Z36 1)⟩,Z934,Z1867,Z2850⟩,⟨⟨Z288,Z4003,Z288,Z288⟩,(R u21 Z1082 21),Z2046,Z3307⟩,⟨⟨Z518,Z4095,Z518,Z518⟩,Z1341,(R Z2376 u126 126),Z3564⟩,⟨Z746,Z1596,Z2657,Z3782⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3941,(R u1 Z100 1),(R u1 Z100 1)⟩,Z982,(R u37 Z1907 37),Z2894⟩,⟨⟨Z353,Z4023,Z353,Z353⟩,(R u21 Z1131 21),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3337⟩,⟨⟨(R u107 Z556 107),Z4116,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1430,Z2416,Z3619⟩,⟨Z778,(R u37 (R u1 Z1672 1) 37),Z2678,Z3829⟩⟩,⟨⟨⟨Z141,Z3963,Z141,Z141⟩,Z1022,(R u37 Z1961 37),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R u65 Z434 65),Z4043,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1187 32),(R u108 (R u107 Z2256 107) 108),Z3433⟩,⟨⟨Z622,Z4143,Z622,Z622⟩,(R (R Z1496 u89 89) u125 125),(R u108 Z2472 108),Z3666⟩,⟨Z807,Z1754,(R u37 (R u21 Z2710 21) 37),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3907,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z906,Z1825,Z2813⟩,⟨⟨Z179,Z3986,Z179,Z179⟩,(R u85 Z1065 85),Z2023,Z3231⟩,⟨⟨Z491,Z4081,Z491,Z491⟩,(R Z1232 u96 96),Z2340,Z3512⟩,⟨Z718,(R u32 Z1556 32),(R (R Z2644 u113 113) u123 123),Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3927,(R u1 Z43 1),(R u1 Z43 1)⟩,Z943,(R u37 (R Z1888 u5 5) 37),Z2862⟩,⟨⟨(R Z296 u69 69),Z4008,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1103 85),Z2052,Z3317⟩,⟨⟨Z541,Z4101,Z541,Z541⟩,Z1373,Z2390,Z3570⟩,⟨Z757,(R Z1600 u96 96),Z2661,Z3800⟩⟩,⟨⟨⟨Z113,Z3945,Z113,Z113⟩,Z989,(R u37 Z1911 37),Z2908⟩,⟨⟨Z378,Z4028,Z378,Z378⟩,(R u85 Z1156 85),(R u122 (R u108 Z2159 108) 122),Z3357⟩,⟨⟨Z565,Z4120,Z565,Z565⟩,(R Z1442 u96 96),(R u107 Z2421 107),Z3635⟩,⟨(R u32 Z785 32),Z1723,Z2683,Z3855⟩⟩,⟨⟨⟨Z151,Z3968,Z151,Z151⟩,Z1035,(R u37 Z1972 37),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z460,Z4047,Z460,Z460⟩,(R u32 Z1196 32),(R u108 Z2260 108),Z3439⟩,⟨⟨Z648,Z4148,Z648,Z648⟩,(R u62 (R u32 Z1504 32) 62),Z2553,Z3690⟩,⟨(R Z828 u96 96),Z1760,Z2753,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3913,(R u65 Z23 65),(R u65 Z23 65)⟩,Z922,Z1837,Z2830⟩,⟨⟨Z184,Z3993,Z184,Z184⟩,(R u85 Z1073 85),Z2029,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z499,Z4087,Z499,Z499⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u62 Z2345 62),Z3519⟩,⟨Z722,(R u32 Z1560 32),Z2648,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3932,(R u65 Z63 65),(R u65 Z63 65)⟩,Z962,(R u101 Z1894 101),Z2875⟩,⟨⟨Z331,Z4012,Z331,Z331⟩,(R u85 Z1107 85),Z2056,Z3322⟩,⟨⟨(R u107 Z545 107),Z4106,(R u107 Z545 107),(R u107 Z545 107)⟩,(R (R Z1391 u89 89) u123 123),Z2402,Z3608⟩,⟨Z765,(R u32 Z1620 32),Z2665,Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3952,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1010 u28 28),(R u101 Z1934 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z401,Z4033,Z401,Z401⟩,(R u85 Z1166 85),(R u107 Z2214 107),Z3412⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4134,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1447,(R u107 Z2427 107),Z3651⟩,⟨(R u32 Z791 32),Z1728,Z2691,Z3860⟩⟩,⟨⟨⟨Z157,Z3973,Z157,Z157⟩,Z1039,(R u101 Z1996 101),(R u122 (R u108 Z3090 108) 122)⟩,⟨⟨Z470,Z4053,Z470,Z470⟩,Z1201,(R u108 Z2275 108),Z3460⟩,⟨⟨Z656,Z4153,Z656,Z656⟩,(R u62 (R u32 Z1513 32) 62),(R (R Z2563 u49 49) u58 58),Z3696⟩,⟨(R u85 (R u65 Z862 65) 85),Z1775,(R u62 Z2768 62),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3918,(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,(R Z1843 u44 44),Z2839⟩,⟨⟨(R Z270 u5 5),Z3999,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1078 21),Z2034,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z512,Z4091,Z512,Z512⟩,(R (R Z1314 u28 28) u58 58),Z2362,Z3525⟩,⟨Z740,Z1579,Z2652,Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3936,(R u65 Z67 65),(R u65 Z67 65)⟩,Z971,(R u101 Z1901 101),(R Z2884 u64 64)⟩,⟨⟨Z343,Z4018,Z343,Z343⟩,(R u85 Z1112 85),Z2060,Z3327⟩,⟨⟨Z550,Z4110,Z550,Z550⟩,Z1423,Z2411,Z3615⟩,⟨Z774,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2674,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3957,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1015 u28 28),(R u101 Z1941 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z405,Z4038,Z405,Z405⟩,(R u85 Z1170 85),(R u108 (R u107 Z2252 107) 108),Z3425⟩,⟨⟨(R u108 Z610 108),Z4138,(R u108 Z610 108),(R u108 Z610 108)⟩,(R (R Z1470 u25 25) u61 61),(R (R Z2456 u44 44) u64 64),Z3658⟩,⟨(R u32 Z796 32),Z1735,Z2697,Z3864⟩⟩,⟨⟨⟨Z161,Z3977,Z161,Z161⟩,(R u21 Z1046 21),Z2009,(R u108 Z3098 108)⟩,⟨⟨Z474,Z4058,Z474,Z474⟩,Z1215,(R (R Z2299 u41 41) u61 61),Z3495⟩,⟨⟨Z671,Z4157,Z671,Z671⟩,(R u62 Z1518 62),Z2594,Z3712⟩,⟨Z896,(R u107 Z1799 107),Z2791,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3904,(R u1 Z5 1),(R u1 Z5 1)⟩,Z901,Z1814,Z2806⟩,⟨⟨Z175,Z3983,Z175,Z175⟩,(R u85 Z1061 85),Z2019,(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨Z484,Z4064,Z484,Z484⟩,Z1227,Z2330,Z3505⟩,⟨⟨Z702,Z4166,Z702,Z702⟩,(R (R Z1550 u96 96) u126 126),Z2639,Z3752⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3923,(R u1 Z37 1),(R u1 Z37 1)⟩,Z936,(R u37 Z1875 37),Z2852⟩,⟨⟨Z290,Z4004,Z290,Z290⟩,(R u21 Z1083 21),Z2047,(R (R Z3312 u96 96) u126 126)⟩,⟨⟨Z520,Z4096,Z520,Z520⟩,Z1358,Z2382,Z3566⟩,⟨Z747,Z1597,Z2658,Z3783⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3942,(R u1 Z102 1),(R u1 Z102 1)⟩,Z983,(R u37 Z1908 37),Z2896⟩,⟨⟨Z365,Z4025,Z365,Z365⟩,(R u21 Z1140 21),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3339⟩,⟨⟨(R u107 Z557 107),Z4117,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1434,Z2417,Z3620⟩,⟨(R u32 Z780 32),(R u101 (R u65 Z1692 65) 101),Z2679,Z3830⟩⟩,⟨⟨⟨Z146,Z3964,Z146,Z146⟩,Z1029,(R u37 Z1962 37),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R u65 Z443 65),Z4044,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1190 32),(R u108 (R u107 Z2257 107) 108),Z3434⟩,⟨⟨(R Z639 u5 5),Z4144,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1500,(R u108 Z2478 108),Z3668⟩,⟨Z808,Z1756,(R u37 (R u21 Z2716 21) 37),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3909,(R u65 Z19 65),(R u65 Z19 65)⟩,Z908,Z1830,Z2815⟩,⟨⟨Z180,Z3989,Z180,Z180⟩,(R u85 Z1066 85),Z2025,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z492,Z4082,Z492,Z492⟩,Z1288,(R u62 Z2341 62),Z3514⟩,⟨Z719,(R u32 Z1557 32),(R Z2645 u123 123),Z3757⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3928,(R u1 Z44 1),(R u1 Z44 1)⟩,Z944,(R u101 Z1889 101),Z2869⟩,⟨⟨(R Z298 u69 69),Z4009,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1104 85),Z2053,Z3318⟩,⟨⟨(R u107 Z542 107),Z4102,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1384,Z2391,Z3572⟩,⟨Z761,(R Z1603 u96 96),Z2662,Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3948,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1001,(R u37 Z1913 37),Z2909⟩,⟨⟨Z379,Z4029,Z379,Z379⟩,(R u85 Z1157 85),(R u108 (R u107 Z2201 107) 108),Z3380⟩,⟨⟨Z566,Z4121,Z566,Z566⟩,(R Z1443 u96 96),Z2424,Z3639⟩,⟨(R u32 Z787 32),Z1724,Z2685,Z3856⟩⟩,⟨⟨⟨Z152,Z3969,Z152,Z152⟩,Z1036,(R u101 Z1985 101),(R u59 (R Z3024 u43 43) 59)⟩,⟨⟨Z462,Z4049,Z462,Z462⟩,(R u32 Z1197 32),(R u108 Z2266 108),Z3447⟩,⟨⟨Z650,Z4149,Z650,Z650⟩,(R u62 Z1507 62),Z2554,Z3691⟩,⟨Z830,Z1765,(R u62 Z2764 62),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3914,(R u65 Z25 65),(R u65 Z25 65)⟩,Z923,(R Z1839 u44 44),Z2832⟩,⟨⟨Z186,Z3994,Z186,Z186⟩,(R u85 (R Z1075 u69 69) 85),Z2030,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z502,Z4088,Z502,Z502⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u62 Z2346 62),Z3521⟩,⟨Z723,(R u32 Z1561 32),Z2649,Z3761⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3933,(R u65 Z64 65),(R u65 Z64 65)⟩,Z967,(R u101 Z1895 101),(R Z2880 u64 64)⟩,⟨⟨Z333,Z4015,Z333,Z333⟩,(R u85 Z1108 85),Z2057,Z3323⟩,⟨⟨Z546,Z4107,Z546,Z546⟩,(R Z1392 u123 123),(R Z2403 u43 43),Z3610⟩,⟨Z766,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2666,Z3818⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3953,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1011 u28 28),(R u101 Z1936 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z402,Z4034,Z402,Z402⟩,(R u85 Z1167 85),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3417⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4135,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u21 Z1449 21),Z2428,Z3653⟩,⟨(R u32 Z793 32),Z1729,Z2692,Z3861⟩⟩,⟨⟨⟨Z158,Z3974,Z158,Z158⟩,Z1040,(R u101 Z1997 101),(R u122 Z3091 122)⟩,⟨⟨Z471,Z4054,Z471,Z471⟩,(R u32 Z1202 32),Z2276,Z3467⟩,⟨⟨(R Z668 u69 69),Z4154,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u32 Z1514 32),(R (R Z2565 u49 49) u58 58),Z3707⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1787 u43 43),(R u62 Z2770 62),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3919,(R u65 Z32 65),(R u65 Z32 65)⟩,Z928,(R Z1844 u44 44),Z2840⟩,⟨⟨Z284,Z4000,Z284,Z284⟩,(R u21 Z1079 21),Z2035,Z3295⟩,⟨⟨Z513,Z4092,Z513,Z513⟩,(R u122 Z1327 122),Z2368,Z3545⟩,⟨Z741,Z1591,Z2653,Z3776⟩⟩,⟨⟨⟨Z87,Z3937,Z87,Z87⟩,Z972,(R u101 (R Z1904 u69 69) 101),(R Z2885 u64 64)⟩,⟨⟨Z344,Z4020,Z344,Z344⟩,Z1128,Z2117,Z3328⟩,⟨⟨(R u107 Z551 107),Z4111,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1424,Z2412,Z3616⟩,⟨Z775,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2675,Z3825⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3958,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1017,Z1957,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z406,Z4039,Z406,Z406⟩,(R u85 Z1171 85),(R u108 (R u107 Z2253 107) 108),Z3427⟩,⟨⟨Z612,Z4140,Z612,Z612⟩,(R u85 Z1475 85),(R (R Z2458 u44 44) u64 64),Z3661⟩,⟨(R u32 Z797 32),Z1737,Z2698,Z3866⟩⟩,⟨⟨⟨Z164,Z3978,Z164,Z164⟩,(R u21 Z1048 21),Z2011,(R u62 Z3178 62)⟩,⟨⟨Z475,Z4059,Z475,Z475⟩,Z1218,(R u101 Z2311 101),Z3496⟩,⟨⟨Z694,Z4160,Z694,Z694⟩,(R u62 Z1519 62),Z2613,Z3713⟩,⟨Z897,Z1801,Z2792,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3905,(R u1 Z6 1),(R u1 Z6 1)⟩,Z903,Z1818,Z2811⟩,⟨⟨Z177,Z3984,Z177,Z177⟩,(R u85 Z1062 85),Z2020,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z486,Z4079,Z486,Z486⟩,(R Z1229 u96 96),(R u62 Z2332 62),Z3509⟩,⟨Z706,Z1553,(R (R Z2641 u113 113) u123 123),Z3754⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3924,(R u1 Z38 1),(R u1 Z38 1)⟩,Z941,(R u37 Z1880 37),Z2855⟩,⟨⟨Z291,Z4006,Z291,Z291⟩,(R u21 Z1084 21),Z2050,(R (R Z3313 u96 96) u126 126)⟩,⟨⟨(R Z538 u43 43),Z4097,(R Z538 u43 43),(R Z538 u43 43)⟩,(R (R Z1362 u25 25) u28 28),Z2385,Z3568⟩,⟨Z748,Z1598,Z2659,Z3784⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3943,(R u1 Z103 1),(R u1 Z103 1)⟩,Z985,(R u37 Z1909 37),Z2906⟩,⟨⟨Z366,Z4026,Z366,Z366⟩,(R u21 Z1142 21),(R (R Z2143 u44 44) u58 58),Z3340⟩,⟨⟨(R u107 Z558 107),Z4118,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1435,Z2418,Z3632⟩,⟨(R u32 Z783 32),(R u101 (R u65 Z1698 65) 101),Z2680,Z3832⟩⟩,⟨⟨⟨Z149,Z3965,Z149,Z149⟩,Z1030,(R u37 Z1969 37),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4045,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u32 Z1191 32),(R u108 (R u107 Z2258 107) 108),Z3436⟩,⟨⟨Z645,Z4145,Z645,Z645⟩,(R u32 Z1501 32),Z2485,Z3670⟩,⟨Z814,Z1757,(R u101 (R u85 Z2736 85) 101),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3910,(R u65 Z21 65),(R u65 Z21 65)⟩,Z920,Z1831,Z2826⟩,⟨⟨Z181,Z3990,Z181,Z181⟩,(R u85 Z1068 85),Z2026,Z3247⟩,⟨⟨Z496,Z4085,Z496,Z496⟩,Z1305,Z2342,Z3515⟩,⟨Z720,(R u32 Z1558 32),(R (R Z2646 u113 113) u123 123),Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3929,(R u1 Z45 1),(R u1 Z45 1)⟩,Z945,(R u101 Z1890 101),Z2871⟩,⟨⟨Z320,Z4010,Z320,Z320⟩,(R u85 Z1105 85),Z2054,Z3319⟩,⟨⟨Z543,Z4103,Z543,Z543⟩,(R (R Z1389 u89 89) u123 123),Z2392,Z3574⟩,⟨Z763,(R u32 Z1608 32),Z2663,Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3949,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1002,(R u101 Z1932 101),Z2910⟩,⟨⟨Z382,Z4030,Z382,Z382⟩,(R u85 Z1158 85),(R u108 (R u107 Z2203 107) 108),Z3382⟩,⟨⟨Z567,Z4123,Z567,Z567⟩,(R Z1445 u96 96),(R u107 Z2425 107),Z3642⟩,⟨(R u32 Z789 32),Z1726,Z2686,Z3858⟩⟩,⟨⟨⟨Z155,Z3970,Z155,Z155⟩,Z1037,(R u101 Z1987 101),Z3052⟩,⟨⟨Z463,Z4051,Z463,Z463⟩,(R u32 Z1199 32),(R u108 Z2268 108),Z3454⟩,⟨⟨Z651,Z4150,Z651,Z651⟩,(R u32 Z1511 32),Z2560,Z3692⟩,⟨(R u21 (R u1 Z836 1) 21),Z1771,Z2766,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3915,(R u65 Z26 65),(R u65 Z26 65)⟩,Z924,(R Z1840 u44 44),Z2837⟩,⟨⟨Z189,Z3995,Z189,Z189⟩,Z1076,Z2031,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z503,Z4089,Z503,Z503⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u62 Z2348 62),Z3522⟩,⟨Z724,(R u32 Z1562 32),Z2650,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3934,(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,(R u101 Z1896 101),(R Z2881 u64 64)⟩,⟨⟨Z334,Z4016,Z334,Z334⟩,(R u85 Z1110 85),Z2058,Z3325⟩,⟨⟨(R u107 Z547 107),Z4108,(R u107 Z547 107),(R u107 Z547 107)⟩,(R (R Z1393 u89 89) u123 123),(R Z2404 u43 43),Z3613⟩,⟨Z772,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2667,Z3820⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3954,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1013 u28 28),(R u101 Z1939 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z403,Z4036,Z403,Z403⟩,(R u85 Z1168 85),(R u108 (R u107 Z2250 107) 108),Z3418⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4136,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u21 Z1455 21),Z2435,Z3654⟩,⟨(R u32 Z794 32),Z1732,Z2693,Z3862⟩⟩,⟨⟨⟨Z159,Z3975,Z159,Z159⟩,Z1041,(R u101 Z1999 101),(R u122 (R u108 Z3094 108) 122)⟩,⟨⟨Z472,Z4056,Z472,Z472⟩,Z1205,(R u37 Z2278 37),Z3488⟩,⟨⟨(R Z669 u69 69),Z4155,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u62 (R u32 Z1515 32) 62),(R Z2567 u58 58),Z3708⟩,⟨Z883,(R Z1791 u43 43),(R u62 Z2771 62),Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3920,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z930,Z1848,Z2841⟩,⟨⟨Z285,Z4001,Z285,Z285⟩,(R u21 Z1080 21),Z2044,Z3296⟩,⟨⟨Z515,Z4093,Z515,Z515⟩,(R u122 Z1330 122),Z2370,Z3546⟩,⟨Z743,Z1592,Z2655,Z3778⟩⟩,⟨⟨⟨Z88,Z3939,Z88,Z88⟩,Z979,Z1905,Z2887⟩,⟨⟨(R Z349 u69 69),Z4021,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1129,Z2135,Z3331⟩,⟨⟨(R u107 Z554 107),Z4113,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1428,(R u107 Z2414 107),Z3617⟩,⟨Z776,Z1659,Z2676,Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3960,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1018,(R u37 Z1959 37),(R (R u122 Z2998 122) u126 126)⟩,⟨⟨(R u1 Z408 1),Z4041,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1180,(R u108 (R u107 Z2254 107) 108),Z3428⟩,⟨⟨Z619,Z4141,Z619,Z619⟩,(R u85 Z1481 85),(R (R Z2460 u44 44) u64 64),Z3663⟩,⟨Z804,Z1750,Z2699,Z3868⟩⟩,⟨⟨⟨Z172,Z3980,Z172,Z172⟩,(R u21 Z1052 21),Z2016,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z478,Z4060,Z478,Z478⟩,Z1220,(R u101 Z2317 101),Z3500⟩,⟨⟨Z695,Z4161,Z695,Z695⟩,Z1532,(R Z2617 u49 49),Z3715⟩,⟨Z898,(R u107 Z1808 107),Z2795,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3906,(R u1 Z10 1),(R u1 Z10 1)⟩,Z904,Z1819,Z2812⟩,⟨⟨Z178,Z3985,Z178,Z178⟩,(R u85 Z1064 85),Z2022,Z3211⟩,⟨⟨Z488,Z4080,Z488,Z488⟩,(R Z1230 u96 96),(R u62 Z2335 62),Z3510⟩,⟨Z715,(R u32 Z1554 32),(R (R Z2642 u113 113) u123 123),Z3755⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3926,(R u1 Z39 1),(R u1 Z39 1)⟩,Z942,(R u37 Z1885 37),Z2859⟩,⟨⟨Z293,Z4007,Z293,Z293⟩,(R u21 Z1085 21),Z2051,(R (R Z3316 u96 96) u126 126)⟩,⟨⟨Z539,Z4098,Z539,Z539⟩,Z1372,Z2386,Z3569⟩,⟨Z749,Z1599,Z2660,Z3786⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3944,(R u1 Z104 1),(R u1 Z104 1)⟩,Z988,(R u37 Z1910 37),Z2907⟩,⟨⟨Z369,Z4027,Z369,Z369⟩,(R u21 Z1144 21),(R u122 (R u108 Z2157 108) 122),Z3351⟩,⟨⟨Z559,Z4119,Z559,Z559⟩,(R Z1441 u96 96),(R u107 Z2420 107),Z3633⟩,⟨Z784,Z1712,Z2682,Z3854⟩⟩,⟨⟨⟨Z150,Z3967,Z150,Z150⟩,Z1033,(R u37 Z1970 37),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z459,Z4046,Z459,Z459⟩,(R u32 Z1193 32),(R u108 (R u107 Z2259 107) 108),Z3437⟩,⟨⟨Z647,Z4147,Z647,Z647⟩,(R u32 Z1503 32),Z2541,Z3689⟩,⟨Z818,Z1759,(R u101 (R u85 Z2742 85) 101),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3911,(R u65 Z22 65),(R u65 Z22 65)⟩,Z921,Z1834,Z2829⟩,⟨⟨Z183,Z3991,Z183,Z183⟩,(R u85 Z1069 85),Z2028,Z3257⟩,⟨⟨Z497,Z4086,Z497,Z497⟩,(R (R Z1309 u25 25) u28 28),(R u62 Z2343 62),Z3517⟩,⟨Z721,(R u32 Z1559 32),Z2647,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3931,(R u65 Z62 65),(R u65 Z62 65)⟩,Z946,(R u101 Z1892 101),Z2872⟩,⟨⟨(R Z323 u5 5),Z4011,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1106 85),Z2055,Z3321⟩,⟨⟨Z544,Z4105,Z544,Z544⟩,(R (R Z1390 u89 89) u123 123),Z2398,Z3596⟩,⟨Z764,(R u32 Z1609 32),Z2664,Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3950,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1008,(R u101 Z1933 101),Z2911⟩,⟨⟨Z400,Z4031,Z400,Z400⟩,(R u85 Z1159 85),(R u108 (R u107 Z2205 107) 108),Z3399⟩,⟨⟨(R Z587 u44 44),Z4133,(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z1446 u96 96),(R u107 Z2426 107),Z3644⟩,⟨Z790,Z1727,Z2689,Z3859⟩⟩,⟨⟨⟨Z156,Z3972,Z156,Z156⟩,Z1038,(R u101 Z1988 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z469,Z4052,Z469,Z469⟩,(R u32 Z1200 32),(R u108 Z2269 108),Z3458⟩,⟨⟨Z654,Z4151,Z654,Z654⟩,(R u32 Z1512 32),(R (R Z2562 u49 49) u58 58),Z3694⟩,⟨(R u21 (R u1 Z842 1) 21),Z1772,(R u62 Z2767 62),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3917,(R u65 Z27 65),(R u65 Z27 65)⟩,Z925,(R Z1842 u44 44),Z2838⟩,⟨⟨Z191,Z3996,Z191,Z191⟩,(R u21 Z1077 21),Z2033,(R Z3262 u123 123)⟩,⟨⟨Z504,Z4090,Z504,Z504⟩,(R (R Z1313 u25 25) u58 58),Z2359,Z3524⟩,⟨Z736,(R u32 Z1563 32),Z2651,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3935,(R u65 Z66 65),(R u65 Z66 65)⟩,Z970,(R u101 Z1898 101),(R Z2883 u64 64)⟩,⟨⟨Z335,Z4017,Z335,Z335⟩,(R u85 Z1111 85),Z2059,Z3326⟩,⟨⟨(R u107 Z548 107),Z4109,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1422,(R Z2408 u43 43),Z3614⟩,⟨Z773,(R (R u32 Z1630 32) u64 64),Z2669,Z3821⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3956,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1014 u28 28),(R u101 Z1940 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z404,Z4037,Z404,Z404⟩,(R u85 Z1169 85),(R u108 (R u107 Z2251 107) 108),Z3424⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4137,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u21 Z1461 21),Z2444,Z3656⟩,⟨Z795,Z1734,Z2694,Z3863⟩⟩,⟨⟨⟨Z160,Z3976,Z160,Z160⟩,(R u21 Z1044 21),(R u101 Z2000 101),(R u108 Z3097 108)⟩,⟨⟨Z473,Z4057,Z473,Z473⟩,Z1214,(R u37 Z2291 37),Z3491⟩,⟨⟨(R Z670 u69 69),Z4156,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u62 (R u32 Z1516 32) 62),(R Z2590 u113 113),Z3710⟩,⟨Z894,Z1797,Z2776,Z3897⟩⟩⟩,⟨⟨⟨⟨Z35,Z3921,Z35,Z35⟩,Z932,Z1854,Z2849⟩,⟨⟨Z287,Z4002,Z287,Z287⟩,(R u21 Z1081 21),Z2045,Z3298⟩,⟨⟨Z517,Z4094,Z517,Z517⟩,(R Z1335 u89 89),Z2373,Z3551⟩,⟨Z745,Z1595,Z2656,Z3780⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3940,(R u1 Z90 1),(R u1 Z90 1)⟩,Z980,(R u37 Z1906 37),Z2893⟩,⟨⟨(R Z352 u69 69),Z4022,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1130 21),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3333⟩,⟨⟨Z555,Z4115,Z555,Z555⟩,Z1429,(R u107 Z2415 107),Z3618⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),Z2677,Z3828⟩⟩,⟨⟨⟨Z139,Z3962,Z139,Z139⟩,Z1020,(R u37 Z1960 37),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R u1 Z411 1),Z4042,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1182,(R u108 (R u107 Z2255 107) 108),Z3432⟩,⟨⟨Z621,Z4142,Z621,Z621⟩,(R u85 Z1487 85),(R (R Z2461 u44 44) u64 64),Z3665⟩,⟨Z805,Z1753,Z2700,Z3874⟩⟩,⟨⟨⟨Z173,Z3981,Z173,Z173⟩,(R u21 (R Z1059 u5 5) 21),Z2017,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z479,Z4061,Z479,Z479⟩,Z1221,(R (R Z2325 u105 105) u125 125),Z3501⟩,⟨⟨Z697,Z4162,Z697,Z697⟩,Z1543,Z2627,Z3735⟩,⟨Z899,Z1810,Z2798,Z3901⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
