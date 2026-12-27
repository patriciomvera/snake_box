import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195139) (lf 155653) (lf 155653)) (node (lf 123708011454609) (lf 116560312827956) (lf 123708011454609) (lf 123708011454609)) (lf 140200551866551) (lf 69825364418639)) (node (node (lf 95118293082253) (lf 3293509) (lf 95118293082253) (lf 95118293082253)) (node (lf 7315267629) (lf 14362173526) (lf 7315267629) (lf 7315267629)) (lf 114362498449544) (lf 9076870067985174806694)) (node (node (lf 17044108140563) (lf 3441021) (lf 17044108140563) (lf 17044108140563)) (lf 12550840499) (lf 16174948557) (lf 1153054011731837136)) (node (node (lf 103914654638235) (lf 92369580261406) (lf 103914654638235) (lf 103914654638235)) (lf 35738222026805) (lf 6376104027) (lf 729145))) (node (node (node (lf 4630585349) (lf 3178773) (lf 4630585349) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 126456051843126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141300197744829) (lf 140202699579599)) (node (node (lf 927828394321764486) (lf 3424597) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4228243495) (lf 16912449636) (lf 4228243495) (lf 4228243495)) (lf 1053962173398220994) (lf 2056427)) (node (node (lf 100615985488007) (lf 105562780467216) (lf 100615985488007) (lf 100615985488007)) (lf 846776247694688404) (lf 14430150867) (lf 679987)) (node (node (lf 86441664369572614550765582) (lf 11275624488) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 95507501207548606221221916) (lf 53332555816989) (lf 14020088513050675216444))) (node (node (node (lf 4764803079) (lf 3211559) (lf 4764803079) (lf 4764803079)) (node (lf 100617059360903) (lf 138551351017536) (lf 100617059360903) (lf 100617059360903)) (lf 811075) (lf 12986944727638820388896)) (node (node (lf 12013756563) (lf 3440993) (lf 12013756563) (lf 12013756563)) (lf 35737416622097) (lf 1695823) (lf 69826572574767)) (node (node (lf 84628054252196339615170568) (lf 548888) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 855784546461073558) (lf 134704470204565) (lf 1728691)) (node (node (lf 8191210140627843104910) (lf 819235) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139100905906333) (lf 123709890978005) (lf 69827243532351))) (node (node (node (lf 13745036271623) (lf 3424567) (lf 13745036271623) (lf 13745036271623)) (node (lf 792726454291169416) (lf 16912449603) (lf 792726454291169416) (lf 792726454291169416)) (lf 14430101703) (lf 6778806341)) (node (node (lf 46732801122309) (lf 3211631) (lf 46732801122309) (lf 46732801122309)) (lf 132504104607917) (lf 8781650092566125265038) (lf 1974385)) (node (node (lf 120409073901723) (lf 98966515908636) (lf 120409073901723) (lf 120409073901723)) (lf 3825639465) (lf 1108007568553951430) (lf 2023543)) (node (node (lf 35736342732817) (lf 11274838056) (lf 35736342732817) (lf 35736342732817)) (lf 34638307647519) (lf 9298167940976811344076) (lf 141304359002337)))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 126455917625396) (lf 1335331) (lf 1335331)) (lf 140200551833759) (lf 123710025195735)) (node (node (lf 112711552966797) (lf 3162443) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686309) (lf 139652339056726) (lf 11879686309) (lf 11879686309)) (lf 647245) (lf 843817)) (node (node (lf 30238650343447) (lf 3383707) (lf 30238650343447) (lf 30238650343447)) (lf 12550824083) (lf 16175079633) (lf 1153054011731607728)) (node (node (lf 121506840682645) (lf 10603749406) (lf 121506840682645) (lf 121506840682645)) (lf 68723570860085) (lf 14832853203) (lf 8389615707))) (node (node (node (lf 9463472261) (lf 3424537) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 138550679928886) (lf 99517413499013) (lf 99517413499013)) (lf 106115557105825) (lf 8265145767599913156766)) (node (node (lf 7674566190327676371080) (lf 3408215) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11879702695) (lf 131956831289446) (lf 11879702695) (lf 11879702695)) (lf 7315529805) (lf 68726792429645)) (node (node (lf 819742003734659206) (lf 123154966773776) (lf 819742003734659206) (lf 819742003734659206)) (lf 9002857884217955877012) (lf 14430134419) (lf 2007267)) (node (node (lf 88521357582479) (lf 12215148598) (lf 88521357582479) (lf 88521357582479)) (lf 103916399665309) (lf 53332555767885) (lf 139105067180253))) (node (node (node (lf 4764917767) (lf 3244331) (lf 4764917767) (lf 4764917767)) (node (lf 8486285992611741450374) (lf 14362001475) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1859779) (lf 141302345490593)) (node (node (lf 15944596496403) (lf 3195235) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446957) (lf 5436465167) (lf 132507192058063)) (node (node (lf 17044376608787) (lf 15033171992) (lf 17044376608787) (lf 17044376608787)) (lf 1107989974220062870) (lf 1098995421161226388) (lf 958565)) (node (node (lf 18144022470673) (lf 1925155) (lf 18144022470673) (lf 18144022470673)) (lf 9298010295745849426076) (lf 121510733455517) (lf 14093884496544365527102))) (node (node (node (lf 22541666230281) (lf 3178813) (lf 22541666230281) (lf 22541666230281)) (node (lf 385069) (lf 117661971955796) (lf 385069) (lf 385069)) (lf 14430036103) (lf 107598678076771388835266596)) (node (node (lf 117108525670547) (lf 3482023) (lf 117108525670547) (lf 117108525670547)) (lf 132503030800529) (lf 62128917192781) (lf 7584210993)) (node (node (lf 981886983818403986) (lf 13087506460) (lf 981886983818403986) (lf 981886983818403986)) (lf 3825541145) (lf 1108007568553853078) (lf 974903)) (node (node (lf 53328528744465) (lf 123156577386536) (lf 53328528744465) (lf 53328528744465)) (lf 96111964126363120197550110) (lf 9298167940976408625308) (lf 141304358772929)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 811043) (lf 139650057355316) (lf 811043) (lf 811043)) (lf 9371806279240076607646) (lf 140202833862871)) (node (node (lf 87420906365063) (lf 3293515) (lf 87420906365063) (lf 87420906365063)) (node (lf 12684992677) (lf 15772418144) (lf 12684992677) (lf 12684992677)) (lf 1679555) (lf 1621357445350457384)) (node (node (lf 47832447000599) (lf 3539327) (lf 47832447000599) (lf 47832447000599)) (lf 93089501971846011145191444) (lf 8855446076609906966672) (lf 958547)) (node (node (lf 8117414157133615939732) (lf 123155906297886) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311925) (lf 16846151899) (lf 17114833147))) (node (node (node (lf 11074117765) (lf 3490077) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 116561118134336) (lf 1368103) (lf 1368103)) (lf 1153027620231151776) (lf 53332690051161)) (node (node (lf 7674638256168252833928) (lf 3178845) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226791) (lf 16108052592) (lf 12819226791) (lf 12819226791)) (lf 14832771277) (lf 139104396091565)) (node (node (lf 31337759301653) (lf 10469212184) (lf 31337759301653) (lf 31337759301653)) (lf 93694038668630720082395158) (lf 102762974726248130400632900) (lf 2023651)) (node (node (lf 105014032031895) (lf 1335363) (lf 105014032031895) (lf 105014032031895)) (lf 106115557138589) (lf 53332555702301) (lf 139104127525053))) (node (node (node (lf 13355786375) (lf 3375413) (lf 13355786375) (lf 13355786375)) (node (lf 3288670247) (lf 819267) (lf 3288670247) (lf 3288670247)) (lf 11953940561512599404548) (lf 1013431976714698912)) (node (node (lf 46732801122323) (lf 3457381) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 14027448519) (lf 132507191861423)) (node (node (lf 10404369013426366930962) (lf 1925144) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 3825655861) (lf 52232775720983) (lf 8389566549)) (node (node (lf 35736342749209) (lf 16107462768) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956091) (lf 123709890928797) (lf 140203773386943))) (node (node (node (lf 11342520455) (lf 3375425) (lf 11342520455) (lf 11342520455)) (node (lf 1417379) (lf 14227955796) (lf 1417379) (lf 1417379)) (lf 127008023044231) (lf 61029808136231)) (node (node (lf 117110136348821) (lf 3539315) (lf 117110136348821) (lf 117110136348821)) (lf 8855234388183685070992) (lf 12396716465226540220432) (lf 141303419363565)) (node (node (lf 51129237069845) (lf 10469802012) (lf 51129237069845) (lf 51129237069845)) (lf 12819341499) (lf 48934106603545) (lf 17114783975)) (node (node (lf 106113677910173) (lf 15771959336) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117051) (lf 53332690034719) (lf 141303419248833)))) (node (node (node (node (lf 1597587) (lf 3211529) (lf 1597587) (lf 1597587)) (node (lf 1859747) (lf 116560447045686) (lf 1859747) (lf 1859747)) (lf 11806208975238511067168) (lf 140202833862815)) (node (node (lf 113811198713999) (lf 3227987) (lf 113811198713999) (lf 113811198713999)) (node (lf 15906349229) (lf 15435874404) (lf 15906349229) (lf 15906349229)) (lf 1794255) (lf 1007723)) (node (node (lf 47832446984199) (lf 9663963152) (lf 47832446984199) (lf 47832446984199)) (lf 93091568025196665124454420) (lf 5704933395) (lf 974899)) (node (node (lf 1302559) (lf 131951999451166) (lf 1302559) (lf 1302559)) (lf 33538661785629) (lf 9224371956933029675162) (lf 17114816699))) (node (node (node (lf 13221798021) (lf 3522847) (lf 13221798021) (lf 13221798021)) (node (lf 127005338443943) (lf 126456722931776) (lf 127005338443943) (lf 127005338443943)) (lf 1597507) (lf 106389051217826615441096736)) (node (node (lf 10403094675) (lf 3211615) (lf 10403094675) (lf 10403094675)) (node (lf 16040452239) (lf 17047576702) (lf 16040452239) (lf 16040452239)) (lf 13758931085) (lf 1135037413930401964)) (node (node (lf 48930482233365) (lf 11274616856) (lf 48930482233365) (lf 48930482233365)) (lf 93696104730989123407757334) (lf 102762974726248130400518164) (lf 2056403)) (node (node (lf 122608365592727) (lf 14362001443) (lf 122608365592727) (lf 122608365592727)) (lf 139101174472861) (lf 68725718556701) (lf 9445872513899808129212))) (node (node (node (lf 13355901063) (lf 3506485) (lf 13355901063) (lf 13355901063)) (node (lf 97318121824421) (lf 1925187) (lf 97318121824421) (lf 97318121824421)) (lf 117111747289221) (lf 1153045214430625952)) (node (node (lf 46730922074117) (lf 3260777) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766697) (lf 16040714439) (lf 9372026984762366017742)) (node (node (lf 120407060603027) (lf 86871887822876) (lf 120407060603027) (lf 120407060603027)) (lf 3825655833) (lf 103367511405016791359471638) (lf 7852433461)) (node (node (lf 53330676293663) (lf 17046986878) (lf 53330676293663) (lf 53330676293663)) (lf 35738356146207) (lf 139103053717709) (lf 9445881521099197104318))) (node (node (node (lf 11342585993) (lf 3506497) (lf 11342585993) (lf 11342585993)) (node (lf 1925295) (lf 139652204838996) (lf 1925295) (lf 1925295)) (lf 14027382921) (lf 1108016365720846502)) (node (node (lf 954862087519248530) (lf 3219847) (lf 954862087519248530) (lf 954862087519248530)) (lf 3959857203) (lf 132506252353743) (lf 141303419363505)) (node (node (lf 51129237020685) (lf 138548935098396) (lf 51129237020685) (lf 51129237020685)) (lf 12550824091) (lf 6510288981) (lf 16577781943)) (node (node (lf 123708011454623) (lf 100067638165556) (lf 123708011454623) (lf 123708011454623)) (lf 106115691307167) (lf 69825498701903) (lf 1157564758318907584))))) (node (node (node (node (node (lf 155655) (lf 3227907) (lf 155655) (lf 155655)) (node (lf 864779649745649808) (lf 117659824472116) (lf 864779649745649808) (lf 864779649745649808)) (lf 140200551866527) (lf 69825364418591)) (node (node (lf 112710479126669) (lf 3227975) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094009381) (lf 15772336214) (lf 4094009381) (lf 4094009381)) (lf 13289160840) (lf 843877)) (node (node (lf 30238247673875) (lf 3506557) (lf 30238247673875) (lf 30238247673875)) (lf 12148170899) (lf 132506252353741) (lf 1153054011731837104)) (node (node (lf 121506840682651) (lf 98966650126366) (lf 121506840682651) (lf 121506840682651)) (lf 35738222026781) (lf 6241869907) (lf 64878971387960))) (node (node (node (lf 2483200005) (lf 3277077) (lf 2483200005) (lf 2483200005)) (node (lf 99517413531813) (lf 12214689846) (lf 99517413531813) (lf 99517413531813)) (lf 106115691323553) (lf 122609976598687)) (node (node (lf 927837191354310790) (lf 3490133) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 7449468967) (lf 17046683748) (lf 7449468967) (lf 7449468967)) (lf 1679437) (lf 1941613)) (node (node (lf 118208171532423) (lf 13087408144) (lf 118208171532423) (lf 118208171532423)) (lf 1098981675319574692) (lf 14698586323) (lf 111830139851395718072385586)) (node (node (lf 88521357615255) (lf 12080021539) (lf 88521357615255) (lf 88521357615255)) (lf 106115557187765) (lf 68725718605909) (lf 14020088513050138345532))) (node (node (node (lf 1543626759) (lf 3309863) (lf 1543626759) (lf 1543626759)) (node (lf 127005875364007) (lf 139650862661696) (lf 127005875364007) (lf 127005875364007)) (lf 1614019) (lf 141302345490653)) (node (node (lf 14161240211) (lf 3490145) (lf 14161240211) (lf 14161240211)) (lf 62126769446959) (lf 5436465223) (lf 69826438094895)) (node (node (lf 84628054252200188107210760) (lf 1597464) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1107989974220161190) (lf 1098999269653364932) (lf 9224480056518695862450)) (node (node (lf 8191210140627843072142) (lf 1335396) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 7084401006900703232156) (lf 139103322218715) (lf 14093884496544902529118))) (node (node (node (lf 22541666164743) (lf 3506487) (lf 22541666164743) (lf 22541666164743)) (node (lf 92919873962120) (lf 16913031292) (lf 92919873962120) (lf 92919873962120)) (lf 15503843527) (lf 7315693637)) (node (node (lf 83418980732527781374738436) (lf 3244399) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030833297) (lf 1712209) (lf 7584211053)) (node (node (lf 837756402579759250) (lf 100066027552796) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639449) (lf 999917328870719638) (lf 1040503)) (node (node (lf 53328528777233) (lf 13087604776) (lf 53328528777233) (lf 53328528777233)) (lf 69823216672815) (lf 8265136760400524181660) (lf 141304359002305)))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 1204357) (lf 1204357)) (node (lf 303139) (lf 12080472116) (lf 303139) (lf 303139)) (lf 140200551768223) (lf 140202833862875)) (node (node (lf 918828892453707908) (lf 3195211) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12685025453) (lf 15033204832) (lf 12685025453) (lf 12685025453)) (lf 745551) (lf 925797)) (node (node (lf 47830836387863) (lf 3408255) (lf 47830836387863) (lf 47830836387863)) (lf 6863008549520194945170) (lf 15101206673) (lf 1153054011597390000)) (node (node (lf 121506840682637) (lf 13087522846) (lf 121506840682637) (lf 121506840682637)) (lf 68723570860061) (lf 16846135515) (lf 8389615675))) (node (node (node (lf 10000343173) (lf 3490073) (lf 10000343173) (lf 10000343173)) (node (lf 774711505958748292) (lf 139650191573046) (lf 774711505958748292) (lf 774711505958748292)) (lf 141300197728433) (lf 9371954918371161129118)) (node (node (lf 7674638247921714299016) (lf 3424599) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12819243183) (lf 138553901154406) (lf 12819243183) (lf 12819243183)) (lf 6241755205) (lf 68726792429613)) (node (node (lf 963857191810515078) (lf 9664495632) (lf 963857191810515078) (lf 963857191810515078)) (lf 1098981675319459988) (lf 14698569875) (lf 2007251)) (node (node (lf 105014166282391) (lf 12885426211) (lf 105014166282391) (lf 105014166282391)) (lf 139100906021045) (lf 68725987057749) (lf 139105067049149))) (node (node (node (lf 4765048839) (lf 3260715) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 14362894422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1613893) (lf 141302345474257)) (node (node (lf 29138736029715) (lf 3342691) (lf 29138736029715) (lf 29138736029715)) (lf 35737416572945) (lf 6375989319) (lf 132507192058031)) (node (node (lf 32437673631771) (lf 819224) (lf 32437673631771) (lf 32437673631771)) (lf 9076653868811560468630) (lf 9003002017000365523092) (lf 958549)) (node (node (lf 35736342749213) (lf 1335403) (lf 35736342749213) (lf 35736342749213)) (lf 1564735) (lf 139103053766813) (lf 14093884494345342271550))) (node (node (node (lf 9740061023700435124228) (lf 3211583) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 876591) (lf 123159530176596) (lf 876591) (lf 876591)) (lf 15503777927) (lf 1892455)) (node (node (lf 117110136283283) (lf 3359091) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607889) (lf 53331750395921) (lf 7584194641)) (node (node (lf 981886983952621714) (lf 116558702215196) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228358203) (lf 9076798001593970114710) (lf 8523800663)) (node (node (lf 53330676293657) (lf 11275108392) (lf 53330676293657) (lf 53330676293657)) (lf 96114251527134608856825886) (lf 1826911) (lf 141304224686305)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 105565330604086) (lf 1351843) (lf 1351843)) (lf 1581121) (lf 123710025162911)) (node (node (lf 113809185431687) (lf 3342667) (lf 113809185431687) (lf 113809185431687)) (node (lf 11611185293) (lf 131956428636256) (lf 11611185293) (lf 11611185293)) (lf 1794253) (lf 893035)) (node (node (lf 47832446984211) (lf 9663873040) (lf 47832446984211) (lf 47832446984211)) (lf 93091568025198314593337380) (lf 1728595) (lf 958515)) (node (node (lf 8117414157133615939724) (lf 10604019742) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738221912093) (lf 14967070875) (lf 16980599003))) (node (node (node (lf 13221601413) (lf 3522845) (lf 13221601413) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 117660629778496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9445602264933595480224) (lf 53332690018337)) (node (node (lf 1543675923) (lf 3244381) (lf 1543675923) (lf 1543675923)) (node (lf 11745419407) (lf 16912449643) (lf 11745419407) (lf 11745419407)) (lf 15906513101) (lf 132507057627309)) (node (node (lf 48929945346069) (lf 10603446296) (lf 48929945346069) (lf 48929945346069)) (lf 93696104730989123407855654) (lf 102762974726248130400632852) (lf 2023635)) (node (node (lf 122606218076311) (lf 1597603) (lf 122606218076311) (lf 122606218076311)) (lf 139101174472885) (lf 68725987057693) (lf 9445872513900345131228))) (node (node (node (lf 10134610055) (lf 3391797) (lf 10134610055) (lf 10134610055)) (node (lf 2751782921) (lf 1597540) (lf 2751782921) (lf 2751782921)) (lf 14295867589) (lf 1153045214564941984)) (node (node (lf 15944596496389) (lf 3539301) (lf 15944596496389) (lf 15944596496389)) (lf 106114751783057) (lf 14966989007) (lf 140203773452495)) (node (node (lf 87421711769747) (lf 16107044888) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558553) (lf 103367511432038939215151174) (lf 8389566517)) (node (node (lf 53328528793625) (lf 16912449571) (lf 53328528793625) (lf 53328528793625)) (lf 35738356211759) (lf 139103322218701) (lf 9445881521099734106334))) (node (node (node (lf 92918464454789) (lf 3408193) (lf 92918464454789) (lf 92918464454789)) (node (lf 1532077) (lf 15772319828) (lf 1532077) (lf 1532077)) (lf 8486466157489704943750) (lf 131407143526599)) (node (node (lf 117110136283269) (lf 3252619) (lf 117110136283269) (lf 117110136283269)) (lf 8855301943827497320592) (lf 15101206735) (lf 132507192107217)) (node (node (lf 51131384569883) (lf 126454307012636) (lf 51131384569883) (lf 51131384569883)) (lf 12685107355) (lf 6510288983) (lf 17114783959)) (node (node (lf 123705863954589) (lf 131952670539816) (lf 123705863954589) (lf 123705863954589)) (lf 106115691372719) (lf 53332690001999) (lf 1157564759124345056)))) (node (node (node (node (lf 873787397950718084) (lf 3326217) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351717) (lf 117659958689846) (lf 1351717) (lf 1351717)) (lf 11806208974138999439392) (lf 140202699612375)) (node (node (lf 96217938911367) (lf 3277139) (lf 96217938911367) (lf 96217938911367)) (node (lf 15906218125) (lf 876644) (lf 15906218125) (lf 15906218125)) (lf 1925327) (lf 1941739)) (node (node (lf 100615985488019) (lf 10939924496) (lf 100615985488019) (lf 100615985488019)) (lf 93091568025198314593222676) (lf 6107619411) (lf 1007699)) (node (node (lf 52231030448159) (lf 138549069316126) (lf 52231030448159) (lf 52231030448159)) (lf 68723570810925) (lf 1810525) (lf 2072701))) (node (node (node (lf 7231862348606289805445) (lf 3227941) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100616656707719) (lf 12885778496) (lf 100616656707719) (lf 100616656707719)) (lf 565315) (lf 12986944728738600517664)) (node (node (lf 12013707411) (lf 3318163) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715618958) (lf 138554572243056) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 15906611405) (lf 1957999)) (node (node (lf 84626873552489231146975240) (lf 12080021528) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 105015642841239) (lf 121510330785941) (lf 2056371)) (node (node (lf 7010483411371519295630) (lf 14362632278) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 103915996946589) (lf 68725718491165) (lf 9335178535360133824700))) (node (node (node (lf 13356032135) (lf 3522869) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 1597547) (lf 92919941079177) (lf 92919941079177)) (lf 954875284410613892) (lf 106993846205060452603936802)) (node (node (lf 46732801155093) (lf 3178861) (lf 46732801155093) (lf 46732801155093)) (lf 97318390276241) (lf 16040845519) (lf 8855513644349823500462)) (node (node (lf 120409073885339) (lf 10469269532) (lf 120409073885339) (lf 120409073885339)) (lf 35737953542185) (lf 103367511432038939215052822) (lf 16980549845)) (node (node (lf 18143888220177) (lf 98967321215016) (lf 18143888220177) (lf 18143888220177)) (lf 69823350956079) (lf 121510330736797) (lf 9445881518900173848766))) (node (node (node (lf 756683911430455428) (lf 3522881) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1532067) (lf 123159664394326) (lf 1532067) (lf 1532067)) (lf 14027366537) (lf 1071983720075411622)) (node (node (lf 954862087049461892) (lf 3375485) (lf 954862087049461892) (lf 954862087049461892)) (lf 3557187603) (lf 123709085573265) (lf 132507191877809)) (node (node (lf 85837127663781805736280084) (lf 139648446742556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16845856923) (lf 53332287332377) (lf 16577650871)) (node (node (lf 106113677893777) (lf 105565196386356) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117039) (lf 53332689936415) (lf 1157563658807279808))))) (node (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 1008894837821505680) (lf 123157382692916) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 105015642808479) (lf 69825364353055)) (node (node (lf 112711552868493) (lf 3293511) (lf 112711552868493) (lf 112711552868493)) (node (lf 7315234853) (lf 131955757547606) (lf 7315234853) (lf 7315234853)) (lf 13960265864) (lf 925799)) (node (node (lf 47830433718291) (lf 3539325) (lf 47830433718291) (lf 47830433718291)) (lf 12550856883) (lf 123709085556881) (lf 1085498367919390896)) (node (node (lf 86322065875085) (lf 100066161770526) (lf 86322065875085) (lf 86322065875085)) (lf 68723839311931) (lf 6376087635) (lf 2056315))) (node (node (node (lf 4630683653) (lf 3375385) (lf 4630683653) (lf 4630683653)) (node (lf 95119098552453) (lf 15772074038) (lf 95119098552453) (lf 95119098552453)) (lf 141300197744817) (lf 140202699579551)) (node (node (lf 82209907429036952849072140) (lf 3539285) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7449600047) (lf 15435915366) (lf 7449600047) (lf 7449600047)) (lf 5436448837) (lf 68727060930661)) (node (node (lf 118209782210711) (lf 116557896908816) (lf 118209782210711) (lf 118209782210711)) (lf 1098981675319574676) (lf 14295916691) (lf 2023669)) (node (node (lf 105014166282395) (lf 12080930868) (lf 105014166282395) (lf 105014166282395)) (lf 106115557187741) (lf 51133398294557) (lf 114852565098911132447113276))) (node (node (node (lf 4764852231) (lf 3162411) (lf 4764852231) (lf 4764852231)) (node (lf 127005875298439) (lf 14227767363) (lf 127005875298439) (lf 127005875298439)) (lf 1630403) (lf 123710025212065)) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416605737) (lf 6376005711) (lf 110620845065368920025317422)) (node (node (lf 84628054252200188107194376) (lf 14227767320) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1107989974220161174) (lf 990909030104334484) (lf 2007157)) (node (node (lf 1318945) (lf 15435874339) (lf 1318945) (lf 1318945)) (lf 9298023808194401697964) (lf 123709890977949) (lf 14093884496544902529086))) (node (node (node (lf 13745036271621) (lf 3522871) (lf 13745036271621) (lf 13745036271621)) (node (lf 96768366002312) (lf 17046683715) (lf 96768366002312) (lf 96768366002312)) (lf 13893165191) (lf 7315693605)) (node (node (lf 83418980840616371454885892) (lf 3285391) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 106114751733905) (lf 62128917192783) (lf 62129856946257)) (node (node (lf 981871590655615122) (lf 105563585773596) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362543145) (lf 1108007568553951382) (lf 974951)) (node (node (lf 53330676293661) (lf 116559507521576) (lf 53330676293661) (lf 53330676293661)) (lf 69823216672799) (lf 9298167940976811344028) (lf 141304358904033)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 319523) (lf 131953475846196) (lf 319523) (lf 319523)) (lf 7084410014100092207262) (lf 123710025195679)) (node (node (lf 25840603766799) (lf 3244363) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879686285) (lf 126458870415456) (lf 11879686285) (lf 11879686285)) (lf 12175328519692063703106) (lf 827433)) (node (node (lf 30238247673863) (lf 3441023) (lf 30238247673863) (lf 30238247673863)) (lf 1482805) (lf 16174948497) (lf 974965)) (node (node (lf 6936696433977169445004) (lf 116558836432926) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738221977645) (lf 14832853147) (lf 8523833435))) (node (node (node (lf 11074084997) (lf 3522841) (lf 11074084997) (lf 11074084997)) (node (lf 810740302977712260) (lf 12885450816) (lf 810740302977712260) (lf 810740302977712260)) (lf 869299194305052832) (lf 9371950412022486253726)) (node (node (lf 7674638256168252850316) (lf 3490135) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879702671) (lf 139653412798566) (lf 11879702671) (lf 11879702671)) (lf 7315628109) (lf 110016382146554406048989228)) (node (node (lf 963870386419851410) (lf 126453501706256) (lf 963870386419851410) (lf 963870386419851410)) (lf 1499191) (lf 1744981) (lf 2007219)) (node (node (lf 122606352326807) (lf 12886237248) (lf 122606352326807) (lf 122606352326807)) (lf 139100906021021) (lf 53332555767837) (lf 141304224653501))) (node (node (node (lf 10134560903) (lf 3309867) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 15033172035) (lf 1384489) (lf 1384489)) (lf 55531042086981) (lf 123709890896033)) (node (node (lf 46730922074131) (lf 3391845) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783081) (lf 7449731143) (lf 140203907735759)) (node (node (lf 50029859676187) (lf 15435874328) (lf 50029859676187) (lf 50029859676187)) (lf 35737953558581) (lf 1098999269653250196) (lf 958517)) (node (node (lf 53328528793629) (lf 1925283) (lf 53328528793629) (lf 53328528793629)) (lf 35738356244535) (lf 123709890928845) (lf 115457101795695841518534718))) (node (node (node (lf 92918464454791) (lf 3277119) (lf 92918464454791) (lf 92918464454791)) (node (lf 10994736881380318609442) (lf 14227898452) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 127008023109831) (lf 7449927719)) (node (node (lf 99516339626117) (lf 3391859) (lf 99516339626117) (lf 99516339626117)) (lf 7084346957107568115856) (lf 62128917192721) (lf 7584194609)) (node (node (lf 1286173) (lf 117658213859356) (lf 1286173) (lf 1286173)) (lf 4228341787) (lf 53332287348821) (lf 8523800631)) (node (node (lf 53330676293649) (lf 126455112319016) (lf 53330676293649) (lf 53330676293649)) (lf 106115691405495) (lf 53332690034775) (lf 141304224686273)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 12214362166) (lf 1368227) (lf 1368227)) (lf 11806208975238779568176) (lf 140202833862863)) (node (node (lf 96217938927759) (lf 3178833) (lf 96217938927759) (lf 96217938927759)) (node (lf 15906218149) (lf 138553498501216) (lf 15906218149) (lf 15906218149)) (lf 1925325) (lf 909419)) (node (node (lf 30238650327047) (lf 85771570872336) (lf 30238650327047) (lf 30238650327047)) (lf 93091568025198314593337364) (lf 5839167571) (lf 1007735)) (node (node (lf 8117414155484147122316) (lf 126454441230366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311917) (lf 14698569883) (lf 16980598971))) (node (node (node (lf 11074183301) (lf 3359007) (lf 11074183301) (lf 11074183301)) (node (lf 100617059377319) (lf 123158187999296) (lf 100617059377319) (lf 100617059377319)) (lf 1153027620231053472) (lf 53332555800609)) (node (node (lf 82814444134824463330082835) (lf 3277149) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040452263) (lf 16913358972) (lf 16040452263) (lf 16040452263)) (lf 14832738501) (lf 139104127393965)) (node (node (lf 48930482233367) (lf 286744) (lf 48930482233367) (lf 48930482233367)) (lf 93696104730989123407855638) (lf 102762974708232082422267924) (lf 2023603)) (node (node (lf 122608365592731) (lf 14227767331) (lf 122608365592731) (lf 122608365592731)) (lf 106115557073053) (lf 68725718556749) (lf 9445872513900345131196))) (node (node (node (lf 11208351879) (lf 3424565) (lf 11208351879) (lf 11208351879)) (node (lf 3288670245) (lf 15435874371) (lf 3288670245) (lf 3288670245)) (lf 13758931077) (lf 9445746397716005126304)) (node (node (lf 29139004497941) (lf 3178857) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607919) (lf 16040730831) (lf 140203773452463)) (node (node (lf 102815008792731) (lf 16912449560) (lf 102815008792731) (lf 102815008792731)) (lf 4362543159) (lf 103366625961301253300994070) (lf 7852564565)) (node (node (lf 35736342749201) (lf 16912769148) (lf 35736342749201) (lf 35736342749201)) (lf 35738356211743) (lf 123709890863261) (lf 9445881521099734106302))) (node (node (node (lf 9731907717) (lf 3440961) (lf 9731907717) (lf 9731907717)) (node (lf 1925293) (lf 131955623329876) (lf 1925293) (lf 1925293)) (lf 14027382981) (lf 131407143297191)) (node (node (lf 810733704834072708) (lf 3449251) (lf 810733704834072708) (lf 810733704834072708)) (lf 1466419) (lf 16174948559) (lf 132507192107185)) (node (node (lf 51129505521685) (lf 10469859356) (lf 51129505521685) (lf 51129505521685)) (lf 16845873339) (lf 53332287348761) (lf 17114783927)) (node (node (lf 106113677910161) (lf 138549740404776) (lf 106113677910161) (lf 106113677910161)) (lf 106115691372703) (lf 69825498701911) (lf 1157564759124345024)))) (node (node (node (node (lf 1089541) (lf 3457297) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 123157516910646) (lf 55528894308389) (lf 55528894308389)) (lf 106115691421873) (lf 122610245099679)) (node (node (lf 113811198828687) (lf 3375445) (lf 113811198828687) (lf 113811198828687)) (node (lf 8707709976289488437388) (lf 1925220) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1794243) (lf 1958123)) (node (node (lf 118208171532435) (lf 92368640737296) (lf 118208171532435) (lf 118208171532435)) (lf 103915996881045) (lf 5839151123) (lf 1007667)) (node (node (lf 86441664369572614550798358) (lf 139648580960286) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570810909) (lf 53332555817045) (lf 14020088513050675347548))) (node (node (node (lf 1543577607) (lf 3309861) (lf 1543577607) (lf 1543577607)) (node (lf 127005875314855) (lf 15772155968) (lf 127005875314855) (lf 127005875314855)) (lf 581699) (lf 12986944728738600452128)) (node (node (lf 10403111059) (lf 3375457) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 139654083887216) (lf 1450033) (lf 1450033)) (lf 15906480269) (lf 69826572574823)) (node (node (lf 84628054144109948558278664) (lf 12214255640) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 105015642742935) (lf 134705007206597) (lf 1859795)) (node (node (lf 8191075032088930599054) (lf 15033172003) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139100905971885) (lf 105180088500219139439820828) (lf 9445872510601273245884))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 792726454291169416) (lf 16107044931) (lf 792726454291169416) (lf 792726454291169416)) (lf 1630279) (lf 1053968771877191842)) (node (node (lf 29139004465157) (lf 3309933) (lf 29139004465157) (lf 29139004465157)) (lf 132503030833321) (lf 14966972559) (lf 9372026984762365821102)) (node (node (lf 102815008776339) (lf 10940022812) (lf 102815008776339) (lf 102815008776339)) (lf 35737953542169) (lf 103367511432038389123694614) (lf 16980549813)) (node (node (lf 35736342732825) (lf 100066832859176) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956063) (lf 139103053717661) (lf 9408965512754617893054))) (node (node (node (lf 24740957921293) (lf 3547567) (lf 24740957921293) (lf 24740957921293)) (node (lf 1053944579064430754) (lf 14362116182) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 13960265924) (lf 1108012517094375590)) (node (node (lf 954862087519248516) (lf 3391869) (lf 954862087519248516) (lf 954862087519248516)) (lf 3691405331) (lf 132505178595473) (lf 141303419347153)) (node (node (lf 85837127663781805736230924) (lf 10603487262) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9224227824150620029082) (lf 5973385241) (lf 1144050110474928310)) (node (node (lf 123705863938193) (lf 12080144436) (lf 123705863938193) (lf 123705863938193)) (lf 140200686117023) (lf 69825498701855) (lf 3162371))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3260675) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1008911880453062800) (lf 12080414772) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 140200551833775) (lf 105784551419033653416149022)) (node (node (lf 95118293049477) (lf 3342663) (lf 95118293049477) (lf 95118293049477)) (node (lf 7315365933) (lf 138552827412566) (lf 7315365933) (lf 7315365933)) (lf 13960249480) (lf 7584145449)) (node (node (lf 17044108140551) (lf 3359103) (lf 17044108140551) (lf 17044108140551)) (lf 12282388627) (lf 132505178579089) (lf 9445818464107209818288)) (node (node (lf 103914654638229) (lf 105563719991326) (lf 103914654638229) (lf 103914654638229)) (lf 33539064504349) (lf 14967087323) (lf 8523849851))) (node (node (node (lf 4630814725) (lf 3408153) (lf 4630814725) (lf 4630814725)) (node (lf 99517145063557) (lf 131953610063926) (lf 99517145063557) (lf 99517145063557)) (lf 141300197744801) (lf 140202699514015)) (node (node (lf 6493974569610265067656) (lf 3359063) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 7449468943) (lf 15772467302) (lf 7449468943) (lf 7449468943)) (lf 6241787981) (lf 68727060930605)) (node (node (lf 118209782145159) (lf 117657408552976) (lf 118209782145159) (lf 118209782145159)) (lf 1098977826827436180) (lf 14698602707) (lf 2056437)) (node (node (lf 122606352326811) (lf 12214255651) (lf 122606352326811) (lf 122606352326811)) (lf 139101174472891) (lf 68725718605853) (lf 14020088509751603462204))) (node (node (node (lf 2617434119) (lf 3195179) (lf 2617434119) (lf 2617434119)) (node (lf 6715398561535624495238) (lf 14228676692) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1728707) (lf 123710025113761)) (node (node (lf 1220629) (lf 3539297) (lf 1220629) (lf 1220629)) (lf 35737416605713) (lf 7449747535) (lf 140203907735783)) (node (node (lf 1269787) (lf 14362001432) (lf 1269787) (lf 1269787)) (lf 1107986125593821334) (lf 1098999269653364884) (lf 1024117)) (node (node (lf 18144022470681) (lf 15436374118) (lf 18144022470681) (lf 18144022470681)) (lf 9298023808194401632412) (lf 139103053766869) (lf 14093884496544902398014))) (node (node (node (lf 22541666164741) (lf 3522875) (lf 22541666164741) (lf 22541666164741)) (node (lf 96768365985928) (lf 17047249022) (lf 96768365985928) (lf 96768365985928)) (lf 15503909063) (lf 6778560549)) (node (node (lf 99516339626131) (lf 3342703) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607913) (lf 53331750412305) (lf 7584211025)) (node (node (lf 981886983952629915) (lf 10469531676) (lf 981886983952629915) (lf 981886983952629915)) (lf 4362543129) (lf 1108003719927611542) (lf 974935)) (node (node (lf 35736342700049) (lf 117659019165736) (lf 35736342700049) (lf 35736342700049)) (lf 69823216607263) (lf 9298167940976811278492) (lf 141304358904001)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 138550545711156) (lf 417827) (lf 417827)) (lf 9371810785588751483038) (lf 123710025162959)) (node (node (lf 43432789811215) (lf 3260747) (lf 43432789811215) (lf 43432789811215)) (node (lf 15906250925) (lf 15033262176) (lf 15906250925) (lf 15906250925)) (lf 1695949) (lf 925737)) (node (node (lf 47830433718279) (lf 3506559) (lf 47830433718279) (lf 47830433718279)) (lf 31339638464533) (lf 132506252353681) (lf 1007733)) (node (node (lf 8117288054694580748428) (lf 117658348077086) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738221977629) (lf 14967070931) (lf 8523833403))) (node (node (node (lf 13221568645) (lf 3326235) (lf 13221568645) (lf 13221568645)) (node (lf 810742502000967812) (lf 13087801408) (lf 810742502000967812) (lf 810742502000967812)) (lf 1153027620231151792) (lf 1843297)) (node (node (lf 7674638256168252850312) (lf 3539287) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16040468655) (lf 16107044971) (lf 16040468655) (lf 16040468655)) (lf 14027432133) (lf 139104396091597)) (node (node (lf 963870386419851398) (lf 131951059927056) (lf 963870386419851398) (lf 963870386419851398)) (lf 34638441930775) (lf 51133264076883) (lf 2056439)) (node (node (lf 87421577519247) (lf 1597475) (lf 87421577519247) (lf 87421577519247)) (lf 106115557138605) (lf 68725987057741) (lf 141304224522429))) (node (node (node (lf 11208302727) (lf 3326251) (lf 11208302727) (lf 11208302727)) (node (lf 2751782949) (lf 15033983072) (lf 2751782949) (lf 2751782949)) (lf 55531042021381) (lf 1153045214564942032)) (node (node (lf 29139004465171) (lf 3424613) (lf 29139004465171) (lf 29139004465171)) (lf 97318524493969) (lf 7449862223) (lf 140203907735727)) (node (node (lf 10404369013426501156891) (lf 876568) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 31339772813337) (lf 1761367) (lf 8389566565)) (node (node (lf 18144022437905) (lf 16107044899) (lf 18144022437905) (lf 18144022437905)) (lf 35738356244511) (lf 139103322218709) (lf 141304358887647))) (node (node (node (lf 9731907719) (lf 3350935) (lf 9731907719) (lf 9731907719)) (node (lf 1433773) (lf 126458065109076) (lf 1433773) (lf 1433773)) (lf 118211393151111) (lf 6912794663)) (node (node (lf 117108525670533) (lf 3506547) (lf 117108525670533) (lf 117108525670533)) (lf 8855301943827497320616) (lf 12396716473473078771788) (lf 7583965233)) (node (node (lf 18143888236565) (lf 123155772080156) (lf 18143888236565) (lf 18143888236565)) (lf 94905178124558541550665754) (lf 5973401685) (lf 7986667575)) (node (node (lf 88521357631633) (lf 11275165736) (lf 88521357631633) (lf 88521357631633)) (lf 106115691405471) (lf 69825498701915) (lf 141304224555201)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 13087719478) (lf 1466531) (lf 1466531)) (lf 11806208975238779568160) (lf 123710025097375)) (node (node (lf 113810124972175) (lf 3211601) (lf 113810124972175) (lf 113810124972175)) (node (lf 12684992653) (lf 139653010145376) (lf 12684992653) (lf 12684992653)) (lf 1695939) (lf 876643)) (node (node (lf 47832447049751) (lf 86871082516496) (lf 47832447049751) (lf 47832447049751)) (lf 93091568007182266614972436) (lf 6107603027) (lf 974931)) (node (node (lf 8117414157133615890572) (lf 10604077086) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723839311901) (lf 16846119067) (lf 17114816731))) (node (node (node (lf 13221666949) (lf 3490079) (lf 13221666949) (lf 13221666949)) (node (lf 96218610196615) (lf 12885721152) (lf 96218610196615) (lf 96218610196615)) (lf 1153027620096835744) (lf 12986944728738600517712)) (node (node (lf 10134659219) (lf 3342685) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 17046683755) (lf 16040583343) (lf 16040583343)) (lf 15906480325) (lf 1080994218401956012)) (node (node (lf 31338296188949) (lf 1335320) (lf 31338296188949) (lf 31338296188949)) (lf 93696104703966975552176150) (lf 102762974726246480931749908) (lf 2056419)) (node (node (lf 122606218043535) (lf 14228414548) (lf 122606218043535) (lf 122606218043535)) (lf 139101174472877) (lf 51132995575837) (lf 9445872513900345000124))) (node (node (node (lf 11208417415) (lf 3473717) (lf 11208417415) (lf 11208417415)) (node (lf 3288670217) (lf 15436636262) (lf 3288670217) (lf 3288670217)) (lf 14295801989) (lf 1153045214564843680)) (node (node (lf 46731190542357) (lf 3211625) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849681) (lf 14966972615) (lf 140203773255855)) (node (node (lf 120407194837147) (lf 17046683672) (lf 120407194837147) (lf 120407194837147)) (lf 3825655849) (lf 103367511432038939215151126) (lf 7852564533)) (node (node (lf 53328528793617) (lf 17046683683) (lf 53328528793617) (lf 53328528793617)) (lf 69823350956087) (lf 139103322218653) (lf 9445881521099733975230))) (node (node (node (lf 11342520453) (lf 3473729) (lf 11342520453) (lf 11342520453)) (node (lf 1532079) (lf 138552693194836) (lf 1532079) (lf 1532079)) (lf 13356277897) (lf 1108016365720846534)) (node (node (lf 954848892909928580) (lf 3187075) (lf 954848892909928580) (lf 954848892909928580)) (lf 3691421747) (lf 14027448465) (lf 141303419363537)) (node (node (lf 51131384602653) (lf 131951865233436) (lf 51131384602653) (lf 51131384602653)) (lf 12819325083) (lf 5973401625) (lf 16577781975)) (node (node (lf 123705863954577) (lf 139649252048936) (lf 123705863954577) (lf 123705863954577)) (lf 140200686117047) (lf 53332690001951) (lf 1157564759124213952)))) (node (node (node (node (lf 1409359877) (lf 3490067) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 12214632502) (lf 55528894341157) (lf 55528894341157)) (lf 106115691421857) (lf 140202699612319)) (node (node (lf 783713206245908614) (lf 3391829) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7449485359) (lf 16107044964) (lf 7449485359) (lf 7449485359)) (lf 1925339) (lf 1925347)) (node (node (lf 118209782145171) (lf 98965710602256) (lf 118209782145171) (lf 118209782145171)) (lf 134702322458773) (lf 102157552558725185994768402) (lf 811059)) (node (node (lf 86441664369572614550798350) (lf 11274616867) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723570745373) (lf 68725987057755) (lf 14020088513050675347516))) (node (node (node (lf 2617319431) (lf 3162407) (lf 2617319431) (lf 2617319431)) (node (lf 127004935774343) (lf 131954281152576) (lf 127004935774343) (lf 127004935774343)) (lf 680003) (lf 12986944728738332016672)) (node (node (lf 12013723795) (lf 3408225) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622121) (lf 139654889193596) (lf 35737416622121) (lf 35737416622121)) (lf 8707854109071898083468) (lf 69826572574799)) (node (node (lf 84628054252200188107210772) (lf 12885426200) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 135802505322663) (lf 121510330671253) (lf 1859763)) (node (node (lf 8191210140627843104918) (lf 15033720928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971869) (lf 105181121517887267174711324) (lf 2089087))) (node (node (node (lf 1122313) (lf 3408183) (lf 1122313) (lf 1122313)) (node (lf 96768366002340) (lf 16107724912) (lf 96768366002340) (lf 96768366002340)) (lf 12027736546106338197510) (lf 7315693667)) (node (node (lf 46732801187861) (lf 3342701) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766673) (lf 16040714383) (lf 9372022478413690945710)) (node (node (lf 120407194820755) (lf 92369446043676) (lf 120407194820755) (lf 120407194820755)) (lf 4362543157) (lf 122609976533143) (lf 16443416757)) (node (node (lf 53328528777241) (lf 105564391079976) (lf 53328528777241) (lf 53328528777241)) (lf 69823216705591) (lf 139103053652125) (lf 141304359002353))) (node (node (node (lf 86321394720901) (lf 3227973) (lf 86321394720901) (lf 86321394720901)) (node (lf 1417261) (lf 126458199326806) (lf 1417261) (lf 1417261)) (lf 114362498449544) (lf 1108016365720617126)) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (lf 12282405043) (lf 15101206733) (lf 141303419347121)) (node (node (lf 88521223397525) (lf 10940039198) (lf 88521223397525) (lf 88521223397525)) (lf 1548349) (lf 6510288921) (lf 974905)) (node (node (lf 123708011454621) (lf 13087703092) (lf 123708011454621) (lf 123708011454621)) (lf 105015911309471) (lf 69825364451359) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2b060e583d5082d 0x29aa561c74b0f05 0x29ea562ca690ae6 0x2b1656285790ade) (w 0xd061a087350691 0xd2641488f51181 0xc86190872d0655 0x2b1e07682290776)) (q (w 0xc82564c2ff0689 0x1f1a565c0ed044e 0x1db41f28acd8f0e 0x2b4628a8556959f) (w 0x2b4e3ce871b0a61 0x2b561f883fb04f9 0x2b5e38b871b0f8d 0x233256cc7e90cb1))) (q (q (w 0x1c5c2aa48cd91fe 0x205c45385558ab6 0x2b6e0a1855b904a 0x1ee63de87270f71) (w 0x1ef62fb85750aa9 0xbdc3ac80db0629 0x1dcc310856095bb 0x2b8648488a695bf)) (q (w 0x2094571c90910b9 0xbdc09f833515cb 0x17f45674ae781b6 0x2bae47f88fc95d3) (w 0x18ec3ce8aed917e 0x12e425a819495df 0x1cd439f867895e3 0x4442b8813e95e7)))) (q (q (q (w 0x22c04980aa95eb 0x1ce43e940938942 0x2e40b14af78e66 0x2b84412417f82fe) (w 0xcd257dc55715f3 0x218c57ec7c70e3a 0x22b44088813121a 0x1c842ab4aff9156)) (q (w 0x1cac2a24b018e32 0x1ce42a345458a9a 0x2c0e3ad87b30a9b 0x45c582c2f70669) (w 0x1d6c3c887b2960f 0x2c2e3b985649613 0x23ec586c909120d 0x180c3d087c7161f))) (q (q (w 0x15a2588c7870ed6 0x11842b1c5630e66 0x115c2a445698c1e 0x1c9c58ac0f31627) (w 0x35418a4b178e72 0x1ef608587bc9633 0x9f258dc72f0f65 0x1e0a1f7c3ef07f2)) (q (w 0x1f8c3db43f98e8e 0x242444e4b1d8f22 0x23fc4394b1f914e 0x2c8e47c888a9643) (w 0x1eda592c5090c9d 0x1d7458e4b278f22 0x242445e4b298766 0x14d2596c9071657))))) (q (q (q (q (w 0x1d2c2b78553163e 0x23ac3914b2f8a2a 0x15cc31f48eb902e 0x2cce205827c9663) (w 0x17259ac8f510a9 0x2b8c428405d88d2 0x2ce63a68782966f 0x2cee3ba84090689)) (q (w 0x22fc59ec8ff113d 0x2d062b98782967f 0xcca595cb2b114d 0xc5a42ec85d06a2) (w 0x205c4284b4386a2 0x1ddc11e867c968b 0x119c33e4b4788ce 0x251c5a389389693))) (q (q (w 0x230a5a3c93d129a 0x2c8442948c3918a 0xc5c5a2885c9697 0x2d163bd834490bb) (w 0x1f0a5a6c4670acd 0x23d44504b4f8f0e 0x2d4e38d87c296a3 0x19025aac813121d)) (q (w 0x2d5e44f880f117e 0x1f125acc4530a85 0x1e443da4b5b8f0e 0x2d7e234856296bb) (w 0x2cba5b0c3d70f8d 0x1c4c3c14b2f8ece 0x2d963088b5e96c7 0x2c9a5b3c90910e1)))) (q (q (q (w 0x1a0c5454b698fc2 0x2db6284848496d7 0x21c25b7c74b0a6d 0x1cd41924b7195c6) (w 0x2dd616c827c96e7 0x15125bbc3510f05 0xb9c21b4b7988a6 0x2df6284865896f7)) (q (w 0x10625a1c2f71685 0x1c4c1884b7f8796 0x1cec3da43118636 0x204c418431b8e5a) (w 0x1edc3ad8a6c9063 0x1d743ad8a009703 0x213445d88909707 0x9f25c2c26d091a))) (q (q (w 0xe9c1db869d0d9e 0x2e2611d8346970f 0x3ac5c5c3030649 0x2e3e173842e971b) (w 0xc825c8c4690035 0x1d6c3db4b938446 0x2e5e3a48782972b 0x1d745ccc3b30f6d)) (q (w 0x2e763a585389737 0x213e136880d109d 0x159a42ec35110b9 0x14842a34b9f8e56) (w 0xbdc3b4885c9743 0x2e8e3ba834490bb 0x10ba5d2c76916ed 0x2e9e1d9822315aa)))))) (q (q (q (q (q (w 0x2ea61df875d0f6d 0x2b3a5d5c79504f9 0x2e9231ec63d165a 0x1d6c2a34bad8e9a) (w 0x12125d8c5dd175f 0x9f25d9c483095e 0x23fc4294bb58512 0x2ee635787b8976f)) (q (w 0x231442c4bbb8bbe 0x159a5dfc8a3177b 0x3a42a24bc188d2 0x252a5e1c4530bb6) (w 0x2f1e4a98bc58d16 0x19fa5e4c3070035 0x1e0a5e5c23d0ef2 0xc925e6c74d06be))) (q (q (w 0x8d41a04bcf877e 0x2f4e200827c97a3 0x10645b3cb67120d 0x14e65ab853897ab) (w 0x252a5abc8c51145 0x16ac4aa4bd78cd2 0x2e462228b9097b3 0x98a324c6490f6d)) (q (w 0x1e0a5edc213042a 0x2d7a5eec74b0ade 0x1e343e34bdf8c12 0x1ccc3a083468f1b) (w 0x2f8e3c9859897c3 0x193a5eec76717b9 0x21341364be58ba6 0x1d6c2e78b68909b)))) (q (q (q (w 0x2fa611f826497cf 0x1c225f5c5d71751 0x2f241a34bed8fe2 0x2f2611e877908d6) (w 0x2fbe29581590b31 0x2fc616c822304cd 0x2fce35882dd0e15 0x241c5facad70aad)) (q (w 0x18fc45e8817114e 0x203c42f48178ae6 0xd4417b8853066a 0x229e3b4874d1686) (w 0x241e4bf898b0035 0x26a44c5c77b068d 0x2f3a5fbc215042e 0x205a5e7c2ff0eba))) (q (q (w 0x15cc2aa48178bea 0x2fee173826497f3 0x24025fecb71082d 0x1e8418a8bff966a) (w 0x1d4c06a85b3073a 0x300e5ff87a09803 0x162c3a14c058622 0x301e2ed8b788b17)) (q (w 0xcca604c59b0f41 0x21c420b4c0b87ae 0xf5c5fe8332981b 0x2c8447e4c0f8eda) (w 0x22ba608c4171643 0x304e432855d102a 0xc5260acc030625 0x7644994c178e42))))) (q (q (q (q (w 0x123459188e09833 0x23d44554c1b8d8a 0x1f4a60ec90d1157 0x23d44304c1f8f22) (w 0x1f1c1998861921a 0x308e47988029843 0x9f2612c0071092 0x2232613c3ab077a)) (q (w 0x308e24680071846 0x23f640788fd0f41 0x2232614caed0f41 0x17d42a94c2b91e6) (w 0x172c2cc4c2d8ed6 0xbdc1994c2f82ae 0x1db4619c34d1863 0xeb41e0827c986b))) (q (q (w 0x30de59687c6875b 0x9f2405c80d1015 0xc9c19283ff0522 0x1d0a406c2ff1592) (w 0x230c31b4c39860a 0x30ee57485fd121e 0x218c61ec8c51159 0x2e2e0738b8a987f)) (q (w 0x2f3a620c30504f9 0x1e1c3ce4c4381da 0x30d61eb8c34988b 0x1d0a623c3d71841) (w 0x37c2994c498f26 0x1e82625c7590b5a 0xf946104c4d8f0e 0x313e3c3876d0bfa)))) (q (q (q (w 0x10c2576caed0c81 0x2cfc31d4c5187da 0x315660887a098a7 0xc5462bcb4b082d) (w 0x134435984a098b3 0x316e22287090e06 0x1c02614cc290c75 0x18ea62ec709051e)) (q (w 0x1dbc5834c5f9656 0x1ae2630c34f160f 0x9f2631c70118ba 0x2c843cf4c658f32) (w 0x30fe61f83369643 0x20b2633c0c70329 0xed41f7482d902a 0x31a60f88437086a))) (q (q (w 0x2582635c4ed0c7d 0x2d444804c6d81ae 0x1e8438d853298df 0x204c48088a318e3) (w 0x204e42a88591022 0x200e4028803000d 0x14ca402c7511025 0x240439088111142)) (q (w 0x1d4440287a1062a 0xac4154842e9023 0x1c2425986b89027 0x5540df48558e06) (w 0x228e03481429143 0x239a639c3911021 0x31041a24c75909e 0xc8a63bc2150486))))))) (q (q (q (q (q (q (w 0xd746394c7985fe 0x20544324c7381b6 0x31ee11c827c90cb 0xc5a63ec3531815) (w 0x31fe06d834f05ee 0x9b240ac81510b5 0x201418a485b984a 0xd741c8871d184b)) (q (w 0x31ce06d875118e6 0x9b2640c7511849 0x31bc29948499092 0x1c5c642c79d1907) (w 0x1232643c7510e2a 0xe8c13e488d911a 0xeec1d4827c9913 0x322e0ab85988753))) (q (q (w 0x209a646c7970c3e 0xc92429c85311fe 0x36c18b4c8f8522 0x1db463e4c918eb2) (w 0x4241f28ae698fb 0x36c6364c938eda 0x203c44f8b9c98db 0x1db40848338901f)) (q (w 0x325638e87c6913f 0x1a64bcb3d104d 0x227a3fec7ff0ffa 0x2be42ac47ff87ca) (w 0x14543b7811115ea 0x22b45aa87c2913f 0x2d562d6863a915b 0x1f5264cc1df0c75)))) (q (q (q (w 0x3fc2aa4c9b87ee 0x1a863508c64993b 0x31962998c97027d 0x324264fcc970a65) (w 0x20a2650c20b041e 0xc141be482991ea 0x17d462f8c2c9947 0x32963c887d498bf)) (q (w 0xcc2653c5151859 0x258a198c3390e32 0x42c4c243398b5a 0x1b141e88c749953) (w 0x31d63e187c7054a 0x32ae18a871d0f41 0x2ef64158bbd0629 0x32b62aa8b2b0c7d))) (q (q (w 0x32be4f385f513ed 0x32c629283070e85 0x32ce07481530189 0x277a65ac4030fb9) (w 0x32aa65bca13047a 0x32ae3a9890310b2 0x151a623c76d188d 0x37c6124cb98bba)) (q (w 0x30ca612c753073a 0x315c1894cbb87aa 0xe740e68c28997b 0x1a943ce4cbf8ea6) (w 0x330e29085649983 0x1a9e353839b0f3d 0x22e62468b231171 0x32d21e2c3730789))))) (q (q (q (q (w 0xebc6444b238f32 0x32d614883c69913 0x1942662cb370629 0x14842a44cc78c26) (w 0x30962dc8c249993 0x1f1a665c5290e85 0x1e82666c60307ba 0x12cc3814ccf98de)) (q (w 0x15c444f4cd18e12 0x5c009812a913f 0x10c41698c8899a7 0x35c4b14cd5886a) (w 0x336605b80f699af 0x1ed439d82890645 0x2540574cdb851e 0x337e2dc853299bb))) (q (q (w 0x52e0a5814d1709 0x5361378273081d 0x338600580090255 0x10c4157828b05e1) (w 0x183c2b04ce3886a 0x149c304856099cb 0x33a6294856699cf 0x4f2675c77b023e)) (q (w 0x18443eb4ced81fe 0x14ca677c77b07ee 0x263258fcad1163e 0xed413e4cf18216) (w 0x18643eb4cf3874a 0x327e64f813c99eb 0x16e4641cc830f41 0x33de06b87510f0e)))) (q (q (q (w 0x9cc180822b0645 0x16402d834699f3 0x33f626c86dc99f7 0x2b3a67fc58d02d1) (w 0xb5421a4d018c06 0x10dc1f98cf29a07 0x33cc6284d05886a 0x341417082d504fa)) (q (w 0x341e27f865898a3 0x31bc3d24d098ba6 0x233e47a88ce8f4b 0x10c421b82e107dd) (w 0x342e309865691eb 0x343627c860f0cad 0x1f32046c08d0295 0x23a4468414b8e3a))) (q (q (w 0xc941b88cb491a3 0xaa421a4cb5864e 0x344639d83249a1f 0x14d42cd80c70f6e) (w 0xb8413e4d138a62 0x10c421b83ed07e6 0x345e12183429a2b 0xdf268cc3ed04f9)) (q (w 0x30745684d1b82aa 0x347e346894a9a3b 0x34863ba83f70685 0x348e015802d0641) (w 0x1212677c7e919dd 0xda468f4d2580f6 0x1d1c3a58a769a4f 0xcf402b82469a53)))))) (q (q (q (q (q (w 0x1fbc5f54d2b8562 0x2ed61558bb49a5b 0x45c3018d1d1a01 0x14433e4d1d8ede) (w 0xcac1808bb49a5f 0x1e72195c437064a 0x1f52698c53118de 0x34ce3b886810e6e)) (q (w 0x1c2269ac4b30cb1 0x202c0034d378a12 0x34e63b886789017 0x19f269dc6110ac5) (w 0xb546444d3d8eee 0xfcc68783429a7f 0x1c9c3928c9a9a1f 0x35063468a9e9937))) (q (q (w 0x9141a34d438d1e 0x10d41f98c889a8b 0x2440574d47886e 0x352e3b58ccc9a93) (w 0x2c426a6c371081d 0x101c5e94d4f87ba 0x35462dc87a097a7 0xd0a6a9c277078d)) (q (w 0x101c3ea8d55856a 0xd1a6abc7750f22 0x356617f8ac90562 0x356e397879504fa) (w 0x28da6aec7791a2d 0x35646a64d5f8d1a 0x11ac2424d4d9592 0xc9a6b1c5091ac3)))) (q (q (q (w 0x18445854c8f991e 0x21ee43e887a9617 0x10141a082b30385 0x359e5e98ac89acb) (w 0x180c6668c1d0aad 0x35326b4c76b0f0e 0xbfc1928d59101a 0x35363ba8d66901b)) (q (w 0x359e1fb87751591 0x355e17f8d57184d 0x33da6b5c6a10fa9 0x1540534cf78a2a) (w 0x440964d6d809e 0xfbc21a412d825e 0x2407b412f83f2 0x337a6b8c0111adf))) (q (q (w 0x35ce3a3856f0a2a 0x151a6bac68d1385 0x1a345034d778b9e 0xe9c13e4d7986c2) (w 0x1a245044d7b876e 0x1d6406f8cde9afb 0x9bc13b83c89aff 0x35ec1578ca48793)) (q (w 0x360e39d87d49b03 0x20e258fc515163d 0x1e1c666483990fa 0x1f5c36786a0999b) (w 0xf2c3eb4d858fb6 0x1234615887e9b0f 0xf745ea487f88a2 0x2ccc6c24c2b999a))))) (q (q (q (q (w 0x2cce3b886c71646 0x34fe6a38d3f1a29 0x351e1d782e1086d 0x1a8413e84030fad) (w 0x1cec34d87b49b13 0xecc21883250656 0x1f6439787da8657 0x265408b8a208fb3)) (q (w 0x362e3018acc8fb7 0x363601882930455 0x3632695c2151a55 0x85c1854d8d8426) (w 0x1b7e34e86de8617 0x11ca36cc69d0db1 0x1a7436d4473888a 0x1976224865c8db7))) (q (q (w 0x91a22dc44308b5 0x8541254247842a 0x92610a82488497 0x1ada36ec69d0db9) (w 0x1a6c35c46b78d36 0x8ae109822a8d73 0x8ba116c2130459 0x84c5da422f8426)) (q (w 0x33f634e8cfc976b 0x8ca356c6930d59 0x10fc28f4233841a 0x114621d84508a3f) (w 0x1b1222fc43d08bd 0x1a5c32d46c58d2a 0x88610582208cb7 0x2d0a56ec34f15b9)))) (q (q (q (w 0x1c45f44b438e9a 0x31fe3ac8c7e97d3 0x1f1a653c56d194d 0x1db45b04d8f8ec6) (w 0x21763a6885c96c3 0x337a605c76d1815 0x1dac6664cdf8ea2 0x336e1de8cda999b)) (q (w 0x2bfa6c5c76b1b15 0xd3c6494aff8eda 0x31de3bc8c769927 0x33e262dc27518b5) (w 0x15c467b4cf984f6 0x2b9e1a78ae699ef 0x205a5e4c4451791 0x1db461048178ece))) (q (q (w 0x32fe2d98cbe9843 0x3602642c7511909 0x1dac615442b8856 0x36063b187829857) (w 0x24a5d3c213174d 0x1d746894093802a 0x202640480069a27 0x1a400c801000d)) (q (w 0x207c05a4007900e 0x201e422826c816b 0x9b240fc84704d9 0x219c1b7426d9096) (w 0x2116444848c86df 0x1232423c88b0919 0x2244246484b911e 0x1236449848c90cf)))))))) (q (q (q (q (q (q (q (w 0x147a444c8990a3d 0x232c32d451f9136 0x196e464865a9117 0x1c8a447c8ed0e45) (w 0x23bc391489191e2 0x20d648488348e47 0x2072447c8ff111d 0x2314415481d91d2)) (q (w 0x20de46288369057 0x20ca05ac8c50169 0x21f41b7483390fa 0x20fe47b883e86df) (w 0x2112403c8f7100d 0x23e4400484591ee 0x207e47c881e9003 0x196a423c8f9108d))) (q (q (w 0x23cc41d465b91f2 0x21f647988829077 0x2362441c8f31111 0x2394003488991ca) (w 0x9b6472826c800f 0x2202425c8e51095 0x22ec44248819176 0x202645d8808910b)) (q (w 0x20ba433c8bb10cd 0x21bc40d482f90de 0x125e24b801a9037 0x6a223c4470035) (w 0x26bc00d44438886 0x224e52d801a90df 0x6a21cc4390035 0x112400d4445888a)))) (q (q (q (w 0x1246248801a8893 0x6a24ec49d0035 0x294c00d489993c6 0x22ee523801a9137) (w 0x6a462ca2f0035 0x299c00d48c994c6 0x236652f801a9197 0x6a472ca4b0035)) (q (w 0x295c00d48e9942e 0x23be4a1801a91db 0x6a478ca4f0035 0x248c00d48f393fe) (w 0x6e4b4801a91ef 0x128200cc0190941 0x3c25048f99366 0x5600a84a0801f))) (q (q (w 0x1972250c9cd11f1 0x824437465d8432 0x224e4e5889290df 0x112221cc9b10871) (w 0x84444544498432 0x196e108865a9117 0x226a44cc9a11131 0x26dc45d489b9386)) (q (w 0x23164d688c49177 0x232a464c9d51191 0x274446c48cb93b2 0x23964dd88e491b3) (w 0x23b2474c9a911d1 0x24dc47748ed938e 0x23c64df88f091df 0x23da479c9a511e5))))) (q (q (q (q (w 0x257400d48f79236 0x23e63ae8cda8037 0x10aa47fcc770681 0x24049441d883a) (w 0x5400784468127 0x149457b86cd0857 0x242430a842a9213 0x1494291869b0d5e)) (q (w 0x1d6c2e785471606 0x149422b84468857 0x1d6c2e785470a8a 0xe3c1c889789213) (w 0x323c016822a9237 0x45c19a4923864e 0x1de433e494387aa 0xcd24d7c23d12d3))) (q (q (w 0x273648889b390ca 0xbdc1f28d0106a2 0x524f1c767022e 0x1eda4ffc60b0c2a) (w 0x28be35b8a178532 0x151c2a284b70e72 0x291e2e78b030eb6 0x8ba179c2ab05e5)) (q (w 0x8fc5f482630512 0xf941a88b069497 0x323c1e38324949f 0x2e8a529c73b0f32) (w 0x1d245364a5797a6 0xd7c4fc4a5b8e96 0x1b1c3814a5f86aa 0x1f5c15b840c94c7)))) (q (q (q (w 0xc9a206c791183e 0x2c0e17f8a67844e 0x1a2c5034ba38eba 0x1a2c55e4c77941a) (w 0x1a2c5134cdb9546 0x2aea6c8ca1f1a03 0x2b426c9caa10d16 0x294a6cac7670ade)) (q (w 0x1a2c53a4a538e4e 0x1a2c5544d9794da 0x28bc3d94d998d06 0x1d1c3a48aa0945f) (w 0x367627c864e9b37 0x1d345034d9f8c2a 0x12dc5174da18e92 0x1d6c58487910a86))) (q (q (w 0x10045da4da38b9e 0x2bcc13282630686 0x369611e87750d8e 0x23c0ce808d0341) (w 0x3314583408d8342 0xf541a68b0785ee 0x369e57f8ad0998b 0x1b1c6d4c23d0cf1)) (q (w 0x10741fd84349b57 0xb7c68c441d9af6 0x36b621b843105a6 0x10c26d7c3f30869) (w 0x35b41a3441d883a 0x1f126b6c77b024e 0xd41914db18d76 0x33e667c83011b67)))))) (q (q (q (q (q (w 0x10c447c82ab04fa 0x65a195c32b086e 0x36de1908db59b1a 0x145e28c85171845) (w 0x14662d680d70a71 0x1ada611cc971739 0x1edc19184bb052a 0x36e639787350f6a)) (q (w 0x1ee43db828f1755 0x204438e8c809757 0x32063c887d69023 0xcae1d9875d0655) (w 0xc9401a82950455 0x1ee43db873b0646 0xc0467c83249b77 0xb7c169827c99f3))) (q (q (w 0x36f6081880285bf 0x22ea3c6c5ef0f19 0x1ce42b34dbf81ce 0x370e06981449b83) (w 0x346a6e2c5f10c75 0x1e143db4dc78602 0x372e52d87829b93 0x1e4c30e8527185d)) (q (w 0x14a408e80c4985f 0x39c0a983031b9b 0x3746596863a9b9f 0x40c6e9c2fd0669) (w 0x4941fa83449bab 0x18ea6ebc77b05fe 0x18946404dd98bde 0x1dcc6404ddb8ee6)))) (q (q (q (w 0x28ac1fe89849bbb 0xfd41fb899c9bbf 0x16746e24ddf9bbe 0x334080813e8b3b) (w 0x2c3456b85329b8b 0x18ec45f88bd167a 0x1c8438b83349bc3 0x209459e8ae30a66)) (q (w 0x378e084813f104e 0x1eda6f2c7210669 0xff46ee4de78f2a 0x208a6f4c7e30c4a) (w 0x16846ec4007800e 0x3766144822a9047 0x151a6f5c4b90115 0x3cc21c4ded81e2))) (q (q (w 0x119423f4def81d6 0x1d742ee8dec9be3 0x37d625d87b69be7 0x2d626fbc46115bd) (w 0x644624df98bb2 0x15926fdc00f002a 0x544654dfd81fe 0x2c26ffcab9001e)) (q (w 0x3202700c07f00ea 0x1bc6a44e038fc6 0x24404080a69a93 0x381e1fa842c9c0b) (w 0x50a704c4e90c81 0x36f2031c063020e 0x4944c3410d821a 0x83c6fe83369b7b))))) (q (q (q (q (w 0x232a6fec521041a 0x42419a4e0b824e 0x2d7e0918b5e9c1b 0x22f44328b0d15f9) (w 0x16ac3204afd918e 0x1a643cf8ab29c1f 0x21a41d04e118d26 0xfac136886c9c27)) (q (w 0x31c2a343eb86d6 0x38561e5843290db 0x1e825e0c1231781 0x1d7c58a4e178f16) (w 0x10fc21d8530962b 0x386e3f18b5c9c33 0x225270ec46f0029 0x1582278c4f1108a))) (q (q (w 0xc9244ac77708ce 0x1f7c60f4e1f85fe 0x10bc1d78d849c43 0x2322711c7e707ee) (w 0x385a712c127023e 0x1c0724e27870a 0x19c06c8144800f 0x2e74226851681cb)) (q (w 0x387a28bce190a66 0x34f2714c75d0766 0x1c2269ecaad08ce 0xecc5ae4e2b8d8e) (w 0xecc63c4e2d8eba 0xfdc2174e2f8eba 0x284c3f68a269c63 0x3242df4e339452)))) (q (q (q (w 0x212c40188b5019a 0x1ac41f740cd911a 0xca439d87b69097 0x38d63ae83b3116b) (w 0x38de34c86950f85 0x38e61e8878f1b1d 0x29da45ac75d1169 0x119c33b4e3b8ebe)) (q (w 0x120271fc6c71c7b 0x131c3e14e418a1a 0x37b2721c5f90c7e 0x110a722c75f0a42) (w 0xf3c20b4e478072 0x3ac44d4385870a 0x2c542a38469079f 0x4fa724c5210ace))) (q (q (w 0x8aa436c52110da 0x5444d4e4b8d62 0x1fea726c00f0032 0x1fee3eb87dd0d8e) (w 0x38ea727c5211699 0x1dec5644e3b8eba 0x394e07988c89ca3 0x39563b986c70cfd)) (q (w 0x37ea723c2131c8d 0x42419b4dfb947a 0x152425a85e69caf 0x396e3668c1e9cb3) (w 0xef472ec6b116b9 0xbd41924e5f8eba 0x21b407f8e489cc3 0x1f7c593486d8ebe))))))) (q (q (q (q (q (q (w 0x642224b278eba 0x12942548ad29cc7 0x36141708432894b 0x12a63f383fd03e2) (w 0x237643388dd0d59 0x226a569c8e70d89 0x35262868e011a92 0x13431f84e30909)) (q (w 0x2dc22188c10bd6 0x20a458a85470ac2 0x14844368e490a86 0x216a436c9c30ebe) (w 0xe1407280631b8a 0xb1415f887b105a 0x12942628b849183 0x190431d859d1c4e))) (q (q (w 0x230445288c7120a 0x12962d582c5057e 0x23063ee8d2b0ad5 0x2a8425289930c4a) (w 0x19dc3ef87370e7a 0x93472a86c70e12 0x1ddc52889c11536 0x360455144a5857a)) (q (w 0x1434252c4a51c4f 0x296c6a182cb1256 0x119c51b886d14da 0x15fc3448a990eee) (w 0xe5442d4e498d1a 0x3940318dc507b2 0x20b420c841b070a 0x16ac31d88c710f6)))) (q (q (q (w 0x32941588c2680c7 0x18c55087df164e 0x23042f586251326 0x1b1c33b87370e7a) (w 0x2a744e1824d1caa 0x1ddc52889c11536 0x296c5368e491c4e 0x1ddc6a1857f10da)) (q (w 0x28dc3448a9908ce 0xd240a140e58d1a 0x159c2f580ff0c76 0x29b2158c5210ac2) (w 0x14341588a5b094a 0x15fc12b82cb1256 0x2a6423387771a86 0x24aa252c68d0d12))) (q (q (w 0x17c03484850a1a 0xf2c3ea42b18562 0x21ec55084190fbe 0x18ec4c988c700c6) (w 0x1cf446085eb0c4a 0x395436386770e6e 0x29444e08a9b049a 0x296c5368e270eee)) (q (w 0x3942cd84a50562 0x1ddc6a1857f146e 0x1a343448a9908ce 0x186c00a824680c7) (w 0xebc14a88c118f2 0x1ca439e84f504de 0x1c2466888550e6e 0x1b1c59487030cee))))) (q (q (q (q (w 0x119c3bb87e71caa 0x1cdc56a87d481cb 0x1b1c072867705c2 0x389c23387770fce) (w 0x15fc126886d14b6 0x119c3bb8a9d1386 0x397c66885e081cb 0x1f4c56a858705c2)) (q (w 0x1b1c33b87370faa 0x212c38542478fce 0x91c71344a58866 0x3942cd82b114b6) (w 0x350c2bf862f00c6 0x119c3bb8a9d1386 0x18e34686891532 0x24ac6e782eb1a91))) (q (q (w 0x7a44b88a371326 0x7140ef81eb03a6 0x18e6a1868d00c6 0x19e2072c6c70cf1) (w 0x397a123c6cb0486 0x1a3453e42b18fbe 0x3612031c0631097 0x1dd41fb8e2305c2)) (q (w 0x54472485b8fce 0x21b65418019001e 0x10ba6a4c3f3085d 0x1cf433b4dc587ea) (w 0x388e23386c70ad6 0x19dc69587370fb9 0x1ddc3638e551c46 0x49c2b34d2b88ce)))) (q (q (q (w 0x11fa711c77b08d2 0x2f4c3eb4e2788a6 0x39263c887df1cbe 0x1f263e587150f91) (w 0x1c745b047cb961a 0x39965718b0d066a 0x399e3f38ad51b09 0xb8416a8ad51ad5)) (q (w 0x3c470f4d6b8fce 0x1f1a734c75f0762 0x7d42524e6b961a 0x12963f682eb0a1a) (w 0x35ac736c6c719a1 0x2252737c7e70d8e 0x1bd43da4e718a42 0x39d61e5842e9ce7))) (q (q (w 0x119c2424e7786fe 0x1c7435d87cc9cf3 0xdd61ba8cf88f9b 0x1e72608cc111899) (w 0x2bac2988e7b8cc6 0x37445664e7d967a 0x39fe262863a9ba3 0x377460f82b71b11)) (q (w 0x1b2c33f4e819cbe 0x309c35887b49d07 0x1e1c6144e8584fa 0x391a744c5fd1d0f) (w 0x1cdc33c4e8b802a 0x3a3e39b86769d1b 0x102c6c24e918fa6 0x16cc1cb8c549d27)))))) (q (q (q (q (q (w 0x2c86590841698ab 0x2b960a18ae50661 0x3a5636484630cfd 0x3a5e2d680d71bc1) (w 0x37fa45ac3bf1169 0x1f126ffcab90032 0x1f2c45e4e998eda 0x3a6e0928b3a8f97)) (q (w 0x18ea74ec0d71bc5 0x13ac3204e9f8b56 0xb5413e4ea18b52 0x84c1914ea385c2) (w 0x397c56a4ea5842e 0x3a9e0c480f69cbf 0x18fa754cea3085d 0x19f2755c1450692))) (q (q (w 0x28a2756c56b0e7a 0x3cc00d4eaf8b56 0x11a47314eb181e2 0xb5c0564e6388c2) (w 0x6400a88d885af 0x2b8c19a4eb39562 0x1db47324eb590e2 0x39c43e7867e9ccb)) (q (w 0x3ac22247cf88ce 0x2bf63b68afc9d6f 0x121a75cc5211629 0x188c2b04ebb88aa) (w 0x116c2414ebd88c2 0x3ac7584ebf9766 0x39961eb8e649d63 0x3b06037850d0909)))) (q (q (q (w 0x11f232ec69f0cb9 0x11f2761c485005e 0x3ac2a44ec588b6 0x2cfe59f85329d8f) (w 0x36cc1924ec98c76 0x3b2e15b86da9b67 0x18ea6eecddd183e 0x13423f4ecd9186)) (q (w 0x16b45d489629d9f 0x49c2b14ed18b36 0x14a42234ed388d2 0x18ec59687c29dab) (w 0x3a6e17f8e9a965b 0x2c2276bc6cd18c5 0x345a76cc6af0bb2 0xea41924d17880a))) (q (q (w 0x4244c74edb81e2 0x3aa667c8ea89dbb 0x1ed46d98e4b0645 0x2912725c72f0e6a) (w 0xf5419a4e199c32 0x86c1304edf8212 0x39fe73f864084c3 0x3b8605780290159)) (q (w 0xd0a771c2c70835 0x8f472a4ee5846a 0x186c2b04e5588ce 0x38fe3b98e3e9dcf) (w 0x1e0c38a87171cf9 0x22fa775c8731dd3 0x1d943c14ee99dd2 0x2e72777ca551ddb))))) (q (q (q (q (w 0x2c7a778c44f01b2 0xe443cf4ef38e96 0x3bde05e816a9deb 0x17962f484930bc9) (w 0x27b42f4c68313d5 0x2d5277dc7791df3 0x195a5aac1e50af2 0x3bfe30b8efd89e6)) (q (w 0x28a780c88f1215 0x11ca26ec4dd00a6 0x1a2c4f94f0389ae 0x3c1e34589ea9e0b) (w 0x1dd46524f0993e6 0x3c3628484869e17 0x1eca324c6450c91 0x173c2a24f0f8fd6))) (q (q (w 0xfdc3ba841c9e23 0x35ec7518dae883b 0x3512789cd15074e 0x1b1c6b54d458ef2) (w 0xdfc6044f158ee2 0x34be0278d2e9813 0x2cae31d8b2b0aad 0x386a78bc4570a89)) (q (w 0x1b3c6bd842f0dea 0x1e1c65f4f19994a 0x9041a04cbf8bfa 0x1e1c47e890a8483) (w 0x23f62d9839d159a 0x92278dc71b1851 0x3c7602d82b50cea 0x3c4a78fc7e31949)))) (q (q (q (w 0x2b542184f138fda 0x1a0c4f64f219a8e 0xb5436788549e47 0x1a2c3f389f29e4b) (w 0x392e7258db89e4f 0x3ca61938c8f0455 0x11fa795c4570455 0x2bb43d34f2d88e6)) (q (w 0x3cbe3f68f0895db 0xd0a798c5eb0fad 0x1d2c6f04f3395e6 0x3a7e2bd8e9e9bc3) (w 0x159a6aac2b71aa9 0x3cac2a24f358a42 0x3cc07588989e57 0x3ce61b389389e6f))) (q (q (w 0xbc279dc36313b5 0x10bc157828f05be 0x3cf64d089f11e3e 0x277279fce5f1e31) (w 0x39a44ee4f4186b2 0x24e41b1835913b6 0x1b546c18d209e87 0x3d0c4af4f458486)) (q (w 0x3d0e2d585b313ca 0x9227a3cf3913be 0x3c542174f4980ae 0x1a0c4f989ed0fce) (w 0x27741d883f70d16 0x27c41b1835913b6 0x3ce44ef89391342 0xdf40d38d849e97))))))))) (q (q (q (q (q (q (q (q (w 0x1c94393872d040a 0x3aa41758ea305c2 0x27c44d08f21085e 0x69c1fb8f40834f) (w 0x3d2c79c89df0c5e 0x27ca0d3cf051272 0xebc3d386a51e4a 0x27c40d3837f1912)) (q (w 0x2bac3a7879b1342 0x77c31d8f27117e 0x3d1c49c8f4b12be 0x24e479d8f3913be) (w 0x15fc49c41a793d6 0xee42ee8b1c8d4b 0x6242c381649d53 0x3cf40d6837d016e))) (q (q (w 0x38a470d8c811e32 0x1dd46b382ff083a 0x1d741d98b2907ee 0xd8c1ac89db13ba) (w 0x69c4fa87e30f22 0x24e44d089f10d4a 0x22620d3cf3913be 0xd141a180b700ae)) (q (w 0x30de61b863a883b 0x1ee43da859b0f0a 0x260413e81d3052a 0xf2c1fa83f307da) (w 0x1072782c9a113e2 0x1d8c2bf8f051c96 0x38bc71481a713ee 0x1d746d98f3913be)))) (q (q (q (w 0x276c1ac89dd05fe 0x277c797893906c6 0x74c766441d9e72 0xfd45668981121e) (w 0xbac4f94ecd8796 0x7a4375842d123a 0x1e7431d8637038a 0x242c4878aeb1186)) (q (w 0x3d0c76687470f0e 0xd644ee841d13ea 0x69c4fb857f0ec6 0x3c1649c8f3913be) (w 0x10b448e82eb0fe5 0x18bc0e281e90862 0x10744fa8f431d9a 0x15fc3b1835913ba))) (q (q (w 0x3ce44ef81a713ee 0x1a0c3624f259272 0x1b8c27584e70d5a 0x14643af89e489cf) (w 0x27ac49c866319f2 0xbac751891d09ce 0x276c2bf89a113e2 0x27cc152893906c6)) (q (w 0x143410244e78dc6 0x3c9e21687050a33 0x6640b689f309ce 0x236c1f483a10dc6) (w 0x201c43588e110d2 0x1a8c143836b103e 0x1aec7928aef1852 0x3c1456687c3054a))))) (q (q (q (q (w 0x1e1c3a38f431d9a 0x27bc4cf841d13ea 0xd8c79c89df0c5e 0x69c4fb87630afe) (w 0xe8649c835913ba 0x1d1c7a181df1851 0xec44fa895f0f0e 0x276c1d0837f0766)) (q (w 0x277c49c83630afe 0x69e0d389f71e72 0x2c7a147c28f085d 0xd9c4ef43a18ed6) (w 0x1f5c6aa86a0883b 0x24e2273cbd30fb2 0x375c4c04869883a 0x236e4fb8caf0bfa))) (q (q (w 0x17ac4d0885b1e11 0xd644ee81a711b6 0x24e41b189db10d2 0x388c761807a834f) (w 0x27b428484671cf2 0x8044f5872b0d06 0x3c1c4f987f11a2a 0x27c449c835913ba)) (q (w 0x21a60d389e91342 0x17ac301885b13ed 0x279c3b3810b1de6 0x26042dc80d710d2) (w 0x34540ff81f912be 0x27c478389f30fe2 0x27d40d389e91342 0x1d7c4f2857d0eba)))) (q (q (q (w 0x21a649c835913ba 0xfcc1a182431e45 0xd644ee88691912 0x27c4392872d13d6) (w 0x27ca434c9391342 0xaa44f686851a6e 0x27a46aa83430486 0x24e41ac89dd034e)) (q (w 0x27741f982ff1df6 0x27c4644893906b2 0x3cac1934caf9342 0x3b363f88f089a2b) (w 0x32be0d389e9195e 0x92277dc3ed1769 0x3c1e1a08f058552 0x3d0477dcefb18f1))) (q (q (w 0x24e44f88431086e 0x24e2791ccaf10d2 0x173c3dc4f259e82 0x3cbe284870a9e57) (w 0xa544f5868b13e6 0x31e41f983ed04fa 0x26844f884231e4a 0x27a47918caf10d2)) (q (w 0x36cc6ec4f23834e 0xd644ee82ff18f2 0x3c8c21788691272 0x5cc0ce4869995e) (w 0x27a4766886882e7 0x107449c8f3b034e 0x1d1c6c041a79272 0x21a62848656883b)))))) (q (q (q (q (q (w 0x32be2c085850a65 0x3766106820f0665 0x1e0a766c1110ab1 0x3c963b38f2386b2) (w 0x297279cc57d1585 0x3cf65288f3b8d16 0x16ac5268f418fe2 0x14d40638e2914c2)) (q (w 0x14b44548b3d1c32 0x10ec21f857d0e96 0xd8c4fe8367145a 0x29427a1c359142a) (w 0x17f474f4f478d16 0x2cf44c488bf03a6 0x16ac52485311bae 0x1fc45328a4d185a))) (q (q (w 0x15f43a58f430fce 0x3d0e21d843f087a 0x299435d83cb16b5 0x8f46d586790686) (w 0x2274586868314aa 0x259a7a5c7290e4a 0x16ac2dc8a4d03fe 0x3d0c69f8f4b1c32)) (q (w 0x1d2c2968369034e 0xbfc52c89b10afa 0x1fc40ff8d3e9c33 0x16ac2dc8a4d12ce) (w 0x21527a5ca591362 0xc946478c891aaa 0x3d3617f8a591362 0xd1c063805f19d9)))) (q (q (q (w 0x1de411e8f4d04ca 0xb9c69f8a55038a 0x69c7a18e190d06 0x2294416878306d2) (w 0x1d2c17f8f4b0a62 0x10fc52c89b10afa 0x33b65288a610876 0x1d2c70cc3630f05)) (q (w 0x33b44fe4f438afa 0x352468c4ced9e86 0x69c1738223085e 0xecc717878306d2) (w 0x15f43a58ced0fda 0x3d0c4fe8a591362 0x10c41bb8bb499db 0x3c8c50a4d19886e))) (q (q (w 0x15f43a58a5d19da 0x3d2e22b854299db 0x391a611cc23027d 0x3d3619083250606) (w 0x4fa7a7c0d5027d 0x151a7a8c35303d6 0x79431d4f539bde 0x3d562b685f50b5a)) (q (w 0x1e0a7abc6cf0fb1 0x15e43c14f598ed2 0x2caa7aec7471eb7 0x2ce27afc5f7039a) (w 0x164c3294f6186a2 0x15f43c14f638b1a 0x3d9e3b48f389ecb 0x1d7c2a34f6986b2))))) (q (q (q (q (w 0x16547b48a451bde 0x2c9452e4f6b8b1a 0x3dbe528868b1edb 0x3c927b8cf251491) (w 0x1da47914f738aee 0x3dde3418a509eeb 0x295278bc0ef1e2d 0x29247388f799eee)) (q (w 0x3d0c5228f731ef7 0x164c7b589fd0e9a 0x3dae4a08a150ed2 0x3df62b287250a8d) (w 0xd647bfc76907f1 0x3d6e3a58f5a9f03 0x1e0c7c1c74914a1 0x3e1e2bf87829f0b))) (q (q (w 0x1da47c24f898e9a 0x3e361aa8f589f17 0x164c7c7c7eb1649 0x3d4c4fe4f918b1a) (w 0x3d4e3a5874d148a 0x30327c9c50f0ca9 0x29943c383d711d6 0x194432781c50fca)) (q (w 0xe4417b8441087e 0x3e563418a54981b 0x3bba7cbc7471f19 0x15cc7cb4eef8afa) (w 0x3e662b98f8c9f2f 0x1b4c7cdc4630ced 0x1b1c3e94f9d8ee2 0xfe45304f9f8ee2)))) (q (q (q (w 0x3e8e1aa87829f43 0x19427d2cbcd13f9 0x38f27d3c60f09e6 0x1a1452a4e3d8eee) (w 0x3eae3bb8a5d1f53 0x1f627d6c4f90031 0x3ec63668faf8c2a 0x3ece00c800f0871)) (q (w 0x2dbe18a8bbf16dd 0x1d2c53085cf1489 0x15a45244bbf8e8e 0x37c18a4fb58ade) (w 0xdcc1d881689f6f 0x3eee34689e09f73 0x159a7decbad13f9 0xee43dc4fbf8eee))) (q (q (w 0x2d363bb8b4c9f83 0x2c727e1c3b90f6d 0x34641904fc58e4a 0x59c166812e9a33) (w 0xdcc1d883af1912 0x346652c89b11a32 0x29342bf8f751429 0xc0418181691a5a)) (q (w 0x25047c183290e76 0x34b61d9875d1ed6 0x3f1e21c82271f75 0x29447e380c10649) (w 0x34b669683b30eba 0x59a7e4c7f11e75 0xc940fc81ff06e6 0x29327e5cfc91a32))))))) (q (q (q (q (q (q (w 0x1da47e58fcd9f0e 0x308a7e5ca5106b2 0x259c08480d70b72 0x7140fc81ff1312) (w 0x3d745268fc91a32 0x3f2c3af8a450afa 0x10ec060868d13c2 0x30652883590ed2)) (q (w 0x15dc5228eb91491 0x3047e34c238afa 0x3dac4a08f8314a2 0x3066968a61142a) (w 0x97a68ccfb90641 0x2d3452a4d2d85ce 0x627b8cf711eee 0x15a43af85470b9a))) (q (q (w 0x29345228a491eef 0x3dc42bf857d0aee 0x296468c80c3017a 0x3dac4a080c11f06) (w 0x308c3c140c1942a 0x30405c84391847 0x25041ac87691f06 0x189c3ec40c1942a)) (q (w 0x6cc0944d198d9a 0x29547388b4d017a 0x1eea7b8c5210d06 0x29127c1c75b0bba) (w 0x3d0c5248f719ee2 0x28544a087691ee6 0x294406089fd0e9a 0x3b167618ec48183)))) (q (q (q (w 0x3ee679785090d5e 0x3f1e05c80ef0871 0x2e46f78c2301ed 0x10e27e5c7471282) (w 0x3d0c7b84fcf81da 0x1d1c7b98a4913fa 0x28543b4894114a2 0xd643a38c229ee3)) (q (w 0x3dc450a87691282 0x3ddc5224c2394c2 0x292452c8f810afa 0x2f406187471ee6) (w 0x3dac61184391f9a 0x28544a083590ed2 0x308e5308f710e8e 0x308c05c8fcf1f95))) (q (q (w 0xd643b48a611ee2 0x3d62611ca151282 0x37cc5224f718e92 0x1e445f54df38afa) (w 0x29446f98f709eef 0x30c50a894106b2 0x1da42bb8f849be7 0x2c2c5244f7186b2)) (q (w 0x1ddc7d44b0b9ee2 0x292430985651f53 0x2efc7a94fcb9ee2 0x193c3578fac9ea7) (w 0x29127d6c7eb0f66 0x3d4c7d685cf1dde 0x184c2b2872f0eee 0x26cc4574eef94b2))))) (q (q (q (q (w 0x3b3408887131367 0x3bbc52485771ee6 0x29941eb8fcb14ba 0x1da421f843d1616) (w 0x1d7405e80c306b2 0x29147da8e9c9617 0x12ec2cd85cf0032 0xd6452c87b50f6e)) (q (w 0x3bbc3f58f3a9ddf 0xdcc1bd8a510e92 0x2c2c4c4816707aa 0x7743ae80bd142a) (w 0x308c6f9894112ce 0xdee7b580c1145a 0x2854585c3591f15 0xdec526857f1282))) (q (q (w 0x15fc5e6437b9282 0x2912777c7691be7 0x4245738f3b975e 0x175c4c483d503a2) (w 0x2b9e06180b902a6 0x5ec29a859b1e75 0xc5442c883116ae 0x259c0ee838f01aa)) (q (w 0x51c21d843f15ce 0x5ee17b80c30172 0x2914418c75b1aed 0x3bbc526817b0afa) (w 0x30c1bd89fd0e9a 0x25041ac87690172 0x308c0608a2d142a 0x1d6c2e78f4a8187)))) (q (q (q (w 0x2914524817b8a42 0x29221bdc57d0aee 0x3d2c573c5211ee2 0x3cee21c875b0b9e) (w 0x1d2c50a8f751281 0x3cec522894106f6 0x10e46118a151282 0x1da4561437b8186)) (q (w 0x25042bf83591e77 0x3e946f783249ea7 0x5b40b4837906e6 0x15fc51687691ed6) (w 0x3d4c522875b1282 0x304061837b149a 0x2922060cc23142a 0x2b9c5d740c39ee6))) (q (q (w 0x3044b38fc70bba 0xdec5268f53148a 0x30650a89411846 0x195a1bcc8cd0cd1) (w 0x2054469437b89f6 0x159a469c669062e 0xcd2573c56509ae 0x2ebe17b8109069e)) (q (w 0x10fc3ac80df16dd 0x12d42a44b6f8876 0x39642a34c238a8e 0x3d4e75a84169cb3) (w 0x2b027b5c1d90c75 0x1e1c5b04f7590e2 0x361e3c28d869f17 0x10fc21e81110ab9)))))) (q (q (q (q (q (w 0x3e961f28bae8abb 0x157452486131312 0x1c8c4488c3d10ca 0x110421f82f70ea6) (w 0x15762f587870eda 0x1c8e2b080590ac9 0x158a7d6c4b70d6d 0x54237c12308de)) (q (w 0x442eb85d302ca 0xf540ec84189f6b 0x67441b88629f8f 0xd4c0848edf07aa) (w 0x3f360f986529f97 0x3b2e3e98ecb0fad 0xcd27e7c38f0629 0x1d6c6fc4b6396c6))) (q (q (w 0x2c2a7e9c5211fa3 0x165c0b44b0b8afe 0x16342a34fd58f2a 0x15fc5d24fd78b2a) (w 0x2c2c4a04ba58e9a 0x3f663a58f729617 0x1d745228f4313f9 0x2c2c50a4fdb8eb6)) (q (w 0x3dc67b889409617 0x28527eec7eb1e79 0x12cc70e4f719ee2 0x184c09186550ad6) (w 0x1ce43ca859702d6 0x522cbc0110e5e 0x65c2c9860f097a 0x1edc3ad80fb1ede)))) (q (q (q (w 0xee43dc859717d6 0x4452c85d703fe 0x59207dc7ef0012 0x3dba2cbc5930c26) (w 0x387600885970fde 0x38747dac58d1f69 0x4452c80fb0b2e 0x442cb8fb481f7)) (q (w 0x3f6c7ee87b69c3b 0x447ea816906e6 0x3eaa70eca591c3a 0x442cb87231f22) (w 0x1da44a08e1d0b2a 0x14847d487229c3b 0x1fac52e8f69148a 0x1c8a7c8ca49149a))) (q (q (w 0x3dba7d4c72f0e72 0x38744a08f910bae 0x2c2c5268f711492 0x2d8270eca150182) (w 0x3f2c41b871d121e 0x4240e883d5033a 0x184c308898914ca 0x3ec5168e1d0bd6)) (q (w 0x1da406081471282 0x29245858a4d142a 0x34d43dc40fb9ee2 0x2d860ee8416828f) (w 0x292439187771ef1 0x16542c989411ee6 0x2eba2caca610e8e 0x39144fe839117fa))))) (q (q (q (q (w 0x5941ea81d10ba2 0x184c5af4bfd9312 0x15f45228bfd1a6b 0x29241aa87690022) (w 0x1da43c187471ee6 0x29844a083550e8e 0x2c2c52680fb0b2a 0xc522caca150182)) (q (w 0x13fc4ff4bfd85ee 0x38763f48ad90ca6 0x5947a0cf411ec5 0x29342ca8a2d0022) (w 0x30a7b7c0c11616 0x1d1c7b781b316be 0x30407d8a611282 0x3f247b641b3942a))) (q (q (w 0x165c2c68a510d16 0x6cc0fc812d02ca 0x29342ca8a2d0022 0x30a0d9c0c11616) (w 0x3dca7b6c74717be 0x165c5af4f6f8e8e 0x3db40b28f6f1492 0x29844a080110366)) (q (w 0x3045858a4d01f6 0x34d406141b3942a 0x3d9452240c38e8e 0x15742ea89fd1c8a) (w 0x15a42b18a65002a 0x3dbc524846916ca 0x1d1c3b48a591eda 0x19422cbc94106b2)))) (q (q (q (w 0x29942ae8b6589fe 0x3e9c70e89fd002a 0x7fc52c85d11c8a 0x38762be8fa08abb) (w 0x29127b6c61110d1 0xd643b4855d1c3a 0x15f420e455d94c2 0x4b47a0855c9c3b)) (q (w 0x6cc2cb81ff1282 0x3ec5308595145a 0x30450a8b0b149a 0x3ec53089410186) (w 0x28540608b0b149a 0x30e0e884168183 0x1da432c87eb1f41 0x1fc41aa8a2c81f7))) (q (q (w 0x5207dc65901f6 0x12120d9c56917be 0x11a40d9855d809a 0x151c2a18def08a6) (w 0x2924284875f0a42 0x25042be8577148a 0x3b344a041b394b2 0x19a22cac43f087a)) (q (w 0x1c24351867504c2 0x1424220843b1e5e 0x165e7d18a2c84c3 0x165a33ac76905ce) (w 0x3e522cbc7690fe2 0x23345b6867504c2 0x1da42ca85971152 0x3e52130cfbb0e92)))))))) (q (q (q (q (q (q (q (w 0x14241308a491cf2 0x1656292854684c3 0x1c2a466c75f1bde 0x116c25b85970cea) (w 0x1d240388439119a 0x6cc130802f0a12 0x29447dd8a1514a2 0x29240888ada84c3)) (q (w 0x1a0c2f58a5508ce 0x25041ac85970c9e 0x984243847d00be 0x10f428480fb038a) (w 0x6cc5288749142a 0x6ce1ac894081f7 0x6cc07d8bbf1eb1 0x547d941b3942a))) (q (q (w 0xaac383426194b2 0x29142be89408873 0x25042bb8a488b2f 0x1b2463186431ce2) (w 0x984321c68314aa 0x165c2e785c10b9a 0x19d65288a590a12 0x6ca466c3d71821)) (q (w 0x194207dc0fb0cea 0x18245f141b38c2e 0x3ee07d8f3c8ceb 0x3aa256dca151f7a) (w 0x1e5c2cc4b0b8eb6 0x13543ec4bbf8c16 0x148c5df4bdf89a6 0x29643218a509bdf)))) (q (q (q (w 0x17342e082610b9e 0x2dba321cf4714ba 0x190c2cb4a59873a 0x2dbe27982608c87) (w 0x982754c4b10b86 0x29644b384f30b8a 0x3aa453084b10b36 0x29142e08b6e94b3)) (q (w 0xbdc32184b114b2 0x15dc7bd464386a2 0x304c5274a599282 0x26245328a49022e) (w 0x17ac30b86150c1e 0x1da421f843d14b2 0x15dc4a04a5993fa 0x2b3a609cadb16df))) (q (q (w 0x110421f87871e02 0x3f4c5304ea98ed2 0x262453282611d52 0x292430986110c12) (w 0x1d3417b85eb1826 0x3ec56d8a5913fa 0x148c5f14989942a 0x3ea45244be384c2)) (q (w 0x3a44a0849d0aee 0x214418a839d12ce 0x151c7a588eb018e 0x148c2cc87270f0a) (w 0x1d34220843f1362 0x193c7e48a2c92cf 0x1a2c52e8503181a 0x29443a683510ed2))))) (q (q (q (q (w 0x29644c4896704c2 0xbdc1a88adb0c86 0x28543b480fb13fa 0x3f4c52442618182) (w 0x9845308be316de 0x190c0608a591312 0x285407d89fd15b6 0x1ddc233867e8183)) (q (w 0x2b6c060859681f7 0x17540f986508183 0x165e1eb833484c3 0x2d32321c3910625) (w 0x3fc19a49678a52 0x27f62bd8c729313 0x28b62fa83d715fd 0x141e28380830161))) (q (q (w 0x1c2252cc0c71cc1 0x15fc7bf4a5d89ea 0x2b6e3ef8e8094c3 0x3e125b7c5dd0a85) (w 0x30452683590afe 0x1212060ca150ed2 0x8dc1324a1588c6 0x2f8e269847e949b)) (q (w 0x2502606c5f70c75 0x8fc13140c18182 0x2e863ad8ba09827 0x1592730c3cb0695) (w 0x1e446774e818a4e 0x3c063b38bcc9d53 0xd2a79ec23d04c5 0x1d9c5a04f418ef6)))) (q (q (q (w 0x3dc61fb83409e8f 0x3dce2e7875b0a85 0x2d727bcc23d068d 0xadc13e428f851e) (w 0x396e30a8e5a9ef7 0x56629581590189 0x3e163ba84090695 0x1e0a7c8c3631671)) (q (w 0x1dc1314f9586d2 0x3b0c25b845a9f43 0x13e476b4fa788fa 0xcda76bc7e5091e) (w 0x6445d4fa99602 0x29ce5398015001e 0xd0a6e3c4031b8d 0x32241e3872506e2))) (q (q (w 0xc84193828b0752 0x11c476a4fab85fe 0x3b563bb85630aca 0x2dd236ec2af0db9) (w 0xb441324b75859a 0x1de41a14fb38472 0x136402884729f6b 0x116a7ddc47d090e)) (q (w 0x314a7dec0370a7e 0x314e2d68c4b039a 0x393a7e4c7710ced 0x1de461c4e4f8eee) (w 0x1b1c3b8867e9873 0xf7c1f18b849f97 0x16ac3c38aee9fab 0x1e1c5964fdb8ea2)))))) (q (q (q (q (q (w 0x76448b4fdd8b56 0x7ac60c4fdf83da 0x1c4c38683349833 0x344070880a9fc3) (w 0x5400c88ee81c3 0x19d27f1c951001e 0x5a233ac5c30a4e 0x13fc00a4fe586ee)) (q (w 0x2f4c7854fe789e6 0x1dbc58083349e17 0x3fa65708ae30222 0x1ecc14c837104f9) (w 0x3c7594feb8f6e 0x15cc31d4eb39562 0x3fbe0e38f4e9fdb 0xa6018802904b9))) (q (q (w 0xc63b985271dcd 0x1d9c773c3670f05 0x1d9c7ad4ff18e96 0x1cdc1dc87b49eb7) (w 0x17345ac4ff38e52 0x3fde39e87291feb 0x3fe615c84df0db5 0x2fd2687c73b1a1d)) (q (w 0x190a7fdc3d70bea 0x315c321c20b041e 0x315e4d187530722 0x2b0a321c7530c85) (w 0x1c3c6a54ffd8ece 0x1d8c61e890f0f06 0x155c38887829fff 0x1d8c1b38fff2003)))) (q (q (q (w 0x27027ffc6030aee 0x166c58f50038d06 0xe5c6145005818e 0x2dc43750078b66) (w 0xa2c12e5009864a 0x4036092897ca017 0x299a807c3f31dc9 0x2e22533c75f01e6)) (q (w 0x8ec4374b89824e 0x40266d99008a023 0x1de4809d0031389 0x405e39580c4a02b) (w 0x7741cb8eeb082d 0x16e42be874b06ce 0x406611e90129dd7 0x98a80dc2ff068e))) (q (q (w 0x275a80ec2270056 0x3bec5e989ab1ffe 0x25f418f831d0446 0x4844dc826304ca) (w 0x40744378127009a 0x24d44e48209067a 0x3b9a18fc0b701fe 0x1a144e74efb8eca)) (q (w 0x15f477d89ab05ce 0xac4da82670e96 0x21bc4e28a67044e 0xc7c1a18057047a) (w 0x24d417f901b016e 0x42c7ff431fa02a 0x40565cb89c09fff 0x24d42bb876706ce))))) (q (q (q (q (w 0x8ec05e812aa037 0x21bc113825ea03f 0x35641a1811f0556 0xbfc3bd8b89046a) (w 0x2e8c7d5825ea043 0xd1c08f886f044e 0x2e2418f89c90412 0x406481082ff0ef6)) (q (w 0x40425d1d01b1372 0xdf45648343017a 0x89c111827d07da 0xc9419087250e4e) (w 0xbfc4e482091912 0xc7e5d189ab063e 0xfcc11a8fb52025 0xbfc5d189ab063e))) (q (q (w 0x2e8e0e58416863f 0x27027d5c5090e09 0x40664cf90118d1a 0x21f4471431f863e) (w 0x2d4e5a9855691c7 0x21ba80dc0690289 0x40864ff8019001e 0xf2c3b986111901)) (q (w 0x8346058dd913ae 0x408e1aa8769041e 0x40962e986b70f69 0x273c813c68b1381) (w 0x21ba815c7eb2053 0x40b600780150032 0x408c19b81111371 0xd643b4820f041a)))) (q (q (q (w 0x269c7b48934a047 0x358a818c31f205f 0x27144e7886f00e2 0x1a0c34580eb133e) (w 0x3ae44e08d770d1a 0x35da819c75d0a42 0x4fc2ab80c70a26 0x196432781c50bd6)) (q (w 0x142481450358b9e 0x26e42bb8111206a 0xd643b4875d2066 0x408c4318c3d1056) (w 0xc7c4d389352056 0xde2811d031136a 0x2704225885f0e92 0x1ce40888f73066e))) (q (q (w 0x40cc5cc86a31372 0x83c10685cf1e56 0x40ac3ae82110416 0x269c49a83590ed2) (w 0x408c4d583b3063e 0x10bc7bd870886f3 0x273c5ba85090d62 0x824346868b133e)) (q (w 0x1e541d987b91392 0x26ac815875d1732 0x25f25ccc9c12046 0x7140fc83cb1bc6) (w 0x273c1738b7b085e 0x2704346868b133e 0x166c2eb895b01ae 0x26d42be874b1732))))))) (q (q (q (q (q (q (w 0x408c4d583b306f2 0x24d418f89a706b2 0x1da480a4379a056 0x376a5ccc31f134e) (w 0x395c6ec897d0796 0x32926edc20f041a 0x24d27bdc6c70ee2 0xd6449a50158afe)) (q (w 0xc7c4d38b992047 0xde61bc89bd202a 0x83c10683551815 0x4446ed89b89733) (w 0x83463e833713ae 0x88c12f4ddb841e 0x40c643087c4a057 0x40ce3c385f50f85))) (q (q (w 0x1e0a81ac7710fad 0x1da449a90378aee 0xde44e987472073 0x40ee18f89a706aa) (w 0x18444eb8787188d 0x274c107820d0bd6 0xc7c4d3835506f2 0x404a623d03b1372)) (q (w 0x26f44da8c471ce2 0x24d43c1857f0afa 0xde44e987470ed2 0x26e418f89a706aa) (w 0x8e47414c47a076 0x1da48188dd89d07 0x274c3c3831f134e 0x3e1c4de4dd986f2)))) (q (q (q (w 0xf94216897d03f2 0x1b1c4eb8dd90796 0x274c3a387690d76 0xd6462389ab06f2) (w 0x376618f89a7126a 0x1cfc39e90091699 0x32246ec86770e52 0x8241738be91d06)) (q (w 0x26ac23387771392 0x311e80c9029188e 0x1d1c18f9039134d 0x311c4dc837913a6) (w 0x311e7ac89a686f3 0xc7c4d3902306f1 0x2b54681431fa026 0xde67908d471912))) (q (q (w 0x27242ed85c92059 0x37660e98c0c9a07 0xc7c4d1835f0c85 0x3c861b189348c87) (w 0x19f252ec6cd14b9 0x99a804c23f08d6 0xc141a15023844a 0x38262d48e08a063)) (q (w 0x1eda81ccf210f05 0x1ce42a5503b8bae 0x40fe2ee87b6a07b 0x312820c6cf1af5) (w 0xb3c66e504382ba 0x1a8c33489c099bb 0x134c32c46698896 0x411e3c98a2ea08b))))) (q (q (q (q (w 0x4082824c3dd082d 0x40a2810c60b1392 0x320426d90210d5e 0x2c2414c8bd31e16) (w 0x2724104877516d2 0x16fa810c5cf0eb6 0x1d3481b45bf894e 0x24d418f89a32097)) (q (w 0x130c38d8c2ca09b 0x3c84826504f9c86 0x41363b3831f1346 0x256a62bc31f18ad) (w 0x25f265cc0c71972 0x20426fecdfd0c4a 0x272481650518b56 0x414e2cd87b8a05b))) (q (q (w 0x1b7a810d0211369 0x4156381870b09aa 0x24644be850f1a15 0x105c0e281e10396) (w 0x26e418f89a3071e 0x15ec3c14919a09a 0x175c2ee89bd136a 0xc7c4d183630e9a)) (q (w 0x267c2338e82a0af 0x1a343bd89cf138a 0x376c4d3868b0d06 0xc4c4d5885115c6) (w 0x83c1bf83b9075a 0x26e410589c90412 0x24d41b1874d209a 0x376e4e0831f1346)))) (q (q (q (w 0x416618f8f911345 0x150c063844b11a5 0x26d4290875b1aee 0x41642bf857d137a) (w 0x27046ed87b90d46 0x844105820f20ae 0xd8c3a6904d1372 0x234e18f89a3126a)) (q (w 0xdfc4da875b207d 0x82c10783131942 0xc7c4d183630e9a 0x1ac43638f0a9bb7) (w 0x27241049027139e 0x15f481089bca04f 0x409c3d950218afe 0x269c3ad85dd204f))) (q (q (w 0x1e443b289c50ed2 0x271282bc76313ae 0x14cc2cd8765204e 0xc7c4d1874d01b6) (w 0x2d5c38b9057136a 0x1e446ed902110b2 0x1da44d3876313ae 0x36ac8144ddb926a)) (q (w 0x40444cf8ddb0e52 0x1d944d389d7138a 0x234c3b087690ec6 0x273c72a899e91a7) (w 0x41344dc868b0d1a 0x273e35887b8933f 0x376e35785030e15 0x398c07a80b70acd)))))) (q (q (q (q (q (w 0x173c7a58d771bf2 0x8243c1857d136a 0x1d3482689b91392 0x268c49a88d306c6) (w 0x1c9c3978763063e 0x3e22104c7930e72 0xc7c4d189c986c6 0x19a43d94d778ec6)) (q (w 0x14843ad85cf0a86 0x26e4108857d136a 0xc5c42b88d1209a 0x82c107874d06c6) (w 0x3546bb89bd0412 0xc7c4d188d312b6 0xd8c3b18783126a 0xc7c4d1874d126a))) (q (q (w 0x26ac1c78b608413 0xf2c42e89a719de 0x21cc10686111902 0x256c06a8317176e) (w 0x1d3449a836311a6 0x82c18f89a3041e 0x1e4482689b90ee6 0x26d2104c20913ae)) (q (w 0x1d9462589c51c9e 0x4fc07f87830e2e 0x8244de857f03be 0xc5c42c882b16ae) (w 0xd8c469895b01aa 0x26e4105820f126a 0xc7c4d1874d209a 0x51e2e981468413)))) (q (q (q (w 0x31c4da85211061 0x82c10783171942 0xd8c3a6904d1372 0x2eea334c31f1346) (w 0x8244e948578772 0x1aec15e87028413 0x18d435187c30836 0x31343c1879f0c62)) (q (w 0xd7c3a687630f0e 0x2c3418f89a30722 0x24145db887310a2 0x21761048643102a) (w 0x2702468ce4f2025 0x269c469c9c5133e 0x268c5e687690eca 0x275c80a899f863e))) (q (q (w 0x361c3d0485d90ba 0x193c0e2859b18ae 0x26e43b9861110d2 0xe441af874d209a) (w 0x2054482831f1346 0x26f428482090c86 0x403472749c190ba 0x22cc2de891907ba)) (q (w 0x14bc2c189b51106 0x1e7c47589a7095a 0x1d8c3c38b99189a 0x26e41088005041e) (w 0xe441af874d209a 0x2144571831f1346 0x20544828bb710e6 0x21744de82090c86))))) (q (q (q (q (w 0x275a002d003138a 0x275a002c0051382 0x145e6899f0ec6 0x40e2002c31f1346) (w 0x1d8c18f89a30e9a 0x41347b689b88423 0x160e77689c48a5f 0x1dcc3a687d50d8e)) (q (w 0x41344dc821113ae 0xc7c4d1893506c6 0x1d341fb8c4690bb 0x22ce18f89a306c6) (w 0x26e43b28e3f1389 0x217439b8783209a 0x275c49a83631166 0xc7c4d1874d0422))) (q (q (w 0x4054108c0051356 0x17342e0902c90bb 0x1824281902c9167 0x26e468686530cb2) (w 0xe7460a4919a09a 0x182481685d512b6 0x1e1c48c859b10d2 0x83c2978d0d13ae)) (q (w 0x1d3482689b90416 0x26f4104831f1346 0x1a8c380452f90ba 0x1e1c3e1879f0d76) (w 0x17ac30889d70ec6 0x2c34284904d1372 0xc4c40a890510a2 0x14bc0ff895b073a)))) (q (q (q (w 0x144d5885d137a 0x268c3a6820b0412 0x269a48cc20f063e 0x118472b85610ef6) (w 0x193c4e288b30eca 0x214457189191ce2 0x26d418985090a42 0x256c4be857d073a)) (q (w 0x14bc0ff81f9126a 0x83c106885d137a 0x1d3482689b90416 0x26ac104831f1346) (w 0x268c7908211000a 0x2f32002d029063e 0x1d346c042098ec6 0x14be3b288d28423))) (q (q (w 0x217618f8f431345 0x35dc4de87f12051 0x32e2459c935000a 0x23444da48d38eb6) (w 0x25f248cd04d1372 0x1fdc566861307ba 0x340c2a3875b13a6 0x15942b385eb09ae)) (q (w 0x2c3463e89a70ef6 0x14107820d15c6 0x26d429089ab0f7e 0x41344dc876310ba) (w 0x15fc33489bc933f 0x2144321878313a6 0xc7c4d1835f0e9a 0x315c5d889d28cd3)))))))))) (q (q (q (w 0x4944be83dd03a2 0x2b8c4cf8c7d134e 0x26d44ad85210cd2 0x31c49a885d01aa) (w 0x41344dc820f041a 0x22cc4d5835f0ec6 0x274a334c31f1346 0x74422b8c571ee6)) (q (w 0x47c4be886f07ba 0xc7c4d1835f024a 0x21744da85211c46 0x234482689b90ec6) (w 0x21746bb89b5137a 0x2b8c60589a70ec6 0x82c3a6831710a2 0x268c1af820d041e))) (q (q (w 0x24d482689b9063e 0x19a645989ab0cd2 0x19a44eb852f10b9 0x1dcc3e780048a5f) (w 0x41344dc866913ae 0x160c29789b5047a 0xc7c4d183630e9a 0x26f43f290288a5f)) (q (w 0x275c002852f0afe 0x40bc297c9350cd2 0xc5c1c788d28b07 0x1d34105820f0626) (w 0x268c29789a706a2 0x160c4da8521063e 0x1f8c4d5904d1372 0x82e33489d7000a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2097187),(3,1703885830509216145507382959587332),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(20,792726454290980997),(24,140202431144134),(46,7932847631706153353351),(49,6678158251129471049753),(70,26125523834744210752942738446213621525698821931025),(73,38884340957047103400135936313234882695),(90,129660319644891343849947155),(96,1491011),(97,96716463925156082222358553),(102,1382790497486574173689316830798016512346079236),(112,123615801299355078483943430),(114,9408947495606859612326),(125,130857387614374),(134,119988322814686348131360772),(150,117659959279767),(151,633896030576466281221019943071),(163,9445872500153832145056),(165,115457101777677043888537651),(166,1144019871287582878),(172,8080475631340185878675),(185,5801001907481576369783034735730710),(189,1139534415213011077),(191,837758051981418645),(211,11274756136),(217,8302025739450421870751),(260,69824894476341),(261,169341770604579),(264,69824894402613),(272,10773348923201055662084),(277,94569275629700),(278,98967322140804),(279,98967590576260),(281,10847144907794660253702),(288,855784546259615879),(291,9076883578784056795311),(292,1035923583082487942),(293,1035927981531652230),(304,8302034746649542385821),(310,14794766160564486242338),(327,633902378470266619079974944941),(344,1148557009375109293),(363,72845455265533976401526924),(367,8633945523490613641361),(377,8855301951524280041616),(389,837769598330101906),(392,11363464596172608667668),(397,1153060608666992819),(399,1482787),(400,103366241058964),(405,633901773306150846784882360480),(408,11437260579666835849238),(412,6715317457704702353462),(416,104465886920854),(420,2892057),(439,130870721258093759498174490),(442,1130537659439423656),(444,633902378027499725314067808416),(445,9445746397715132317841),(450,96718677547955176494858271),(464,2576153250166027710283027342082068),(468,8633927506343123763357),(470,9335106447525364908189),(482,9298023808193998979227),(484,1135011022027219100),(487,7859128208855432986724),(501,2555846072693576652367855465283614),(503,8633945526239057166495),(508,68727396302904),(518,5192928284428498061084938158391454),(526,69827377692728),(533,633902378470253125874822168724),(540,77380144857966262831538351),(545,887298196832829572),(546,896305396087570564),(547,950348591616016516),(548,124804368744580),(552,1459221259950268420),(557,116561924366468),(559,1468229558850871302),(567,999917328669073543),(569,1035945575865442438),(582,15053020595190753755202),(584,923326993851793540),(587,932334193106534532),(590,986377388634980484),(592,119860593524899),(594,626470506292979725095851516049),(596,5172623588276476220650027312472221),(622,1004398385019674767),(627,5192928282312435154896619734139042),(632,277330608654923736974124138512),(643,72845344589573134576918664),(651,3791284592382776944835789979695616435442204676),(652,8892339564754305794204),(655,14757800630218742456338),(663,12282306595),(668,2352999702199755993894608833871892),(674,120960574849172),(678,1130537661654278292),(682,12617996333166656798742),(685,10367493556174091501590),(686,114362498080903),(689,122060220711062),(692,123709488226454),(705,11342094371),(709,74357940935342691024781490),(714,1098999269652856979),(715,767561212105432901075004178454),(718,106389051204313617334009887),(735,105181121517887267174752284),(754,1135030266232471708),(756,11275132968),(798,2576175533993503016825790451154975),(801,169333179818019),(804,76473782561664169179316385),(813,1769970735361318978),(814,1884387),(820,1040419),(826,1139534415481462938),(848,1148555905367113890),(850,92365487022120),(851,114852565098911132782338093),(854,13429734148748914294828),(859,131957301805228),(860,138554371571884),(866,13503521126143398363182),(876,1144046262788341966),(877,1080995317645164718),(878,1144046262788145329),(879,1144045712428351662),(913,1108007568553951367),(966,14093884494344469831742),(978,103065538357668497993728060),(988,1153060608667254972),(990,12618009843414641926169),(996,1720444884026638398),(997,1589840494832894014),(998,115461233888886349520945203),(1004,1153061708313116862),(1005,8486322015906839584791),(1021,5172638446277916354218360879710398),(1022,14351864145614343290884),(1023,93696436745360301518741529),(1024,14499438098204019703812),(1025,14647012050793696116740),(1026,93394131665628081068408852),(1027,14352044302795457003554),(1028,14942159955973048942596),(1029,15089733908562725355524),(1030,42207978943119045691707177698162032788),(1031,15384998937023700566036),(1032,309512818362206001126114238484),(1033,1153027620096827559),(1034,3547445),(1035,38386973832971928157290518),(1037,3350793),(1038,3481873),(1039,14499618255385133416482),(1041,106390158035981287140098077),(1044,3449113),(1045,3514649),(1046,3547417),(1047,3350811),(1048,1139534415078768788),(1049,3547421),(1050,3383583),(1051,3514655),(1052,3547423),(1053,3252517),(1055,3186983),(1058,14352044320389790793794),(1059,14499618272979467206722),(1060,14610298719827390726178),(1061,14362001449),(1062,14905446625006743552034),(1063,15089914065743839068194),(1065,2531609),(1066,77380550699847784580120748),(1067,9445872508949925208221),(1069,77077913330981370322133154),(1072,3137847),(1074,3547447),(1075,14942340130748496445506),(1076,1153054010859307168),(1078,981902380337037398),(1085,3547457),(1086,3252551),(1087,262473514794756239832709087236),(1088,3318085),(1089,14647120165776485146642),(1090,3318087),(1092,3285353),(1093,1837524729771876418),(1094,14610298737421724516418),(1095,126035018231867610875183154),(1096,130568490055422470280331314),(1097,80273342496875),(1098,127008492937426),(1100,756685010740740136),(1101,80273342496868),(1103,215427259092119380839597547540),(1104,67102393593621030745907350),(1105,693273020434064477219409018897),(1107,2287643992258964013076),(1109,3449175),(1110,12655038458795557503070),(1114,77380587498728999045275796),(1116,12950091770787864870978),(1117,954843394345042004),(1120,42374213577183544972411760654457045159),(1121,3514721),(1122,864771401797632064),(1124,1134987379439861884),(1125,1143994578694602878),(1126,2576175539735826751410799204818976),(1127,3449189),(1132,1080944183911415920),(1133,628931877380093160382171701288),(1134,2271899778577775274351287710793772),(1137,3006791),(1138,963850593599782998),(1140,819735405523927094),(1141,124826092412252981700476978),(1142,1035908187637710950),(1143,80273342496792),(1144,1008886589873487968),(1145,810728206269186100),(1146,633898146528692006745246269599),(1147,657604719426961424),(1148,1153060604975915181),(1150,2576175540341175249067532026814493),(1151,8634116662475879710870),(1155,711649014467035166),(1156,9335065928322052685958),(1164,10067017763),(1165,1134992872366907445),(1169,9002826357370625622153),(1185,767558490878640635589368889375),(1203,127008022642835),(1204,1040455772025577638),(1220,93697322468302865973043250),(1221,968374537145335958),(1239,1040455772025577641),(1241,103669742742809814099181590),(1252,64877696032793),(1254,115759000938956105846243350),(1255,9445872508950931800237),(1265,4686035992508094652447),(1278,37782510945685360687357977),(1279,9408893443614701092999),(1290,127007553347720),(1291,77380587633871627382128813),(1302,849265253923603832262216835094),(1303,77380587633871627583455436),(1315,9445872508401511735444),(1317,8523206502904599994500),(1318,792729753027149959),(1319,11437553330685045284895),(1321,77078319289954831235776660),(1323,77077654900915705845399702),(1324,1098981675318534165),(1325,1736821),(1326,1153061708514320560),(1327,100067638255673),(1328,563003283493806105),(1329,9445881516151260635312),(1331,959366238378991749),(1337,981901280825409620),(1376,96716463916146683877253149),(1377,64877092315192),(1378,123159665344601),(1379,99517413433477),(1380,1107989974220185750),(1381,846776247090651269),(1382,14093884498194169839678),(1383,14093884498192558907423),(1384,103367511432038939215175702),(1385,15053047628335000698926),(1386,9408893426020367302818),(1387,1720444882952806462),(1388,9408852908468268966048),(1389,42374274424413263064541129182150934687),(1390,11363577188362450542617),(1391,1148536116574019782),(1392,3383639),(1393,3383607),(1394,1785005566613209172068741805162504),(1395,1108003719927685270),(1396,14093884498192760234015),(1397,3416445),(1398,2535588435190149223542019976560672),(1399,2535603292888878138225496202870816),(1400,7564052382712138514580),(1401,130857387319462),(1402,693272719272588296476533399572),(1403,1153061708313116883),(1404,2810137),(1405,84931392682915844300881942),(1406,106692389477358200485765142),(1407,103670074928321627548999702),(1408,12617996333166656643094),(1409,9002835366219214913669),(1410,93696104730989123407880214),(1411,2352974934330993490893130210467860),(1412,9445881522748330311893),(1413,1148557007496159389),(1414,3383679),(1415,3137917),(1416,314474553190408551085338230815),(1417,1098995421160833157),(1418,117112082702469),(1419,138003004956805),(1420,762606125262424593148619759641),(1421,9445872512251077689564),(1422,9408979022452780179644),(1423,2393611563733162676467502080507924),(1424,2535603292888877994092713793224736),(1425,9408947493956987871391),(1426,1153054010859307228),(1427,9408979020803512697013),(1428,1148557007965921461),(1429,2393564522011669832017055712542742),(1430,2576168112700718175857000131002400),(1431,3468379745758919294996),(1432,12986944728738264907808),(1433,5192928280801277920932169986097311),(1434,3449141),(1435,2548021),(1436,64877092077621),(1437,1148518522240098454),(1438,3416405),(1439,106691983639995675218427924),(1440,531488534214402104),(1441,1387138925356941332),(1442,968378385771675798),(1443,8338387735761333321752),(1444,1108012517094514854),(1445,2629941),(1446,127008023134358),(1447,14093884498194169970782),(1448,3449173),(1449,7748727257969558001869394706882582),(1450,12986944728738130567197),(1451,3514709),(1452,1098999269653364941),(1453,14093884498194169970750),(1454,9445881522748867313852),(1455,122060220391559),(1457,93696104848086012321521686),(1458,1013431976714674336),(1459,3137857),(1460,9408979022453115945148),(1461,15033229408),(1462,132506252263560),(1463,9335151496718194344093),(1464,2629943),(1465,1112523260997050516),(1466,8633945523490613698722),(1467,531488533610160181),(1468,120960574922900),(1469,9445818439364976648352),(1470,1153054010859290784),(1471,11806776430440827191328),(1472,77380587633858429953278036),(1473,139104663273524),(1474,2150158270771006118241827568320546),(1475,77078356138432821710004386),(1476,9076766458802244755591),(1477,1098981675319402643),(1478,1098995419684708499),(1479,9445818439365111021737),(1480,968383332164452484),(1481,846776247359185044),(1482,9445872513898734330044),(1483,64877964755000),(1485,9445872513898734166197),(1486,12544200349672429617172),(1487,1108020212937572502),(1488,1139531666433941652),(1489,96716463925156082222358557),(1490,53330005368857),(1491,5192928284428055208616731950260389),(1492,9445872513898734067869),(1493,5192923329947815094563755007525026),(1494,5906030645),(1495,93696104730988573517668377),(1496,1139527817807241364),(1497,13758939272),(1498,1053947328648847525),(1499,3416373),(1500,9445872508950931939516),(1501,9445872508949925167261),(1502,84931318742799567664070676),(1503,9408852908469007302810),(1504,1108003719927292039),(1505,117111746961555),(1506,925720),(1507,1966104),(1508,69822808711137822655037572),(1509,1071983718196240553),(1510,64877092151349),(1511,1139511323186667668),(1512,855784546259771542),(1513,9408893424920318804130),(1514,14130498728525914570784),(1515,107598678076769737554296856),(1516,1134960438653132824),(1517,11342733448),(1518,5839167544),(1519,1153061706366836926),(1520,116010759012502),(1521,1004416529646256264),(1522,9445872500154973159629),(1523,1148557008301629628),(1524,127005405552775),(1525,9445872513899069612189),(1526,8892402623948336406704),(1527,9224371956933029240979),(1528,869294245496037512),(1529,9445872508950126370985),(1530,7748727257969557929808502066757654),(1531,118208439959606),(1532,12618009847264073793558),(1533,1085473624411127944),(1534,93091568025198314727579668),(1535,3121461),(1536,309521885637763895933809172505),(1537,11400650854583918886972),(1538,2535603292888287675761057945911316),(1539,117111746961556),(1540,14020520895449146540148),(1542,106389051208817217095598111),(1543,314456417236916848212670988320),(1544,2576175539735826751411898984890400),(1545,1040424433662099591),(1547,93091568128783305247465492),(1548,86867928686625),(1549,2271904730338006202848682145497134),(1550,3137879),(1551,9445881522749001547998),(1552,314473645684251975838515740710),(1553,1098995421161300116),(1554,37782178872750892799901725),(1555,9335106447525834768546),(1556,2535603292888472296343975930331168),(1557,314474552120375780576875249695),(1558,103367843486943064869191750),(1559,1139531116677685405),(1560,93696104730989123407880230),(1561,93696104744503220824875046),(1562,11437553318590417379366),(1563,2576168112700238546999185020272672),(1564,75566866777478066511241399),(1565,314474552489432276835339001887),(1566,3514711),(1567,103669742715787666243502102),(1568,8633900483645847994530),(1569,1139511323186667653),(1570,14020097521899197530204),(1572,76473634987712128990462130),(1573,102762273731957281459183645),(1574,14020097521899197399100),(1575,314474552489270129104798400543),(1576,633898146528692003996467200157),(1577,240188780625134525140777033757),(1578,2535603292888472165723091914457117),(1580,2352920464969264934159934936055828),(1581,77380144857956366622785709),(1582,1153054011731607725),(1583,314466089824209518745889587232),(1584,93694961032856003525468185),(1585,77380550699847784580382924),(1586,19275672138467955724196192034754838548),(1587,8117414155484147056661),(1588,77379886400854259230040221),(1589,106389641527148872540094481),(1590,810733700538114069),(1591,3121493),(1592,7708157486397560741648699153154068),(1593,37782326460230225082359833),(1594,4259615216634865394156568640973637368391499810),(1595,16107601972),(1596,1098981675453816996),(1597,70730683680981960566825122),(1599,11363577185613537116185),(1600,9445881522749001416894),(1601,2535603292888287801877792377241620),(1602,309521886043754414385807376404),(1603,37783322674486047780020244),(1604,8633945525140149616802),(1605,75566055071195379098968221),(1606,9408830389920510238877),(1607,1098977826827509908),(1608,93090424309049696622772249),(1609,314463369482712331315556114457),(1610,14093884494344268267571),(1611,2793753),(1612,106389051217826615440678937),(1613,9445881518350417797303),(1614,12618253041644019048518),(1615,19275672138467955724088101795205906440),(1617,9224227824150620070042),(1618,9445881522749001547966),(1619,12618144956902162473030),(1620,6715326459403781218327),(1621,129359674799147903906914324),(1622,240188780625143531241661005846),(1623,102762974739760578751537172),(1624,75566940623001156706558099),(1625,64383048328718116948459667),(1626,623995531359238162279860240532),(1627,8523260544995784310824),(1629,93696104744499372399837215),(1630,2352920464969264934159934936088608),(1631,38388006895680449608409117),(1632,114852565098911132782731356),(1633,1108007568553975958),(1634,287228385649131817761157406740),(1635,8302025743298779676831),(1636,1098996520874180756),(1637,75566940623001156840734867),(1638,14093884498192089227295),(1639,12581242475301330190396),(1640,1153054011731583152),(1641,117658684211351),(1642,633896029395861152452834492561),(1643,6715317451105014849557),(1644,954848893044170884),(1645,17047617662),(1646,62870599741582824055120008),(1647,102763306749625409193877524),(1648,117658348609669),(1649,633897844481704544924962390160),(1650,9076811512392852299974),(1651,1108009218089869510),(1652,1108003719121911955),(1653,118210789040275),(1654,7120974698786272600089),(1655,9408965501208202059959),(1656,7822131103828367581207),(1657,8633945525139679756445),(1658,77380661420849020926410911),(1659,38388006850642804537008153),(1660,1098981675722252456),(1661,1107994922022486151),(1662,1144046262788087982),(1663,995397782700515474),(1664,131953609973814),(1666,633896029395829624506663829661),(1667,1153045214430601376),(1668,1153060607928934560),(1669,9445746393866908729503),(1671,77380513828852892863684768),(1672,1130537659506532500),(1673,56497382744171945496208457852261122116),(1674,604181237950472603556283482260),(1675,9076838516396282732703),(1676,9445881516149314142367),(1677,75564874335441879278280861),(1678,38388006855147505353941023),(1679,335896),(1680,1148524020133937318),(1681,103366240837765),(1682,7674737339758034337924),(1683,466985),(1684,16913170549),(1685,9408924972110560551080),(1686,1085473624411127972),(1687,1108012517093875847),(1688,2535603292888878115704199061323844),(1689,77380661366797577248817318),(1690,123709487833223),(1691,1153054011731746992),(1692,1148548762367180966),(1693,1148541614467629206),(1694,9371963921168879042662),(1695,633898146528692003997742284960),(1696,16107044905),(1697,1966121),(1698,1040432131183132807),(1699,9445818439364506919072),(1700,9445602263833748308143),(1701,14093884496542821785631),(1702,77077654900917355112841366),(1703,314474553190408551085539557407),(1704,114852565098911130903347229),(1705,9298023808193663434908),(1706,1108016912255041711),(1707,633902378470221580884208165026),(1708,1107986125795221654),(1709,626473528607483721824894992534),(1710,1040435979809603759),(1711,12885426217),(1712,127007552766087),(1713,1085494518889906311),(1714,8191178623676855869590),(1715,1148524020133961878),(1716,314474552157368362210888507414),(1717,631423777865852868787929751714),(1718,532369531816794499237045960839),(1719,954848892909928583),(1720,116558702747783),(1721,12544348967910376710164),(1722,1335337),(1724,12080062505),(1725,9335106449725394895010),(1726,126455917215785),(1727,102763306749625409194074141),(1728,69826773712952),(1729,9445881518900173586611),(1730,633902378211998707192077582498),(1732,5192928282312435154891671529078943),(1733,14093884498192089202719),(1734,11275640973),(1735,1720444884831944766),(1736,16107618358),(1737,16913399932),(1738,1540282755446382614),(1739,16107864148),(1740,16108011621),(1741,2064501),(1742,9445818456959444811983),(1743,9445881516150522347727),(1744,1474677),(1745,77380661434356521273827538),(1746,77077913385045456571408520),(1747,21103887990178097343257285262888591382),(1748,9076870067985174683817),(1749,77078097884011393944314025),(1750,633896029395852146353091379345),(1751,9445602261084499468448),(1752,14094388902452215595070),(1753,1098981675319574661),(1754,66497856811271777246486676),(1755,66497856869820221669744788),(1756,77380587620360828701081781),(1757,77380587606836832189718696),(1758,7932964743439010234398),(1759,64079746868077093224218708),(1760,1130538760830238870),(1761,693273020434023943173495128069),(1762,9445602263833748308127),(1763,77078245219249011094184093),(1764,9445872510600199241851),(1765,116556152111160),(1766,7932901679850289528979),(1767,968373436358566035),(1768,2576175540340474259280834415018016),(1769,93696104730989123407626259),(1770,93696104730989123407650835),(1771,968380035039142047),(1772,106389051208817217095589913),(1773,9445872508951267483824),(1774,5192928284428498142170624588177614),(1775,869299739899117598),(1776,2576106208444534865831480120311828),(1777,157906306158329487247986210662206088093716),(1778,93696104825568014184669206),(1779,9445872510600199241915),(1780,1148557007630377119),(1781,887303695062114436),(1782,9003002017000365400221),(1783,9408852908469007327386),(1784,936862535100989575),(1785,531478086706176025),(1786,77380587633871627382005948),(1787,140202162667727),(1789,981897982156210240),(1790,51512757460245908201036442649766420510),(1791,1144034165945630846),(1792,7674638256169058181253),(1793,9408979023552426025150),(1794,435807185773826451725500874887),(1795,7121289989798958989471),(1796,106389641527145573804253216),(1797,76774722469722402436710526),(1798,767558489956262898957153460249),(1799,106390084249003342833516576),(1800,1711506404651393084),(1801,117268165960611931365933084),(1802,9445602263833278414911),(1803,14020088509750529458235),(1804,531488533610143769),(1805,9408979022453853921468),(1806,572025877857501209),(1807,1098981675453816980),(1808,9408979023553701462238),(1809,118211594346631),(1810,9298127387684947132540),(1811,959381083598143624),(1812,1139516820879220884),(1813,9445881516150924902576),(1814,9445881522748330090677),(1815,1139516820879220900),(1816,9445881489759759950000),(1817,9482446177196128600118),(1818,77380587498735597255950484),(1819,1720444884563615838),(1820,1720444882952659003),(1821,134702322122836),(1822,130857387704535),(1823,1148550411634622679),(1824,1085476375001964680),(1825,7748752016770491319457928652120096),(1826,990910129817165981),(1827,108312969494662),(1828,5172640920948884651433241160884386),(1829,77380587620360825211363496),(1830,1053962173398220900),(1831,127008023158934),(1832,968378385771700374),(1833,76170185763930494244798588),(1834,9408924972110090526889),(1836,623995532539951397781544075412),(1837,77380661434359820882550991),(1838,77380661434358721370620077),(1839,5192928284428313647687946682671266),(1840,9076622340864584368191),(1841,70730204196258027511496836),(1842,124826276771579287373799446),(1843,631423777865834847792350462114),(1844,959372835784401053),(1845,15237582629114894598206),(1846,9445881516150924878000),(1847,631423777865834852740958265506),(1848,127008492937429),(1849,633901773896676373714697683121),(1850,1153027620096835647),(1851,1153027619290603581),(1852,127008023117960),(1853,114852565098911131977351237),(1854,8458074326609085509640164817412178),(1855,12986944727638820380704),(1856,1108007568822427798),(1857,9076883578782177681577),(1858,42540427933790804815610302520303665314),(1859,2576175539736011349473519827648544),(1860,2576175539736011340464119670374431),(1861,70730204155725630730969234),(1862,1130538762374013094),(1863,1130538762374013126),(1864,77380661402830224773333190),(1865,5192928282312693409309253218615455),(1866,1108018014988132518),(1867,21103847432788343701251629107351101465),(1868,14093884496544365264951),(1869,1148536114761867423),(1870,157906306158329487247986210662206088126489),(1871,106390084249006641368006681),(1872,106389051190801168647585809),(1873,8892384591956164354210),(1874,134153036538019),(1875,8154415732221310812292),(1876,9408979012007084171447),(1877,1967626490880917445407372778569736),(1878,74357461301979076122427542),(1879,9297978721614351212598),(1880,959366236432547868),(1881,1080983771162443888),(1882,97020650734929353638297622),(1883,64382642513860942950875268),(1884,118211795656837),(1885,114362967720069),(1886,1108003719927685279),(1887,116561521213572),(1888,132504439890055),(1889,13960265861),(1890,116562192859334),(1891,9002970490152766840979),(1892,2352999702804366491168061698342932),(1893,633902378359595187678180262094),(1894,846786653429897554816791928857),(1895,936857587298787463),(1896,5192923331759285186911614091829302),(1897,122060220588167),(1898,8523395679379461947524),(1899,9408974517204825153743),(1900,9445881522748665798861),(1901,604185469190841254758529122461),(1902,7895918079571503816727),(1903,767558490066943363399410769945),(1904,7674638256168252850309),(1905,96716463916146683206172689),(1906,9076653868811560542377),(1907,531488533610242073),(1908,874023450947440970486912819256),(1909,37782658488101757654376473),(1910,63778587344952),(1911,436884901674262553),(1912,102762421323925919113617413),(1913,292182262422707962826025254932),(1914,114852565098911132446892085),(1915,981886983952621719),(1916,15436415016),(1917,522474187529920537),(1918,1153045214564835488),(1919,1153045213557817503),(1920,48384350625845),(1921,1035950524204638342),(1922,1035925232349929606),(1923,69520245214845237038596230),(1924,16107503656),(1925,633902378470239620021729198242),(1926,132506252247176),(1927,76473782561672966145056988),(1928,1139534415078654100),(1929,76473450475217251263070368),(1930,77077913385045457242562722),(1931,120960574529669),(1932,42540468506038256928285255407521743010),(1933,2535588431865492539137347690135584),(1934,131404995559591),(1935,9408979023553499766974),(1937,531488533610160153),(1938,522465941125521433),(1939,40047821170881665278684995869914415260),(1940,9002826357370625622148),(1941,9445872506202488479932),(1942,69521130771166710578872454),(1943,1153054011597529264),(1944,9445881521099733712991),(1945,9076870067982758764710),(1946,1108003720128938134),(1947,7859128219301800099880),(1948,64876890751001),(1949,48384216334391),(1950,1040432130579267720),(1951,42540468506038256928285255407521669282),(1952,7932955736241568268438),(1953,64876890726425),(1954,633902378211953655252885364911),(1955,63778184683576),(1956,1035923583082487959),(1957,1098999269653364869),(1958,9002898420463094104198),(1959,693273020434118520415205924886),(1960,693275741697858329887904022548),(1961,2393485284176568275008928950255638),(1962,106390158035979087915786269),(1963,9445881516150320775343),(1964,63777580449847),(1965,53332153114680),(1966,563014831117606968),(1967,2393564521407059343750799619760150),(1968,64877092069429),(1969,1153045214363123867),(1970,531488533408841753),(1971,46733002727449),(1972,5704704025),(1973,106389051217826615440973855),(1975,68725315657753),(1976,1148524020133838998),(1977,1139534415078768836),(1978,124521757767283154895495197),(1979,9445881522747591794845),(1980,9076838516396282683542),(1981,9445881522748665946302),(1982,67103500524395383366008980),(1983,68725382774839),(1984,68725382766617),(1985,9335178530960543547549),(1986,9408663734191356371094),(1987,531488534214148121),(1988,531478086102196249),(1989,14093884498192558989367),(1990,63777580523575),(1991,1139543211977195740),(1992,64877092053017),(1993,77380144799411771899379857),(1994,531488533610045465),(1995,563003285574262839),(1996,522470888927928375),(1997,1108016365720846543),(1998,140203236540623),(1999,9445881521099398504670),(2000,92919873962117),(2001,531488533610242103),(2002,93696437024583479422345241),(2003,130306356674758),(2004,56830784658964547859598665067161501718),(2005,1085498367919530160),(2006,131957301747884),(2007,9445881514501254799550),(2008,9445881516150522241214),(2009,1085494515534733448),(2010,1040435979809603750),(2011,762606126184779812882075762717),(2012,77380587593328783697428656),(2013,1076486769141743812),(2014,121509726691477),(2015,1040449725517054102),(2016,9445872506202152771741),(2017,77380587633871626241056925),(2018,9408979024102047621308),(2019,96717644530285399425548319),(2020,1148548762367180998),(2021,1148550411634393254),(2022,9445746397716004724893),(2023,762606125446892033885715275796),(2024,139102516822221),(2025,139102651064525),(2026,21103644591356310488466181658901839906),(2027,1098998719897100436),(2028,47834460512281),(2029,314474552895283167754157989920),(2030,2576175540340953888138649257287712),(2031,711647912471830561),(2032,11437508280944943357974),(2033,119860593524760),(2034,981889732597473426),(2035,1053966022494265479),(2036,1022566885453503855081363529753),(2037,5192923331761572821935160869372066),(2038,12986944728738600509472),(2039,693273020434118519865450110998),(2040,396364601669197849),(2041,9445872506202622533789),(2042,1099002018432434381),(2043,124809670992077),(2044,131957436235919),(2045,63477573697286618671671713373337608214),(2046,48384350789688),(2047,572004985794191385),(2048,103367511432038939214938134),(2050,4482781464206317953657673066651670),(2051,2535603292888472296341775363342365),(2052,1108012517094137991),(2053,6973648475517619568776),(2055,9076667379610442653865),(2059,9039706321523815121043),(2060,1376291),(2061,693273020434064477219409002513),(2062,815244452427899013),(2063,64684283618913795393675415),(2065,792728653515522181),(2066,5192923331761572848959509426045100),(2068,1966115),(2069,815248301188522150),(2072,1107989974488637606),(2073,115457101809206640400670807),(2074,9445881521098727342270),(2075,531488533543059481),(2077,77380587633871626576560285),(2078,9261364524271848161428),(2079,77380587633871625771253917),(2080,631425893486041697988612956322),(2081,63475505413779753958277267),(2082,9445746398265760932000),(2083,77380587606847829453791436),(2084,96718751334932021088878623),(2085,531472588544057369),(2086,712739),(2087,520009949623907065356184682592640187359264),(2088,309514329519480519412582621204),(2089,1153060608666992733),(2090,77380624486822979638263982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21445718cbb1bf9 0x8343f189ab0416 0x19a44eb8773000a 0x268c1a8904d1372) (w 0x14bc4d38769063e 0x2462105c583136a 0x2144571833701fe 0x268c1a8820f041a)) (q (w 0x14bc4d38769063e 0x1f9c814420d8b06 0x274c10686431356 0x19a44eb80050416) (w 0x11044454005a032 0x836220865a8417 0x3ef20dbc1b709b9 0x1f7c7bd420f896a))) (q (q (w 0x13763f68856863f 0x36aa297c7e51b3d 0x1de468b45838ee2 0x196e7a189408c87) (w 0x250a334c77b1711 0x1e4452947cf8ede 0x21761a98ede90af 0x2502437c76f1d99)) (q (w 0x126c76b488b99da 0x23463f18ba69167 0x292a215c7e50855 0x1f846d148d38012) (w 0x24d63928db89233 0x31524a1c7751c91 0x1dc4737495b83ca 0x267e3af8eda92fb)))) (q (q (q (w 0x392a4d1c7731bb9 0x1d9c77949a78e4a 0x26d63ae8dba9357 0x397a1bcc7e706f1) (w 0x1de47a249b98fce 0x27063ae8e84937b 0x3ba2460c7731181 0x1dd427349c58e9e)) (q (w 0x274e3b78fa889cf 0x1fea4ebc76b16a5 0x77c74b47fb8ee2 0x294e3f38f3e9497) (w 0x34525a9c7e31e31 0x1fac7dc4b61991e 0x2e663b68ffa9713 0x3e607c800b01f9))) (q (q (w 0x3f633d87310cfd 0x40ca33dc365034d 0x1c4469467f8ed6 0x25f624a897c91a7) (w 0x26f24d5c56f1355 0x1d4c47e49bd880e 0x2b6e3b98ada91fb 0x294a525c57b1495)) (q (w 0x1d7c5b04a538eba 0x120c01b8ebe96c3 0x1a243468a98974f 0x305605b8ce89817) (w 0x64e25a84b90325 0x3a2a25cc2231c5d 0x34445d44c478032 0x1d6c2ee80f1077e))))) (q (q (q (q (w 0x315e6de8a1298ab 0x3fc19d8f3115a1 0x1f8460f4c7d8e76 0x32e63f28f929943) (w 0x32ee35882e30e15 0x33a63c985cb1751 0x274a676c4b70f71 0x19624e9cae315c2)) (q (w 0x142432a4d038a16 0x4fc57c8ad09a1b 0x1e846378cde95f3 0x31be3a8871d0e42) (w 0x34561ac81110281 0x40d268bc3691295 0x39326bbc7910fc6 0x1dd43a14d87953a))) (q (q (w 0x1ee26d1c7911b3f 0x19626d5c6b1077a 0x1fc428485d103fe 0x36ee34689f69b73) (w 0x151c6dec0f31d6d 0x1dcc293856a9bbb 0x2a743458ab09bf3 0x10d45bacb7505ce)) (q (w 0x17f42fb8a889bfb 0x263c2fa899c9c93 0x1da45154e499c92 0x1da450d4e4b8ec6) (w 0x1b543ee4e4d8ece 0x180c1f28bf49caf 0x41143294e5f822e 0x140c2ea86549cdf)))) (q (q (q (w 0x3a2e1fa83409d0b 0x348274bc3fd19e9 0x161428f4eb7847a 0x3b360f38ee28b0b) (w 0x1db417b8eb50829 0x16c2b14eb587ae 0x1442b1405b80ae 0x47476a4ed7809a)) (q (w 0x3b6e00b800b0c26 0x3b7e3bb846719cd 0x3a443c88708bd 0x152a771c50509f6) (w 0x18ea774c7290e7a 0x31d2253c63f094e 0x143fe4c75800a 0x200600288008ffb))) (q (q (w 0x200a405c0051015 0x144044803800a 0x2136002884c9013 0x213a046c0050119) (w 0x14424484f800a 0x201e00288069093 0x9b240fc005103d 0x1428b426d800a)) (q (w 0x2e160028b848a2f 0x1a066c0050199 0x141f54007800a 0x436002810c87d7) (w 0x382779c0051fa9 0x161c3144005800a 0x30e1ee80c281c3 0x316264ac7191929)))))) (q (q (q (q (q (w 0x1c3c64a81d906be 0x3c661ee85fd0f8e 0x19b440488430465 0x30d405981150546) (w 0x45657185fd1cca 0x19b650f86831441 0x3f8c4a6846d19d5 0x115c2e3868311de)) (q (w 0x388c2a485471296 0x25143ad85211fa2 0x20262bc893d128e 0x2f347a3811512aa) (w 0x1c3c56687c91282 0x93406385fd0f8e 0xc3c20b88710046 0x37cc0ec83dd1e32))) (q (q (w 0x67c021880a822b 0x3740b880cf033a 0x674021819e81bb 0x16fc068800502a2) (w 0x211441788b101ba 0x18fc25384c7091a 0x21c441a86950c76 0xc4a002c8791186)) (q (w 0x1c3c08a8b3506be 0xf742fe8c950f8e 0x3461af84168087 0xf740ec804310ea) (w 0x3761ad81a68087 0x135c08ac5870c55 0x202455041518ace 0x8747a3824f1866)))) (q (q (q (w 0x7644a080051272 0x1c3c3c68acd0f92 0xf742fe87c70f1e 0x21c457180dd018e) (w 0x21cc5db83131be6 0x76402180dd082e 0x17f43e3870f192a 0x2e12002cf1907ba)) (q (w 0x12021c4f1058e 0x1e448940058ec6 0x244443d80d081bb 0x160ec83dd000a) (w 0x3463b7811115f1 0x54478419f81ae 0x8765488019001e 0x93e35785010e01))) (q (q (w 0x23ba163c80b0919 0xc3e1918d230606 0x25321adc5731859 0x26e418f84c78d06) (w 0x16fe4a5893712a2 0x254a3c6c1fb0865 0x16fe4a585bf0d16 0x15923c7c1cd1265)) (q (w 0x2026294877b023e 0x178a41ac4b519d9 0x21e63da87b90f26 0x11fa59ad0411e3d) (w 0x3d2c0158c338962 0x23ba61ac4531846 0x2fa41328ced80ee 0x994016825e9be7))))) (q (q (q (q (w 0x35e66bc81a69e33 0x3c863b187651559 0x3cc606d80d512d5 0x3f463dc21518f5) (w 0x3d162b88ad09e7f 0x211642288b10b79 0xf0a458c10b15f1 0x22327b6c26f04ee)) (q (w 0x31027bdc5f30bda 0x31061a08a57046a 0x2b027c9cbd30fb9 0x2b061ea833516e2) (w 0x3ea63ac838f1f6d 0x3daa7bcc7791ef1 0xac23f4f6b8b56 0xcd27dbc4570a8a))) (q (q (w 0xbdc3b7834f0222 0x2ac417389f09f73 0x21b27dec68b0d1a 0x3ef454e4fd59c7a) (w 0x36a63bc8da89f7b 0x21f6446887d08bd 0x5027fdc74b1e45 0x20b40a0500381b6)) (q (w 0xd0c7a48344a01b 0x40464158fee9e93 0x15dc7ea501390b2 0x127c24d84950d3a) (w 0x80432c44958d3e 0x127e3b887d48937 0x221a7eac1110aa9 0x117464e48879016)))) (q (q (q (w 0x1c844374c9d8696 0x44c2ab5015866e 0x3c7e3b88f1ea033 0x2542810cd27034d) (w 0x107455c4495892a 0x1c043f587e5156a 0x125434d869d0a1e 0x9d417682ef0cf6)) (q (w 0x409e7de8a3d04f2 0x1d8c814cb971539 0x28f433d84951572 0x1d1c5a0502d9f7a) (w 0x1d9c3ef8ab5205f 0x38f42868a830e02 0x1a7c34d869d205a 0x9d417682ef0cf6))) (q (q (w 0x2a447de8a3d04f2 0x2e42224275a04e 0x2c346c74279806e 0x10643c188710e1e) (w 0xd545cb42ed8ec6 0x1a7c34e8da8a04f 0x37966f2886e9b53 0xd543b484952051)) (q (w 0x3dca24acfbd147a 0x2f842b24f738a42 0x12546d48a2497c3 0xbfc1a1427584ea) (w 0x2a9c3418a9c892b 0x105213ac2751f7b 0x1cb41a14b4b9696 0x40ce1ca8b84a05b))))))) (q (q (q (q (q (q (w 0xc8a81ac1eb0831 0x27f281cc7250e6a 0x1e1c3cf49fd8b56 0x2c044e687c8a083) (w 0x15d408883d7145a 0x86c12f50458bea 0x273658089cca09b 0x1a6c34e87e70e05)) (q (w 0x1a74381505784ea 0x416613a869b1562 0x3c8a7eac5f51fa9 0x415c55c905b8ec6) (w 0x2d0282ec7470afe 0x38f44f88a8306d2 0x1d1c3b1869f1b52 0x41745128fbd0d3a))) (q (q (w 0x1fc454890571572 0x2ac451e87ed156a 0x289617c831293e3 0x27c64a889f120b1) (w 0x331a51ec7471df5 0x15fc51e4b418ba2 0x38fc7a38a82947b 0x18bc3fb8a3d154e)) (q (w 0x1e6c1b384130d3e 0x32ca34fcab10e8e 0x28f629283070236 0x1a7434f8fab1521) (w 0x254455882750d36 0x1a6c34e870313e2 0x40a234fcab104ea 0x1f7c55c876306ce)))) (q (q (q (w 0x1fac548857f13e2 0x2544558869f156a 0x9d434d869d0e06 0x142c32842759562) (w 0x414087880a8d37 0x1e2c1c4879e8d3b 0x9d43458a9c8d3f 0x1e2e2d98c9884eb)) (q (w 0x444020803f2029 0x53e1b6814e807f 0xdb6119881f1081 0x3f02420c3f50869) (w 0x1f3a4a8c7ef0bae 0x27c62fb81171602 0x922541c7e11901 0x10240e180550566))) (q (q (w 0x40ea02ac1f31f0a 0x22d2548c7eb077e 0x15245ac7eb0bae 0x186465c40558c32) (w 0x10243f287d8953b 0x2ac6204831e954f 0x25ec4b18d6712c9 0x38bc01a80f6956b)) (q (w 0x1fbc4da4ab99c52 0x53c05a4c998766 0x375417e81db039e 0x20bc40d880b00d6) (w 0x12ac227803f091a 0x14d457a8d15195e 0x21bc265874b0a66 0x4447a2856f0a2a))))) (q (q (q (q (w 0xff46bb403f8ece 0x53e3c287c2816b 0x206e50f8e291541 0x504265802110fd) (w 0x12ac7a28caf0ab2 0x50628a85330a6a 0xd1c3bc87751559 0x12a41da8d848957)) (q (w 0x132e3f58b7c8953 0x24c44aa87e11eed 0x20be49d894912ae 0x3aca437c50908f9) (w 0x182c7f1487f89fe 0xecc3f78436995f 0x25542df89569967 0x9d46ad45bf9276))) (q (q (w 0x356e122867c9973 0xfb41f9821504f9 0x35de13a8345068e 0x1a5e34c869711d5) (w 0x36a63498c451565 0x26b26eac7750695 0x1dd46528f0b07ee 0x26b45e94f7784ea)) (q (w 0x22327d5c27507ee 0x37522d1c5b50b46 0x175c4b845b59f56 0xe245124fbd9516) (w 0x5e40ba80a4944b 0x70c26f87dc814b 0x1fac3f68a3482f3 0x1dd41fb8e029f83)))) (q (q (q (w 0x85c10a83429c07 0x40a617c88eaa02b 0x40ee3ba83f70fad 0x114622888811079) (w 0x32823e0c7c111d5 0x374a41ec7710daa 0x44e17e87c10226 0x3aca17ec025110d)) (q (w 0x1dc465086c70da6 0x220613a8ad48f83 0x24a13ec27504f9 0x9d41f7409384ea) (w 0x234613a88d087df 0x31a2475c27511fd 0x9d442a48ff84ea 0xeb613a83ac90ab))) (q (q (w 0x32221d4c2750751 0x9d46794ad584ea 0x318e13a8c6298d3 0x23d2644c2751a09) (w 0x9d459948f584ea 0x33ce13a8d3e9667 0x2f4a5dac2751769 0x9d40974bd384ea)) (q (w 0x341613a8d7a825f 0x3622613c275184d 0x9d44064d3f84ea 0x355e13a8d56901b) (w 0x33526a6c2751a99 0x9d452b4cd584ea 0x35ee13a8da494af 0xcaa007c275001d)))))) (q (q (q (q (q (w 0x9d46d6432b84ea 0x2eae13a8baa9b13 0x5216fc27505bd 0x9d400c401584ea) (w 0x27fe13a89fe8033 0x250a252c2750949 0x9d456d494384ea 0x35ae13a8d6a95b7)) (q (w 0x399a4e0c2751381 0x9d44cf4da584ea 0x294e13a8a52933f 0x3a8a5a9c27516a5) (w 0x9d41bc4dad84ea 0x26e613a89b886f3 0x3c4a6e9c2751e29 0x9d46284e6784ea))) (q (q (w 0x398e13a8e6298a3 0x3faa273c27509cd 0x9d47854ea384ea 0x3c4e13a8fe69e17) (w 0x311a771c2751dc5 0x9d47c94c4784ea 0x3cfe13a8f3e9e2b 0x2cd263dc27518f5)) (q (w 0x9d46204b3584ea 0x284405a8a0884eb 0x24ca05ac98313f6 0x33ca620c94903f2) (w 0x3c4794f938fe2 0x3fae09083409fcf 0x384a82bc3d31099 0x3a941954807900e)))) (q (q (q (w 0x23a2709c3b30eba 0x232282cc00f0032 0x54476505d8032 0x1f0482fc00f0032) (w 0x3ada3e0c5c30ba6 0xb9c420506185fe 0x1fa43f38a92a0c7 0x142435d8708a0cb)) (q (w 0x12de25b86b8a0cf 0x41a61d881ff16f5 0x1fc41738d47025d 0x10dc1d78880a0d7) (w 0x2204218506d886a 0x41b416682d915aa 0x6400a8fe6a0db 0x10dc16c88809fcf))) (q (q (w 0x2dd4216506f8862 0xc040f8907187de 0xc84192897b0446 0x41ce4ec80c701ae) (w 0xc94468830116e9 0x1d741d98ea50642 0x41d61d38b7491a3 0x22624dcc9b9171d)) (q (w 0x37f283bc00f0032 0xedc1d38dfd9102 0x26e283cc7e320de 0x1d741d98ea50fc6) (w 0x2eac3ca90249373 0x2dec16688f916ea 0x32ce3ae83b31966 0x10dc21883ed16e9))))) (q (q (q (q (w 0x34145ba8daea04b 0x3d5a6d7d025074e 0x41f6613907b8816 0x355e3ae8d571c3d) (w 0x41fe39a83010819 0x407a5b9c72516e5 0xc141be83430346 0x407e3ba827504fa)) (q (w 0x4172840c71d0625 0x226a82ec00f002a 0x1e82841c1210236 0x79c48a5081a102) (w 0x85c1098326922b 0x254c06d8a0ca10b 0x24c406f893aa10f 0x36c4a5508998da))) (q (q (w 0x395a846ca072117 0x24f272bc7710816 0x2c9a847c36706aa 0x41b283ec7df20fa) (w 0x992848c7e903fe 0x1fa4836509385d2 0x425e1b38bdca12b 0xd1a84ccbd31dc9)) (q (w 0x2e4a84dc21519a6 0x2e4e2038bd30752 0x41bc1d283b51bf9 0xb7413e43a58fd2) (w 0x4440a043b585a2 0x15bc3b3874b007e 0x37f60858fee807f 0x644040815504f9)))) (q (q (q (w 0xe92837c3ad032e 0x42761fb8775202a 0x277a84fc1f91309 0x42864fa89dd1c06) (w 0x428e20283ff04f9 0x42960ff83b92049 0x24fa420d0751081 0xb6480f45bf8b7e)) (q (w 0x407e1fb842f059a 0x320465284db0c51 0x9d65e98274a0eb 0x309a853c5cb1bf5) (w 0x93c3da870b055e 0xabe3ae86af0a02 0x42a630f86271bf5 0x309c1da86cf0e0d))) (q (q (w 0x1ecc3da84b10756 0x42ae3ae87910d5e 0x3c00c80150035 0x335e66b893ca15b) (w 0x24c407380ed11dd 0x2dfe15e8b7ea15f 0xc4a858c30711e5 0x3f2a10fc38d043e)) (q (w 0xb7438150b3847a 0x5483b50b58d8e 0x416600a9058a0ef 0x35ca85bc3ed04f9) (w 0x2540544d7381ae 0x42ee17f8f78a173 0x42f67bc873f135d 0x3ed285fc2a10465)))))))) (q (q (q (q (q (q (q (w 0x55483850c1847a 0xfe1ac803ea0e3 0x8f44d7873f0685 0x642861c3f50ef2) (w 0x41c621682d920e2 0x32ca84fd09f1439 0x3eec69b4cb38fde 0x38bc4ea4fbb85ce)) (q (w 0x8ec7f550c58426 0x210642090249fd7 0x1d741d98d111735 0x17c0e2813c9a23) (w 0x42963f790a4a18f 0x21063f781f91081 0xfba834c7f120d1 0x2dd409750c985b2))) (q (q (w 0x2fea865c3b7074e 0xfcc85b50cd8476 0x46c09088f0a16f 0x1b0636087c4a19f) (w 0x434661382ab04b9 0x434e4aa8841127d 0x43563f584f90ca9 0x9f2628c7f118a1)) (q (w 0x434a450d0a31142 0x429449850d3926e 0x131a86bc955126e 0x8bc12f50d9847a) (w 0x2f2485e50db9e32 0x18fa86ecf191793 0x18347f150df89c6 0x438e6d68432a1c3)))) (q (q (q (w 0x409464482cd18d1 0x16e41ce87a4a04b 0x392454b47a59afe 0x25bc06b8948a1cb) (w 0xd0415b8cfca1cf 0x8f485e8f7915e6 0x256406b8932a1d3 0xa1e1438806a1d7)) (q (w 0x2cfa403d00f15a9 0x2cfe28a8f550b5a 0x3d56111900b2071 0x35ba18ec31d21a1) (w 0xbfc4034d6f816e 0x402e03c9092900f 0x371a849c6cb0cf1 0x3a326e3c27d0d42))) (q (q (w 0x8e43b88e570daa 0x14d464b8af49d1b 0x76459550d18a2a 0x405c19250ed8bee) (w 0x405e18180e702a6 0x43b2526c2d11499 0x185c86a50ef822e 0x43c612c8322a1ab)) (q (w 0x3192879c6d10e0d 0x30f40a050f5818e 0x217c4318b3d1056 0x38160368e04a1ef) (w 0x2e9a87cc4930c59 0x7ec2164ba788d6 0x403680688ae83f7 0x1202609c0711825))))) (q (q (q (q (w 0x88c13e50fb88b6 0x43f619283210602 0x2caa16dc2db1c09 0x39c4b14e0583a6) (w 0x175400c50ff91d2 0x17dc70251018b8a 0x440e15187c49c0b 0x1062198c04b0661)) (q (w 0x175c7e651058586 0x3a4e7498d3e9f9b 0x32e2812c1ff2049 0x36cc3db80f7016e) (w 0x12e485282ff1c3e 0x43144d651078766 0x1b4c3b88ca0a213 0x52404782c6a217))) (q (q (w 0x6740d0806500c2 0x16dc4168839027a 0x2b441d088af0b4a 0x3043b783e50c06) (w 0x1860888571065a 0x19636782d11a6d 0x3192047c5870bc5 0x174c7f3414983b6)) (q (w 0x1aec07e42c78b86 0x20ac5ab81408b4b 0x506428885915c2 0x11122dbc11115ba) (w 0x2bcc7da45e399f6 0x6c40c8510d847a 0xa841f541b1a0e2 0x19fc3728c84a0e3)))) (q (q (q (w 0x18dc2d585150f0e 0x227459e8b0d117e 0x17d42d585150a66 0x1b96202834a8c6f) (w 0x1c2a642c5030cb1 0x2194630510f8a02 0x2c7c63288a50336 0x36c3ac85150a66)) (q (w 0x17547f1419b8216 0x44467d38f2e98c3 0x16da889c11118c9 0xe922dbc0db0eb2) (w 0x16e449843a583fe 0x84c10a825ea22b 0xa8414183eaa22f 0x11742d242a1866e))) (q (q (w 0xc5c1c6822087d7 0x26cc568438d862a 0xbdc1a685968b4b 0xf361e690568b2f) (w 0x1dc436a840b1949 0x5ce0bb81729367 0x1cfc182909304f9 0x415e3bc90a30696)) (q (w 0xb9c35890b7085d 0x36bc3c8901ea233 0x16b40ef8c64a03f 0x4476412813ea237) (w 0x447e30f862720b1 0x3316499837f1989 0x10c22efc5df214d 0x7c447f90a7a192)))))) (q (q (q (q (q (w 0x10da864c9d91c92 0x7e486590a7a14e 0x429e0fc90a6a197 0x19f261fcc3f0aad) (w 0x136c640512188c6 0x228a891c7910faa 0x53c3db48a383d2 0xe8461e859b121e)) (q (w 0x406a0a7c76b15a2 0x403456843a183d2 0x10d41d382dea01b 0xb7e1fa81f51b12) (w 0x42c30181c715f1 0xf942d2501b8ed6 0x406c4c051258c06 0x44a688d897aa24f))) (q (q (w 0x2202895c6c901f9 0x1e4c3db512d8d62 0x177e2ef8dfb225f 0x2b2898cd1b04f9) (w 0x199c29a51338526 0x205459e8c7f226b 0x44456888af1152 0x44de06d87590a2a)) (q (w 0x2f4a66ec07919b9 0xfba89cc31f0d62 0x44ee3da842f0d62 0x227a89ec1f91301) (w 0xf2c3378431038a 0xc547dc833706fe 0xbdc1a790f70282 0x44fe06d87590222)))) (q (q (q (w 0x450618f912d16b9 0x44928a1c6c90e11 0x1c0a892c2f7022e 0x374c363831f225a) (w 0x451668f8938a25b 0x24ca8a3c7670f05 0x24f41f78351224a 0x10dc7338435076e)) (q (w 0x3ff28a4c9370ece 0x138c5f9514b86a2 0x3fc1e590b7102e 0x37cc1838f790686) (w 0x452c49e8779047a 0xb9c8a481c5126e 0x44961a89124902f 0x1b2c6829119127a))) (q (q (w 0x25246208f2f1a6e 0x1d9c1739149102e 0x1d9c8924817926e 0x451440b8bc6a24b) (w 0x44b45e34817929a 0x24dc4a6881712ae 0x257c2eb89e8902f 0x3cba7decfbd0d1a)) (q (w 0x264c54583ef0d62 0x452e3468a8aa293 0xd840d3514d93d2 0x35d66ba89a0a29f) (w 0x25da8a8cd431e11 0x3ed28a9c95f0d1e 0x1a2c4c95155860a 0x45663458a8aa2af))))) (q (q (q (q (w 0x2dd4132515b9526 0x36ec5514bdb97b6 0x35d48aed12d1b77 0x1a34551515fa2a2) (w 0x3c7e36a8f1ea2c3 0x276a8b1c6d50cf1 0x459e50391658d1a 0x1f2468984cd05f9)) (q (w 0x1240598b3d161a 0x317c76488bf117a 0x14542fa8b2b0c76 0x254a059c74b0ece) (w 0x344e49c82fd8d1e 0x34428b4c1a70f05 0x2cc2cd85ad215e 0x170c5cd516b9282))) (q (q (w 0x1b2c13e8fe30f2a 0x376c69b8bf30d92 0x2fa48b589490a12 0x10bc1e58b7b038a) (w 0x451440b893b05ce 0x2f1c8a282e7222e 0x45ac1d9893aa2d7 0x27b28b5c94d102e)) (q (w 0x457e8af916d9816 0x1e6c40b916b0b7d 0x45ae8a78782902f 0x45be3a5876722d1) (w 0x45c64f6868f1551 0x205e40b87ed178d 0x226a8b9c0ff21d1 0x45de46c91758d16)))) (q (q (q (w 0x45e6557868b1535 0x205c8bdc6831295 0x45f63ca8ca2902f 0x8f425c90b71f69) (w 0x220478f517f85fe 0x44c278fcd05076e 0x44c63bc834b0486 0x2cba8c0c4b9216d)) (q (w 0x3ff221dc43d0876 0x5247de4b2f86d2 0xfbc87141498b36 0x2cac88c9052a1c7) (w 0xd64098813713f2 0x36c84389db0f06 0x4de3a587670a2a 0x38663a587671c31))) (q (q (w 0x71488c90531d91 0x3ff41ac843713f2 0x38644ed8a0d05ce 0x4de3a58515026e) (w 0x41dc3ca859306f9 0x10cc23182f51b5a 0x199c85b84811922 0x14d435886af0896)) (q (w 0x205459e87b91a1a 0x22a42cd81c500be 0x26ac57c900d115e 0xd8c3a585151b2a) (w 0x1a0c4f6850901b6 0x12063b3913713ba 0x130457088870aa5 0x174c2999077113a))))))) (q (q (q (q (q (q (w 0x41da806c5150b36 0x1ee486a90538d5e 0x91444c801d201a 0xdf40ae816120ae) (w 0x36b41708795060a 0x26040fc83f50866 0x3fc08781050216 0x44dc4f689dd0902)) (q (w 0x1d9c4f589e90d06 0x36c21d8b2f0e96 0x32443e68d36803b 0x44641e58667143a) (w 0x243c3dc84330a6a 0x166c0e28815167a 0x2be445788a9187a 0x1d2c28a8d951356))) (q (q (w 0x44dc17380db06c6 0x2fcc1f741058ece 0x2614087c4330a12 0x586173909f143a) (w 0x10bc79783f51321 0x42c21dc1612232 0x1d9c89b82e7020a 0x45240e28432820b)) (q (w 0x446450f912501a2 0xb9c06d83631e5e 0x7600e81051516 0x21044bb901b1331) (w 0x44dc54f4105a14a 0x2a4c0828a270903 0xd8c06d801d13e6 0x64200ecb2f0ece)))) (q (q (q (w 0x31b40ff843306ee 0x52c2d24105818e 0x3440e284330796 0xb1c61e890f020a) (w 0x1b2c3648d9504fa 0x27e450483590222 0x2fcc88c86bb0d06 0x14247978d37140e)) (q (w 0x276c5068a0505ce 0x2cbc3b38137003a 0x4163a59168803b 0xf2c688859b0165) (w 0x424c3ed8d948167 0x104448688131156 0x1e143ca83ef0f8e 0x2e6c6d5872f0e6e))) (q (q (w 0x2cc0638ec90b36 0x1efc3a587670a2a 0x46041e58b7b038a 0x369a059c2e7085e) (w 0x1a0c50f83590222 0x10bc1e591810166 0x1d9c445916f05ce 0x4de3a58f248167)) (q (w 0x289c8bf8d99153d 0x2ce05989f3026e 0x3ef40ff8db51169 0x27a406380d712be) (w 0x118c3c990528297 0x112c2418b9b0f72 0x26ac29a805f0b36 0x22a44168b3d1a2a))))) (q (q (q (q (w 0x14540888d95115e 0x449c7de43778e96 0x27746798c9903f2 0x1a0c4f6814b06ee) (w 0x2cc0d389eb13d2 0x2a321bbcb2f003a 0x204c15b90931a6e 0x88c39f830104fa)) (q (w 0x31c5b98321064a 0x10ce173842f0eba 0x1f36088810b213d 0xd6450e9067029d) (w 0x1d9c341843315f2 0x1f340e2875d0e96 0x2dec173842f2302 0xd640cf8970829f))) (q (q (w 0x53c5458a1f20d2 0x2dec21781c52302 0x74059837705ce 0x441c513414f965e) (w 0x35c4d580610b36 0x266449789770216 0x429c10081ff038a 0x2abc4f98a931966)) (q (w 0x743ae80b3029e 0x76597874b0a5a 0x2744030c2e7222d 0x76597801d1342) (w 0x2822059ce1913f1 0x3fc7fe836321d2 0x2ce09b80b2829f 0x1d9c57c836318ed)))) (q (q (q (w 0x2cc6d781c5029e 0x1b843df916f211a 0x2a62059c68b0d0a 0x2cc4f58d9122fe) (w 0x4dc34586850dc2 0x2cbc00e868b1386 0x4574341916c803b 0x2842059c9a113d6)) (q (w 0x28820a7ca09225a 0x377a0cfca2b225a 0x36bc21781c51162 0xd8c06d9137033e) (w 0xb9c3b38683029e 0x16940e28e1486ef 0xd6408882f701a2 0x407c50f8a07211a))) (q (q (w 0x1d9c2a783771546 0x29642d2437785ce 0x28ac1ac811101a2 0x10bc0e283cb2302) (w 0xddc3ae8b7b1372 0xb9c88b82e70ece 0x1d9c24040d18166 0x2ca480288d086ef)) (q (w 0x289c0888377141a 0x27cc4e88abd203e 0x1d2c3b3854f01a2 0x364480f8cda81a3) (w 0x153c09b89eb06ef 0x270c068868b0dc2 0x2cbc00e80d10d16 0x26040fc88f4803b)))))) (q (q (q (q (q (w 0x1b2416340d193d2 0x28140fc8d371a1a 0xb9c5d68a091306 0x17d43018b2f01a2) (w 0x346341801d0bd6 0x3448b782e70875 0x742fa8603165e 0xb9c0fc810e81a3)) (q (w 0x43e4f58a8b1326 0x7e432a81491239 0x26040a58509094a 0x221a0a4c74b13d2) (w 0x113c57181130662 0x227c1e588250cc2 0x7142178af521a2 0x524173843316f6))) (q (q (w 0xcb41ac81110182 0x17ac3a587670a2a 0x1a0c30085f50c06 0x5848c0842e8227) (w 0x344089916f05ce 0x17d43018b2f021e 0x429c4cc40d1803a 0x2cbc06889f31526)) (q (w 0x34600e85f50c06 0x364454588411325 0x1b84345813713d6 0x17d43018b2f01a2) (w 0xfd480a40d1803a 0x26941b18bdc821f 0x44c3ae8ea48227 0x1a0c89f40d181a2)))) (q (q (q (w 0x27dc8af89db2142 0x1d9c3cd89ef13c2 0x34400e85eb165e 0x4dc40b4149902e) (w 0x2af480f8d908297 0xfd479790e482c3 0x67c5c7901f2232 0x1a2c0a5816105ce)) (q (w 0x34400e854f0d06 0x3ee2163c149102e 0x43dc2db8c7f0542 0xd643a587670282) (w 0xbdc19680c10222 0x166c7e287d68283 0x1e447dc819b0796 0xdda0a0d0f70282))) (q (q (w 0x407c551419b971e 0xb1c0a582a1943e 0x52440b80d10a9e 0x271c7cf89d08293) (w 0x4440a086830d16 0x380c1b180db1352 0x272c4ec89a50f22 0x1d2c3b381491362)) (q (w 0x205c068801d0bd6 0x2ce05991508283 0x392486490732251 0x2e6a0a4c5150a9e) (w 0x1b2c2cd827d0f2a 0x142469b8c6517e6 0x2ab40a48a970866 0xb9c5bd89b9038a))))) (q (q (q (q (w 0x43d20a4c75d0a2a 0x41e4468859b038a 0x4440a48abd1652 0x5263a5851506b2) (w 0x5840cd9181033d 0x1a0c34580b30292 0x26e455140b38a9e 0x31c1ac91128293)) (q (w 0x23446c8859b038a 0x336c80f8b2920f2 0x153c05989eb0292 0x1d74752874b0a2a) (w 0x2cbc00e80d10282 0x1b2c69b401d902e 0x3465048a050167 0x50650e80b31441))) (q (q (w 0x8f436590b71e65 0xd8c50489f90ef2 0x52e11a90da8293 0x1a0c09b81491ff9) (w 0x283489b8d908293 0x52c34587670292 0x5045d680d08293 0x3642068c5f50d06)) (q (w 0x3445068141975a 0x4145ba814b0292 0x2f72068c7670d16 0x52c50f4149834e) (w 0x260a0cdc13702c3 0x2dd40cd42c79082 0xedc68280d10292 0x2cbc08983b3074e)))) (q (q (q (w 0x53c63b40d18766 0x2d5c01f41138d06 0x2b8c57086971056 0xbdc56e885110b2) (w 0xfe3a587670a2a 0x44c01f819f1b21 0x457c5ba814b0182 0x19450641138d06)) (q (w 0x446c5048a050d0a 0x276c50889611e3e 0xd6408880c1007e 0x34143a58515065a) (w 0xdfc1d983b918da 0x3ddc36789f280cb 0x27dc8af89dd0d0a 0x5245ba81608293))) (q (q (w 0x2cbc682811300ca 0x31b41d383b706fe 0x7406883b30772 0x34844d44065902e) (w 0x26c44ec89a5007e 0x3440328217042a 0xdfc1dc83b318da 0x7640b8b2f003a)) (q (w 0x1fb440b8e1918ed 0x4dc719403f803a 0x36648a889d122fe 0x1fb440b879b0d16) (w 0x2a62032c03f003a 0x45fc068ca9f0d0a 0x4dc4f58ea51b22 0xfc3ae8b2f00ca))))))))) (q (q (q (q (q (q (q (q (w 0xecc00e87ed102e 0xfe49f801d807e 0x44aa032c68b146d 0x38644fd411388c6) (w 0x99201fc03f003a 0xd445fe4149846a 0x66e3418a36829f 0x1ac485a419f9472)) (q (w 0x9f463d91628663 0x19451f43778ee2 0x10ee27a91428867 0x37ec28086af0e15) (w 0x1e4c3ca83b50876 0x35bc24e444f935a 0x36cc6fd85df016e 0x387c3bc8113068e))) (q (q (w 0x4dc5098cb705fe 0xabc3ae852d127e 0x277c3418a39089e 0x7401f89ad0d1a) (w 0x120623c8fb2889f 0x1b2c1688f3f0e12 0x113c61383ab077a 0x1a344ef803f135a)) (q (w 0x28dc00e86831472 0x113e00e8433003a 0x357a1abc3570f05 0x1c45d345a5803a) (w 0x36cc05b88c50b6f 0x284c17f8e1f2176 0x277c296893f026e 0x177e51b86831472)))) (q (q (q (w 0xb4479f84810e09 0xeac3d683bd0d96 0x1a0c51c85df184e 0xfc3ae89ad146e) (w 0x7422785a513be 0x1eda00ec01d0866 0x1b246ff403f8b96 0x428c898444f8d8e)) (q (w 0x1696358827c8903 0x1cdc3ca82470f72 0x56c2cc45df8f6e 0x3e6a0adc72b0e4e) (w 0x1b3c78546018d92 0x1a5e1d683c10cc3 0x32523d6c6d10e01 0x303c20b87db96ce))) (q (q (w 0x7744b7481787ae 0x1e4c2e587ba9117 0xfae11883ea913f 0x1cdc3ca824704f9) (w 0x3c2c36a83ac9153 0x1b6c65243c18782 0x22d630b864e9163 0xab4177491d89e6)) (q (w 0x28ba156c0b10152 0x448c45849ab8966 0xf0e1b883c29163 0x1b924d5c9ab0f65) (w 0x1f6c62c46e58486 0x1b963bc86e48fb7 0x2c345db8c950629 0x26c620a887110e6))))) (q (q (q (q (w 0xbdc1eb8b4b0629 0x2bd60198dea94b3 0x299a57cc61b1bf1 0x1f8472d4a6785fe) (w 0x2d2e3f48e96965f 0x2d3a5d3c7eb1bb5 0x1d1c6224b4f8ec6 0x2a463ae8a9097fb)) (q (w 0x2d0254ec1f71539 0x7fc84e4b4183e6 0x165e3b68596988b 0x91a0a7c74d029d) (w 0x189456d42478ef2 0x31b62ba8dd895b7 0x3ab263dc7751e29 0x1dec5f04c7f8eee))) (q (q (w 0x221e21e888697c3 0x1a9a686c5751fa9 0x1d2466046a78ea6 0x87e3ab821e9983) (w 0x371a3abc2172135 0x7fc6284d158752 0x35be3a98ef498a3 0x44b26d3c7df2155)) (q (w 0x3a9487e4db58fce 0x1a5e3ef86969b8f 0x31ba6ecc75f1bb9 0x1dac72f4c6f8b72) (w 0x37761a68eb49bb7 0x2cfa43ec43d10f9 0xbfc83f4b3f8ada 0x1e963a987a49bbf)))) (q (q (q (w 0x20326f5c7ed2231 0xd4c822480da10a 0x12a61fe84a89bf3 0x407a61fc76f187d) (w 0x1dbc8774e158fc6 0x38162ba8e049c33 0x29620b0c26f02c1 0x1d5428b4a59869a)) (q (w 0x31f639a8c7c8a2f 0x31d20d8c1f10361 0x7240464c759c6e 0x1d741df8b8a811b) (w 0xc943a085468393 0xefc078875d0bba 0x396e3b3902e9c6f 0x41aa16dc1ef05b5))) (q (q (w 0x1fbc8654e5f83f2 0x37e63b68df89d2f 0x3812254c7e70951 0xb340b04e058216) (w 0x320441e8ea282c3 0x16b45d48930907b 0x187c7f14c818b36 0x100c4e04ead8c4e)) (q (w 0xefc2eb89b49d6b 0x3c5628584849deb 0x3c9630685c30c9d 0x1692799cc270f75) (w 0x16963db87b90f2a 0x3dde27a86d10e11 0x3f347378d0921c1 0xd2a7cdc5d703e6)))))) (q (q (q (q (q (w 0x221a7dec72f0e76 0x1b1235ec6bf0d7a 0x13cc00746bf91c6 0x3ad418f4fc589fe) (w 0x26ce3ef87911366 0x105a6facdf516b9 0x7ac49847db8fb6 0x35c4af4fd583ca)) (q (w 0x7cc32a50059272 0x403606f89628cab 0x40d480dcfe910e1 0x33762868cdca03f) (w 0xeac61383b50291 0x3a0a4c75d1c3e 0x309c6e34e1f8d6a 0x26043468992a05f))) (q (q (w 0x3be66058ef8a08b 0x414e4f486891519 0x15bc00e867b1ff9 0x1a1434489f2a0cf) (w 0x27dc3448aaca0d7 0x3c967928d86a0e7 0x41e62e1860d0ca5 0x11120d9c4f30365)) (q (w 0xcc45e9507f88d6 0xdda198c7df063e 0x160a843c3b518b6 0x2ab2198c3310432) (w 0x2822846caa30d06 0x3c0484dca070d06 0x42765b58a8c9e03 0x1aec1a583cb0f91)))) (q (q (q (w 0x3fc33e80fd0e7e 0x2c34616855708ba 0x30b62fa877915c2 0x1e0c84fc3671275) (w 0x2f343a587670ade 0x15bc00e87670ade 0x429e09088caa143 0x255c855c367172d)) (q (w 0x417a85ac3311546 0x369c78584db0b1e 0xac43ef89c71286 0x136c2c78d86a193) (w 0x270c4a18da71e16 0x1f7c15890c90d06 0x42d432e908d1b46 0x28aa4a1c75d05fe))) (q (q (w 0x1d9c2b78aa3204e 0x85410c86789b4f 0x42844a18da6a16b 0x15bc3b3801d20ce) (w 0x26147688e049b4f 0x15bc28a8137143a 0x24ca09bd0a10ece 0x2524640893d1c32)) (q (w 0x15bc00e8515026e 0x1d748174137a142 0x42844d981369903 0x1dc485a87910fbe) (w 0x42844a18da70d8e 0x15bc3b3801d20ce 0x131e263894a826f 0x4dc84e8f990cd9))))) (q (q (q (q (w 0x743a587671286 0x4de85090670ade 0x250e49890af179d 0x1f2435d80fd19f6) (w 0x30f43c1890f06ce 0x14542fa8b3f0aae 0x15bc00e874b0ece 0xd0c1e590bb01fe)) (q (w 0x419c17f8779047a 0x2a2c85589489367 0x7409b87671366 0x250a09bd0a10ade) (w 0x43ac1b390ed0b5a 0x3a0c0288bdd21ce 0x323c64081492146 0x4dc0638bcf210a))) (q (q (w 0x1de411e80ff0686 0x1d9c28a82ff2176 0x74850875d20ce 0x423c7a341378ade) (w 0x3e8c50e49438e96 0x743a587671286 0x3d1a09bc1370ade 0x26ce3a5894386ce)) (q (w 0x131a59fc68312e1 0x42742b7801d1366 0x170c32c4137826e 0x2fac15782031fc6) (w 0x402c5f988a92146 0x1fac49b85090226 0x8f417f8fb50ef2 0x428409b8413212e)))) (q (q (q (w 0x4de2b7801d20ce 0x1d746138de704f9 0x270c34189c6855f 0x4dc77384c697d7) (w 0x15bc00e874b0ece 0x27643638d38826f 0x3ff269cc2150432 0x4dc2b7801d211e)) (q (w 0x3466cc80d0826f 0x7409b8ff1178d 0x1ca43db401d8ade 0x1a2c4bb41378e6e) (w 0xc141bb4d9992e2 0x8f45e98fb50e7e 0x369e34589c286ef 0xd7c84f4de793a2))) (q (q (w 0x28343428a089c33 0x3e663058eb29da3 0x4fa57dcafb027d 0x176483b455b8ab6) (w 0x14945d84ff18b8e 0xfdc8914bb181d2 0x17d42fb80b49ffb 0xd2409f40b58bd6)) (q (w 0xee40f189308693 0xfd416f84311226 0x362216fc1c5126e 0x75c49889130772) (w 0x71416f8933039a 0x3c7c58e42df926e 0x419e3658708a05f 0x419a01ac0350a89))))))) (q (q (q (q (q (q (w 0x2df42ef8d050852 0x1fbc2e787790a12 0x1e4450b8b08a12f 0x36843c14a178eb6) (w 0x40065709000a13f 0x17dc085813f104a 0xd1a850c5730ece 0x24c285ac217042a)) (q (w 0x17647f1503fa07e 0x65a864cffd0b8e 0x2a2865c07f01de 0x6be0ab81af1dc6) (w 0x70e30b80970385 0x43462e185d314e5 0x427a86ac0f50a8d 0x35e486dc7670aee))) (q (q (w 0xa5411750e1a28a 0x9f2872c25f1e32 0x1aec4eb50e78556 0x22f407e8ae1161a) (w 0x17d4656863f08ba 0x2df40d68b24995b 0x26bc7a5907ea1d7 0x41fe39f8741060e)) (q (w 0x43be1738deb0e15 0x19e44d78d5519f9 0x1de43db81370e76 0x3e444fd4cfd847a) (w 0x2f348558a069aab 0x355287ac5770ece 0x355687a85770ece 0x1aec07e8af31939)))) (q (q (q (w 0x1c6c56b87c30796 0x2b843bc85f5185a 0x175c4b54c2d961a 0x11144d74c9d8b9e) (w 0x89479e50f78892 0x48408d90f72146 0x1fc0f981aea1fb 0xe0c1c9884c835f)) (q (w 0x43e08787568707 0x284441286032001 0x173c085902f027e 0x2ce45008b831306) (w 0x3a5c2bb8767003a 0x21363f78daf038a 0x3ed478c804d2161 0x107c2148bdb17a2))) (q (q (w 0x40bc67e83a71a0a 0x28045c185cf212e 0x1fbc6d7884d06c6 0x3852426c23d003a) (w 0x3a5e3bc810f1e3e 0x31dc73390c717f5 0xb9c07f90dca003 0x8f463b90012163)) (q (w 0x28145088c2d104a 0x213474b90db06c6 0x1de411e8d55021e 0x15dc3b390e10a9e) (w 0x3f4439c8f0e821f 0x186441e484d8d5e 0x20f63c887710fc2 0x15dc0878f9113f1))))) (q (q (q (q (w 0x132c5e3410f8ece 0x744a285cf038a 0x35560878bc68997 0xf741a590eb1265) (w 0x41fc2f587db0796 0x1fac2ef837f164a 0x8f43bc89371aaa 0x173c3a6875b127a)) (q (w 0x3864265801d128a 0x132e870810f1276 0x132c4ab8331178d 0x43c49f893d21c2) (w 0x177e1ee87da8997 0x38642658f471291 0x43c49d874d127e 0x41fc20f83428997))) (q (q (w 0x1fbc2e78cfd1b5e 0x15cc4a48cfda12e 0x1d6c11e8779126e 0x153c74b801d128a) (w 0x1a0439f8fb49aab 0x2b5c22e86bb0796 0x2c342ab855513ae 0x33f2787c77915c2)) (q (w 0x33f63ad823d0ef2 0x138c1a18bf3216d 0xb7c6f98cad060e 0x25245e387ed05ce) (w 0x744a2893719fa 0x3a5c4ab823d0ef2 0x37ca16fcd550a9e 0xd1c1f6830716ea)))) (q (q (q (w 0x132c16f80ff0682 0x24f411e8779126e 0x2d8a087d0e1021e 0x4443b784cb95c6) (w 0x427a5b1c3590aee 0x35561ac85770ede 0xfac4eb4e97821e 0x427a1f5cd0d13a6)) (q (w 0x29ca686c57706b2 0x2c341f5500189f6 0xfae2fa811115c2 0x41fe43289110f8d) (w 0x24441bf8dc90f8d 0x244a583c865160e 0x1f6c0e281e11a06 0x15447cd8931071e))) (q (q (w 0xbdc3e785971266 0x25242e7874d06a2 0xf5c00e89450ae6 0x3d2c6a589068aa3) (w 0x1ce43c28bb11f36 0x86c3db89311826 0x53c5a1837f071e 0x217c4328bb71222)) (q (w 0x25242e7875b0aa2 0x154600e89450ae6 0x24dc41e8cc516d1 0x744a285cf0eb6) (w 0x15443f58bc68f0b 0x15cc4a4878512ae 0x24fc5d691450e9a 0x154674b893b021e)))))) (q (q (q (q (q (w 0x41e43c2cd091fc5 0x18bc4998c411dfe 0xf9458347cf8fde 0x255c3e78a4f0c06) (w 0x1dbc3f785cf205e 0x744a2875b126e 0x24ec3a6810f06a2 0x2fe22a8c5511d2e)) (q (w 0x1dbc08c83370096 0x25242b98bac8f9f 0x43c74b893b0aa2 0xdfc1c7903e821f) (w 0x1cf42a345518eb6 0x293e3b5904a8fb7 0x43e2583c76b0f05 0x1d345834cc5891e))) (q (q (w 0x293e1b18a4e960f 0x340e3b5823d1859 0x3e426e4c11b21ed 0x6c47454e978aee) (w 0x15dc3b5909e8363 0x3a2e52789fb1c32 0x13c27cdcb97140d 0x155c4eb84cd0a36)) (q (w 0x15dc3b58bf91146 0xb1c502451b8bea 0x104c4d280b50c06 0x28043df8cfc816b) (w 0x3e6a163c01d134a 0x33f2451c5770ed6 0x1e413249d7934a 0x2814635891f05ca)))) (q (q (q (w 0x4c478788bd13ae 0x28043b587bf1146 0x2d411e8577003a 0xb1c50248a38cd6) (w 0x427a163c8a303be 0x43c16389d79af2 0x3a2c2bb89f90ed6 0x260a163ca4f141a)) (q (w 0x228c0d88a0503a6 0x2694063823d214a 0x7450085dd0772 0x2834163896113ae) (w 0x15dc4fc876b021e 0x437a0d8ce8b149e 0x4394681870b117a 0x36bc84b81c5140a))) (q (q (w 0x19ac11e82e7016a 0x745c189a51402 0x3a2c0d889d70fda 0x1dac52789f90aee) (w 0x1e4c2918c8a816b 0x343405a41b18bba 0x1dac5fa40b58ed6 0x228e4128142858f)) (q (w 0xd8c4ebc7671671 0x217617b885c949f 0xaea5fac6971775 0x8e416780950816) (w 0xb3e0f7906f0daa 0x32a25fcc73f1f39 0x15dc5274c6b8222 0x20f62e7883c9917))))) (q (q (q (q (w 0x2d45088ab118ed 0x43d44fd4ab19916 0x2ac46aa89f89953 0x40bc6544ab19916) (w 0x2e0c4d28a010b9e 0x322c05a8a11003a 0x33f66458c769953 0x38644fc901b082d)) (q (w 0x1edc4fd8f0b06fe 0x2694500902f142e 0x15dc3c8801d1706 0x32a450285f703a6) (w 0x1b1c3ef8ab11306 0x284467e831f0796 0x221a5c1c0b51916 0x2b840d087bd008a))) (q (q (w 0x147406984c11072 0x258431488c7117a 0x17742e38c6d1c0a 0x3e7c1e58b830b36) (w 0x17dc67e87df063e 0x42c6548a0503a6 0x153c3b38ab11306 0x74500810f0cd6)) (q (w 0x2d46458a110f22 0xcc01780a8816b 0x18a63978e8e8067 0x221e05a8b071275) (w 0x25043fe882101c5 0x24ec3b58bcc81c7 0x20865bb893c8ffb 0x1ff605a87fd12ad)))) (q (q (q (w 0x2c1c6bc917305bd 0x1ff449f893b12ae 0x147480c47fd816a 0x1dac3fe88209563) (w 0x2d449d89570e9a 0x24fc85882de8ffb 0x221c6bc8e19047a 0x1ff441080b5126e)) (q (w 0x24ec3a689570ed6 0x18045e342df816a 0x1cf429184531fc6 0x25244188f110e66) (w 0x43c06382df0ae6 0xb7e05a801d128a 0xb3a3fecbcd127d 0x432481742cf8bba))) (q (q (w 0x1dc43ad89370fc6 0x744a2893b0ffa 0x208405a876705be 0x2d449d87670e9a) (w 0x1f842158a468ffb 0x15cc4a44821926e 0x251416f87fd1042 0x7408780c7016a)) (q (w 0xb7e04880a8821f 0x12be25784d50029 0x23aa3fec84f15a5 0x1ac48714821a16e) (w 0x221e3db87b90f2a 0x2d4a523c5231b45 0x42da569c77507ee 0x2c1e217870b0d62)))))))) (q (q (q (q (q (q (q (w 0xca25a9c7751ff9 0x148c2a14b778456 0x41c25c1c75b0b8e 0x53c7dc83370732) (w 0x209c4128bb715c6 0x1d9c08882f7027e 0x4502636c0d506c6 0x1ef44c94ca99e3e)) (q (w 0x2b8c57083370cde 0x77c09f88250d06 0xd4417b876701aa 0x53a337c32d18d6) (w 0x214e1a8813f10a6 0x19be585866f167d 0xe1c3e783e106d9 0x2b847f489d30732))) (q (q (w 0x354412885315c6 0x25cc2fb81cd1bfa 0xd4417b8aa5132a 0x2c2c337832d18d6) (w 0x2a6a1c3c4c71816 0x19be55283e18d06 0x2cfa3e7c1df18da 0x1efc3e789731616)) (q (w 0x2c723e7c1991616 0x34147f18c6d8b8e 0x24dc3ad86cf0d9a 0x33f475687d899fb) (w 0x3b641c383fd0f9e 0x1f3e3418992870f 0x187c58e8b870fb1 0x3b643ad90771fe2)))) (q (q (q (w 0x361a5c3c3fd1a32 0x3b643ad8b1d0b8e 0xe1e1c3819e99fb 0x1a0c15081611a09) (w 0x586186854f0f7e 0x8544d48cd30b69 0x17a2150c271042e 0xa840b085b58d12)) (q (w 0x2cd463641618a9e 0x271c3ba83f720ea 0x1d6c2a781611442 0x447a0b0c3870c5e) (w 0x341459a907b0eea 0x2b4c82c42a187fa 0x1d6c1508b1d0b8e 0xa861fe8d191db2))) (q (q (w 0x8644d48a470941 0xff468c82a1042e 0xe1c76c875b02c2 0x1c4418a4161833e) (w 0x2edc57085571602 0xa8609f8827104a 0x1d6c2ee81f1110d 0x42c06a82a0870f)) (q (w 0x1d041a142a186c6 0x404443145e98e66 0x221e08b8fb9069e 0x291e3df8d391951) (w 0x426a569d00b0409 0x2c063ad8a470766 0x386c35889b916ed 0x2dde10b800d134a))))) (q (q (q (q (w 0x31b63ad8a472135 0x41d463689b9134d 0x1ac458e85c71102 0x153c3178b011c36) (w 0x1a3479b49a78eb6 0x26944e18b771372 0x2c043ad89a70026 0x2c0609f85be934f)) (q (w 0x5c458083590b7d 0x20e445e819d0c72 0x15544578ae1105a 0x3cfc384845d09c6) (w 0xaac51b868d13be 0x66c51c831f0796 0x1e6c1d58c270d9e 0x17dc51f82b1135a))) (q (q (w 0x27ec62a8965039a 0x43c20b8c987022e 0x3f2407e87090e7e 0x135c269868d13be) (w 0x1b340cd8a391f3e 0x2c9c2e38a371bf6 0x3b643c8875b02e2 0x41ea0b8c9fb147e)) (q (w 0x26947f3827d0c3e 0x34641d983b7074e 0x1a345c3419d87fa 0x171c7f384a11372) (w 0x34640ce8b1d19fa 0x6761fe875b1db2 0x3acc89183b31269 0x283459485c70bb2)))) (q (q (q (w 0xc8a0cec3fd033a 0xfbc39d86398446 0xecc1738b8f2276 0x283647c822a915f) (w 0x27046fd84031a31 0x2b8c57089f08807 0x1b603680929383 0x104613782730821)) (q (w 0xbfc6e28db31419 0x27c61d988af1c5e 0x28361db88811669 0x86425085230e85) (w 0xe3c4b14b01842e 0xf944434b359426 0x1d6c2ee8fc2910f 0x274e4e9911c96ef))) (q (q (w 0x2e1e007801901e9 0xa82636c7390a85 0x43ca150c603038e 0x33f61d38d051b5a) (w 0x41ea686c60b1f3d 0x19841574d558c4e 0x1d6c3ba8b2f1602 0x3b643c885cf1b56)) (q (w 0x20c43a08b608cc3 0x291c84e4b2f8b9e 0x169668285a496c3 0x2c7450687330a8d) (w 0x1d9c1504b1d8eb6 0x8e484e42a18aee 0x26441f7809d0576 0x1abc10e86d10542)))))) (q (q (q (q (q (w 0x1edc3d9896f06fe 0x151c39c852316ee 0x9bc1738b1d152e 0x28143ad89bf0b4a) (w 0x3374494409d9292 0xa8642981c503b6 0x1abc3c98f770439 0xa841bf87b90f6e)) (q (w 0xb9c08888871322 0xa862bb89bf0b4a 0xb9c150814b1439 0x2a5c4df85a504de) (w 0x4272150ca0516c2 0x1cbc47882372126 0x2ddc07780e9026e 0x31c150896f0772))) (q (q (w 0x26fc2d28949013a 0x1b4478409d8eb6 0x3ac079821d09fa 0x34443c982050d5e) (w 0x22bc5cd8b7b0f72 0x9bc04e8c550766 0xb9c4df875b0b4a 0x27621d909c80db)) (q (w 0xa8617384f5160d 0x87227ec4f50909 0x4232368c5c70bb2 0xfec7d748878166) (w 0x4405d8908960f 0x1e4c29187430616 0x3540a740bb8eb6 0x2ee3be80ba8617)))) (q (q (q (w 0x1df613782e70295 0x12846dc852321a9 0xb9c2e7875b174e 0xc8a58ec00d002e) (w 0x2d8610982170766 0x2dee1b1836713f5 0x10ac3058187170d 0x173c3ad8ed916d2)) (q (w 0x34dc36788868857 0x173c6d582af05a2 0x2eac1d68202910f 0x276469b82d105d2) (w 0x2c94297891d09b6 0x14be2e7875b16fa 0x18b2583c6d7160d 0x193a5c3c64f03f2))) (q (q (w 0x1b6c3ec4bab89e6 0x344605b80f48fb3 0xecc31c86b71e55 0x1d6c2e78a2f0e76) (w 0x386e27f864e9bfb 0x111a45ac4f91169 0x185c32b4e8b8942 0x18548854e8f89f2)) (q (w 0x2b8422e8de49d5b 0x8c441280fd15c6 0x4443b78ae50286 0xabe6d582ae95cb) (w 0x361a0cec19d134d 0x1d9c5cb49a78c3e 0x275a6f2c67b1b57 0xee41c34f0fa29e))))) (q (q (q (q (w 0x3c7e3a6916a870f 0x1a343b381a7172d 0x16c62d886409e57 0x1a7215fc2bf0831) (w 0x42a483e40d381a6 0x1b8459489ad02e2 0x67220cced9061a 0x41ec201419d8dc2)) (q (w 0x10640b885c72152 0x26b476c87910dc2 0xe820b8c30d033a 0x44b40b040d381a6) (w 0x28dc4e18aa3033a 0x2bfc4e682c682c3 0x228a0cec3e5022e 0x3be461f83eb04a6))) (q (q (w 0x4443c187130e22 0x17d44f587671296 0x264c850894a84a7 0x287c40d89f1018e) (w 0x270c3ad879b04a6 0x100e0e28e1284a7 0x281c2018d1704a5 0x27ac51b81611e1e)) (q (w 0x3ad20b0d14d1e56 0x94e3c88d191aaa 0x117a0ecc1d91819 0x19c415184cd0d7e) (w 0x1f2464a833306b6 0x2e641eb811915ae 0x3b3208cc5f50ece 0xcce2788b850726)))) (q (q (q (w 0x582201c767209d 0x19ec59c44199bca 0x252a338c76702c2 0x269c83e46bf83d6) (w 0x3dd240dc9c304a6 0x287c40d89931382 0xabc1bf86cf1e16 0x206e15889c3164e)) (q (w 0x287c4e088bd03b1 0x1b341298f0b1326 0x206c2cd85c71b0e 0x281c62a82b112e2) (w 0x270c33d8ed90ce2 0x275a0ecc1610832 0x2c3408c42b18cf6 0x308208ccae315c2))) (q (q (w 0x3d1c389870f04a2 0x9462fa83d705da 0x1cf40908dd901f9 0x91c37286cb0486) (w 0x252c7ff89931df2 0x287c17f89c3055e 0x19ec4f586bf04a2 0x117a158c2b1140e)) (q (w 0xa94362804911c6 0x2cb46c78c5f1656 0x3d1c38787110d12 0x361c45e84c1161a) (w 0x166c2e385d90c76 0x76455185f50562 0x1d9c20c89eb0d7e 0x7660b0867b0dc2))))))) (q (q (q (q (q (q (w 0x2a2a158c3db057d 0x58433d81d9172e 0x114c10e41618ece 0x5842b9914c83b3) (w 0x24c40f1891282c3 0x5860b09150857f 0x106621e843f0aa5 0xbba21ec0970381)) (q (w 0x9147da44c18516 0x1d6c63687b68ce3 0x238e75289a49147 0x106c20b82c90799) (w 0xf3627485b08593 0x15cc3b38b9713d5 0x146c06984f089d3 0x129c31f8403091a))) (q (q (w 0x17d42b981df1046 0x1fb45cb8a3681a7 0x18bc0b085730ece 0x5dc0ba83108807) (w 0x5de201915082eb 0x36da033c0671b85 0x100e2ee80f1077e 0x34a28dc5731b55)) (q (w 0x21d45708b0d1052 0xf441ed833310e2 0x2cc427882cb05da 0x7ac2fa85731046) (w 0x1b1434e88e681a7 0x1c3c38887c30aae 0x2c3415880671e8e 0x22f443d882d15c2)))) (q (q (q (w 0x15cc3b380d3118e 0x19e34481eb0bea 0x130c48688ab06b5 0x15cc3b38b311c86) (w 0x13343e140d38bea 0x22f45708b0d0aa6 0x3d1c387871101a6 0x19c2fa85730ece)) (q (w 0x8a444d406783d6 0xd2c372827d048a 0x6940d1815502a6 0x1de417f8d8d032a) (w 0xefc2018a1f0642 0x3be4087825101e2 0x264c03389710bba 0x15cc4a581eb1ffe))) (q (q (w 0x270c54d817709d2 0x1f7c55186e114a2 0x19e28d862f02c2 0x31d41c982c50835) (w 0x2c347a386890e1e 0x129c46388bd10f6 0x17d42b9876703ca 0x22a424040d38912)) (q (w 0x9fc07f877905fe 0x31d42ab8a1f1326 0x1c441df82511a96 0x281c77c86890e1e) (w 0x2b845868b391e8e 0x25c435f84a7117a 0x17d4033848901a6 0x1d9c37087df1546))))) (q (q (q (q (w 0x13a431781610ae6 0x454428d89c302ee 0x1f0c15286c480cf 0x3fb2069c71b15ae) (w 0x357a0aac5ed0b42 0x19ec31781610fda 0xda417e8067034e 0x1692033c067034e)) (q (w 0x138c2cd87090d96 0x5863f6863f0c76 0xb241c183d32209 0x13dc50a417790ce) (w 0x5de1e6817684a3 0x155426185a10199 0x33631f863b094e 0x3347bd84eb0b61))) (q (q (w 0x200c400881900d6 0x5da035c01f0192 0xcb4060857302aa 0x3363f688ae8193) (w 0xafc66e8d050949 0x24dc0e287ed070e 0x117c442884282ab 0x426461342338466)) (q (w 0xac63ba82ff077a 0xb16038807711b1 0x104035851d000d 0x4fc2ab8555003e) (w 0x289a003c4190286 0x2e3a00fca131372 0x1061d991810fda 0x2532035c11b214d)))) (q (q (q (w 0x3e42164d17b021e 0xb2e84d87670ae6 0x19b2164c2c9016a 0x19ac2b9908d0232) (w 0x1f7c0b841198d0a 0x19c2b987bf003e 0x6744c9401f8dc2 0x270c55180cd0bea)) (q (w 0x1d9c3ad8359146e 0x19b40b8c0670ae6 0x45ec341866b003e 0x17dc1ea901e85fb) (w 0x94c52e8993057a 0x25c440d85c71b0e 0x31541b385731386 0x1a0c50f87df1db2))) (q (q (w 0x1a129c2fd22f6 0x209445e85f5145a 0x1d9c54d81191546 0x4441b386830ae6) (w 0x19c126801d0f36 0x94c8bd82fd061a 0x466335866d0592 0x2b845868ddb1279)) (q (w 0x17d44998161117a 0x24fc2df80cd05ce 0x1d6c3cd894d126e 0xb2418680670ae6) (w 0x6744ca42538232 0x271c55680cd0bea 0x2e5c0b843339472 0x5c61ac85730ece)))))) (q (q (q (w 0x22f45708b0d058d 0x17d463581610796 0xecc06682e7171e 0x284c7198a2b1442) (w 0x7c12981711352 0x19c2b9875b0f36 0x58608c86e10592 0x15cc3b38b971531)) (q (w 0x166c5c0417186aa 0x105c7f68b9706fe 0x1d9c00e8871117a 0x2e5c4a542538ae6) (w 0x5841aa85730ece 0x3fa412942c7927a 0xc7c7cf83cb0bd6 0xd9c2b987910fbe))) (q (w 0x209434a800684a7 0xfac6fc8afd15fe 0x1e08885f507ae 0xd6e2b987672155) (w 0x5c412980071546 0x15cc3b3801d0f36 0xd9c1868067049a 0x2e3)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,4685909879624235917343),(3,1416120923770500675079858490388743279977476843249768595481),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,16979255381),(15,5172640919436694125037100573843520),(20,792726454290980997),(24,140202431144134),(25,7674732831760427630725),(26,990909029164556421),(31,77380587633871626173907101),(32,76473450290564168848580770),(33,152464114477142015958780054190553332850734),(42,5172583969358076896419974768468118),(45,122060220457095),(46,7932847631706153353351),(48,132504104542371),(49,6678158251129471049753),(50,12885827648),(51,1139527814988177495),(53,9371770235597569949822),(54,42540427911501838704517561585754701911),(70,389300641935232441916208542080267184160785),(71,8265145769249046364316),(73,4422080338314117699579800034803847),(78,9445818456408682004576),(82,673467491848248150193405566990),(89,9445818460258180661423),(90,1139537711398051865),(93,2832539044188602389226032042440185109575794850),(96,1491011),(97,96718751334932021088870425),(100,3925366735148544090210107953240069202925322269),(102,626471413245598849251845357727),(104,1966310),(105,7748786679091443709134187568717902),(110,92917926658064),(112,8265145769249180598430),(113,25388475337673277540712452),(114,9408947495606859612326),(124,116560313417877),(125,130857387614374),(126,130857387475110),(130,756669614490558504),(134,14647012062339038109700),(135,139103724535895),(137,132506654990502),(138,9371954918371362455710),(140,626470505518166887670542426144),(150,117659959279767),(151,77379554359460933129224351),(155,1153060608063275196),(160,131953609867317),(163,9445872500153832145056),(164,626470504411357775936588251272),(165,6752319075679391285417),(166,1144019871287582878),(167,1387141674270367764),(168,5152341173534926836467689682354326),(170,5132046381205229269438366103117848),(172,8080475631340185878675),(173,9039904516195933970589),(176,626470505518166884371336265760),(184,344405802637964156318820898241167390670873),(185,708130115659372115451963482134),(186,93090719456954875036049437),(187,263426902379207665147974738050847282102259405209993245),(188,5172633493307947841262007134445718),(189,1139534415213011077),(191,837758051981418645),(201,7564052382712339865754),(205,12885745728),(206,314472436758549471842150047775),(207,15436611648),(211,11274756136),(215,557121078272726585324201902213),(216,9335052420825128099997),(217,1013430876330262687),(219,122607224676495),(225,68009715161141307633746065),(228,139100368904339),(236,8265123246852460290144),(253,7121298999746992775313),(260,69824894476341),(261,224307217989731),(262,216060880781411),(263,14832672917),(264,69824894402613),(270,1008926177124515936),(271,93091014645394101443641389),(272,10773348923201055662084),(277,94569275629700),(278,98967322140804),(279,98967590576260),(281,30830486412029407640477702),(288,855784546259615879),(291,1085494518957400239),(292,1035923583082487942),(293,1035927981531652230),(295,1153060609002946765),(296,127007485730952),(304,8302034746649542385821),(310,1806001728584532012),(314,9408663730893022838934),(316,7342691439533838475398),(318,102266259734690),(323,269902967459890680502558244892),(327,633902378470266619079974944941),(336,5192923329040124484075613274316962),(342,4868293345967529398097962876371080),(343,77380587593326032837787810),(344,77078355904214853955690658),(351,702640713216827416),(354,1080956829100482672),(355,626470505518166884371336003608),(356,139100301303895),(357,1035926876851986457),(359,42374274387266597006895442183134019729),(363,72845455265533976401526924),(365,6383334645262242160775),(367,62870046294216368882516103),(374,314465182982167258647262265376),(377,8855301951524280041616),(382,5132046381204823495081153696292928),(389,11363464595622852796441),(391,73751411787505796151033880),(392,11363464596172608667668),(397,1153060608666992819),(398,5131922579947303091869184766943368),(399,1148557009375518910),(400,103366241058964),(405,77380587377131809374748832),(408,9408979020804250853545),(409,1557204808886423898115040233485381425489247028201994518583),(412,6715317457704702353462),(416,104465886920854),(420,106690950460167170545598484),(427,531488533610160169),(429,454916894517370905),(438,262474118076930293647676858374),(439,130870721258093759498174490),(442,1130537659439423656),(443,9408879909722651959458),(444,9408924951217087725728),(445,9445746397715132317841),(450,96718677547955176494858271),(454,419276395221449458094800193338749927718916),(464,693275741697817789794676277265),(466,9408852893622244491421),(468,851279847053607069),(470,1139514621251829917),(474,1085469776657326242),(480,633902378470208070085325897885),(481,7084410015749225414812),(482,9298023808193998979227),(484,1135011022027219100),(487,7859128208855432986724),(496,876647),(501,8377207132993263568256593849409561),(503,869299742987010207),(508,68727396302904),(518,5192928284428498061084938158391454),(520,1144019320927789214),(526,69827377692728),(533,348491518001453015613058137971080983494817),(537,16107700288),(540,77380144857966262831538351),(541,1153054011261837488),(542,67103020796430335752749201),(545,887298196832829572),(546,896305396087570564),(547,950348591616016516),(548,124804368744580),(551,8892407130847169839230),(552,1319609671501783044),(557,116561924366468),(567,999917328669073543),(569,1035945575865442438),(582,15053020595190753755202),(584,923326993851793540),(586,1107989974220185766),(587,932334193106534532),(589,9445746396615688069265),(590,986377388634980484),(591,9445881521099197178046),(592,119860593524899),(596,631423777865780788651822932125),(597,6752310062980900307046),(599,1076480171736342663),(603,138554371514540),(604,9334921796642577686697),(608,8855301950424768430248),(611,1884184),(613,124825944703162713570205718),(622,1139543210634780829),(627,77380661294713593589498018),(632,277330608654923736974124138512),(638,132505044304008),(643,72845344589573134576918664),(651,56494340006368608151984496294695583748),(652,8892339564754305794204),(655,14757800630218742456338),(663,5192923329040788656944705330028670),(668,2352999702199755993894608833871892),(674,120960574849172),(678,1130537661654278292),(680,633901773896536665357279469592),(682,12617996333166656798742),(685,1906764406486890619787100750528532),(686,114362498080903),(689,122060220711062),(692,123709488226454),(705,9408924972110828724393),(706,14757823148216879308818),(709,74357940935342691024781490),(714,1098999269652856979),(715,11437553318590417379350),(718,106389051204313617334009887),(721,119688268305299409180672066),(722,633901773675301922483341738146),(730,1376359),(731,1040448073497747591),(751,21103847425351937720198863931708792852),(753,74356280534697629862477956),(754,1135030266232471708),(756,116011228913830),(768,1108018014988288207),(788,138004683088070),(795,2576175539736601658792478325252116),(796,9002857884217955950761),(798,2576175533993503016825790451154975),(801,1040432131183337631),(804,76473782561664169179316385),(810,77379554490089513994674333),(813,64876890841141),(814,1884387),(816,633902378470253125874822340789),(820,968374537145360519),(822,15436529718),(823,1884267),(824,1040435979809603719),(826,1139534415481462938),(829,11274821689),(831,14093884498193632993367),(843,77078356138405333248000157),(845,1013431976714305681),(847,14020088509751603191861),(848,1148555905367113890),(850,92365487022120),(851,14020088513050473570349),(854,13429734148748914294828),(859,131957301805228),(860,138554371571884),(862,38387564236863727164506116),(864,115457101795695841719599151),(866,13503521126143398363182),(872,9335061429123894853728),(876,1144046262788341966),(877,1080995317645164718),(878,1144046262788145329),(879,1144045712428351662),(882,8523220018653901873302),(913,1108007568553951367),(939,1108003168359571614),(958,8892199938873481355433),(962,77380587521267340965838872),(965,106390084249006641569308697),(966,77378373754336014173970577),(967,711622069653315608),(978,309521886043736398337828888605),(982,9445818463005819134127),(988,1153060608667254972),(990,12618009843414641926169),(992,631425892895669319290288210022),(996,1720444884026638398),(997,1589840494832894014),(998,58337386136381010359820311),(999,10604044318),(1004,633902377990588238712735776942),(1005,1099003118413848724),(1021,631425591586592153365460287678),(1022,277332120402588641210264829996),(1023,93696436745360301518741529),(1025,1787965337157812228),(1026,93394131665628081068408852),(1027,74356059200793093166407842),(1028,122060220588179),(1029,1842008532686258180),(1030,628947897897755379059177734292),(1031,15384998937023700566036),(1032,309512818362206001126114238484),(1033,1153027620096827559),(1034,3547445),(1035,314465182133594509959883964448),(1038,3481873),(1039,1769972931565568044),(1040,8523265057398753345686),(1045,3514649),(1046,3547417),(1047,4649138005708648972312),(1048,1139534415078768788),(1049,3547421),(1050,1153060606586691772),(1051,3514655),(1052,3547423),(1053,3252517),(1054,631425893596686128687390933151),(1055,3186983),(1056,76472859994753809337565343),(1058,2150173130585465956269840052797468),(1059,14499618272979467206722),(1060,1783483730447679532),(1061,14362001449),(1062,76473561187224485581463757),(1063,1842030525603495980),(1065,217895582830901704302031716372),(1066,9445868005352512290988),(1067,9408969986663605567636),(1069,77077913330981370322133154),(1070,93696104744499372399779865),(1072,3137847),(1074,3547447),(1076,1153054010859307168),(1078,981902380337037398),(1079,132506252263620),(1084,5192923329947888899567644306800796),(1085,3547457),(1086,32040297760945562395926534),(1087,8855450585157538005104),(1088,1148524020670759074),(1089,14647120165776485146642),(1091,5192923329040788656930410135306366),(1092,3285353),(1093,8264843959344669401113),(1094,14610298737421724516418),(1095,126035018231867610875183154),(1096,130568490055422470280331314),(1097,80273342496875),(1098,127008492937426),(1100,756685010740740136),(1101,80273342496868),(1103,9335151509363181977757),(1104,4503148070659668846165739286274198),(1105,9445872497405590012092),(1107,2287643992258964013076),(1108,626473529050466815860840693922),(1109,3449175),(1110,12655038458795557503070),(1112,633902378470275652120437309614),(1113,1148556459619655887),(1114,9445818456959310487711),(1116,12950091770787864870978),(1117,954843394345042004),(1120,5172633490890096238072543470485671),(1121,3514721),(1122,864771401797632064),(1124,1134987379439861884),(1125,1143994578694602878),(1126,2576175539735826751410799204818976),(1127,3449189),(1128,9408978994412616229012),(1129,127005673988231),(1133,628931877380093160382171701288),(1134,2271899778577775274351287710793772),(1137,134153036390452),(1138,963850593599782998),(1140,819735405523927094),(1141,1040435979809554582),(1142,1035908187637710950),(1143,80273342496792),(1144,1008886589873487968),(1145,810728206269186100),(1146,77380144655277888233537695),(1147,657604719426961424),(1148,1153060604975915181),(1150,314474553264218049226603929629),(1151,9445602257235269116061),(1155,711649014467035166),(1156,9335065928322052685958),(1162,5756032705080064180249),(1164,9408979020254092632274),(1165,1134992872366907445),(1166,1153045214430617759),(1169,9002826357370625622153),(1178,9445872512250808860853),(1185,522470888927928345),(1192,1139540463197888669),(1197,309521886338924824917369618461),(1203,127008022642835),(1204,1040455772025577638),(1214,9408924972109419520162),(1220,93697322468302865973043250),(1221,968374537145335958),(1231,7859128224801036189853),(1233,633902378470248625024578281678),(1237,77380587633871627583455441),(1239,1040455772025577641),(1240,21103847425351937794003856275733348372),(1241,436896998315532313),(1242,9445872497403912167592),(1244,9408979020801700700329),(1246,9445881510650816422063),(1250,106692315721923597861298232),(1252,64877696032793),(1255,9445872508950931800237),(1257,15620214017936376680060815445055422484),(1259,48384350552117),(1265,4686035992508094652447),(1278,4612122914324849532953),(1279,1148541615004549255),(1286,77078356160951919358484642),(1291,9445881522747256512685),(1298,93091900318794869966807076),(1302,849265253923603832262216835094),(1303,77380587633871627583455436),(1310,959367336615452819),(1315,77380661434358721370972353),(1317,314471832406347149468475039769),(1318,1085463728806232199),(1319,48384350527513),(1321,77078356160951919358419106),(1323,9408663734191759048854),(1324,314471831225602389870454898708),(1325,1736821),(1326,1153061708514320560),(1327,100067638255673),(1328,563003283493806105),(1329,9445881516151260635312),(1331,959367338091946117),(1337,981901280825409620),(1345,9408979023552627589310),(1352,9335178533710127866013),(1358,9408924968811890991249),(1363,77077913403056559163367583),(1368,103367511432038939214929939),(1370,54709649397322185169092636),(1372,76472380379407893694480530),(1376,2393485283571957786742675004956694),(1377,64877092315192),(1378,123159665344601),(1379,99517413433477),(1380,1107989974220185750),(1381,846776247090651269),(1382,14093884498194169839678),(1383,14093884498192558907423),(1384,103367511432038939215175702),(1385,72846045534326036951711900),(1386,869298644079460514),(1388,9408852908468268966048),(1389,77078356138419626764943519),(1390,11363577188362450542617),(1391,1148536116574019782),(1392,3383639),(1393,3383607),(1394,39549218329123434093208235383017644040),(1395,1108003719927685270),(1396,14093884498192760234015),(1397,3416445),(1398,2535588435190149223542019976560672),(1399,2535603292888878138225496202870816),(1400,7564052382712138514580),(1401,130857387319462),(1402,108313439338637),(1403,1153061708313116883),(1404,1148538315932745878),(1405,19608019702233996458672799008914849812),(1408,75566940622994009411387555),(1409,9002835366219214913669),(1410,93696104730989123407880214),(1411,9445881507353221144751),(1412,9445881522748330311893),(1413,1148557007496159389),(1414,3383679),(1415,3137917),(1416,314474553190408551085338230815),(1417,1098995421160833157),(1418,117112082702469),(1419,138003004956805),(1420,762606125262424593148619759641),(1421,9445872512251077689564),(1422,5132046384832744764697085490831523),(1423,2393611563733162676467502080507924),(1424,2535603292888877994092713793224736),(1425,9408947493956987871391),(1426,1153054010859307228),(1428,1148557007965921461),(1429,2393564522011669832017055712542742),(1430,2576168112700718175857000131002400),(1431,9335065928323327918228),(1433,633902378027486230457500319903),(1434,7084369465202650300469),(1435,2548021),(1436,64877092077621),(1437,1148518522240098454),(1438,3416405),(1439,10469826588),(1440,8302003224201131188381),(1441,1387138925356941332),(1442,968378385771675798),(1443,8338387735761333321752),(1444,1108012517094514854),(1445,9408965512753745240223),(1446,127008023134358),(1447,1720444885033402462),(1448,3449173),(1449,9445881522746383933623),(1450,12986944728738130567197),(1451,3514709),(1452,1098999269653364941),(1453,14093884498194169970750),(1454,9445881522748867313852),(1455,122060220391559),(1456,1139544859096817827),(1457,1860034479021023257),(1458,1013431976714674336),(1459,3137857),(1460,9408979022453115945148),(1461,15033229408),(1462,132506252263560),(1463,9335151496718194344093),(1464,2629943),(1465,135802303979668),(1466,869296994543542434),(1467,9445872513898264404125),(1468,120960574922900),(1469,105565196328985),(1470,1153054010859290784),(1471,11806776492014082392096),(1473,139102919499972),(1474,262470492037476332793191841836),(1475,42540448154296152099453737660669501601),(1476,9335137992516516233392),(1477,1098981675319402643),(1478,1098995419684708499),(1479,9445818439365111021737),(1480,968383332164452484),(1481,631407152995754114171500994708),(1482,9445872513898734330044),(1483,64877964755000),(1485,9445872513898734166197),(1486,12544200349672429617172),(1487,1108020212937572502),(1488,1139531666433941652),(1489,96716463925156082222358557),(1490,53330005368857),(1491,1139543211977056432),(1492,9445872513898734067869),(1493,1153045214564942031),(1494,5906030645),(1495,93696104730988573517668377),(1496,139102516387987),(1497,13758939272),(1498,105015844151461),(1499,3416373),(1500,9445872508950931939516),(1501,9445872508949925167261),(1502,84931318742799567664070676),(1503,9408852908469007302810),(1504,1108003719927292039),(1505,117111746961555),(1506,925720),(1507,1966104),(1508,8523220013705227059332),(1509,1071983718196240553),(1510,64877092151349),(1511,1139511323186667668),(1512,855784546259771542),(1513,1148522920622260386),(1514,14130498728525914570784),(1515,107598678076769737554296856),(1516,1134960438653132824),(1517,869296994006646920),(1518,5839167544),(1519,1153061706366836926),(1520,999917327058518166),(1521,1004416529646256264),(1522,9445872500154973159629),(1523,1148557008301629628),(1524,127005405552775),(1525,1884323),(1526,8892402623948336406704),(1527,9224371956933029240979),(1528,869294245496037512),(1529,9445872508950126370985),(1530,633902378470253114877692625053),(1531,118208439959606),(1532,140203236384947),(1533,1085473624411127944),(1534,1711437685778645084),(1535,3121461),(1536,309521885637763895933809172505),(1537,11400650854583918886972),(1538,2535603292888287675761057945911316),(1539,117111746961556),(1540,14020520895449146540148),(1541,1884201),(1543,314456417236916848212670988320),(1544,2576175539735826751411898984890400),(1545,127004935749767),(1546,1108003719121903763),(1547,93091568128783305247465492),(1548,86867928686625),(1549,2271904730338006202848682145497134),(1550,3137879),(1551,9445881522749001547998),(1553,1098995421161300116),(1554,37782178872750892799901725),(1555,1139514621721690274),(1556,2535603292888472296343975930331168),(1557,314474552120375780576875249695),(1558,8377207149920770869201004862832727),(1559,1139531116677685405),(1560,93696104730989123407880230),(1561,995408230879887496),(1562,9002970490153370960005),(1563,2576168112700238546999185020272672),(1564,75566866777478066511241399),(1565,314474552489432276835339001887),(1566,3514711),(1568,869283245211238424),(1569,1139511323186667653),(1570,9408852893623184072861),(1571,981897982156251301),(1572,76473634987712128990462130),(1573,102762273731957281459183645),(1574,14020097521899197399100),(1575,314474552489270129104798400543),(1576,8892344059559316570269),(1577,240188780625134525140777033757),(1579,7932964725840985636894),(1580,2352920464969264934159934936055828),(1581,77380144857956366622785709),(1582,1153054011731607725),(1584,8302030248547540246552),(1585,9445868005352512553164),(1586,19275672138467955724196192034754838548),(1587,8117414155484147056661),(1588,869298643609600157),(1589,819741999438700567),(1591,37782178872753091688767508),(1592,7708157486397560741648699153154068),(1593,37782326460230225082359833),(1595,16107601972),(1596,1098981675453816996),(1597,77078245444448234050519202),(1598,56829689748068423390672078615454867541),(1599,8523395679381877997718),(1600,9334867748498441519252),(1601,2535603292888287801877792377241620),(1602,9445818456959310471328),(1603,37783322674486047780020244),(1604,77378373722804218773110941),(1605,5838905369),(1606,9408830389920510238877),(1607,1098977826827509908),(1608,93090424309049696622772249),(1609,314463369482712331315556114457),(1610,1720444882952634419),(1611,2793753),(1612,9335065932172424028328),(1613,9445881518350417797303),(1614,1139534415614607388),(1615,19275672138467955724088101795205906440),(1616,9408979023553500029150),(1617,9224227824150620070042),(1618,9445881522749001547966),(1619,12618144956902162473030),(1620,633902378470266645471005515938),(1621,129359674799147903906914324),(1622,4685647652923552451662458839629846),(1623,9408852910117402279960),(1624,75566940623001156706558099),(1625,76472859994752709825937568),(1626,623995531359238162279860240532),(1627,8523260544995784310824),(1628,76473819180408546650243222),(1629,9445872508950126370961),(1630,2352920464969264934159934936088608),(1631,38388006895680449608409117),(1632,14020088513050473963612),(1633,1108007568553975958),(1634,1144036915261579422),(1635,8302025743298779676831),(1636,1098996520874180756),(1637,75566940623001156840734867),(1638,14093884498192089227295),(1639,12581242475301330190396),(1640,1153054011731583152),(1641,117658684211351),(1642,77378373754332164943773841),(1643,819740899793092629),(1644,954848893044170884),(1645,17047617662),(1647,102763306749625409193877524),(1648,117658348609669),(1649,633897844481704544924962390160),(1650,9076811512392852299974),(1651,1108009218089869510),(1652,1153060607526084765),(1653,118210789040275),(1654,761188610569453592),(1655,9408965501208202059959),(1656,7822131103828367581207),(1657,77380144655275140729553056),(1658,77380661420849020926410911),(1659,38388006850642804537008153),(1660,1098981675722252456),(1661,1107994922022486151),(1662,5192923329041194462796328870584482),(1663,995397782700515474),(1664,131953609973814),(1665,1022608294668076361041736040535),(1666,1139516821281816738),(1667,1153045214430601376),(1668,1153060607928934560),(1669,9445746393866908729503),(1670,77380661420846272550281435),(1671,77380513828852892863684768),(1672,810733704968315012),(1673,16107503640),(1674,77075699505508196780597405),(1677,75564874335441879278280861),(1678,38388006855147505353941023),(1679,335896),(1680,1148524020133937318),(1681,103366240837765),(1682,7674737339758034337924),(1683,466985),(1684,16913170549),(1685,9408924972110560551080),(1686,1085473624411127972),(1687,1108012517093875847),(1688,2535603292888878115704199061323844),(1689,77380661366797577248817318),(1690,123709487833223),(1691,1153054011731746992),(1692,132506654630014),(1693,1148541614467629206),(1694,9371963921168879042662),(1695,633902378211913112409670434975),(1696,16107044905),(1697,1966121),(1698,1040432131183132807),(1699,9445818439364506919072),(1700,9445602263833748308143),(1702,9408663735841026490518),(1703,314474553190408551085539557407),(1704,114852565098911130903347229),(1705,9298023808193663434908),(1707,77380661434325182239228052),(1708,1107986125795221654),(1709,9076838540037124972679),(1710,1040435979809603759),(1711,12885426217),(1712,127007552766087),(1713,1085494518889906311),(1714,8191178623676855869590),(1715,1148524020133961878),(1716,314474552157368362210888507414),(1717,77078097884015240020369570),(1718,532369531816794499237045960839),(1719,14020088513050138124341),(1720,116558702747783),(1721,12544348967910376710169),(1722,1376419),(1723,9076667379610442629270),(1724,12080971833),(1725,9408924972107942928520),(1726,126455917215785),(1727,102763306749625409194074141),(1728,69826773712952),(1729,9445881518900173586611),(1730,633902378211998707192077582498),(1731,119860593524836),(1732,77378373745326065200660625),(1733,14093884498192089202719),(1734,11275640973),(1735,1720444884831944766),(1736,16107618358),(1737,16913399932),(1738,1540282755446382614),(1739,16107864148),(1740,16107405340),(1741,2064501),(1742,9445818456959444811983),(1743,77078245471472032650027186),(1744,1474677),(1745,77078356151936474907336882),(1746,77078097884006443927306402),(1747,1335409),(1748,14020660472952130461788),(1749,55531243495480),(1750,1085473625552068770),(1751,77380587377132908953485472),(1752,14094388902452215595070),(1753,1098981675319574661),(1754,9408979020804250935458),(1755,66497856869820221669744788),(1756,1085491219550183581),(1757,17047027838),(1758,7859209291242790887558),(1759,64079746868077093224218708),(1760,1130538760830238870),(1762,9445602263833748308127),(1763,9002857884217687482516),(1764,571983612741822223762909610116),(1765,116556152111160),(1766,7932901679850289528979),(1767,968373436358566035),(1768,2576175540340474259280834415018016),(1769,9408924972108614082722),(1770,9408695262138332397718),(1771,968380035039142047),(1772,66498779337645340180627590),(1774,38385793119740276307787798),(1775,633902378470167539337812926622),(1776,2576106208444534865831480120311828),(1777,157906306158329487247986210662206088093716),(1779,1966243),(1780,1148557007630377119),(1781,626470506403660189539518193826),(1782,9003002017000365400221),(1783,9408852908469007327386),(1784,936862535100989575),(1785,8523188488508103868440),(1786,77380661434362020106969276),(1787,140202162667727),(1789,981897982156210240),(1790,5192923328738557202039398836117673),(1791,1144034165945630846),(1792,7674638256169058181253),(1793,1148557008100139191),(1794,35666890761360860283920409),(1795,7121289989798958989471),(1796,106389641527145573804253216),(1797,76774722469722402436710526),(1798,767558489956262898957153460249),(1799,106390084249003342833516576),(1800,1711506404651393084),(1802,631425892489710327135999434914),(1803,14020088509750529458235),(1804,12080128057),(1805,1153045214564942029),(1806,572025877857501209),(1807,9335119974269313196165),(1808,9408979023553701462238),(1809,118211594346631),(1810,9298127387684947132540),(1811,959381083598143624),(1812,1139516820879220884),(1813,9445881516150924902576),(1814,9445881522748330090677),(1815,1139516820879220900),(1816,9445881489759759950000),(1818,77380587498735597255950484),(1819,139102516584605),(1820,1720444882952659003),(1821,134702322122836),(1822,130857387704535),(1823,1148550411634622679),(1824,1085476375001964680),(1826,990910129817165981),(1827,108312969494662),(1828,1144031963700273247),(1829,17047142519),(1830,14362787959),(1831,127008023158934),(1832,968378385771700374),(1833,76170185763930494244798588),(1834,9408924972110090526889),(1835,9408965504507206557855),(1836,623995532539951397781544075412),(1837,68725987008568),(1838,77380661434358721370620077),(1839,72846082535908822301819039),(1840,9076622340864584368191),(1841,8043748802220791185540),(1842,124826276771579287373799446),(1843,9335137974922383736992),(1844,959372835784401053),(1845,15237582629114894598206),(1846,9445881516150924878000),(1847,1153045214430617760),(1848,127008492937429),(1849,633901773896676373714697683121),(1850,1153027620096835647),(1851,1153027619290603581),(1852,127008023117960),(1853,114852565098911131977351237),(1854,8458074326609085509640164817412178),(1855,12986944727638820380704),(1856,1108007568822427798),(1857,9076883578782177681577),(1858,77380144799411770892746909),(1859,2576175539736011349473519827648544),(1860,2576175539736011340464119670374431),(1861,65894242622850078675615876),(1862,9408879931163330027679),(1863,9445818456958437687455),(1864,77380661402830224773333190),(1865,633902378211998707190869541023),(1866,1108018014988132518),(1867,64877024944153),(1868,14093884496544365264951),(1869,1148536114761867423),(1870,157906306158329487247986210662206088126489),(1871,106390084249006641368006681),(1872,106389051190801168647585809),(1873,633901773896676362166604251298),(1875,8154415732221310812292),(1876,9408979012007084171447),(1877,1967626490880917445407372778569736),(1878,1148557008704381135),(1879,9297978721614351212598),(1880,959366236432547868),(1881,1080983771162443888),(1883,9408879915220948369577),(1884,118211795656837),(1885,114362967720069),(1886,1108003719927685279),(1887,116561521213572),(1888,132504439890055),(1889,13960265861),(1890,116562192859334),(1891,9002970490152766840979),(1892,2352999702804366491168061698342932),(1893,633902378359595187678180262094),(1895,936857587298787463),(1896,131956831846452),(1897,122060220588167),(1898,8523395679379461947524),(1899,122060220211335),(1900,9445881522748665798861),(1901,1040455223410417811),(1902,7895918079571503816727),(1903,127008694296791),(1904,7674638256168252850309),(1905,1013429776952729733),(1906,9076653868811560542377),(1907,531488533610242073),(1908,1022438075987951764),(1909,37782658488101757654376473),(1910,63778587344952),(1911,436884901674262553),(1912,102762421323925919113617413),(1913,2576128490155799620174094440783916),(1914,9445872500152221368477),(1915,981886983952621719),(1916,1884328),(1917,522474187529920537),(1918,1153045214564835488),(1919,1153045213557817503),(1920,1035926876248006721),(1921,1035950524204638342),(1922,1035925232349929606),(1923,69520245214845237038596230),(1924,16107503656),(1926,132506252247176),(1928,1139534415078654100),(1929,123709689569415),(1930,123708346867848),(1931,120960574529669),(1932,96768366002309),(1933,2535588431865492539137347690135584),(1934,131404995559591),(1935,92366896300085),(1936,17047535735),(1937,531488533610160153),(1938,633901772974177021198832230500),(1939,40047821170881665278684995869914415260),(1940,9002826357370625622148),(1942,69521130771166710578872454),(1943,1153054011597529264),(1944,954848886466486293),(1945,626473226745202411863123804322),(1946,1108003720128938134),(1948,64876890751001),(1949,48384216334391),(1950,1040432130579267720),(1952,7932955736241568268438),(1953,64876890726425),(1954,103367511432038389324652566),(1955,63778184683576),(1956,74357424264358147099312296),(1957,1098999269653364869),(1958,9002898420463094104198),(1959,693273020434118520415205924886),(1960,693275741697858329887904022548),(1961,2393485284176568275008928950255638),(1962,9113506819064171118728),(1963,9445881516150320775343),(1964,63777580449847),(1965,53332153114680),(1966,563014831117606968),(1967,2393564521407059343750799619760150),(1968,64877092069429),(1969,1153045214363123867),(1970,531488533408841753),(1971,46733002727449),(1972,5704704025),(1973,871547570167862407739535269919),(1974,864795044384989340),(1975,68725315657753),(1976,1148524020133838998),(1977,1139534415213011140),(1979,1153054009650970799),(1980,1040432131183288470),(1982,67103500524395383366008980),(1983,68725382774839),(1984,68725382766617),(1985,9335178530960543547549),(1986,9408663734191356371094),(1987,531488534214148121),(1988,531478086102196249),(1989,14093884498192558989367),(1990,63777580523575),(1991,1139543211977195740),(1992,64877092053017),(1993,72846082535909922618753184),(1994,531488533610045465),(1995,563003285574262839),(1996,77077876451020516003250288),(1999,9445881521099398504670),(2000,92919873962117),(2001,531488533610242103),(2002,93696437024583479422345241),(2003,130306356674758),(2004,93090424349583742737989661),(2005,1148522920622260288),(2006,131957301747884),(2007,9445881514501254799550),(2008,9445881516150522241214),(2009,1085494515534733448),(2010,1040435979809603750),(2011,990909029970133125),(2013,5192893615155299808382027172421801),(2014,1130507972356915350),(2015,1040449725517054102),(2016,1157564208629153856),(2018,123709689569413),(2019,96717644530285399425548319),(2020,1148548762367180998),(2021,1148550411634393254),(2022,9445872500154972758173),(2023,762606125446892033885715275796),(2024,139102516822221),(2025,139102651064525),(2026,85768417058849),(2027,1098998719897100436),(2028,47834460512281),(2029,314474552895283167754157989920),(2030,2576175540340953888138649257287712),(2031,711647912471830561),(2032,11437508280944943357974),(2033,119860593524760),(2034,981889732597473426),(2035,981897982156111924),(2037,855784545857036423),(2039,693273020434118519865450110998),(2040,9335047913926496157736),(2041,9445872506202622533789),(2042,1099002018432434381),(2043,124809670992077),(2044,131957436235919),(2045,531473140246044697),(2047,572004985794191385),(2048,68010121088617062100770900),(2049,693273021504043199033845661704),(2050,756690505009790997),(2051,2535603292888472296341775363342365),(2052,1108012517094137991),(2053,132502493905041),(2054,6715317451105015078933),(2055,9076667379610442653865),(2057,765073542712670575809599315990),(2058,135252682399907),(2059,6936791010669057196179),(2062,815244452427899013),(2063,16118796213298591665138041763471425561),(2064,1376313),(2065,792728653515522181),(2066,77379554359464781218594973),(2067,531480287273033783),(2068,1022575349041176426090307477557),(2069,815248301188522150),(2070,1108020211259728038),(2071,77078356151939224357576866),(2072,1107989974488637606),(2073,20771337592410081520240230993746149422),(2074,96717644530288698027540505),(2075,531488533543059481),(2076,135802303979684),(2077,9445881521098123124919),(2078,9261364524271848161428),(2080,14020097521899197530172),(2081,63475505413779753958277267),(2082,11275583518),(2083,77380587606847829453791436),(2084,96718751334932021088878623),(2085,531472588544057369),(2086,96768366002213),(2088,309514329519480519412582621204),(2089,126458870956128),(2090,77380624486822979638263982),(2091,596756921153919078720158818454),(2093,572020930256494617),(2094,1135026966690889852),(2095,1035947774888738918),(2096,9408879915220948394153),(2097,77380144655275139924230303),(2098,1157565304919687264),(2099,9445818460257039810735),(2100,8892344059559182409885),(2101,16107503719),(2102,77380661164108104280064160),(2105,139653413142654),(2107,981897982156013608),(2111,11474446838078146068542),(2112,7708078258235046477295710500200484),(2113,824246153117728868),(2114,134152566628500),(2115,348491517758056674542501813002600841552034),(2116,98966516178965),(2117,54981286076437),(2118,17047535742),(2119,12214345785),(2120,77077322904560024413290653),(2121,9076883578784056729766),(2122,77077322904560024413290656),(2125,15436513332),(2126,15436873824),(2129,860288145685758111),(2133,531480287273033753),(2134,981897982155915292),(2135,815233455163146264),(2137,9408924972108949676201),(2138,135252212474006),(2139,869299743725289634),(2140,62870599701049876713406600),(2141,1040432131384615062),(2142,1040440377856041110),(2143,10847144917140509089798),(2144,1040435979809603753),(2145,8523287580895186591903),(2146,869295345544487036),(2149,66498779238544706290983045),(2150,8892199938872742838407),(2151,8264965591174996852832),(2152,9335065932723455115348),(2153,68008829622849625295159320),(2154,604181237950603209043914932356),(2155,68009198620786991827222552),(2156,824251651749355544),(2162,1067452079545852070),(2163,860289795288826018),(2164,9372026980360896454806),(2166,2393564521407059343750801901477910),(2167,5192923329040161377563760693420194),(2171,69822218352273219801628804),(2173,7822356348138817650820),(2174,571986031110001813932322513032),(2175,55012803184930330922893340),(2176,1013431426018943123),(2177,115457101795695838296924199),(2180,824258248550875200),(2182,1071983717659369641),(2183,1153054011597365424),(2184,77380144799406273536245936),(2186,702630267588354072),(2192,1108012517094449318),(2199,9445872510600199495868),(2201,62870636653088118829883534),(2202,841834289289466077568756391956),(2204,77078356138431724748464290),(2206,8301904120267162320926),(2210,1376280),(2211,63777580703800),(2213,15033172009),(2214,15033761888),(2216,1966248),(2217,131952670900252),(2218,1040435980078080166),(2219,10604126238),(2220,15033311328),(2221,16107962464),(2224,17046683689),(2226,98967321616436),(2227,12080971828),(2232,131956831748198),(2234,80273342496881),(2235,131951194325124),(2236,1966187),(2237,843800),(2238,9334908288592877379738),(2239,76473081355682694657548450),(2240,76471679394125893476884642)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1c0b8835b143d 0x466164811902c2 0x2fc20b0c66b01a1 0x176435b889b00e2) (w 0x2ca45ae80f301d6 0x28dc1d987e311a2 0x22b20b8c75b172e 0x1c4454f85570dce)) (q (w 0x18fc3c18b970e1e 0x336c2fa83eb117a 0x3442b9876702e2 0x19c5e3811106b2) (w 0x5c608c82c91b22 0x3d1a129c35b153d 0x1d9c57085570e22 0xb1e08883550ae6))) (q (q (w 0xf544b882cf1325 0x139480f892b0192 0x18fc06386ef09da 0x21c441288bd1ea2) (w 0xd540338573058e 0x3263458a9b0222 0x15641e9804b0465 0x1c4c3888fe1066e)) (q (w 0x1d9c7a38ae115c6 0xd54033824d0ae6 0x2fe46c3404b8222 0x3e0c11186b50652) (w 0x25c406381b11a2a 0x209445e81771ea2 0x3a34613804b10e2 0x17cc2f685f71326)))) (q (q (q (w 0x1a2c54d80c90bd6 0x1c66d879104a6 0x379c3358bc70222 0x1d6c00e879b01a2) (w 0x19c12685730ece 0x254a003c355061a 0x3642025c94d0d0a 0xb2408c8171000e)) (q (w 0x3d8484d40078182 0x2532064c5730ece 0x7c17e833306b2 0x15cc3b3875b0192) (w 0x24c200fc66d00ce 0x38dc49f81550f1e 0x7c0038067021e 0x28dc4e180cc8193))) (q (q (w 0xd645cb41199326 0x5c62b9876702ab 0x26a450980cd1309 0x2d40e9811902e2) (w 0x19c3ad801f0192 0x1d9c813401f800e 0x7ac4a5893d0ae6 0x34400fc007003e)) (q (w 0x5c471b89708193 0x36440878bc703be 0x1e064801f000e 0x67c26380410595) (w 0x7e003806717d6 0x32615782d120cd 0x46629280eb0a8d 0x5c685d8be90256))))) (q (q (q (q (w 0x5c416886ff1e65 0xcc43ad814d1152 0x8f417f83430082 0x4846e441718ef2) (w 0x18ec2cd80c902e2 0x340c65688bd09c6 0x290c07f81df0bea 0x10485d8965127e)) (q (w 0x43c5338e372212 0x8f42b9854f0f36 0x19c003801f0662 0x7c2b98f00803f) (w 0x355c29d87b682e3 0x1e443ef82b11b46 0x35920bbc2ff0eb6 0x3146408bd1036a))) (q (q (w 0x6c617f80eb0236 0x3fac0388f552145 0x402c10381b11136 0x6c63998e3714ce) (w 0x8d411d83cf1901 0x420c1a341b594ce 0x299c4c981b50362 0x42347ff835b05fe)) (q (w 0x2fac263817102ee 0x1c033862f0cba 0x43c0b8c01f0826 0x22a437c8e7282ef) (w 0x3f41328149063a 0x48402c804d029a 0x42ec198877921ee 0x6c611e82ff1f6a)))) (q (q (q (w 0x320474184770a91 0x6c429280eb0292 0x52653387790eb6 0x5244e1835b126d) (w 0x5c400f841302ee 0x28e200fc067000e 0x3420b8ca3f0d0a 0xfb48aa4177803e)) (q (w 0x45fc21941b197b6 0x1c0338bc7016a 0x2d600f8de702ee 0x31e412f82ab184d) (w 0xbb43778998836b 0x336c7248cad1ffe 0x6d411183772146 0x7ac7da80ff0796))) (q (q (w 0x2f1c17f90bb06ce 0x153c6f380b5021e 0x8f400f85730eb6 0x1e033800702ee) (w 0x7e43c98f770c59 0x7e5cd8b2905aa 0x277a033c5771b55 0x1d6c42640b5a27a)) (q (w 0x148c64641778b9e 0x121c028847c836b 0x81e090834a80a3 0x1ccc682841f1dc9) (w 0x1c84e42338e82 0xecc22988a284a7 0x2ec31642ab9bfa 0x169421582770296)))))) (q (q (q (q (q (w 0x19743ad854f163a 0x7e477c82e70b9e 0x7c15740bb89b6 0x34dc5f980bb16c2) (w 0xb9c2848b2516fa 0x3f0477c875b0a9e 0x67c12985cf000e 0x4441ac813e84a7)) (q (w 0x173c15542b18aee 0x94c06842ab8fde 0xb1e1c78ba284a7 0x23ba164c7eb110d) (w 0x140400742cb81e6 0x247479242cf89ea 0x1fac2e781770a12 0x14bc164842a85db))) (q (q (w 0x264c7ff908d0593 0x1fac5928b7d05da 0x42743418beb0b9e 0x94c2098ef9000e) (w 0x7f434d4253898e 0x94e12980d085db 0x2ea17ec6151f31 0x2df469b826f003e)) (q (w 0x34417385a5164a 0x271c77c875b0a9e 0x94c54687ef0b9e 0xb24556401f800e) (w 0x2c9400f89c71df2 0x3443f585cf16fa 0x2ee0038253151a 0x265445a860d20bd)))) (q (q (q (w 0x2c940bb80bb1ffe 0x2a342e780d10fd6 0x7c51c84c7000e 0xfb4651401f84a6) (w 0x1b404e86d08177 0x453451a8fc105ce 0x2d8a036c00722b6 0x423c033409d87ae)) (q (w 0x43c03684130292 0x2a2c8a6915b1292 0x1e00f8007137e 0x19e39e87332011) (w 0x26b2036c245040d 0x1424064414996c2 0x1de424a40c98fd6 0x42144844207847a))) (q (q (w 0x94e3ad883100ce 0x13cc48c86dd17d1 0x1c4033848501fa 0x23bc064846b047e) (w 0x94c07580f3126e 0x448458042538b9e 0x19c2298909042a 0x3c4439987390e7a)) (q (w 0x7a164c75b1062 0x11ac6de431d821e 0x2cbc38482a901fa 0x1fac28482af0d96) (w 0xcc62e78d7522a2 0x3244e190ab0291 0x15dc2e787670eb6 0x1c18e833104a6))))) (q (q (q (q (w 0x246466d40c9803e 0x209444d809d00ce 0x15dc3b382b12156 0x77407980eb018e) (w 0x3246cc82ab0866 0xcc412982c901e2 0x27600f8007063a 0x1c41118f1505e5)) (q (w 0x43dc6098be908d6 0x379c04e8d91040e 0x3ac07980c90556 0x1c18e83310592) (w 0xd8459c4007803e 0x276301819c803f 0x2a945578e551501 0x3264f78a23156e))) (q (q (w 0x9f20cec6110ac1 0x1e64123867718b6 0x374c24f87370f2e 0x94e1fb87e70d8e) (w 0x1dec67787390339 0x31fc3e880fc8563 0xbce1c88b208593 0x2a6c345868d0191)) (q (w 0xc763088e708193 0x1e0a064c3e10191 0x1dc81143318e8a 0xd6e3a58eec8667) (w 0x3e421c1c7491535 0x6444943878eca 0x15821c9c015001e 0x1d945e643bf8a42)))) (q (q (q (w 0xf3e810841c879b 0x3d921e8c72b0ac1 0x39c433743d38ec6 0x1d8c3c1857d14e2) (w 0x2a921edcab30e8e 0x1cac2b084670d06 0x19a454d88931b66 0x282c51d82ff100e)) (q (w 0xf6c1b183672042 0x253c3bd89cb1012 0xf6e5118a810192 0x1fbc1a18259085d) (w 0xbfc8c08e2f0766 0xd8c1b38a0b1476 0xf863bd89cb2042 0x330c1f5cf3914e1))) (q (q (w 0x100e3b183e10ef6 0x47c449817b07d5 0x100c093876307c2 0x288c54080c9129e) (w 0x3f4c53843db87b6 0x1d8c1c187830afa 0xbca1f0c3e10726 0x110a179c1d107ba)) (q (w 0x140423e8ceb1d86 0x1a0c5578aa508ce 0x40843348a9b0d16 0x2d621f5c2ff1396) (w 0x15f453885210ebe 0x45e21f5c3eb0f06 0x25d42be8a711b72 0xbcc1ce87831476))))))) (q (q (q (q (q (q (w 0x166c1f58a0b06c6 0x242c575879f1b52 0x2acc3b18747169e 0x1a5434c869307c2) (w 0x18244cb8393129e 0xf6c2f586130c1e 0xe4e5118a810192 0x8f408f8f191125)) (q (w 0x2abc55282e71ef2 0x19a454d868b0d06 0xda41b389ef1476 0xe0c3c18a8105fe) (w 0x2a3c4a787630afe 0xf6e3b189c88707 0xe0c5058a8f129e 0x32651180c90726))) (q (q (w 0x4fa1c1cc170a65 0x38a1c9c57b01b6 0x200c44685a30b4e 0x170432840e39282) (w 0x1fc483143e18c1a 0x100e3b68fa487d7 0x23d409783a31b59 0x1f844d1412f9a8e)) (q (w 0xdcc0c081628833 0xea1b9c1a3017a 0x9cc14d829502fe 0x1adc23a8479088a) (w 0x1ee439285610e46 0x2f40d183730f6e 0xdce28489aa8077 0x26aa215c5c30f26)))) (q (q (q (w 0xd9c2bb85090662 0x7400389451462 0xcc62e187930ece 0x29d476f868514dd) (w 0x194c0fc833114d2 0x117e2e1864f0a12 0x3d92215c75b0855 0x11d63a5894706ce)) (q (w 0x1d843b18cf51511 0x193a23aca3308ea 0xdce3c985c306e6 0x68c0d2856508e9) (w 0xdcc392872b0b32 0x7e4198842b08be 0x170c329864f0f26 0xdce2be8dca8663))) (q (q (w 0x3a0222fc52d128e 0x9c422f84758076 0x16640c087b90d6e 0x124c51787250e56) (w 0x1e4c5d48e19003a 0x193c28582030a12 0xcc42e186530826 0x2a241e08a7e88bf)) (q (w 0x60433a89bb1c9a 0x2a121e0c7650ec6 0x125653e84818d16 0x1adc2cc827108ea) (w 0xf043db87b90e56 0x124c101845f0ec2 0x7419886530f26 0x170c327850b0a12))))) (q (q (q (q (w 0x9ec0b143c18826 0x26aa13dc0bd0076 0x9ee13d85650e4a 0x29f222fc68f13cd) (w 0x2a1400e84758d16 0xd4449e449f803a 0xd644fc44a586c6 0x130e25284a79276)) (q (w 0x193c284827b0ca5 0xec392856484f7 0x7fc0c089ad0f6e 0x127c293867504f6) (w 0x194c3c984930782 0x170c32785090662 0x28c40038a328077 0x14242158d968303))) (q (q (w 0xee2e1864f0076 0x29bc13dc68314d9 0xf063468a6c8663 0x1d246c0442b93ca) (w 0xd9c1ac8a12893f 0x79c0e88916899b 0x261c0e7892089cb 0x182401d44e989ca)) (q (w 0x280a276c7ef09d7 0x251a28dca01003a 0x1c94816451d86c6 0x24dc1b189a48a5f) (w 0xaec3be86d88aa7 0x8d413280710142 0x1edc20f84291a0a 0x126439287750ef2)))) (q (q (q (w 0x1fbc3c985c31736 0x4aa2d0c20103f2 0xd0c183826500e2 0x10a4682823517a2) (w 0x25122d1c7b7083e 0x146c28e801d06c6 0x154c2d085a30eb6 0x1e4c2e18b9b2042)) (q (w 0x154e0fc84ed0fde 0x1d6c534810f0661 0x16fe87287b88b63 0x8f47da841f0846) (w 0x1a0c53f45ed8e5a 0x16c2337ca7d0be7 0x279a33ac66f003a 0x29f433a85ed0d1a))) (q (q (w 0x170c5cd85b1003a 0x16c627687ef0f26 0xd0c09d82f51779 0x17b6410824301fe) (w 0x17b433ac68914fd 0x279c06a874d00d2 0x280c4b68927128e 0x154c10081c51736)) (q (w 0xdfc27681f90b46 0x1edc682841f076e 0x1e4c2e187ef0b62 0x29bc34489e480d3) (w 0x154e087801d000e 0x2e6c2d885a300d2 0x13b43f787930b86 0x2e6c2a9406983f2)))))) (q (q (q (q (q (w 0x19d44f345a38fde 0x1de42d085a30b63 0x13b43c985c300d2 0x1686305903a80d3) (w 0x26ec003801d1175 0x168e00b800d0026 0x279a034c4ed00d2 0x19d66d785ed9096)) (q (w 0x1a427689bb0fde 0x26dc6d785528d33 0x1a434c801d000e 0x1fbc3c985c31736) (w 0x744dd867480d3 0x1fbc276806903fe 0x19d62bb8b968aa7 0x29b44a2876706c6))) (q (q (w 0x2ddc28d855314d2 0x170c5cd84ed00d2 0x2512034c7ef0f26 0x13b63b380070cea) (w 0x29b2195cdaf0655 0x36bc810800709da 0x1c4db44ed8fde 0x1043be85a48aa7)) (q (w 0x19d63ad85cf0fde 0x35da34ccb75085d 0xecc02084b9126a 0x1a344f2469d85fe) (w 0x2ae405b869d0d6b 0x13b40ff87ef1c52 0x13b60038a6d0aa6 0x13b4087868314dd)))) (q (q (q (w 0x2ae2276c00714da 0x173c3228a691012 0x43141958ef51932 0xcae27687ef0f36) (w 0x20c22a9c4610ac1 0x1afe290817b01ea 0x7fc41a8e6f0941 0x3dcc35f85cf0772)) (q (w 0x1fbc00b89bb136e 0x398c67584428db3 0x3dcc0bd8fd31c46 0x10ac2f680690a42) (w 0x1a4276832b0db2 0x1b763078baa8657 0xcac4dd86750901 0x37f2240c4ed14fa))) (q (q (w 0x43141d98041106a 0x6233ac7ef0f36 0xd14307841f106a 0x1afc183811f1012) (w 0x19d436c90251b5e 0x1fbc240877b1ee6 0x120619584ed00d2 0x20d453982a11b2d)) (q (w 0xa864db80690fde 0x11fc7698077092d 0x183c40484f308c2 0x1ee46f58d968ceb) (w 0x1fbc150867521a2 0x3c6445d42a1936e 0x8d45e88127023e 0xa8420f84291a0a))))) (q (q (q (q (w 0xa863f789b71b5e 0x12e455c811f1aed 0xa8453444b985fe 0xa86276832b0902) (w 0x59a195c77b0971 0x47c1a280c507da 0x59e3bd83070a52 0x19142228e1f0f71)) (q (w 0x12062b485650ace 0x120225ccdeb01a1 0x1fbc6d7877b00d2 0x1cac25c87b48903) (w 0x35dc20f84810e72 0x1dec3348f79068a 0x409442081671b5e 0x3412240c0690fde))) (q (q (w 0x159225cc41f17a2 0x1cb43a084b90c92 0x36bc3bd84810e76 0xcec34c44818fde) (w 0xdf45ba433b860a 0xa5412f437d885e 0xdf485b8423067a 0x40940b28daf0f6a)) (q (w 0x1fbc19d80691082 0x894014829c89db 0x1ea4014c561088a 0xcf42df87390c8a) (w 0x1e545ba842f216e 0x1fbc6d7877b09da 0x191401444ed824e 0x108c19e90e50f72)))) (q (q (q (w 0x1c9c395837d216e 0x36bc3bd833b09da 0x1fbc812816702ca 0x120409380691082) (w 0x1584323847c8053 0x8d478c8443088a 0xa42148d050466 0x3e40b38481024e)) (q (w 0x40944208daf0656 0xa8429680690fde 0x15f410840298ef6 0x2764119c3630423) (w 0x1e6c0149109134a 0xa675482a10826 0x108c5ba842922f9 0x1cb43248be08677))) (q (q (w 0x19a411d84b90e76 0xdf63f78daf024e 0x3f8c2b184d90e0d 0x1ee42e986450c9a) (w 0x59c0b2833b1bd6 0xa84296832b01f2 0x435c0b6841321a6 0x1fbc6d780690f36)) (q (w 0x8f40258029126e 0xcec2178f19067a 0x23bc3f78daf02ca 0x3e40b3893706fa) (w 0x434c150852d0656 0xa486b816d0826 0x3c62240c0690f36 0xcec2408d05046a)))))))) (q (q (q (q (q (q (q (w 0x23bc3f78daf02ca 0x3e40b3893706fa 0x434c150852d0656 0xa486b816d0826) (w 0x1a72014c0690f36 0x3e67148ab9016e 0x2a243b1851d1671 0x280c4a3857d1c2a)) (q (w 0x14b44dd902501f2 0xa4150801d0fde 0x2edc826831082cb 0x3fc1b1813f104e) (w 0x10a468284b9046a 0x3e4501816506fe 0x25b40e280d70afa 0x26ec4a390251b5e))) (q (q (w 0x7429687ef0052 0x742f680298542 0x1d8c54440f98542 0x59e307855282cb) (w 0x111a150c4290f71 0x59c76988091d86 0x183c3bd84f308c2 0xcee1f386c08657)) (q (w 0x21ba1bec60f1df9 0x3c75984431cc6 0x2e9a240c0150032 0x2a7c150c6af0542) (w 0x1a3424085d31a12 0x454225cc7ef0d1e 0x41dc2e98d090542 0x1fbc6ba832b0972)))) (q (q (q (w 0xa607c802900d2 0x1a6436801d14e5 0x328207cc73d0ac1 0x1a2453742a18ee6) (w 0x12842218f728973 0x3b8c53980150032 0x183c1bd44ed8a0a 0x154e3928b1a86f7)) (q (w 0x6721e8c72507a1 0x184c094419d8ee6 0x16fe3bb8b4d0ac2 0x1a1423e85091d65) (w 0x16fc47687ef09d6 0x398c22184970052 0x28022dfc7ef09d6 0x1212323c74b0e9a))) (q (q (w 0x5430786499dae 0x398c2df86759e26 0x4a22dfc7ef09d6 0x12841be856903f2) (w 0x19d422346998026 0xa434c8e630b7e 0x2eca2dfc7ef09d6 0x1a662348675809a)) (q (w 0x1eca34ec72f1b81 0x3e9c34e8553173e 0x3f4c2e984690d32 0x2322a9c7ef09fe) (w 0x20dc6488add0506 0x100c42f8863176e 0x38d4479834f05ee 0x6c109810907ca))))) (q (q (q (q (w 0x232c45d890711ee 0x124447788e91126 0x7fc2f580f70aa6 0x13fc32781f90402) (w 0x128c2e98fd31a12 0xa406087ef0b7e 0x154e00c800f0507 0xa0c2dfc0090251)) (q (w 0x15c42dc8b1e8d33 0x1e8c38787a68ae3 0x159c2c7862a8d7f 0x845ce458f8ac6) (w 0x231c41680d9028a 0x6d2010c8bf167a 0x11b47e440d98b92 0x47c22141b58da6))) (q (q (w 0xe7418546d9824e 0x105c5b88fe08617 0x2a0a373c3d71822 0x145a377c7730c22) (w 0x3bc409f8145007a 0x145e1fa8b44807b 0x1bfe39687411845 0xb0616082c309e1)) (q (w 0x312161c7170f05 0x13c62948307023e 0x1c4e39a87410ac1 0x1df622284470ac1) (w 0x1e3e50d801d1431 0x21c23cac60d0075 0x105c38787a39cd6 0x1ea61c880048f4f)))) (q (q (q (w 0xfaa3e1c0b70255 0x1c53543eb83f2 0x2b546e347d1803a 0x85410c867c9003) (w 0x200e4dd877708ce 0x2066310861b1fcd 0x1c28d481b9a56 0x2bdc0ce451b9406)) (q (w 0x12b442248218c22 0x181e45c86069047 0x2d92150c6110541 0x15e459c48298baa) (w 0x21062e68d069063 0x26941d9875d11c5 0x85c75883269087 0x2c12109c2130026))) (q (q (w 0x200c4e3421786a2 0x1d1c6438782909b 0x21d60fc8d0a90cf 0x194a442c4b10ca5) (w 0x4947c248878b82 0x224e2e88e44911b 0x22b62e685c10941 0x3d4a457c68b1b0d)) (q (w 0x368a45ac2f70722 0x18a45cc2ff0eba 0x254634406386d2 0x23463af8542918f) (w 0x144246cc0810319 0x144623e848300f2 0x367a471cc8b11dd 0x183c39148f585fe)))))) (q (q (q (q (q (w 0x245e30487229213 0x3f2248cc1d51855 0x1cdc3cb8799210e 0x1e663f28f9f0d8e) (w 0xdc413783fb078d 0x248611d825c923b 0x126a495c7e10075 0x32ba24dc7f10a1e)) (q (w 0x348249ac4d30a06 0x25d617f8d6700ae 0x251a4cbc68314f9 0x1bc16f49a386ce) (w 0x1c743908c82934f 0xc663a888050632 0x1c765db8aeb2101 0xd2402c1f91dfd))) (q (q (w 0xb4c63440358072 0x1d4c1c88cbc85a7 0x47409188ca9353 0x35dc182827c9357) (w 0x2d0c08490129383 0x158a4e5c0d506c6 0x382a4e6c4d909b6 0x172400749f1823e)) (q (w 0x11b46724a158bb6 0x17047be4a238eee 0x423251dc5210c12 0x272a528c521169a) (w 0x272e54b897b0afe 0x311c77b8167032a 0x276436c8a2b0436 0xe44d5899d12ae)))) (q (q (q (w 0x164c39188ca9507 0x18244e54aa5817a 0x2a0c5528599032a 0x8bc13982910526) (w 0x1c9c3af853d1422 0x114c4ce821b0e4a 0x276436c8a2b12ae 0x65629080391356)) (q (w 0x171c54b8a61157d 0x3f229ec3590b82 0x134c26d848504b6 0x398c623908d1ce2) (w 0x114c0ca85470a7a 0x294436c8a2b12ae 0x65601c852113b2 0x3f229eca5114f1))) (q (q (w 0x423413284850df6 0x16402b804d19b6 0x65429e80b71196 0xe66dd8a790072) (w 0x2d242c380b71dd1 0x13412d8dff1196 0x120c27a8501005a 0x393c2338e7108fa)) (q (w 0x65666d908d0eee 0x321212dc75f1d8d 0xe40ca453d8b9a 0x2e3a01cca791b76) (w 0x81c84641958fe2 0x27dc5088223216e 0x1bee4ec836906c6 0x1c55f8747228d))))) (q (q (q (q (w 0x1bee37d8a890aee 0x26ae05b80bd0319 0x29e20b5c58d02d5 0x96a37dc0390df6) (w 0x3dfc55f425b8a4a 0x29e41ac8577000e 0x1bec51580391512 0x272e29285488df7)) (q (w 0x15dc37d8ee71485 0x1c55f87470ece 0xe653c80391512 0x65a37dc29315e9) (w 0x255a1e2c18f078a 0x182474040398072 0x2986233886e94a3 0x151a541c57f12ad))) (q (q (w 0x17443284aa58b92 0x4663af8118955f 0xd340ee80d518b1 0x133c3e24ab385ee) (w 0x11c58680e31f16 0x16ec4388023019e 0x105c4d48c591ea6 0xbdc1a68c0f119a)) (q (w 0xf5c559876d0f0e 0x38aa011c3970ea6 0x1acc88740cf8fca 0x2ae62fa8e8681c7) (w 0x3a56bc57b1c1d 0x3f9a56ece6308c2 0x2bd62c384d30962 0x304215cc2b90145)))) (q (q (q (w 0x338c3ea4afd87ba 0x2c0615b827c95ff 0x21c20d5c1ab0cad 0x4743be4b059cca) (w 0x3d258dced50246 0x7f432c4b1d8012 0x282434489da963f 0x2c9e2bb8d809413)) (q (w 0x1c2c38482991601 0x10dc2848b0186e2 0x28244d282e7086a 0x39d40b94b2f9da2) (w 0x2bac3cf879d06fe 0x2d3c488890b1072 0x3cbc69b86a30d76 0x180c0858ed105ce))) (q (q (w 0x7e449d89611306 0x1e1c5048b2f03fe 0x153c28d8a0f0e8e 0x5cc3f88ed082e7) (w 0x1dec0928cc282e7 0x1c0416a86de9413 0x1d4428a8ec88e03 0x1c043854b2f8b56)) (q (w 0x215636588548e03 0xb4e64482d31b11 0x2cc649d836917b9 0x26946e98e6d1035) (w 0x280c508824d1afa 0x114c7f3481b9662 0x14845118a611dbe 0x416c5084b31a136))))))) (q (q (q (q (q (q (w 0x24ec40c89f90afe 0x11f476184530db2 0x2d342338e71134a 0x3c6424e4b438a42) (w 0xb9c4fc823d023e 0x2d164d28b7b06b2 0x24ec2bf8d8111a6 0x134c40c8fe71422)) (q (w 0x39c45a68b430a02 0x31dc6d0909b22ce 0x2cc463b4b438a42 0xae2598cb43140a) (w 0x11ec2a242b989be 0x2d0e27a8c7689bf 0x2d262b084672135 0x146c5a487772135))) (q (q (w 0x12c47f3858915ea 0x198c50345899686 0x14e4299871b0f3a 0x22fc5758b3d0e8e) (w 0x15e4271859b0c82 0x16245078a051402 0x31dc5a2909a8a73 0x3a041ac89f9024e)) (q (w 0x12c42f08af50ef6 0xd644fc8d790b12 0x12a4288479d9276 0x260c2258a110eea) (w 0x381429885f508ba 0x280c28a8f450ab2 0x27e429c81310f3a 0x1e0c1ac8d7916f6)))) (q (q (q (w 0x22fc45e8b3d15c2 0x166c27189a50c82 0x283c2f2874715ea 0x12645008a050af2) (w 0x24ec2c484b10bc2 0x10b446381c08263 0x35e44fc82e507ea 0x1e0c49d89a506b2)) (q (w 0x7ac4fd81d31306 0x71449d81e9123e 0x12c42f0858d0262 0x15e43a38af50bca) (w 0x28142c48a0f1402 0x19044e28a068263 0x3a04092898303a6 0x1da43bf8a0313f2))) (q (q (w 0x24ec09887610ece 0x283c57a859b09c6 0x17845008a050af2 0x31da098c5890962) (w 0x3f9a098c1310a12 0x4c425885c109e6 0x160c6818a1083d3 0x19043c188bd094e)) (q (w 0x17244b0891f03c6 0x15cc3a387670b36 0x94c50844a7940a 0x2dec1ac89f91a06) (w 0x269425387311276 0x78c3208783117a 0x258463b850d123e 0x1d9c271859b0b92))))) (q (q (q (q (w 0x15cc2c48a0f0e8e 0x2cc450181e9140a 0x4c684d91670262 0x12c40988b431fcd) (w 0x78e3f38f9e8263 0x2b7a0f4c5fd0c79 0x135426884a795ee 0x13461eb8e988953)) (q (w 0x416a26ac6fd0f75 0x20647cf45118afe 0x1e443ef86c7049e 0x1eda127c51b18ee) (w 0x24ea29cc7bb0de2 0x2cc43238a011eca 0x93c50887630a36 0x3fcc569424fa136))) (q (q (w 0x37ac4d7823d2186 0x341421b89f91712 0x2dec1ac87ed05ce 0x119c741824f1276) (w 0x26948b3909b0eee 0x93e28d8c771662 0x388220cc6110831 0xbac3c645598ee6)) (q (w 0x1b3431085588b13 0xd6488689f88ab3 0x2b3420e86bb0796 0x1d8c45e8b0d169e) (w 0x17865988a008b1b 0x17962b985791406 0x397231ec7731b49 0x1fb43b9863d141a)))) (q (q (q (w 0x1cc62388fbe8de3 0x1dec183811f068d 0x16ac28a8e048eff 0x1e762e68fe68f1b) (w 0x14f20aec15d1b99 0x4458e453d8fe2 0x150c13c85989033 0x231e393859884f3)) (q (w 0x410248fc15f1b99 0x1e5c76549af8e8e 0x106c1ec903295a7 0xf660f58385206a) (w 0x307a57ac7df1db1 0x1e443eb8ea3056e 0x2c760fe865095ef 0x2d0e3ad87df15ed))) (q (q (w 0x393a3cec5c10f39 0x105a5a2c4570db2 0xa2c8734b4996ce 0x14a40944b5986e2) (w 0x1dcc30885611a76 0x1ca439280e496c7 0x5963b3816481cb 0x2d964a380d512d9)) (q (w 0x162a0f2c1e5200d 0xe5c4b5452b8a56 0x11c46ad458b9462 0x149c6244b678ef2) (w 0x2dde1cb893096e3 0x24fa036c77900d9 0x7444ac467b8cf6 0x2e660938d449703)))))) (q (q (q (q (q (w 0xbfc6478a571019 0x39c0769176901b 0x251400e8946973f 0x279400e89e69747) (w 0x24a40ea89909753 0x309406f8c6e97b7 0x24ec6b9896097c3 0x40a25f9ca0f1402)) (q (w 0x211c40f843f0882 0x12b414086c511c2 0x133c2c0829f0dd2 0x10546268d6f1c22) (w 0x21cc4828d8f0f8a 0x21445db8815161a 0x1e1c3a3879b0ec6 0x41da21fc39106be))) (q (q (w 0xb2a220c5c10b9a 0x1a344b842cb81d6 0x111422184828d8b 0x114c28084868dd3) (w 0xa1e1b5828691c3 0x1c2bb8a5b1f19 0x26dc659842a86d7 0x2fe60878007003a)) (q (w 0x2fe40fc809d1319 0x15dc3b38a4714f2 0x38ec1ac87eb000e 0x291e00e879b021e) (w 0x74523836b1461 0x8041bd436b800e 0x369c69c89d086f7 0x1efc523cbeb13a3)))) (q (q (q (w 0xcda606c88117f3 0x1f6219ac335217e 0xfdc75b87e90c22 0x400a3ecc77b201e) (w 0x2dec3c14c0f86c6 0x1054140879e982f 0x41ac8b84395872a 0x2d863ae8b609843)) (q (w 0x43425a9c7e316a5 0x173c3684c258b9e 0x2c1e3f48b068da3 0x379a0a4c75d0291) (w 0x1d7c109406180c2 0x2e363af8b8c8427 0x24aa504c6131411 0xc240ae492b8c16))) (q (q (w 0xc261f98bd082bb 0x70a31cc3af0c71 0x173470d41c383ee 0x1dbe3b78ab09857) (w 0x1682020cb610081 0x1d4c34f45a18f2e 0x145e09285168d3f 0xdd248bc527122d)) (q (w 0x188425443758e4e 0x2ac63f18ca88953 0x20f2330c7df0cc1 0x1fb42d2483d8eb6) (w 0x2763b5809c8b4b 0x13b2129c77504a5 0x1ddc58d44ed89f6 0x2c065ac8b0089f7))))) (q (q (q (q (w 0x2f82253c621094d 0x1a4c1434b1b873a 0x2d862be8c0e850f 0x22a23fec6950ff9) (w 0x9bc0a548a98e5e 0x2f863f68cfc8297 0x1202097c7f1025d 0x15b459744818942)) (q (w 0x1c763a9871c965f 0x43ba406d0851019 0x4444e94c0f8fda 0x34e38b80d293a7) (w 0xb022b8c7510ae1 0x1dac616426b84d6 0xbce3a982f28583 0x10a616c359164d))) (q (q (w 0x2f2c263404384d6 0x135c26d83672042 0x9ae1aa8367127a 0x2f1a61fc4ff1d75) (w 0x2ecc67d84731af6 0x42cc2634c478eea 0x2f1a624c477178e 0xddc05b8c8f01ca)) (q (w 0x11f42398bc9047a 0x1c403b84911892 0x182c7f184ff188e 0xbfc1b389372042) (w 0x131a623d08f1c32 0x31266b480ff2176 0x14542a78c4712ae 0x386413590210ade)))) (q (q (q (w 0xd9c00e8955211e 0x15bc28a8c4884d7 0x81a623c01d12aa 0x24cc26390bb0372) (w 0x38641b3902104d6 0x1f3c4ca41b9a11e 0x2aac3418aa084d7 0x48467690fc8f9f)) (q (w 0x255c62389330236 0x131c3cc90bb040e 0x6e470c908f178e 0x6e68108367126e) (w 0x1aec5fe8b0f169d 0x180c7978d370d46 0x397c49889330b72 0x2f1c83487f105ce))) (q (q (w 0x24fc00e8955126e 0x25ca587c1b92042 0x25c440386830ef2 0x201a5a7c3b112c6) (w 0x33dc51487cf0ef2 0x2d3e00e837f169e 0x8f485b82231a59 0x28a46c987cf032a)) (q (w 0x42dc5ba902a988f 0x18411e820707da 0x31ac30185709893 0x397c4b18cd7130a) (w 0x15c63b38d9120d2 0x30766c58c1d1b29 0x9ac1e586030216 0x31240688e5f032a))))))))) (q (q (q (q (q (q (q (q (w 0x1845a78c470ae2 0x2c3c1ac9021003a 0x2d3e3018c1c8ae3 0x48487e807721ed) (w 0xf2c5a789870236 0x67c85d820701fe 0x15c44d68a41099a 0x6e4810801d161e)) (q (w 0x2c3e103819e8ae3 0x67a5a7c2dd0865 0x2d3c12f8c1d996e 0xd645878bd30446) (w 0x24fc4d684cd1486 0x4232587d0211a4e 0x255a5a7cc4907ee 0x2ad2623ca2b06b2))) (q (q (w 0x1f3464f8a290b72 0x14543a5801d06b2 0x33a3e6c1c50ade 0x2f1c49ac799126a) (w 0x13c063824b0f9a 0x4b4190825f00be 0x107c211822317e2 0x425444083fd07f6)) (q (w 0x18bc5a78c472122 0x6e42b88b0f00c2 0x24d2096d0210a9e 0x1842638bc71ba6) (w 0x15c45878c472042 0x1424067441f8372 0x364433682e70f9b 0x2c3c623841f06b2)))) (q (q (q (w 0x107e81081b90ae2 0x42340ca8775100d 0x4b420f8c4901a2 0x40842b88b0f00c2) (w 0x19944a5412d8372 0xc6448186bf032b 0x337c2dc839d16ae 0x24ec1d290891262)) (q (w 0x145400e895512ae 0x4084030812d0ade 0x430463e8f70883f 0x2b8484d83f7047a) (w 0x31143f48bf3113a 0xd641b189f91422 0x742968767083e 0x107e09690210ade))) (q (q (w 0x24c479786a30f49 0x1e1c3f882e718a2 0x5cc1b189550096 0x4b42b78515003a) (w 0x5ce20f902100c2 0x35fc2dc839d199d 0xd8c4aa89310f0e 0x1afe18390c08ae3)) (q (w 0x1fc417390e50e15 0x1e968108c770a12 0xd8c2b88c51178d 0x107c0b9823d0f4a) (w 0x14543a5801d00c2 0x4b426190210ade 0x5cc5bd893e82e7 0x4b65ee81b9025a))))) (q (q (q (q (w 0x43020b9c41d141d 0x1e5c68641b9a16e 0xc1c0ac441f8fca 0x1714306865482b3) (w 0x19565e98d848ae3 0x195244ecbd32061 0x2fe45e946558eea 0x2a8434689f49207)) (q (w 0x2ad66e980ce926b 0x1cdc35082a90cf1 0x22043eb4b0f8ee2 0x3c8bb4881a0ca) (w 0x2c462d98b1097e7 0x1e82623c26f1aa5 0x13ea2c0c7890b02 0x3b7c43a86131f8a))) (q (q (w 0x1f841e88af68f13 0x2c148244c518c22 0x315600e8a6c960b 0x1acc25f4c5f94fa) (w 0xd3c3a98314897f 0x1b6c63d4c6b85ee 0xd0a36dc27304ee 0x4b45194c6da16e)) (q (w 0x1e1c6604c6f9462 0x1d4c1ce8b1898eb 0x1dcc30887229633 0x2c346d8870498f7) (w 0x105c59088710d46 0x134263ec7470f0e 0x13460ee83d71692 0x342a2cac0e90b29)))) (q (q (q (w 0xb5a442c613110a 0x1c53742d78a1e 0x2c6a640ca7f003a 0x1c4f24c8386be) (w 0x18344434c8593ea 0xbdc1a68c58910f 0x11f425a8ec4990f 0x327e2e88f16991b)) (q (w 0x32860ab85c50b31 0x283c651cc490f9d 0x29041b48363034e 0x3f6451489b317ba) (w 0x26ce4aa812d152a 0xbc21e4c3c91025 0x10c41458aff1a1e 0x1f5a178c3f7086a))) (q (q (w 0x38aa409c7970c3e 0x1d2c7d14aff8fce 0x262e17f898a9953 0x155a2b3c73d0acd) (w 0x155e388870d0bea 0xa3a388c4650909 0x8f40d8428f876e 0xa6c25e86b88363)) (q (w 0xede3f28b248537 0x121a22cc4590a89 0x1dc75d44bd80ee 0x32be1128fa0995b) (w 0x23ca4a1c7471285 0x35e47f581b100ee 0x32ce0878a0f1cb6 0x16cc4b08983147a)))))) (q (q (q (q (q (w 0x43c50785ab1402 0xd04697812a92c3 0x8f40d8873f060e 0x66472d8d792182) (w 0x153c3bc83cb12c2 0x43c507894313f6 0x1324022887c997b 0x11608581a10f7a)) (q (w 0x1144c183f512c1 0x20e445588c30c7e 0x1f1c488890d121e 0x19ac2cf85af197a) (w 0x17d43c385770ec6 0x43c507894313f6 0x35e472d40459416 0x15dc022863b0b1a))) (q (q (w 0x1162fa810f141e 0x396c65986bf1af1 0x260c1fa810f141e 0x250c4fd804503a6) (w 0x116508810f141e 0x42e3f881f916f9 0x8f420e87a516f5 0x6860878a0f0aee)) (q (w 0xf3a264c5770839 0x43c50785770342 0x1165088045140a 0x23cc09384712179) (w 0x8f4173877f1e32 0x28042be849e8343 0x281c0d08b7b1662 0x28440228a0318ee)))) (q (q (q (w 0x15f412781728343 0x280c6bc8b311402 0x1160d08a11008a 0x24ea0b9c3651b01) (w 0x32bc5e44045808a 0x1144d28275047a 0x15dc3b38c168343 0x47c1838a031a42)) (q (w 0xddc65788f31276 0x26940d08da111a6 0xb22022c23d008a 0x1148b241a188ce) (w 0x9f43508c38808b 0x426c0228a068593 0x4943128cc2808b 0xb4c17843778eea))) (q (q (w 0x1f62169c7e9074a 0x33bc158873b08c2 0xe967ac89f88563 0x1144fc84c31efd) (w 0x153c28d8a0f0bca 0x191c1d243cf940a 0x11479d89f8874b 0x11426185e10bca)) (q (w 0xf3e1e78a03140a 0x38f2238c2e715fd 0x3dfc4fc40f981f2 0x16362be85e08987) (w 0x2cc40228a5f0749 0xe9649d89fb0b1a 0x15dc28d84c3141d 0xe940228a5f1406))))) (q (q (q (q (w 0x3dfa1d2c93b13f6 0x2cc450084c38afa 0x35ac384451b9406 0x4c43ce858d8d9a) (w 0xf3c1d287f1134a 0x269427c858c8263 0x16361e783a50fe2 0x182c7f3897d2135)) (q (w 0x2694098858d076e 0x4c61d28a11079e 0x284409887712135 0x18443cc909a8263) (w 0x2694500812d1406 0x280440d89db079e 0xe943f88a110262 0x42c4c14131879e))) (q (q (w 0xe941e78577013a 0x4c402289f906b2 0xd641278a0f0a36 0x1e722c6c04513f2) (w 0x2745008983100a 0xe943f8812d0aee 0x1144fc8359079e 0x283c28d81310b1a)) (q (w 0x1144fc8359049e 0x298438040459276 0x31da098c4bb096a 0x174458e4045808a) (w 0x18640f98aae849f 0xf3e24c8ad2874b 0x12d64bb80d712a5 0xecc3ae8cf91b59)))) (q (q (q (w 0x2f843da451b85ce 0x167e1bc80448b1b 0x37c2d7c39d029d 0x179656a80448bc3) (w 0x29f434180b314fd 0x26ec1d38dad1a0a 0x1c243648a7e8167 0x16e474e43a78d06)) (q (w 0x191e1ac87470afa 0x3eea35fc5091569 0x174c43647998a12 0xecc022479d8b86) (w 0x182c30a886c8f4b 0x20045c68e528f7b 0x1f1e4ea875f15aa 0x23246de84771395))) (q (q (w 0x8e4365807701fa 0xb9c5f487c71f66 0x27543af87cf1b26 0x242400a47c7800e) (w 0x15dc04e47d9922e 0x1dc43cb87d6900b 0x206e2d68a768faf 0x3e241cc6c7154d)) (q (w 0x2f9207cc77708ce 0x1c62a487d8fd6 0x31ac09c87829157 0x165c7a9885f176e) (w 0xd543b4874707ae 0x3d92469c39105ee 0x1d9c53e48f38ed2 0x2e1436088dc9213))))))) (q (q (q (q (q (q (w 0x1b0656687c5099e 0x132e3b484cb1049 0x45da412cb450905 0x173422c490d8e62) (w 0x215e42b804488b3 0x245e54389b314ed 0x24ee1d9851b086d 0x250e17e8efd1d65)) (q (w 0x194c32c860910fd 0x16ac299487f86fa 0x260e0778b1292c3 0x3aca4d2c0db20a1) (w 0x13ac2e78fd30dba 0x183465049cb8fde 0x330c39a8dcc93b7 0x27e608e80e902a6))) (q (q (w 0x3c5c3928ebd1429 0x2d7c4fc91771306 0x107455d49838a42 0xdf40a38eb293f3) (w 0x7453a414789d6 0x2fbc5c849fb800e 0x24ba500c7970c36 0x3142501c6570a16)) (q (w 0x2a1423386110f82 0x19ac6f38c8b1d5a 0x19c8a847c18ee2 0x119c3c4819d16c6) (w 0x194a033c32d1bce 0x280a502c1ff0ba2 0x20ac7a781c503b6 0x28144bb830b10b2)))) (q (q (q (w 0xe744bb41db86a2 0x31c0e281ff10a6 0x114c2e6854515b2 0x29d40ed82fd09fe) (w 0x2a140888577025a 0x41943e08abb00ce 0x19e0688ba51526 0x76e64589cb1509)) (q (w 0x1e247bf85771509 0x214457184031332 0x26623e0c3511bce 0x3acc542888713c6) (w 0x1964737887f09fe 0x2c644bb81ff0ba2 0xd440ed8abb0f82 0x27e20edcabd05ee))) (q (q (w 0x120464981c51a12 0x1e2476f860f1332 0x29d42be812d150a 0x2af41a88de703b6) (w 0x100c4308ace8f83 0x21868258a8490a7 0x2aec42989990c26 0x17ac1a887690fde)) (q (w 0x714789865690ff 0x26642948c930252 0x1e2476f85630ac2 0x4b4542877708ce) (w 0x1f040ed8a750afa 0x76e55e832d1bce 0x1d3473888f314e9 0x76c43f886106a2))))) (q (q (q (q (w 0x76e55e83510ed2 0x19c0ed8f891525 0x19e1a8876901a2 0x76e1a887691eb9) (w 0x3a023e0c7691061 0x300a418c7730c36 0x1d342f0839d0b72 0x419442089428bc3)) (q (w 0x19c4a948619526 0x21fe2e68b7880cf 0x21844a1c41d1579 0x18bc58a85231397) (w 0x27ec55d857706b2 0x272a4fcc12d14ea 0x27e48bb81190b82 0x27ec0968abb14ea))) (q (q (w 0xd6431780450aee 0x2aa24e5c06712a6 0x2a7c7598a230d06 0x1d7c08c8ff50b82) (w 0x3da44a949f98a52 0x27e64fc8a0394ea 0x51e1d987ef028d 0x280a502c3590839)) (q (w 0x2a144fc91771d72 0x272e03380451396 0x1da44498f6514e9 0x51c55d874706b2) (w 0x31ec55e49f992a6 0x191c63283e50a26 0xd642be84b50b72 0x25dc0e381090e8e)))) (q (q (q (w 0x1ddc3ec44b592a6 0x1d7c29080d11fea 0x26644fc84b514ea 0x1140a38d351576) (w 0x3d8c2e08dee828f 0x250c317906510c2 0x27ec0968abb14ea 0x272c0a38a850aee)) (q (w 0x51e033895306b2 0x15142f580c715f5 0x12d62e684531856 0x2eac440853b191d) (w 0x419425a82fd1d66 0x2a142bb809d157a 0x1d0428985210a46 0x1da46f387330e72))) (q (q (w 0x4240e283590c5e 0x12d63af81f91332 0x1d7c6f3880122a1 0x45dc232847c8a27) (w 0x2c1c28980eb0a7e 0x2c5432685c11d66 0x342232c75f1fea 0x2efc0bf83f10fae)) (q (w 0x2eac2a39177002a 0x419417e84650232 0x3fd458a81f90c5e 0xd64402417f8ebe) (w 0xfc673880d085fb 0x2a143af85470c8a 0x12d40bf8abd05fa 0x342232c1f91332)))))) (q (q (q (q (q (w 0x3ac8bb87d90eee 0x2af417e8a8508ca 0x12d458a8ff502fe 0x7e44cc80450ebe) (w 0x3ce453a417f92a6 0xd643b4814702fe 0xf2033c06712a6 0x2e5c54f403d9cfe)) (q (w 0x1c3c83f8fe0828f 0x1da428883e50bfa 0x51a0bfc10906b2 0x1da44a983590afe) (w 0x2aea033c0671526 0x51e54289fb1cb6 0x11417ecc4901a1 0x11968a88067144e))) (q (q (w 0x15e462987171671 0x14460d880d0896b 0x47c5e483871551 0x144e2bf8de70016) (w 0x3e443b281b11551 0x254c28982c50afe 0x19c513846522a2 0x254c1b181471526)) (q (w 0x45420a3ca9308ca 0xbf602282c585fa 0x121a232c3f91575 0x115c27f84590056) (w 0x49c08f917688b3 0x144c87480d08a27 0x1d9c23242b18562 0xa41588a850aee)))) (q (q (q (w 0x1dc28842b193e6 0x289c6a189f30562 0xac41b182fc8563 0x19c513814712a6) (w 0x32b419986b880cf 0x40840a3c2e71e5e 0x51a158c5090fe2 0x51e28487f10052)) (q (w 0x2702232c6110ca9 0x1dec72883410792 0x12ec35c43c9a16e 0x14ee2338ec28a23) (w 0x1386230860f09c1 0x19364ab857d14f1 0x2016498857d12d5 0x21864aa857d14ed))) (q (q (w 0x51c284853b1df1 0x250e396834a9103 0x33c24ccc2e101c5 0x1d9453f49cb825a) (w 0x5943c149f98ece 0x17b4096842a93f7 0x1dc0d88f2c9407 0x280c22a848f0012)) (q (w 0x251a22ac8810a12 0x29a2501c945025a 0x1e0c503c5770afa 0x18b44be84729417) (w 0x30ac2e6810b1f6e 0x1fc4247849308aa 0x2204004800d0a12 0x16847d8800e88ab))))) (q (q (q (q (w 0x3c32507c7f107ee 0x3c2e085450056 0x118c4374a1188ae 0x1c242118f0688c7) (w 0x136432b81f919c2 0x2428487f11e06 0x115c5088463028e 0x19620a3c5091d86)) (q (w 0x280a211c6570b0e 0xac43a381651416 0xac60148917141e 0x118e544812d14f1) (w 0x220422a81470561 0x281c20e414780ce 0xa448b84630563 0x26dc09689ba88ab))) (q (q (w 0x25b4096896a9103 0x284622a8a02941f 0x3ec4436812d14e5 0x1fc450883f70b42) (w 0x41dc34488ec9423 0x6435f84430f32 0x16847d884a1002a 0x11f23ccc7f107ee)) (q (w 0x642218a27888a 0x297e28484a1002a 0x451a54fccf30089 0x2ad63a38aa78aee) (w 0x2aee63186c91df1 0x1fc4173843b0f9d 0x297c0148ab5126a 0x1fc40148aba95a7)))) (q (q (q (w 0x10ec2634ad98a12 0x297c5698ad905ce 0x8f46964a5f8fe2 0x1ae413782950dbe) (w 0xa41738d371e5e 0x3c746924ad38fe2 0x31e486a4ad9848a 0x19f403d87290022)) (q (w 0x25e257dc779090a 0x15dc2ad80d5156a 0x150406280ff228a 0x1141838cb11e1a) (w 0x19cc6ec849d00f6 0xa6457d845d08d6 0x36e435c8271052a 0x17ac21181c50a46))) (q (q (w 0x1de459285930b22 0x2b4c0148c6315b2 0x1fc42e0849b0932 0x1d5c6d640c58a12) (w 0x31479784290176 0x142421187990ef2 0x2c942c985910216 0x1ae2062c7f10b82)) (q (w 0x31436f870104de 0x14243f8802918c6 0x284452f84990f32 0x168456985ec818b) (w 0x29f2137c7f10932 0x14243f882e7074e 0xa428487f11576 0x19c062826f10da)))))))) (q (q (q (q (q (q (w 0x18e435c40c5828e 0x3cbc01482ff0ebe 0x252a137c7f105ce 0x1141b190e521b2) (w 0x40841738f2f04de 0x16e4534426f8fe2 0x2bac09e8bfd1396 0x1f14488890b105a)) (q (w 0x31c23183cb0f0e 0xc847188b8f00be 0xb9c14a829917e2 0xa448b86a307d6) (w 0x281c3f89025141e 0x27e40308f93038a 0xd8c02286b91892 0x3cbc35d826f1406))) (q (q (w 0x31481082e71a6e 0x31603387f10052 0x3b1456985a115b9 0x18419585090fe2) (w 0x47c36c8a26827b 0x110c23e426f824e 0x294456e80150032 0xe9e3bd832b04de)) (q (w 0xe9c4d086891099 0x4f62a78509027a 0x47c6758a5115b9 0x14241d343eb8ef6) (w 0x22b43048b24874f 0x4f429081670942 0x1fc4062877b074e 0x2682062c14700ce)))) (q (q (q (w 0x200c4e380610d12 0x9bc1e4413d8a9e 0x1fc401490251332 0xe9e09e8ef90a12) (w 0x1d04221804f1e81 0x2d345308e7919d6 0x266485b83a708ce 0xe9e09e85090fe2)) (q (w 0xe9c093811f0921 0x4b4537413d827a 0x408422a43a794fe 0x1afc4cc81b90793) (w 0x2dc43f8a03074e 0xe9a0dcc7f1060e 0x1640268d631c4e 0x6e628481b90922))) (q (q (w 0x344431689750255 0x173443f810b016e 0x123c3f88db91856 0x216c02244558926) (w 0x156e5038eec8937 0x156a2d0c0590ce9 0xa448b87472042 0x19cc17391108ce7)) (q (w 0x19ac2d084731406 0x123c28487f10372 0x6e622a888108aa 0x34dc4cc82750dbd) (w 0x1fc41738bc90612 0x156c1d34275891e 0x408401489170e8e 0x25f40dc888104ea))))) (q (q (q (q (w 0x6e444082750792 0xad464d43099406 0x25f46ea8ff50492 0x5c183852504ea) (w 0xfdc6b380f51032 0x173443f810b0c5a 0x6e41848db91856 0x3142478493027a)) (q (w 0x31603387f1028e 0x1fb402083b31369 0x26bc1428310828f 0x1c5460041b98736) (w 0x9d61b189c90e32 0x3c9a142c7471f0d 0xfa40d3819905ce 0x207c20e886b06d2))) (q (q (w 0xe2c35183cb054a 0x1aec34a837f073e 0x2cb46148aef186e 0x1d1c2bf87630826) (w 0xc260ef816d0f0e 0x9aa1c5c5f50cdd 0x17f4624838b1bae 0xe6e7ca88da8717)) (q (w 0xcb403383090716 0x1d8c3df8045018a 0xe6a184c7470afe 0x1d1c2bf87630f7e) (w 0x381c1d8896c8717 0x2024483439b9bae 0x256433483b11596 0xf262f582ff1c92)))) (q (q (q (w 0x375c1cd81f112d9 0x17d41c582e70792 0xe2e3df80670bfa 0xe6e1d881f11c0d) (w 0xa1a1e4cb3f12e5 0x2cb45778c37054a 0xfa63c381d31d12 0x31241e4839b04d5)) (q (w 0x1d1c1f4804505ce 0x115620987630afe 0xe6c6d683751a35 0x257a1bac3f505fe) (w 0x2b541ba839b8d8a 0x3be43bc8643202a 0xfa422a904507ea 0x19c20983090716))) (q (q (w 0x15fc3b1804505fe 0x312419843098e8e 0x39a4536868d13ca 0x46401a844686eb) (w 0xc9c01ac75f0a8e 0x16cc3af82ff1d62 0x1c4866438b8b36 0xe2c142836912be)) (q (w 0x16cc1ba895d12d6 0x11403383090b56 0x1f1c49a42858ec6 0x24d2184ca87122e) (w 0xa1602282851946 0x1148a28c49098d 0x16ac2d9896a86eb 0xa1614283748717)))))) (q (q (q (q (q (w 0xdd68a68c492139 0x42721f4c36907f1 0xa141ba44558ef2 0x3c12142c045018a) (w 0xdd62178b8f1ba6 0x2b5440389bd20a5 0x41944ba8d2106ea 0x26fc54b877507ee)) (q (w 0x1434384455b85fe 0x216c6b381ad040a 0x36b41d887e706f2 0x85456a82b50746) (w 0x42dc6ae823520e6 0xebc17f821515aa 0x41cc1138d2c835b 0x1ae17f8d2100d6))) (q (q (w 0x26747af81cd1e35 0x3fc544806b1c92 0x35741a087610ef6 0x42dc63687470b66) (w 0x2afc541897b15aa 0xebc0d68d2113b2 0x156c17f837f0762 0x6b65a78dba80d7)) (q (w 0x6b484682071b75 0x348480a8374835b 0x1dd41fb87e712ea 0x19c142806b035a) (w 0x1ae02282ff018a 0x8ac102850d1975 0x51c6d98dc50312 0x38bc714893b0a36)))) (q (q (q (w 0x1fb43ae80410766 0x11417f806b1086 0x1c2a020c0c500ce 0x36b41fa8e670a32) (w 0x1ac43dc85dd07da 0x1c2a035c7ed216e 0x62c14e822d059e 0x1e4c03588791cce)) (q (w 0xfb46d680e30f6a 0x1fb485b86b10f72 0x15fc2bc894480d7 0x3148a68f1f0313) (w 0x161c2b5418b8082 0x38f4233833d089e 0x1d9479081651a7a 0x1cac3ad818b0ec6))) (q (q (w 0x31403587250e52 0x36b40718041061a 0x42dc35887b907da 0x812035c0670fda) (w 0x8f423c89691fe6 0x303c82a850d0362 0x36b4358806b1b5e 0x19c3f680c5216e)) (q (w 0x1ae1f983f507da 0x1aa0c5c0611ae9 0x1ae1f9818b1a0a 0x3be20d6c02b092d) (w 0x19c3f6806b171e 0x8b63e88a7a8457 0x1ee409b86f50ced 0x814095818308ce))))) (q (q (q (q (w 0x2ec05e86710346 0xb846d688eb060a 0x1fb4733842f05d6 0x1d8c7c840bb8ef2) (w 0x41dc3468d868307 0x1e4c45486011332 0x8ac3bc80bb0e6e 0x1fb40358b8f018a)) (q (w 0x143405040bb80ce 0x1c241a581a900a6 0x90c21d873f0576 0x399c3bc82470d96) (w 0x341477c82d50fda 0x2864558a7c80a7 0x19c05d806b00a5 0x1ae2be8a6a80a7))) (q (q (w 0x341416a814b00a5 0x19c020830d0176 0x27f449e40538316 0x62e30e8fe28297) (w 0x97a0d4c60b0fad 0x1cc2115c28b0522 0x7fc16942478246 0xa462299076850b)) (q (w 0x357214ec6131f99 0x144c48642bb880e 0xa3e1fb828e85a7 0x19fc56880490d79) (w 0x15b42fa876b194e 0x24cc0f889308093 0x18fc32085f70b66 0x1d4431b42eb838a)))) (q (q (q (w 0x5ae0b5818c86eb 0xde62ea85c5001d 0x19621d1c1d10bbd 0x65a1d9c42318c2) (w 0x161c16744798752 0x36fa28ccec31e96 0x2d322adc96b01da 0x15b44b0426f84de)) (q (w 0x744d987510a2a 0x177e2eb8b1e8b43 0x12122fbc2990d71 0x12be24180fd095e) (w 0x1dbc29880250091 0x24045708b0d16a2 0x14542d5875111f6 0x962fa856d06ea))) (w 0x3eba024c4cf1835 0x1c4c643758da6 0x531803a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,4685909879624235917343),(3,16980287575),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,16979255381),(15,64877092053033),(16,874013476276339404279480786949),(17,314474552821352054828417941533),(18,943348697942427512466863464503),(20,139103321989303),(24,140202431144134),(25,7674732831760427630725),(26,66498779207022258014027910),(28,139649050722388),(29,1153060607929073883),(30,32156827529097479677573914751141049943219153084436),(31,77380587633871626173907101),(32,106115153920052),(33,18611342099260499994968268333807779889),(34,1474612),(36,2271904730338006225373277352116270),(37,16108011544),(40,13960249479),(41,1144053406526529648),(42,5172583969358076896419974768468118),(45,122060220457095),(46,7932847631706153353351),(48,12953395363),(49,815204864639705113),(50,12885827648),(51,16107708528),(52,9335034403677772824780),(53,1008922871206715417),(54,8523251546600273862791),(70,389300641935232441916208542080267184160785),(71,8265145769249046364316),(73,4422080338314117699579800034803847),(78,4685869359321949069343),(80,16980295780),(82,673467491848248150193405566990),(89,633901773564549397148511739990),(90,8301791526421677801502),(93,76776124467328344084725872),(96,1491011),(97,96718751334932021088870425),(98,123708011634800),(100,7181353014),(102,626471413245598849251845357727),(103,9408924972110761820336),(104,1966310),(105,945896811412502722554310058062),(108,1148538315798208669),(110,92917926658064),(112,8265145769249180598430),(113,1153054009516753069),(114,1148552611329007782),(124,130857387671767),(125,130857387614374),(126,130857387475110),(130,756669614490558504),(133,1085491220019945631),(134,14647012062339038109700),(135,139103724535895),(137,132506654990502),(138,9371954918371362455710),(140,120960574726291),(150,15100207189),(151,72846082535908821832040607),(152,42540448193911744624545392785794638017),(155,1153060608063275196),(158,72846082635001209854288004),(160,131953609867317),(163,9335137989766461972661),(164,139100368953408),(165,55010736915379952298672181),(166,1144019871287582878),(167,1387141674270367764),(168,5152341173534926836467689682354326),(170,531480287272951833),(172,8080498149338322731155),(173,9039904516195933970589),(174,968376734893375635),(176,1966183),(178,17047404663),(179,1108009217821393103),(181,4482878044082744748514611005898892),(184,131956831944768),(185,572020930256576553),(186,93090719456954875036049437),(187,1139543211977121997),(188,5172633493307947841262007134445718),(189,1139534415213011077),(191,572010482681241625),(192,1139528366354497600),(193,69824894378009),(196,14227873881),(197,8228216244057733849112),(201,7564052382712339865754),(202,7315169304),(205,12885745728),(206,1148541614467727558),(207,15436611648),(208,9408879927316113047702),(211,11274756136),(212,9445881510652964200638),(213,77379554490082915784056983),(214,7637681711578803675270),(215,557121078272726585324201902213),(216,1040437629076971656),(217,1013430876330262687),(218,1148544913740849359),(219,122607224676495),(220,940927521831035310835316924436),(225,8301967182756440096913),(228,139100368904339),(236,8265123246852460290144),(237,563003285439963189),(241,9408965510005369061569),(242,309521886338924840862033125405),(244,314474552489432272435614580767),(253,7121298999746992775313),(259,1040435979809628329),(260,69824894476341),(261,224307217989731),(262,216060880781411),(263,14832672917),(264,572003885678764057),(265,117110136397852),(267,11437512784544503603222),(270,1008926177124515936),(271,93091014645394101443641389),(272,10773348923201055662084),(277,103915460042918),(278,139103255052384),(279,98967590576260),(281,69824693051417),(288,855784546259615879),(291,1040449725516734599),(292,1035923583082487942),(293,1035927981531652230),(295,8302034749398522765457),(296,127007485730952),(297,9408924972108614131874),(301,117111143178387),(304,8302034746649542385821),(309,15436333086),(310,1806001728584532012),(311,69823399128566813185818756),(314,563003283292266521),(316,340322912878049595222002457726033773895814),(317,14227923028),(318,102266259734690),(321,76776124611458376238514308),(322,631423777828900811304695251101),(323,32945590051500394952376348),(327,77380661434358718149353645),(328,8043739796120913903656),(333,16913375373),(334,9445872500154502996125),(336,1148557009174143191),(341,76473413541207702985154729),(342,4868293345967529398097962876371080),(343,77380587593326032837787810),(344,7896161296496068067353),(348,131402243891334),(349,1148544910854865071),(351,702640713216827416),(352,1022608294668062850242853929047),(353,63777580671032),(354,131954348843189),(355,96716463925153882997776413),(356,5172618633494152180603390147264674),(357,959366236432547864),(359,132505782591621),(361,72544072541029185182908548),(363,72846082454832482526281868),(365,6383334645262242160775),(367,62870046294216368882516103),(373,7139886074004428508420343390142488),(374,1013431976714281105),(376,5192928282312656385221114383827088),(377,2576175541549805776640902447751193),(382,131954348843060),(388,1135024766795030652),(389,11363757329598631878681),(391,73751411787505796151033880),(392,11363464596172608667668),(396,309512818362206001125912772628),(397,1153060608666992819),(398,1148544913673740501),(399,1148557009375518910),(400,103366241058964),(405,1013428127551381666),(408,15436775508),(409,96768634462341),(410,51513548157273642612160143723340152838),(412,6715317457704702353462),(413,115457101795695841719476255),(416,104465886920854),(420,106690950460167170545598484),(427,531488533610160169),(429,56630755106872),(437,76473450461724038123675673),(438,262474118076930293647676858374),(439,130870721258093759498174490),(441,954827997893296153),(442,9445881510652964102334),(443,1148536116775149727),(444,1013431426018943109),(445,9445746393866841890961),(446,1153045214095073440),(449,56498437090246746967971531993240739860),(450,96718677547955176494858271),(451,56630754844697),(453,954848891298914397),(454,419276395221449458094800193338749927718916),(457,693275741587137331949958537238),(458,7708107968796210795440332832440365),(461,11275567132),(464,693275741697817789794676277265),(465,21103847425351937720198863931641634836),(466,9408852904619977990301),(467,1035951623716372582),(468,851279847053607069),(470,1139514621251829917),(473,77379554427031419408850968),(474,1085469776657326242),(475,1148550411231936732),(479,1108007568553976006),(480,14227767337),(481,7084410015749225414812),(482,5111711971772587458231506138464396),(484,15436316700),(486,56630754943029),(487,77380661402831324217852123),(488,134705074331846),(489,572020930055176217),(492,29231426687488808817556849196952186265974580961305),(493,69825498357785),(496,8302021238599640678559),(500,563014830513266713),(501,8302003219251651166355),(503,869299742987010207),(504,131956295262421),(508,68727396302904),(513,11437553313092724842521),(518,5192928284428498061084938158391454),(520,1144019320927789214),(524,77078356133924276428005582),(526,69827377692728),(527,1148550411634614491),(529,1153045214363517088),(533,14228455508),(537,16107700288),(540,77380144857966262831538351),(541,1153054011261837488),(542,67103020796430335752749201),(543,93394205601230858849075253),(544,8302030245798761267240),(545,887298196832829572),(546,896305396087570564),(547,950348591616016516),(548,124804368744580),(551,8892407130847169839230),(552,1319609671501783044),(554,135804719915104),(556,123709353992325),(557,116561924366468),(559,117659019386966),(561,1144038014773264510),(562,633902378027459205012183679138),(567,999917328669073543),(568,9408924972109620846761),(569,1035945575865442438),(570,14362222678),(572,544748327599101491687795622028),(576,8302016736099391078512),(582,15053020595190753755202),(584,923326993851793540),(586,16107880534),(587,932334193106534532),(589,77077913330981370321977396),(590,986377388634980484),(591,69825767079992),(592,119860593524899),(594,12214280245),(595,9445881514500583710918),(596,1153061706769506511),(597,6752310062980900307046),(599,8523377655635371950215),(602,29319919496377373091422237),(603,138554371514540),(604,126458064961577),(606,114362364010629),(607,72845898136035275568423052),(608,8855301950424768430248),(609,562996686424039449),(611,1884184),(612,572025877991718937),(613,10367466520280595619862),(614,105565330546713),(616,2576168110281206163007028504797209),(618,636377653975247134263221035196),(622,1139543210634780829),(623,990909030036832393),(624,8781663607213365256334),(626,711647910324084761),(627,77380661294713593589498018),(628,864777999537676313),(629,1153060607929049303),(630,76472860107361394892087380),(632,968374535534575763),(637,8523395679379462021252),(638,132505044304008),(643,72845344589573134576918664),(648,138554371711148),(649,1080982120351064196),(651,968380035039117471),(652,73753367331555736647417989),(653,9335137974922249642146),(654,117653516001333),(655,14757800630218742456338),(661,74357940935342691024519315),(663,134702926586022),(664,139098824826910),(668,76473782561672966346342588),(669,127008023117957),(670,8892344070555909496992),(674,120960574849172),(678,1130537661654278292),(680,633901773896536665357279469592),(681,628950012817080541043446350017),(682,12617996333166656798742),(683,103367843577020005286076438),(684,1148557009375387855),(685,7822234720708013490204),(686,114362498080903),(689,122060220711062),(691,1108010317332922518),(692,123709488226454),(696,9445746396065931976861),(704,14020088509750731038780),(705,9408924972110828724393),(706,14757823148216879308818),(708,77380144655278989489971345),(709,7822284264151601283133),(710,42540427933790804815619321815931297954),(711,628947897159989211547749826710),(714,1098999269652930707),(715,11437553318590417379350),(718,106389051204313617334009887),(719,9408924951215812640820),(720,1531277205459083284),(721,16980295843),(722,76473561187221734990135458),(727,11363757329598631878676),(728,126458199867478),(730,1376359),(731,1040448073497747591),(735,819742003734659205),(751,9445872500154033217681),(752,4612235504314862706717),(753,74356280534697629862477956),(754,869298643609600052),(756,116011228913830),(758,14362673238),(761,126458199318614),(763,138554371571901),(768,1108018014988288207),(771,2150173131189928875084353894891550),(788,138004683088070),(796,9002880402216092803241),(798,77077913330993465621053602),(801,1040432131183337631),(803,309510701782655860308499996697),(804,999917328736501895),(806,139652204839001),(810,77380661380303427321823394),(813,64876890841141),(814,1884387),(816,77078356138425126470738101),(820,968374537145360519),(822,15436529718),(829,105564391022616),(843,77078356138405333248000157),(844,5152358504997413012671081212993682),(845,1013431976714305681),(846,138003139313814),(847,1711436585125765173),(848,1148555905367113890),(850,92365487022120),(851,14020088513050473570349),(854,13429734148748914294828),(858,116559507660884),(859,131957301805228),(860,138554371571884),(863,9408924972110761697442),(864,285857938298936282707408083334315654616395251412582444),(872,1139532216055480416),(876,7932987261437885997188),(877,5172633491494854327308035040927906),(878,1153045214430683343),(879,1144045712428351662),(882,8523220018653901873302),(883,2576175532481275687022846613389334),(884,729663413110751364),(887,1148557008301646014),(888,631425893596731163034531668130),(893,108312969576589),(895,117111747141780),(904,114363101937799),(905,122060220711091),(910,126035128795207673676472356),(913,1108007568553951367),(920,1040449725516660871),(958,74357129229031411410845828),(959,118209782268051),(962,77380587521267340965838872),(964,77379775864526447605727391),(965,106390084249006641569308697),(966,37783285731455555479003161),(967,1139528367697477686),(970,1153060607929049247),(974,9335065932723589333078),(977,11843381719552337100862),(978,139101174472756),(979,2576158208877581997968002529034272),(980,4686035998006323879967),(982,9445818463005819134127),(988,1153060608667254972),(990,9408852910117939150934),(992,436895896857665589),(993,963857191810539654),(996,1720444884026638398),(997,1589840494832894014),(998,1148550411634614448),(999,16913318012),(1000,139103254085719),(1004,9076811512392852275335),(1005,1099003118413848724),(1021,631425591586592153365460287678),(1022,33854018585804027250196524),(1023,93696436745360301518741529),(1024,73751596254952032952402068),(1025,15503482966),(1026,116558702256156),(1027,74356059200793093166407842),(1028,122060220588179),(1029,1842008532686258180),(1030,74357940782199410422628500),(1031,15384998937023700566036),(1032,309512818362206001126114238484),(1033,9445881518898898518175),(1034,3547445),(1035,314465182133594509959883964448),(1036,98966516703367),(1037,9298113844446847803421),(1038,3481873),(1040,9445881514501254865094),(1041,2211045119104011747347490360803356),(1042,69823399142072114509791368),(1044,1013431975707672733),(1045,3514649),(1047,4649138005708648972312),(1048,140202431144086),(1049,3547421),(1050,1153060606586691772),(1051,3514655),(1052,77077913371531361771774111),(1053,3252517),(1054,77078356093389130196861087),(1055,3186983),(1056,1153045213960839328),(1057,139101174259764),(1058,2150173130585465956269840052797468),(1059,14499618272979467206722),(1060,1783483730447679532),(1061,14362001449),(1063,1842030525603495980),(1065,38388006882151508784439321),(1066,77380550699843932397101228),(1067,9408969986661927780404),(1070,93696104744499372399779865),(1072,138552693194841),(1074,3547447),(1075,37782916774056632907137044),(1076,1153054010859307168),(1078,981902380337037398),(1079,132506252263620),(1082,9445746393866908999839),(1085,3547457),(1086,9335137992517187403981),(1087,123709353992340),(1089,14647120165776485146642),(1090,9445746393866707402911),(1091,9445746396066267529375),(1092,3285353),(1093,8264843959344669401113),(1094,9408807852129016660127),(1095,126035018231867610875183154),(1096,130568490055422470280331314),(1097,1013428127954018461),(1098,127008492937426),(1100,756685010740740136),(1101,80273342496868),(1102,77078097640790622163222690),(1103,9335151509363181977757),(1104,4503148070659668846165739286274198),(1105,9445872497405590012092),(1107,2287643992258964013076),(1108,76473819441644813566705826),(1109,16979361879),(1111,119860593524849),(1112,633902378470275652120437309614),(1113,1148556459619655887),(1114,2535593373953062369972965936988182),(1116,9408979012556504359093),(1117,954843394345042004),(1120,5172633490890096238072543470485671),(1121,3514721),(1122,864771401797632064),(1123,9039904516195934159002),(1124,1134987379439861884),(1125,1143994578694602878),(1126,2576175539735826751410799204818976),(1127,3449189),(1128,990909030104334517),(1129,38388006751547119590645782),(1132,56825896815999337094086801),(1134,2271899778577775274351287710793772),(1136,132505447014536),(1137,657599221734236213),(1138,963850593599782998),(1140,819735405523927094),(1142,1035908187637710950),(1143,80273342496792),(1144,1008886589873487968),(1145,522464289777704985),(1146,77078245471472032650027189),(1147,657604719426961424),(1148,1153060604975915181),(1150,314474553264218049226603929629),(1151,9445602257235269116061),(1153,140200551833772),(1155,711649014467035166),(1156,14362271844),(1162,5756032705080064180249),(1163,138552828133500),(1164,314474552120375780576875241489),(1165,1134992872366907445),(1166,9408974489714014150812),(1167,8080642276071874658451),(1168,6752301057431852613767),(1169,9002826357370625622153),(1173,140204712927451),(1181,77380587593311189430714528),(1185,9076901570639692087446),(1192,1139540463197888669),(1197,309521886338924824917369618461),(1200,841837009926003066741801500692),(1203,127008022642835),(1210,1148524020133961863),(1214,9408924972109419520162),(1217,8855437072709656502429),(1220,93697322468302865973043250),(1221,968374537346662550),(1227,14362140758),(1228,1153054009516892333),(1231,7859128224801036189853),(1233,117653516066873),(1234,309514329519480519412582621209),(1235,7674566198024459092103),(1236,309504657153562302308401053728),(1237,6936696433976968110220),(1240,21103847425351937794003856275733348372),(1241,138546787311701),(1244,9408979020801700700329),(1246,9445881510650816422063),(1248,74356059173766546995822742),(1250,106692315721923597861298232),(1252,64877696032793),(1254,131406069620886),(1255,9445872508950931800237),(1256,15503483006),(1257,1906764406486374106452736260382740),(1259,48384350552117),(1261,9224385467181551575197),(1265,4686035992508094652447),(1272,9371914363979785339006),(1276,15436791927),(1277,1144031960881627192),(1278,4612122914324849532953),(1279,1148541615004549255),(1280,631415919036265032420110344324),(1281,123709421158424),(1282,572025878058819609),(1283,117661971980313),(1284,1013428127954034847),(1285,7896161291547661762585),(1286,77078356160951919358484642),(1287,1013427578130890780),(1290,995412629462950021),(1291,9445881522747256512685),(1297,1040455223410835663),(1298,93091900318794869966807076),(1302,849265253923603832262216835094),(1303,77380587633871627583455436),(1309,8302021239699487768724),(1310,959367336615452819),(1315,1335422),(1317,314471832406347149468475039769),(1318,1085463728806232199),(1319,48384350527513),(1320,1108009218089869462),(1321,77078356160951919358419106),(1323,9408663734191759048854),(1324,314471831225602389870454898708),(1325,1736821),(1326,1153061708514320560),(1328,1085494518890553540),(1329,9445881516151260635312),(1331,959367338091946117),(1337,981901280825409620),(1352,9335178533710127866013),(1358,9408924968811890991249),(1359,77380144655275139454468148),(1362,9002997513400737833108),(1363,63777513340953),(1367,8302034749398522790045),(1368,77078356151944722653913250),(1369,287221736446443472858439196697),(1372,2576175539736011340464121482543136),(1376,2393485283571957786742675004956694),(1377,64877092315192),(1378,123159665344601),(1379,99517413433477),(1380,1107989974220185750),(1381,846776247090651269),(1382,14093884498194169839678),(1383,14093884498192558907423),(1387,106390084249001693230137369),(1389,77078356138419626764943519),(1390,981902929958592674),(1391,1148536116574019782),(1393,3383607),(1394,39549218329123434093208235383017644040),(1395,1108003719927685270),(1396,14093884498192760234015),(1397,3416445),(1398,2535588435190149223542019976560672),(1399,2535603292888878138225496202870816),(1400,7564052382712138514580),(1401,130857387319462),(1402,1148557009375371469),(1403,633902378470275654318923940002),(1404,1148538315932745878),(1406,2576175539735826751410799204630559),(1407,9408924972109620846768),(1408,9445818447611515347106),(1409,9002835366219214913669),(1410,2576098772038406225591369034096662),(1412,9445881522748330311893),(1413,1148557007496159389),(1414,3383679),(1415,77078282337941328869294242),(1416,2576175539736011317931827882352669),(1417,1098995421160833157),(1418,117112082702469),(1419,138003004956805),(1420,93091900048575593386844185),(1421,4612082381927599218717),(1424,2535603292888877994092713793224736),(1425,9408947493956987871391),(1426,1153054010859307228),(1427,572020930189393945),(1428,1148557007965921461),(1429,2393564522011669832017055712542742),(1430,2576168112700718175857000131002400),(1431,37782510954693660795731988),(1433,633902378027486230457500319903),(1434,7084369465202650300469),(1435,2548021),(1436,64877092077621),(1437,1148518522240098454),(1438,3416405),(1440,8302003224201131188381),(1441,631425893670518139329705582754),(1442,8523364153084907806882),(1443,8338387735761333321752),(1444,14130498728526183071776),(1445,9408965512753745240223),(1446,127008023134358),(1449,1148557007093506231),(1450,12986944728738130567197),(1451,3514709),(1452,105016045478050),(1453,14093884498194169970750),(1454,9445881522748867313852),(1455,122060220391559),(1456,10330559516384411435016),(1457,77077323003648562936660102),(1458,963856087936049173),(1459,1040455773166428295),(1460,9408979022453115945148),(1461,15033229408),(1462,132506252263560),(1463,9335151496718194344093),(1464,76473634987712128990503090),(1465,135802303979668),(1466,869296994543542434),(1467,702630265709109272),(1469,105565196328985),(1470,1153054010859290784),(1471,11806776492014082392096),(1472,5829873724570430832665),(1473,139102919499972),(1475,42540448154296152099453737660669501601),(1476,9335137992516516233392),(1477,1098981675319402643),(1478,117110606307475),(1479,9445818439365111021737),(1480,968383332164452484),(1481,631407152995754114171500994708),(1482,9445872513898734330044),(1483,64877964755000),(1484,1040449723704950919),(1485,9445872513898734166197),(1486,12544200349672429617172),(1487,1080963426908545158),(1488,1139531666433941652),(1489,139102583947288),(1490,53330005368857),(1491,1139543211977056432),(1492,1139528367697362984),(1493,1153045214564942031),(1494,5906030645),(1495,93696104730988573517668377),(1496,139102516387987),(1497,13758939272),(1498,105015844151461),(1499,3416373),(1500,9445872508950931939516),(1501,9445872508949925167261),(1502,84931318742799567664070676),(1504,1108003719927292039),(1505,117111746961555),(1506,925720),(1507,1966104),(1508,8523220013705227059332),(1509,1071983718196240553),(1510,64877092151349),(1511,1139511323186667668),(1512,855784546259771542),(1513,1148522920622260386),(1514,14130498728525914570784),(1515,107598678076769737554296856),(1516,1134960438653132824),(1517,8264852992934283845665),(1518,5839167544),(1519,1153061706366836926),(1521,1004416529646256264),(1523,1148557008301629628),(1525,1884323),(1526,8892402623948336406704),(1528,869294245496037512),(1529,8855419053362740609158),(1530,633902378470253114877692625053),(1531,118208439959606),(1532,2089123),(1533,1085473624411127944),(1535,3121461),(1537,11400650854583918886972),(1538,2535603292888287675761057945911316),(1539,117111746961556),(1540,14020520895449146540148),(1541,1884201),(1542,140200686117036),(1544,2576175539735826751411898984890400),(1545,127004935749767),(1546,1108003719121903763),(1548,86867928686625),(1550,864782941971464232),(1551,9445881522749001547998),(1552,16108011688),(1553,1098995421161300116),(1554,1139534415615606868),(1555,1139514621721690274),(1556,2535603292888472296343975930331168),(1558,572020930189385753),(1559,1139531116677685405),(1560,93696104730989123407880230),(1561,995408230879887496),(1562,9002970490153370960005),(1563,2576168112700238546999185020272672),(1565,314474552489432276835339001887),(1566,3514711),(1567,123708816556165),(1568,869283245211238424),(1569,1139511323186667653),(1570,9408852893623184072861),(1571,1135012671898640540),(1572,1040437629077069993),(1573,102762273731957281459183645),(1574,14020097521899197399100),(1575,314474552489270129104798400543),(1576,631425893670446080635820359842),(1579,7932964725840985636894),(1580,2352920464969264934159934936055828),(1581,77380144857956366622785709),(1582,1153054011731607725),(1583,139102583947364),(1585,9445868005352512553164),(1586,19275672138467955724196192034754838548),(1587,8117414155484147056661),(1588,869298643609600157),(1589,93091900066591091609247764),(1590,74356059173768746019111074),(1591,1013427578131185728),(1592,7708157486397560741648699153154068),(1593,37782326460230225082359833),(1594,14020097521898996146268),(1596,1098981675453816996),(1598,328066765209693651387346689078954278977568),(1599,8523395679381877997718),(1600,139103657705574),(1601,4612082381928203198493),(1602,756672912958324776),(1603,287221736446443472858439221268),(1604,77378373722804218773110941),(1605,5838905369),(1606,121510263652550),(1607,1098977826827509908),(1608,93090424309049696622772249),(1609,314463369482712331315556114457),(1610,1720444882952634419),(1611,2793753),(1612,9335065932172424028328),(1614,1139534415614607388),(1615,123709353599109),(1618,9445881522749001547966),(1620,531473140246126647),(1621,129359674799147903906914324),(1624,75566940623001156706558099),(1626,623995531359238162279860240532),(1627,8523260544995784310824),(1628,76473819180408546650243222),(1631,38388006895680449608409117),(1633,1108007568553975958),(1634,1144036915261579422),(1635,8302025743298779676831),(1636,1098996520874180756),(1637,75566940623001156840734867),(1638,14093884498192089227295),(1640,1153054011731583152),(1641,117658684211351),(1642,77378373754332164943773841),(1643,819740899793092629),(1644,954848893044170884),(1645,17047617662),(1651,1108009218089869510),(1652,1153060607526084765),(1653,118210789040275),(1655,9408965501208202059959),(1658,77380661420849020926410911),(1663,995397782700515474),(1664,131953609973814),(1666,1139516821281816738),(1668,1153060607928934560),(1672,810733704968315012),(1673,16107503640),(1674,77075699505508196780597405),(1678,38388006855147505353941023),(1679,335896),(1680,1148524020133937318),(1681,103366240837765),(1683,466985),(1684,16913170549),(1685,9408924972110560551080),(1686,1085473624411127972),(1687,1108012517093875847),(1688,2535603292888878115704199061323844),(1689,77380661366797577248817318),(1690,123709487833223),(1691,1153054011731746992),(1693,1148541614467629206),(1695,633902378211913112409670434975),(1696,16107044905),(1697,1966121),(1698,1040432131183132807),(1700,9445602263833748308143),(1702,9408663735841026490518),(1703,314474553190408551085539557407),(1704,114852565098911130903347229),(1708,1107986125795221654),(1711,12885426217),(1712,127007552766087),(1713,1085494518889906311),(1715,1148524020133961878),(1718,532369531816794499237045960839),(1719,14020088513050138124341),(1720,116558702747783),(1723,9076667379610442629270),(1728,69826773712952),(1729,9445881518900173586611),(1731,119860593524836),(1734,11275640973),(1735,1720444884831944766),(1736,16107618358),(1737,16913399932),(1739,16107864148),(1741,2064501),(1742,9445818456959444811983),(1750,1085473625552068770),(1753,1098981675319574661),(1754,9408979020804250935458),(1755,66497856869820221669744788),(1756,1085491219550183581),(1757,17047027838),(1758,7859209291242790887558),(1765,116556152111160),(1766,7932901679850289528979),(1767,968373436358566035),(1768,2576175540340474259280834415018016),(1769,9408924972108614082722),(1771,968380035039142047),(1772,66498779337645340180627590),(1774,38385793119740276307787798),(1775,633902378470167539337812926622),(1776,2576106208444534865831480120311828),(1777,157906306158329487247986210662206088093716),(1779,1966243),(1780,1148557007630377119),(1782,9003002017000365400221),(1784,936862535100989575),(1785,8523188488508103868440),(1786,77380661434362020106969276),(1787,140202162667727),(1789,981897982156210240),(1792,7674638256169058181253),(1793,1148557008100139191),(1796,106389641527145573804253216),(1798,767558489956262898957153460249),(1803,14020088509750529458235),(1806,572025877857501209),(1809,118211594346631),(1810,9298127387684947132540),(1812,1139516820879220884),(1814,9445881522748330090677),(1816,9445881489759759950000),(1819,139102516584605),(1820,1720444882952659003),(1821,134702322122836),(1822,130857387704535),(1823,1148550411634622679),(1824,1085476375001964680),(1826,990910129817165981),(1827,108312969494662),(1829,17047142519),(1830,14362787959),(1831,127008023158934),(1832,968378385771700374),(1835,9408965504507206557855),(1836,623995532539951397781544075412),(1837,68725987008568),(1840,9076622340864584368191),(1842,124826276771579287373799446),(1848,127008492937429),(1851,1153027619290603581),(1852,127008023117960),(1853,114852565098911131977351237),(1854,8458074326609085509640164817412178),(1856,1108007568822427798),(1858,77380144799411770892746909),(1860,2576175539736011340464119670374431),(1861,65894242622850078675615876),(1863,9445818456958437687455),(1864,77380661402830224773333190),(1865,633902378211998707190869541023),(1866,1108018014988132518),(1867,64877024944153),(1869,1148536114761867423),(1871,106390084249006641368006681),(1872,106389051190801168647585809),(1875,8154415732221310812292),(1877,1967626490880917445407372778569736),(1878,1148557008704381135),(1879,9297978721614351212598),(1880,959366236432547868),(1884,118211795656837),(1887,116561521213572),(1888,132504439890055),(1889,13960265861),(1890,116562192859334),(1892,2352999702804366491168061698342932),(1895,936857587298787463),(1899,122060220211335),(1901,1040455223410417811),(1902,7895918079571503816727),(1903,127008694296791),(1904,7674638256168252850309),(1905,1013429776952729733),(1909,37782658488101757654376473),(1910,63778587344952),(1911,436884901674262553),(1913,2576128490155799620174094440783916),(1915,981886983952621719),(1916,1884328),(1917,522474187529920537),(1924,16107503656),(1926,132506252247176),(1929,123709689569415),(1931,120960574529669),(1936,17047535735),(1937,531488533610160153),(1940,9002826357370625622148),(1943,1153054011597529264),(1944,954848886466486293),(1946,1108003720128938134),(1948,64876890751001),(1950,1040432130579267720),(1953,64876890726425),(1955,63778184683576),(1956,74357424264358147099312296),(1957,1098999269653364869),(1958,9002898420463094104198),(1961,2393485284176568275008928950255638),(1963,9445881516150320775343),(1965,53332153114680),(1966,563014831117606968),(1970,531488533408841753),(1971,46733002727449),(1973,871547570167862407739535269919),(1974,864795044384989340),(1975,68725315657753),(1977,1139534415213011140),(1979,1153054009650970799),(1980,1040432131183288470),(1983,68725382774839),(1984,68725382766617),(1986,9408663734191356371094),(1987,531488534214148121),(1990,63777580523575),(1991,1139543211977195740),(1992,64877092053017),(1993,72846082535909922618753184),(1995,563003285574262839),(1999,9445881521099398504670),(2000,92919873962117),(2003,130306356674758),(2004,93090424349583742737989661),(2005,1148522920622260288),(2006,131957301747884),(2008,9445881516150522241214),(2010,1040435979809603750),(2011,990909029970133125),(2014,1130507972356915350),(2016,1157564208629153856),(2018,123709689569413),(2019,96717644530285399425548319),(2021,1148550411634393254),(2023,762606125446892033885715275796),(2024,139102516822221),(2025,139102651064525),(2026,85768417058849),(2027,1098998719897100436),(2028,47834460512281),(2029,314474552895283167754157989920),(2030,2576175540340953888138649257287712),(2031,711647912471830561),(2033,119860593524760),(2034,981889732597473426),(2037,855784545857036423),(2039,693273020434118519865450110998),(2040,9335047913926496157736),(2042,1099002018432434381),(2043,124809670992077),(2044,131957436235919),(2045,531473140246044697),(2047,572004985794191385),(2048,68010121088617062100770900),(2050,756690505009790997),(2053,132502493905041),(2054,6715317451105015078933),(2055,9076667379610442653865),(2058,135252682399907),(2059,6936791010669057196179),(2062,815244452427899013),(2064,1376313),(2067,531480287273033783),(2071,77078356151939224357576866),(2075,531488533543059481),(2076,135802303979684),(2078,9261364524271848161428),(2081,63475505413779753958277267),(2082,11275583518),(2083,77380587606847829453791436),(2084,96718751334932021088878623),(2089,126458870956128),(2091,596756921153919078720158818454),(2094,1135026966690889852),(2095,1035947774888738918),(2096,9408879915220948394153),(2102,77380661164108104280064160),(2107,981897982156013608),(2114,134152566628500),(2116,98966516178965),(2117,54981286076437),(2118,17047535742),(2119,12214345785),(2121,9076883578784056729766),(2126,15436873824),(2129,860288145685758111),(2133,531480287273033753),(2134,981897982155915292),(2135,815233455163146264),(2138,135252212474006),(2139,869299743725289634),(2140,62870599701049876713406600),(2141,1040432131384615062),(2149,66498779238544706290983045),(2151,8264965591174996852832),(2162,1067452079545852070),(2166,2393564521407059343750801901477910),(2171,69822218352273219801628804),(2173,7822356348138817650820),(2174,571986031110001813932322513032),(2175,55012803184930330922893340),(2176,1013431426018943123),(2177,115457101795695838296924199),(2184,77380144799406273536245936),(2186,702630267588354072),(2199,9445872510600199495868),(2201,62870636653088118829883534),(2202,841834289289466077568756391956),(2204,77078356138431724748464290),(2210,1376280),(2211,63777580703800),(2213,15033172009),(2214,15033761888),(2216,1966248),(2217,131952670900252),(2219,10604126238),(2220,15033311328),(2221,16107962464),(2224,17046683689),(2234,80273342496881),(2235,131951194325124),(2237,843800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x962d5802518e9 0x358231bc5231549 0x102c0e0463f9a5e 0xea446c41c1812a) (w 0x1e5c0ab8e571a2a 0x6340408d1482af 0x3f14761440b8382 0x19c60888edc8cdf)) (q (w 0x12ba339c00f1d15 0x25b2257c04d00ae 0x22a33aca33072e 0x22e05780a9051a) (w 0x1714146c01517e5 0xa3233fc5d52202 0x74519428d8032 0x5433946959462))) (q (q (w 0x1af63e5863a8ce7 0x3162362c38f1565 0x309432c43818702 0x806100837b09da) (w 0x29a2276c1f91109 0x187409446f593fa 0x110a380cb4d0ac2 0x150c7a585990172)) (q (w 0x1cae27f828c8173 0xd262bd834915ad 0x1d4c3cf8bff18d5 0x27323a0c0d5073a) (w 0x106415084a90356 0xd4c26841ab8c22 0x264c3098a7c8953 0x16562e8859489a3)))) (q (q (q (w 0x24523abc3d71169 0xf5c62c476f83ba 0x3c4c388479985ee 0x177478b4711851a) (w 0x130433f81968f8f 0xcc0588095012e 0x1fc0f78037005e 0xde3b983ce8067)) (q (w 0x171c3ad82790a8d 0x15e46c040978f26 0x9e67f88b9483df 0x41da1d8c3b10089) (w 0x3a3c83b43cf8c36 0x260405a88870a7a 0x124c82340b58826 0x136460f44c18b8e))) (q (q (w 0x19fe3b9862115be 0x285c2a18a0d1f59 0x19fc7f882791612 0x1d6c4f387730a42) (w 0x26843f18791000e 0x69c3528f7e8cff 0x39c477c47cb93ea 0x27dc33f87ca8faf)) (q (w 0x207e0d38f5a8cff 0x20b62bc81a71efd 0x12ec04786f11e11 0x26847168b290eba) (w 0x112047c7e30c5e 0x20b44fa808f0f82 0x19fc4f2881f13ce 0x23e0b689f7034e))))) (q (q (q (q (w 0x27942bc87690209 0x3e1c49c41059616 0x4143e5467f834e 0x23e4fb808f12be) (w 0x37a44f380071751 0x1abc1e78ba8820b 0x268450687b904f2 0x380c8a887910fc6)) (q (w 0x9e62cd877516a6 0x9e44fa81a71cb5 0x20c456e43cf93ba 0x226408f8ceb1786) (w 0x1bc62908e231e2e 0x257c4f283cf13ce 0x9e44fa85b30b56 0x9e64ee89a10b36))) (q (q (w 0x45421e7c9a10de1 0x1e0c3b289ed04a6 0x15e43a389a1034e 0x1f061e786f193ca) (w 0x1d1c06d82c318c9 0xb12161c1d30af2 0xb1602280410dc2 0x22fc2468e0913e5)) (q (w 0x2cf42fd85f104a6 0x1d944b08ec913da 0x4043c1880b0e2e 0x36c16181d3020e) (w 0x26844f781a713c2 0x2772080c5790e8e 0xddc37841078f82 0x27b412989f28587)))) (q (q (q (w 0x1e0c32087650dd6 0x40406d802110ce 0x15e43a389a1034e 0x41da010c2c503a6) (w 0x14842ed85c91bee 0x260449c802113ca 0x9e44ee81070586 0x41dc5dd91508043)) (q (w 0x2d4c70183b90c36 0x277401089f50fc6 0x38b425a80448043 0x69c2ec84bb13ca) (w 0x40608289810fc6 0x11425a8fd313c9 0x260483b81011652 0x380c08285eb0c36))) (q (q (w 0xd22080c1a716a6 0x69c80288670dd6 0x24e2082c9390afe 0x3ae444c410783be) (w 0x114728811f12ea 0xb0e1fb895f04ea 0xb0c4f281050081 0x9d40228e5101fe)) (q (w 0x41c08089f507ee 0x2774010893912be 0x1d2c642402184f2 0x15cc0d387831cb6) (w 0x36cc02241018ece 0x41e3138178820b 0x23c010810113cd 0x1b848a8402193ee)))))) (q (q (q (q (q (w 0x5e6393903c811f 0x27cc4d086bf1df1 0x844f489f7011e 0x2742bb89388043) (w 0x279c09689e5016a 0x27743f88021034e 0x41da04ec6e1018a 0x1efc21186590262)) (q (w 0x8404e87f10a12 0x18241488a60816b 0x4c62208b251df2 0x378c022859b1931) (w 0x40142be8c9313ea 0x4c44f2874b0c8e 0x21d44c083e5034e 0x8404e87f10a12))) (q (q (w 0x71437080c513ba 0x2d40ff895f1272 0x121476b807a816b 0xdec30784611d86) (w 0x1fc4284809d016a 0x27629d826e80f7 0x24e405ac57f172d 0x27a43b181a713d6)) (q (w 0x7ba098c02100f6 0x27a40d381ef8e96 0xc2a03dc02100f6 0x158a13ccbaf166e) (w 0x3b7c3374291823a 0x30d460a88988587 0x30ca162c5211846 0x114c1628543009a)))) (q (q (q (w 0x37dc3b990771e6a 0x112162c0310a42 0x3c402243499126 0xdee09689e686ef) (w 0x1f52220c50310f9 0x3a4a21cc6cf0872 0xe44408448d8c4a 0xc0e18180448977)) (q (w 0x2512078c0f108f1 0xd644a24479940e 0x1d9c6e545439b96 0x17ee52d8c2c8be3) (w 0x29ca313c68b14d9 0x141480046479d0a 0x251450390aa8dd7 0x184c534876b14da))) (q (q (w 0x1fbc518861914f2 0x1a6c30686eb0bbe 0x7de0b681f7193a 0x1d44452890518e1) (w 0x177c419817c8bbf 0xeec022417d8b72 0x8a611480448777 0x112111c2230089)) (q (w 0xc9c02243238646 0x177e5638044864f 0x11234dcac90089 0xebc0224325864a) (w 0xca61948044875f 0x112190c3210089 0xc3407a46f19596 0x3b6076804481eb))))) (q (q (q (q (w 0x112073c0e70089 0x3cc02240eb81d6 0x1d763ae804481e7 0x1123afc75f0089) (w 0xbfc0224227844e 0xc06180804485ff 0x1121d5c3ab0089 0xc3411747c1962e)) (q (w 0xef61de8044845f 0x1123e5cbcf0089 0x31e4022480b97e2 0x207e62180449023) (w 0x1121d4c3a90089 0x348c022482d9ace 0x213647c80449067 0x11242dcc8f0089))) (q (q (w 0x309c022486b996a 0x22066a6804490f3 0x112442cd590089 0x373c022489399aa) (w 0x22b64918044914b 0x11245ace3b0089 0x2b6c02248d99c52 0x23ae6eb804491b7)) (q (w 0x11247ccb150089 0x3ac4022490d933e 0x248e5298044922b 0x11249acdb70089) (w 0x391402249699d36 0x267e7a680449303 0x1124d7cb9b0089 0x3ae402249b5a03a)))) (q (q (q (w 0x27366ec80449397 0x1124eccce90089 0x299c02249e19b7a 0xc3e187804493df) (w 0x3db24f9d0390089 0x32e40224a11861a 0x289e5488044942f 0x112529cddf0089)) (q (w 0x41840224807900e 0x299e186908894bf 0x112541d0af0089 0x34540224a91a176) (w 0x2ace80b8044954b 0x11255ad06d0089 0x2e4c0224abb9f26 0x2b265b98044958f))) (q (q (w 0x1124dcc9b90089 0x43fc0224acba10a 0x2b4e5c5804495a3 0x11256ace370089) (w 0x198402241c98392 0x2b661868b7a8cc3 0x1121e1c30d0785 0xc3487246398c72)) (q (w 0x81e103804495b7 0x112066c0cd0089 0xabc02241498292 0xaae1558044855f) (w 0x112097c12f0089 0x84c02248019002 0x43e186810e8427 0x11256fc30d1a21))))))) (q (q (q (q (q (q (w 0xc341e241198232 0x23464688044878b 0x11247ac8f50089 0x3ca4022406380c6) (w 0x96e12d804495c3 0x11257dcb8d0089 0x22e4022497592ea 0x203640680449173)) (q (w 0x112583cc490089 0x2e7c02242cb8596 0xc3618688189613 0x11240cc98b0089) (w 0x24ec022498b9606 0xc2618480449277 0x1122adc55b0089 0x146c0224035806a))) (q (q (w 0x51e0a380448a37 0x1120abc1570089 0x37b4022440b8816 0x11607880449607) (w 0x1252078ce4d0f05 0x15f44a34b0b96da 0xd640784b1594d2 0x29a43a58a0a962f)) (q (w 0x1e3c58b8ba29417 0x2c54534874b0052 0x282e50589468f1f 0x59463280ff1059) (w 0x2c6c0788a0b0e2e 0x35c0e28b150e96 0x7fc50785b9128e 0x35e534878f122e)))) (q (q (q (w 0x20b64fc8a5f02c9 0x29f43418b0714fd 0x40841ac851d1436 0xbf206bc94701ae) (w 0x297e06b89bb1576 0x297a55dc68b0189 0xd644a3451d8a3a 0x181a28ec51d1436)) (q (w 0x1e1c3e28acd099e 0x29a43a580f08c0f 0xbc252fcb150a3a 0xbc63ba83f71126) (w 0x297c3a58c4513f5 0x29a458a8b1b141e 0x117c3c789170a3a 0x48408d88e488bf))) (q (q (w 0x20b43f482f08f1f 0x1b8422f878302ca 0x2c54534874b1376 0x31452f851d01ae) (w 0xad440040d794be 0x31c3af8d3717f6 0x50c09f8fef00be 0x50e17387f11376)) (q (w 0x3dfc5c787a5150d 0x50c26583cb1f22 0x7e44b6898f0ce2 0x1fc406b81c503fe) (w 0x286c1ac8e4d150a 0x3dfc5434143818a 0xd640a184370166 0xb9c0628a1b0fe2))))) (q (q (q (q (w 0x2ce4f38947150a 0x1cdc39e88c101f9 0x18840da86d31796 0x3b5c388414388da) (w 0x6ac275861116c6 0x1f8420c84d9091e 0x1caa0d5c6ef0542 0x2b1c10342f189e6)) (q (w 0x2f402b91768833 0xbfc34d83430de2 0x10de6f38775158e 0x7f415482b3015d) (w 0x3b7c01b40af8752 0x184432b886905e2 0x16c761877c806f 0x119c3bb85610a52))) (q (q (w 0x102c0e083a880b7 0x102e2908df683fb 0x26a218ec31d01a1 0xbdc1a68b210cca) (w 0xe443c3874f07ae 0x11b622b84bc88bf 0x12f6341845f1471 0x25c407f80e91475)) (q (w 0x2a6c51b80230eae 0x1fc40e287cf097a 0x194404b8351211a 0x182408c83b7164a) (w 0x2b743b4849d0b82 0x19b45f5845308d2 0x148473c8f0d090a 0x2d044c944bd8a12)))) (q (q (q (w 0x1b14469810912e2 0x132e3a383d71296 0x264c2f588531295 0x28dc3f888750c9e) (w 0x18441db44cb8996 0x20242658a1e89b3 0x3b5c25e451d8232 0x287c26589cb1136)) (q (w 0x2c943f58aa10a3a 0x12f628484d91546 0x80c63e82e91df1 0xd9c4e68c9f0722) (w 0x252c1df889b07ba 0x28243bd8e231326 0x2a8451b851d097a 0x3c843f587f1038a))) (q (q (w 0x14847388b250ca2 0x136455189c30a12 0x12f61d184c6877f 0x31451b835f0722) (w 0x31c3a284cb143e 0x3fd455088d114c2 0x361c0bb845310fe 0x17ac307860909a2)) (q (w 0x14842a78aa3077e 0xefe26c85090dc2 0x132e78b80e90921 0x305423386831471) (w 0x28dc4d684590922 0x148443f8e230ef6 0x2c09e80d089a3 0x21fc3bd8c1508ce)))))) (q (q (q (q (q (w 0x3edc67382f0827b 0x19c637080d08a3b 0x1b848ba851d08ce 0x1484711877b018a) (w 0x5c09e83ea8d8b 0x2824135413d8d8a 0x42341af85eb097a 0x2f0c06387451236)) (q (w 0x3f4c43f8ff509a2 0x33ac1f5861108ce 0x148400b81191012 0x2fac24844bd827a) (w 0x148471184bd08b2 0x21bc7db82d288b3 0x13fc25e852108ce 0x194a169c45908a6))) (q (q (w 0x142c36d82030fea 0xac0b184870a12 0x1c9c2a286090b32 0x3d2c22b817b001e) (w 0x59c504800d193e 0x12f409e85210ef6 0x1a0c476402b85a6 0xac0b1c89b027b)) (q (w 0xae25e85211c46 0x3b7c0bdc8af0901 0x1dec0b382d30056 0x1d5c51c402b8a42) (w 0x194455687f1038a 0x1da428484d9164a 0x3b7c510860906a2 0x3fc55580d10056)))) (q (q (q (w 0x339c74089cd012e 0x18244e385210fb2 0x2db406842d39dbe 0x151c05c8ed708d2) (w 0x271c16987250e5e 0xb4e2908edf0c12 0x151c05b864911d9 0x59c2308fb70e4a)) (q (w 0x15a4279860f1446 0x36e451c44598a42 0x53c4b9839101a2 0x120642f8bb70b5e) (w 0x28e44ca81f9198d 0x1da410b859707ca 0x265420184c6897b 0x12f407f8cc30c26))) (q (q (w 0x13fc0158a210902 0x114c4688fd31556 0x3fd4392887f018e 0x136418e402b8a42) (w 0x5ea015c02b155a 0xac169c45905a6 0x11fc02691768057 0x393c233851d016e)) (q (w 0x3fd4392802b14c2 0xb4c27f845310fe 0x3b3c79a402b8a42 0x5860b0802a85a7) (w 0xac0b08683077d 0xd64847893e8057 0xc761ac8a1e82c3 0x252c55083e504f1))))) (q (q (q (q (w 0x1a0c551899312e2 0x2cdc58c43bf8cda 0x11661a782f70806 0x1fc417385f71e5d) (w 0x586810816115f6 0x12063f882e71e5d 0x66c1eb8c7d0f9d 0x1be484684c709d2)) (q (w 0x311c32b809f09c2 0xdfc2fb84810406 0x445b68079064a 0xf441df81610e26) (w 0x288c08e81670ec2 0x102c279860f0a42 0x15a405b85d115ba 0x5c1f585c10032))) (q (q (w 0x1f5c01585cf0b9a 0x17342e080190c1e 0x1204570409f8056 0xfac04f866c82c3) (w 0x170400c80171446 0x27e290802b0b9a 0x17dc37381611471 0x9e44cf8aab06fe)) (q (w 0x25340e383e506b2 0x25cc5568a21132a 0x173c2cd809f1556 0xfac008800b0ba2) (w 0x3fc3898a230816 0x15240b38761023a 0x5c56e860f07a2 0x170400c8569016e)))) (q (q (q (w 0x344290802b0b9a 0x170429080191446 0x6b204fc02b0b9a 0x58629f847f1dae) (w 0x3420d6c067147d 0x1704290828d1446 0x4a20e3c02b0b9a 0x71c284809f0aba)) (q (w 0x59c3bd84610ad2 0x2c4c24b41678a42 0x11841e8852102c2 0x183c0b38d3517d6) (w 0x288c015809f0a12 0x17340bd81c70a42 0x21d2015c02b0b82 0x3a1204fc5090fe2))) (q (q (w 0x281c502416183e6 0x43dc115883282cf 0x46c09090a321fa 0x71e11e8a91040e) (w 0x365c537836b1289 0x3424539422b94d2 0x14a434c436b86fa 0xefe7568a230ad2)) (q (w 0xfae23384ff1d85 0x20dc0a783990119 0x100c42f8863176e 0x4245228a711e62) (w 0xc92046c3e512d6 0x2341ccc75d0f4a 0x14a460a8b4d017e 0x193c2f583eb0506)))))))) (q (q (q (q (q (q (q (w 0x314425184ff14f2 0x7fc1df8c2514e6 0x2634100892506d6 0x26dc3c484671dbe) (w 0x29bc3bb87ef065a 0x4a2046c22b128a 0x158439e85290c7e 0x1ddc23384ff0ac6)) (q (w 0x806537832d02ce 0x1f942b886190c8d 0xdae3b485428457 0x1dcc3cb861b0fa5) (w 0xbdc1a8833687d7 0x16dc60a88ba866f 0x29bc29d877708ce 0x29ac284816704f6))) (q (q (w 0x2f457844a382fe 0x2c145a6837f0b16 0x80445d85eb0a52 0x39e45308ec500e2) (w 0x128c537853b08ce 0x104c0b3835904f6 0x29ac284810903a2 0x806215898d02fe)) (q (w 0x1c445d811d12cd 0x29bc0b384671d7e 0xb3c29387008857 0x2c0048077090a) (w 0x1ddc196842b1b2e 0x1ad4537816708ce 0x8046cb442b94da 0x26ca100c27b0856)))) (q (q (q (w 0xec146427b803a 0x290a01dc37d1a12 0x28c456c86110422 0x3b0c87b442b8056) (w 0x2a443bf8b990abe 0x1e0c266823d05fe 0x140c2158763135a 0xac518857d0e96)) (q (w 0x18246fd86111486 0x277a215c4330c1e 0xcd2215c42b1abe 0x1cd419341038206) (w 0xe746a843358e4a 0x1d8c19d44a38ea2 0x5ae0b581968677 0x4fa147c7e3051d))) (q (q (w 0x2cf41c144bd977a 0x1e621c1c759176e 0x1f9c71844d1869a 0xe3c7a944d985ce) (w 0x12b435644e985ee 0xe443a987a11ade 0x1f9c16a842e8a3b 0x7a60e681e885ab)) (q (w 0x150e6528b590e05 0x17ca2aec75f0c71 0x157e53e8a850d8e 0x2a1c3a38b171435) (w 0x29ea2b8ca851372 0x162e4a3857f1a6e 0xb9c2c58571128d 0x162c59c8a850fce))))) (q (q (q (q (w 0x28cc3f382e70abe 0x286c1ac8e4d150a 0x25b22afc5ed128e 0x34146348a8704ea) (w 0x94c2d845719376 0x157c5198a851376 0x1b3c6c1900e8b17 0x162c26c88070ae2)) (q (w 0x3141fb877514f6 0x28cc3f389bb0abe 0x4ba26cc947150a 0x12c42f3412f83f2) (w 0x13de27b8df08abf 0x8b22b8c7651391 0xda40d3458b8b9e 0x16be4fc8f908b2f))) (q (q (w 0x16c629285230ce5 0x19ea2dbc3091481 0x2f4c3ea45e78b2e 0x1ebc3d688788be7) (w 0x1be03784f68c13 0x3212080c10113d1 0x142455744f784f6 0x18fe3f28fb08c73)) (q (w 0x1d9c0d390371271 0x279c27bc4f70e8e 0x40608086478056 0x7944f685eb1ce1) (w 0x8438a876513be 0x27a40d3841d0f06 0x1d1c08089e70c8e 0x8632389e90d4a)))) (q (q (q (w 0x1d1c323867f13d1 0x285467588988c93 0x14841e78e2308ce 0x27dc4ee89ed0286) (w 0x19243b187690eca 0x4044f3802112be 0x50e3a68fce8043 0x27a40d386a51b01)) (q (w 0xf3e4f587490c8e 0x11a456e861b012d 0x3f443ad89a1058a 0x279c290802113ea) (w 0xf3c4fb40218202 0xbc432740218042 0x33341ee8b488203 0xf743d19048858b))) (q (q (w 0xf4e3a583d2879f 0x191e01089e5034e 0x16a03dc07b13bd 0x16e76f861105e2) (w 0x24e2021c04307b1 0x10e41d643d98c8e 0x191e28086af1776 0x34ac77c4649a0ee)) (q (w 0x19ee1e989f68ce7 0x15643ef87910c91 0x19ca324c7731342 0x16ac4e28e9f0bd6) (w 0x27dc2bd81eb13d6 0x279409889df03de 0x19ca098c1a70042 0x4c44fa86490c36)))))) (q (q (q (q (q (w 0x27940d381ef13ee 0x19ea098c9390042 0x69c2eb8f8f0c22 0x27a449c802113ca) (w 0x38744fb46498262 0x24e401089e5034e 0x129a324c64913ea 0x41dc253cadd0d9a)) (q (w 0x1f9432785d50b8a 0x27a428486490c22 0x4c68a889a10262 0xdee01089e506f6) (w 0x9ec1bd8e5b13d1 0x27940d3813113ce 0x2ffc25141318042 0x14dc390871b1f52))) (q (q (w 0x19ca1bdccab16ae 0x279c1ec89f70c22 0x401429943d989ee 0x1d540d387830e2e) (w 0x4c44af85ad13d6 0x27a401089e50af2 0x34ac4fb44a387b2 0x2d546c085eb1df2)) (q (w 0x27ac3aa81a7117e 0x13dc4f3813112be 0x4c601089e50af2 0x27a40988b3d0945) (w 0x844f2807b07b2 0x1f8449581008043 0x848a8407b8c22 0x4062e98bb88043)))) (q (q (q (w 0x6ac2e986d30519 0x2e2203dc07b0542 0x36ec84682e708ce 0x3c3be41318056) (w 0x21f400c84a1002a 0x4c43b986110ab2 0x4c63f784eb0a12 0x13ac098807b19b5)) (q (w 0x29e2098c7ef065a 0x4c4544801d000e 0x14b400e80d6834f 0x40bc3428c808543) (w 0x136452f85cf0eb6 0xf66209832d1376 0xa84003857706d5 0x4c609881a707b2))) (q (q (w 0xa844a28007128d 0x156443e8fe2834f 0x1844275807b0a12 0x4c44ab81a70fde) (w 0x1c5d1407b865a 0x1e120d3c9470263 0x1582150c4eb06fa 0x1ee439787390c8a)) (q (w 0x10a441a436b8f6a 0x1fbc53086af1e5e 0x25341df8fe3178e 0x13ac15081f922f6) (w 0x69e3f7832d034e 0xac150c4671f4d 0x1abc06843bf89fe 0x13ac2a943bf877e))))) (q (q (q (q (w 0x11847d343d98fde 0x10a601583d909e6 0x10a2250c00b0b7d 0xefe03d87bf077e) (w 0x1d3447986850119 0x5c1a7858d035a 0xdac14187a50f56 0x1b7443a83d10942)) (q (w 0x13cc2b4860f06fa 0x1fbc209832d08c2 0xac0d3807b0f7e 0x23cc4c6408d877e) (w 0x53c4288ae30806 0x1e941a78f310e9a 0x13b42e987b906fe 0xefc4a8808d07b2))) (q (q (w 0x1ec3df87ef0056 0x17ec06b408d834e 0x53e04681a700f6 0x53c04680070bd9) (w 0x34dc26d8014834f 0xaac1738443164a 0x1f0422981a70292 0x4644d788a30f26)) (q (w 0x173c3f784130f4a 0xb9c69b4149829e 0x2843418c808507 0x28bc04684d70c52) (w 0x123c5d584db0506 0x53c2e787ef0eb6 0xbc45c386588557 0x1d6c2e787ef0982)))) (q (q (q (w 0x341415a8ada869f 0x151c07a87b7002e 0x18b42d8846d0f26 0x5dc24082e70506) (w 0x2c9408585091b72 0x1efc3f782ab069e 0x1d6c2e7808d00f6 0x1ee0d38149029e)) (q (w 0x2367988a671289 0x1e444588a110f6d 0x2c348818c308217 0x5261f1876d15c6) (w 0x215c292865d11e9 0xd0c11d82cb11de 0x1d7c3ba82ff040e 0x1341a3414f93de))) (q (q (w 0x88c16e823b1242 0x53c4358bd30596 0x1dd417f89370ebe 0x23bc50b8cca829f) (w 0x2044082865d0446 0x3de449b875d10f2 0x1dec44282ff0cd2 0xbfc7bc84c6834f)) (q (w 0x24fc84785e706be 0x2c445b689488507 0x53c499895707ba 0x48402c804d1262) (w 0x1c165837712aa 0x24fc1af85e7211e 0x24ca0a7c7490506 0x131c2d581c721da))))))) (q (q (q (q (q (q (w 0x4b42b785151292 0xaae3b3893704f6 0xd7c1bb8b77029d 0x53e0038955127e) (w 0xaac4a2875f064a 0x252c14180ff05fe 0x24fc1af85e7211e 0x20cc79e84c6856b)) (q (w 0x19a408f88ef044e 0xbfc2f382b51346 0xa0c49f908f06be 0x131c11e8fa0856b) (w 0x19a408f88ef044e 0xbfc2f382ab1346 0x3fc49f908f06be 0x19a4477434f8506))) (q (q (w 0x1c11a89a30efe 0x27bc17f893710f2 0x23ba1b5d08f06be 0xd0a1dfc669023e) (w 0xf4617f8775158e 0x255c6a7859b0069 0x252c3a4893707a2 0xd617f875f064e)) (q (w 0xf664358207098d 0x251c0a782b506d6 0xbfc3af894b077e 0xd7c1a7894513de) (w 0xa0c49f908f0bce 0x243411a803487c7 0x23bc08d893307c6 0xdac4aa837f126e)))) (q (q (q (w 0xefc4a3814f056a 0xd7c17f828313de 0x251449f908f0bce 0x243201ac94b069e) (w 0xf6417f8937149a 0x251c0a78035009a 0x1d7c4f7836b077e 0x179c4a5834f128a)) (q (w 0x24fc847835f05fe 0x2f1c01ac2b50506 0x21fc1f08fe2829f 0xdfc57d8df28507) (w 0x75448c82c5057a 0x402c1558913128a 0x8f40e380ff1266 0x53c49b91451522))) (q (q (w 0xa0a0e3c953127e 0x71c26342838366 0x4c44ab8bc512aa 0x27bc1df41318a9e) (w 0xbfc26391451522 0x2ea0e3c131128e 0x341449b8bc70dc2 0x2ee49b83f307ee)) (q (w 0x252a155c2ff0ab9 0x2b6c38542b59576 0x2f1c26384e3047a 0x243c461857305d6) (w 0x23f44988c89159a 0x37ca162c9370ec6 0x251c263823d0efe 0xfb45ba82ab058a))))) (q (q (q (q (w 0x25242fe8937216e 0xf2c1fa8933056a 0xfdc4ab80bb12aa 0xa4c4d542aba28a) (w 0x24c45e48df31a5a 0x131c47e8333047a 0x1a2c3f98041228a 0x1dac4aa89370c5e)) (q (w 0x2f1a149c94b12ae 0x180c14989490fe2 0x1bdc23e429392ae 0x119c3f9833d01f6) (w 0x131c0158b4d168a 0x109c14989470a42 0xf2c1558421084a 0x24cc1fb8937216e))) (q (q (w 0x6c2149c0bb07ea 0x451426381d701ba 0x16ac3b18189186e 0x251415a89490bfa) (w 0x2ec4aa87870526 0xfdc1fa89571266 0x142404e40bb8796 0x24dc3468b470e7a)) (q (w 0x4b44a3866b065a 0x53c4a981ef1292 0x2764a584c70176 0x29438282e91225) (w 0x451427783110a12 0x19944a48845112e 0x12b446e8631108e 0x35bc62685810d46)))) (q (q (q (w 0x2c34575881d1b1e 0x1054438887310ee 0x9a414f82a70d86 0x1e1c3a3894f1282) (w 0x29635d839112a6 0x2c84482816f06dd 0x28940a181951ade 0x3761c8874705f2)) (q (w 0x313428e866502e9 0x21ec57584171ade 0x237c6c789111216 0x3743fe884f099e) (w 0xe443c38747129e 0x18e44a440dd887e 0x2c346c785eb0c66 0x35bc59088fb038a))) (q (q (w 0xe443c38747032a 0x105c31a85bc82df 0x2444485887b0e3a 0x122c26788b71b1e) (w 0x28943fe884f0912 0x253c06e893102de 0x25144a987870e8e 0x2f3421f80a50722)) (q (w 0x233c5eb40dd8ec6 0x10541ca82811202 0x12b426788448363 0x1c746c78d6f0b02) (w 0x21c44398b0d15d6 0x17442a2844b0362 0x1d1c4a789411262 0x25241c889450f0e)))))) (q (q (q (q (q (w 0x16ec0248d8e8363 0x21c457e8b0d0b4e 0x1e1c3a382c70396 0x31c0d840498722) (w 0x5bc18983110e3e 0x24cc3d480491262 0x29406e827f2146 0x53c3a3894f126e)) (q (w 0x1d8c5e6843f0722 0x254c04e8945038e 0x250405d893f0f7e 0x642024d17b0796) (w 0x3f8c207859306e2 0x93c38284db056e 0x244c1e2850f0106 0x24fc0cc81d5029a))) (q (q (w 0x14241414083838a 0x31c49880831266 0x18d418881751292 0x71435181950b36) (w 0x105c6b78c4d057a 0x242c43d8aeb082a 0x10fc02487c51222 0x45ec0e38bcd0722)) (q (w 0xf2c4a9809d128a 0x24fc0a787470f36 0x1d8c3c387bf0176 0x3d1c4a34049978a) (w 0x3f2c3e684671292 0x24dc8a2823d076a 0x2ec0a784c70e8e 0x254c02489570802)))) (q (q (q (w 0x6245e64049978a 0x2762d588668107 0x2862052ce5b1291 0x206c4bc40dd9d5e) (w 0xce450c416f8716 0x29e400e8a8882eb 0x1c5438b8d30803b 0x119c0ce41918e96)) (q (w 0x6763468c5e832b 0x6c603d80291435 0x12f20e3c38310e5 0x1eca127c75901b6) (w 0xdea134c7910fc2 0x1ef41db40df81be 0xeaa13fc5cf15ea 0x34dc1b683b5043e))) (q (q (w 0x1f2402386bb0546 0x39945db8e39192a 0x1a3434185ed161a 0x105c40b887110e6) (w 0x1fac4dd8a8106fe 0x6c451983d71346 0x1804640404794fa 0x1cbc3c9886d0d06)) (q (w 0x17ac02381370f6e 0x2df40bb8b25038a 0x1fac3ad85cf14fa 0x11e50d827f1512) (w 0x29f4544868b09b1 0x87e167847e826f 0xd5a133c2670041 0x1a3444d427f8ed2))))) (q (q (q (q (w 0xec419042818042 0x1ca439f83248507 0xa7e3f6893a8527 0x52131c2630041) (w 0x82151c5d90b8e 0x1cdc0f142a797f6 0x874155c621036a 0x374c53184710966)) (q (w 0x1b1c3f383eb137e 0xd6457242b5a29a 0x2ad44a4805f038a 0x30341e589bf1016) (w 0x25ba15bc3f7143a 0x9e40e789d318ce 0x8b454a8a7b0ece 0x3f2c118894906a2))) (q (q (w 0x218c61e855508ba 0x1a3401082b7042e 0x264408b83cb0ece 0xa6c1fb8a1d14f6) (w 0x1b1c381822d0bee 0x17ac57f850d1252 0x164c15a83fd01c2 0x10ec10e879703c6)) (q (w 0x26fc4be8dd30fce 0x45e2bb894881c3 0x2a2c15a8a7b01c2 0x2bfc5ef821c81c3) (w 0x1e5c4df8dd319a2 0x1b1c3b880e10faa 0x2dfc66840e18fce 0x2ecc10e41e38faa)))) (q (q (q (w 0x188c30e821c842f 0x1dcc31287d2856f 0x25c56e42c58f22 0x25e23485211fa6) (w 0x40541a182350751 0x26ac0b542c785fe 0x5ae13983bb0102 0x2564167c4090d35)) (q (w 0x131c0ee81d10eea 0xc4e2da899485d7 0x74417582ff00aa 0x39c4834055898e) (w 0x2204563823b0bbe 0x1a6c59d90b5068e 0x1dd417f82eb00aa 0x264202ac4c703a2))) (q (q (w 0x7ac3ba8055059e 0x1bc202ac4c703a2 0x433c2049053058e 0xb3e3ba896f1322) (w 0x88c67a87271021 0x8d48bb8aa50fca 0xb1c80a83430de2 0xbae204877505fe)) (q (w 0x143c2e8812d0455 0x45dc472863f153a 0x3a115c40911ee 0x1f9431f81611026) (w 0x8ac1758c210c32 0x1dd409281210236 0x7440ee8055059e 0x71426381e703d6))))))))) (q (q (q (q (q (q (q (q (w 0x8d41e841618812 0x4b44c68377121a 0x25fc17f898f0626 0xbae30882ec8457) (w 0x26604c86d709c1 0x10dc15c82ef1dc1 0xea4350818d0fba 0xde4771863f0132)) (q (w 0x5ac5e982eb0b8a 0x49c48380ed00fe 0x25fc1158611023e 0xb3c3ba816109ca) (w 0x7ac0e881dd00aa 0x26620981c5098e 0x283c77089ef05dd 0x2c8c3f2864b1ff2))) (q (q (w 0x25743ba827d1a7e 0x5a421e41618c32 0x283c2e685c1215a 0x33fc0e0416984e6) (w 0x5a40b0418d84ee 0x6c2048619031a 0x283c4f7808e82c3 0x6c0b08a9d12ee)) (q (w 0x256409281210236 0x15416780990ede 0x131c0f581d103ba 0x454a02ac1c50826) (w 0x81c30c883903ba 0x20e468980550812 0x15420482070c32 0x1024103808e8133)))) (q (q (q (w 0x1140bc8e56811f 0x3b8c0198a750ba2 0x24bc096815700fe 0x2c240478de70c32) (w 0x102410382ff00da 0xce20986191072 0x249c0fe8075035d 0x2c2468981e70066)) (q (w 0x81c6f391770132 0x1b4092811b1072 0x71417f86190812 0x366c8a3403380aa) (w 0x263c2bb8531008b 0x344c810803303a2 0x22428184be80eb 0x3bdc4ff81930baa))) (q (q (w 0x2f4c20087d30776 0x1643408d330e6e 0x1f94669812b00ae 0x71403a86c7083e) (w 0x16601980550eea 0x8642f189b51315 0xbfc2c18fcb0e52 0x304a03ac23d0eea)) (q (w 0x2b1c5e98b090446 0x16410380751bce 0x3634190405980aa 0xbfc15d83a91356) (w 0x16400b80b70832 0x24ca02cc055038a 0x24c203ac1dd0396 0x164044c0751702))))) (q (q (q (q (w 0x192c15640598066 0xea43f289351066 0x106417f82bb09ce 0x244c047c16b00fe) (w 0x75449b88ef1506 0x1540e2841303a2 0x1d4093811f0c22 0x1d601980590112)) (q (w 0x241c27280ed011d 0x22403a893312fe 0x164308811f024e 0x1540e284130066) (w 0x26440e889488067 0x7ac8a640599832 0x164204820700eb 0x81c8a280550066))) (q (q (w 0xcc02a80590812 0x3f5444589488067 0x2660448099011f 0xca41bc8727020d) (w 0x45dc0438229032e 0x22841d48b0902a6 0x186410a8839037e 0x102403686e51f0a)) (q (w 0x4112036c77505fe 0x714019806d1522 0x23ba043c05503a2 0x17443af90cb0b2a) (w 0x1844695805a820f 0x41c4a2812d128e 0x91449b82430752 0xbfc3ba80490696)))) (q (q (q (w 0x18bc0b687bf105e 0x24cc0ea89131522 0xcc0e2806d010e 0x451202dc09900aa) (w 0xcc548805b00ea 0x4b4492403380aa 0x3f7c5ed4055924e 0xacc16b895280b7)) (q (w 0x1fc41983a90d16 0x1bc407c8f4880db 0x2bc15482b9036e 0x1b42858e010152) (w 0x49c477807f1296 0x12434d8343023e 0x71417f87cb12aa 0x1dec0ea8913126e))) (q (q (w 0x104c0198131128e 0x1b60e8819900b2 0x285c513868712a5 0x84024814d12aa) (w 0x49c334894d0d36 0x1dec0368a831732 0x1640988937128e 0x104c17f819903a2)) (q (w 0x2632036c16d0066 0xd9c4cd8ad507a6 0x21e1b383d280eb 0x1b4019899d1266) (w 0xd24264898e8133 0x1d41b38099131a 0x1b4019899d1266 0x391c090824080db)))))) (q (q (q (q (q (w 0x28f42a58335080a 0x17441bb8213121a 0x1ccc392816d05fe 0x1fc01690b880eb) (w 0x79c45d89250dd6 0x7142098131025a 0x26608d81210066 0xac2054cbd10b69)) (q (w 0x2a404c89471346 0x2b2c48b83a92146 0x1f2c564833510b6 0x1cbc4ed872505fe) (w 0x118c3bc83a70e66 0x1dec019806d00ea 0x1e3c096855a8133 0x4b447240a98242))) (q (q (w 0x4c44a340af8ab6 0x61428282de820f 0x13c0e181bb002a 0x1ccc39789db067e) (w 0x142c4d341318122 0x4c41a090a30102 0x41c00981e700aa 0x3b407380a9015e)) (q (w 0x104c3bd80750132 0x1b40b68033038a 0x7dc20e891680eb 0x118c02a8a0707a6) (w 0x41c1b381e700da 0x3be202ac4130066 0xc943218405058e 0x1d7c1bb8213121a)))) (q (q (q (w 0x1b40b682ff00aa 0x178c2b1405580ea 0x42d434d90a30bbe 0x1540928613114a) (w 0x15617f806d00ea 0x1b648981eb1251 0x1d60f381ed1291 0x255417187f91099)) (q (w 0xbfc47780491ada 0x2a5c1e98a6a8133 0x20404c81eb06ce 0x2214851890d0bbe) (w 0x49445290b50d36 0x71420982ff0ef6 0x1d403680590066 0x3514829409980aa))) (q (q (w 0x177c55988f105b6 0x1a6c44290a30752 0x29a054c9bf05fe 0x27bc04a82a9115a) (w 0x2f74535875f121a 0x177c03f90a30686 0xbfc05490cf01da 0xd9c53d8455137e)) (q (w 0x1b404c810703d6 0x104c02a805900ea 0x204202ac033038a 0x2143af80ad176a) (w 0x185c30990ad141e 0x4840088fe5037a 0x2441ff80132146 0x27cc144913280ff))))) (q (q (q (q (w 0x124c045804f068e 0x48400482ff00fe 0x13e04880132146 0x13c14582970159) (w 0x7743b780910a16 0x4c851808f038a 0x216a027c0550112 0x28244aa8d710eba)) (q (w 0xbfc02781070092 0x428c04780330826 0x13e02a80890026 0x41c0ee868912e5) (w 0x1a6c7f5877b0042 0xbfc0908d45009e 0x15404480330826 0x283c4f7801a809f))) (q (q (w 0xf1a03fc1250236 0x216c564801b2086 0x1dec507891513de 0x1fc34d87250e66) (w 0x104c3cd839b05fe 0x774027808f0112 0x1c507401b80aa 0x49434d407f92da)) (q (w 0x6c4bc807f0ef6 0x77402a808f0112 0x28241e9896a8037 0x2454435408586ce) (w 0x214507807f0ebe 0xbfc0ee897b0036 0x23c04480330826 0x92200dc04f00aa)))) (q (q (q (w 0x21e40d3810509f6 0x1a6c02489550eba 0x4943098819110a 0x6c49b81070ef6) (w 0x224019841305fe 0x6e0278055011e 0xce29080970ac1 0x15fc326802b152d)) (q (w 0x18ac08a912e809f 0x2163f5810080ab 0x2faa045c7911be9 0x2562a780919006) (w 0x18446240978886 0x23a2030c59706ce 0x120204cc02900f6 0x9c48bb82810d72))) (q (q (w 0x29e04c84530886 0x25c47283670991 0x110c05389ad126e 0x2a65fc8442814f) (w 0x232c053800713a9 0x110c04b88e50152 0x29c09688ba814f 0x110a04bc09711ca)) (q (w 0x24dc22140a78122 0x1d2403087828153 0x2a42ba8a470ed6 0x23c4221889b014e) (w 0x2542d14061812e 0x2ac40b140959192 0x23248bb875b012a 0x3340318020812f))))))) (q (q (q (q (q (q (w 0x23a43bd877c814f 0x29c483862b02fe 0x127424b917707b6 0x264478875b012a) (w 0x1c47280971196 0x127424b8fe31192 0x232204bc0950922 0x138c7554099800e)) (q (w 0x39c423e805f0bd6 0x226c341905f0dd2 0x125c2228cc9018e 0x7ac3ad8491093a) (w 0x254477857f06ce 0x25c4628f7311e2 0x26447288c900c2 0x226c71f813c812f))) (q (q (w 0x25c03491770892 0x25424b8491093a 0x84445d40699192 0x232c04b88ef06c6) (w 0x15f47f1406980d2 0x254248849d092e 0xbc204cc0971176 0x5c04a40a78a12)) (q (w 0x2a630887bc812b 0x1e3a056c62308dd 0x184c15b40af824a 0x1b603a806c819b) (w 0x2c0a03ac8430a35 0x1da419b41018ebe 0x4c61fd82d4820f 0x248a09ecd1d04f5)))) (q (q (q (w 0x2cbc13d414d9086 0x55e3c6827a82a7 0x25820b0c2ff18d9 0x42d44e041638ea2) (w 0x5ae3f2846482d3 0x9ea0bcc0070bf5 0x1dcc2464025804a 0x50e1af8142830b)) (q (w 0x17ca01dc8690075 0xac5c4418d8eea 0x65e2bd89a48327 0xbca0d3c76904f1) (w 0xd5458241af8f0e 0x6ee1a684e8836f 0x18220dec7df0a85 0xd741d141bf8f62))) (q (q (w 0x2e629180b88383 0x31f206fc39d01bd 0xb6401041c38ec6 0x7de16e802083db) (w 0x820fec2250041 0xb3401042078446 0x84e17280208423 0x8210ac2e70041)) (q (w 0x964010421985d2 0x89616880208447 0x8203cc0790041 0x1c4010407380e6) (w 0x89e113802080e3 0x82114c2350041 0x8e4010422b846e 0x8de11f8020846b))))) (q (q (q (q (w 0x8211cc23d0041 0x8ec010407780ee 0x8f612f80208477 0x8211fc25d0041) (w 0x934124402184ca 0xf62bd803c8483 0x372a121c6930d81 0x1da44778359012e)) (q (w 0x23bc04388ba848b 0x23a445c88cb012e 0x2542238449048a 0x51a124c8c900d2) (w 0x1fb446c8a9f1d4e 0x9144748249118a 0x1a404b88c922ee 0x11f2034c099012a))) (q (q (w 0x3bb44764097814e 0x51e11c867c8133 0x15fc2d589c515ad 0x231402088e8848b) (w 0x45d41b3836306b2 0x19dc20e844e8493 0x112434188ed0eee 0x1274248844522ee)) (q (w 0x8742bf80691136 0x124424b849d012e 0x18422288ef0492 0x96603c8e40849b) (w 0x9763ba8d830685 0x9320a3c779028d 0x19da048c54f0122 0x45dc36389d1088a)))) (q (q (q (w 0xd0212fc8cb0892 0x8a463442658472 0x2fdc1a0842d04e3 0x9ce196812507ea) (w 0x9de1b187531b01 0x9e604888e311c9 0x26212fc77104bd 0x1d1c030917714c2)) (q (w 0xac45d406180d2 0x18204cc8ef0afa 0x18647780990492 0x396a04cc25f1195) (w 0x23bc09688f10492 0x97e04888e500d2 0x23bc04884c911c9 0x1a0c476809900d2))) (q (q (w 0x23bc124889b00d3 0x59e0b38a768493 0xa061b183670b6d 0x8fa144c21504cd) (w 0x2a1a145c2190472 0x484093899b1ffe 0x35144aa82151482 0x1cfc55f82390042)) (q (w 0x11ac33e8fcb00e2 0x1f3c34687790472 0x242090cd931542 0xb601680918efe) (w 0x2a1c2bb828113ad 0x2a1c1408aa6852f 0x3892154cd9b12aa 0x2d14727848300ee)))))) (q (q (q (q (q (w 0x1f3c4ea82a908ce 0x39e2154caa10d1a 0xd9c6e542ad8a12 0x2afc3b182a71482) (w 0x21844aa80fb0d8e 0x1dc04842b1922e 0x1a3415489170562 0x2465508d930f9e)) (q (w 0x1dc48181fd04c5 0x3ed40fe90b68553 0x48404841fd84c6 0x106c12b80918472) (w 0x2edc4158873028a 0x1d940a18aab10b2 0xe3c0ee8f910e32 0xfa090c0d506c6))) (q (q (w 0x9f201fc7930772 0x2fd20a1c1f7044a 0x8e469041458fbe 0x29a4309898c84af) (w 0xa0e1bb82828563 0xace4aa80071289 0x3be07780e90491 0xade2e085cd1fc5)) (q (w 0x92215cc0291279 0x14ec84e42bb9d86 0xb1e67581270492 0x25bc5d88acf1529) (w 0x158409d85eb01aa 0x24a45358529039e 0x1c403c8b610252 0x2444346848500be)))) (q (q (q (w 0x100c43188651056 0x3fc4a483631322 0x48c15d405f943a 0x2a2c163805f023a) (w 0x32c17d831680bf 0x161c05b85448197 0x1c403b821d11e2 0x11f4241850109ea)) (q (w 0x4a6018821c816f 0x26444298a970816 0x114c36c80cd143a 0x119c2f580b708ae) (w 0x1a3484e8e4f112a 0x15dc53d8521137e 0x15fc2be8a6b1516 0x272c12d88f0816f))) (q (q (w 0x1d0c2a084f08277 0xc1c56e85910b26 0x15944788f350cba 0x115c22986d9168a) (w 0x1484711877b137e 0xaee50a8f16839f 0x2e440388031042d 0x102c15d89bf11e2)) (q (w 0x15fc535857714f6 0x18dc10e42178afa 0xb363af8377180e 0x29ac5e1914b042d) (w 0x172450042178afa 0xb3e20582bb0062 0x102c16782170439 0x15f42bb8a6b14f6))))) (q (q (q (q (w 0x321a10bc949137e 0x18842b142d187aa 0x20c44df8add043a 0x11ac11b80fc85ab) (w 0xb6610c826685af 0x11fa16dc4671049 0x3f4c22988d10abe 0x102c2908031043a)) (q (w 0x119c32e852a8063 0x278436883031cb2 0xc423489cd1722 0x1dcc4df875f11f2) (w 0x4a2018c40b0a42 0x4a6205845308ee 0xb76234804d1e69 0x2dc8ad42df8276))) (q (q (w 0x2b7a172c94905c7 0xb545d082e79e96 0x2a543ad8fd30da2 0x102c290821705ca) (w 0x1c4094813a85ab 0x85e10b82d50062 0x1dcc018812905bd 0x4a68a582168063)) (q (w 0x4a410bc57714f5 0x1ae4a4806b1292 0x83c03780ad0409 0x1cbc56489af0546) (w 0x1e9457d824915aa 0x13d4049406f9396 0x15410284110932 0x1bc01982dd1782)))) (q (q (q (w 0x3f4c57d842f0492 0x2b543d2829f00ea 0x14843af806b137e 0x302419240339396) (w 0x23c2037c75f0a8e 0x1d65af8563023a 0xc0c6e68fd703b1 0x23c409d846113c2)) (q (w 0x1d7c4df8b5f00ea 0x73c09d40939396 0x10437085128253 0x2a4c7e0803283b3) (w 0x272c72781d922b2 0x29ac2bb8a7b146a 0xce5b58a8d0afa 0x87403880eb0e01))) (q (q (w 0xbd474a802100de 0x8543ff8e0d0462 0x242c346886515d6 0x2a543c38acf1222) (w 0x3344c883e50066 0x1ddc0358a970ec6 0x39c42f584670a42 0x45645498a8b0e92)) (q (w 0x393c0ec8a1d06b2 0x15dc53d8a351396 0x2dac546857d14d6 0x114c257813a8067) (w 0x393c23380330926 0x2dac546857714f6 0x2e82019c57d14d6 0x1d6c7e0803f15be)))))))) (q (q (q (q (q (q (w 0x24446c78787152a 0x12841f2840310ca 0x17ac7278a35143a 0x2a52037c9911ce2) (w 0x4540378053016e 0x140427a80cd043a 0x119c738877700be 0x29ac0358a971c9e)) (q (w 0xcc51a86e10afa 0x13d41638ae68067 0x1dec4df821d15ba 0x456c019909c80bf) (w 0x393c84e4033842e 0x456019894880df 0x8bc13e830503f9 0x8413181ed0422))) (q (q (w 0x86402d41d98472 0x87456e84fc80b7 0x388c09441fd937e 0x135402a41298a42) (w 0x7f427a85c70f26 0x26440db8e7906fe 0x17ac06680ff1526 0x2a3444a8e4f22b2)) (q (w 0x1ac54b8fd316d6 0x4a450e85210ebe 0x15f4535857714f6 0x15608a808f1292) (w 0x4274034868d05ad 0x1aec2cd81191516 0x1d1c1cb84a91822 0x23c02a8a950f0e)))) (q (q (q (w 0xf5c4e5836712de 0x15dc53d8129143a 0x2a5c4a4857d14d6 0x39e202ac11500d6) (w 0x29ec290889509a6 0x29ac02a82cd0aee 0x15684e89490afa 0x1f1c56e80cd00e9)) (q (w 0x234c54a8c2f1fa6 0x26fc09a8059011e 0x15408a806b152e 0x1a64a4857d14d6) (w 0x15f45358e712139 0xb5c84e40759292 0x1f2447886bb2296 0x25bc4888bb10f8e))) (q (q (w 0x42442e81bb10ca 0x1d42f580cd1322 0x2a5c1eb876d1fa6 0x29ac02a811500d6) (w 0x1a603489490afa 0x15403482e31529 0xb8c02a40699292 0x2e0a02aca951292)) (q (w 0x14847e9805f039e 0x28744a4857d14d6 0x2f543e2405f80d2 0x15402f915a80d3) (w 0x1b4202ac949042e 0x304454a915b037e 0xf5c1aa89bf00b2 0x1d2408a806b152e))))) (q (q (q (q (w 0x17e1bf859b1516 0x267c02f80cd0125 0x11ec229811901d6 0x272c3af813b11e2) (w 0x4cc7a9405f80aa 0x1d617b83d709a2 0xe3c4b78bb11529 0x1e403680750722)) (q (w 0x15401788f12296 0xd540358a970ec6 0x17c3a68949022a 0x25bc3ad8b6e805f) (w 0x4541c8838f152a 0x377412a8078811f 0x4d409c806d114e 0x1d34017808f00ea))) (q (q (w 0x148402a894900be 0x2a5c1eb83550ec6 0x1ba017c11500d6 0x452c03b88f1023e) (w 0xbe02a802f143a 0x1cc4546868900e1 0x154290802f009a 0x29ac2be8948805f)) (q (w 0x45c53d4055805e 0x1f4454a405580aa 0x1b60fb826680bf 0x82037c1f70479) (w 0x1dd444e408f83da 0x3361b389488127 0x4561a18b590479 0x2a32039c07305b1)))) (q (q (q (w 0x2a4c54b8a35056a 0x5a402b8240822f 0x8546d682e10126 0x24e1fb842f0262) (w 0xebc2f2822902c1 0x21e425884388267 0x1e44357808b0f66 0x56c57b408b8eba)) (q (w 0x186c2e58c2f081a 0x4c04a41358ee6 0x81c6064095801a 0x2be402690fa8273) (w 0x440048b91002a 0x8ec15340098de6 0x1b1c16b413b80e2 0x334452e905c82b7))) (q (q (w 0x245c10a86c707d6 0x5a6103823c82c3 0x6ee367822904b9 0x6fe21781390641) (w 0x73e365823501f5 0x5ea0fec2352125 0x36720bdc5d30b86 0xa450c420f8c1e)) (q (w 0x195210bca3100f6 0x1b2407c421d939e 0x1b3441040f98c1e 0x17542e2905d15ba) (w 0x25604a8611164a 0x1b1c0678c5d161d 0xdd40d4828c819f 0x4ac18686fe8353)))))) (q (q (q (q (q (w 0x1cec1838b4b19de 0x8e412b82850682 0xfdc0d487711bce 0x5400782488257) (w 0x334427c800f8032 0x1b1c20f821515fe 0x140c3598706802b 0x3400982788033)) (q (w 0xc1c07a86fe8353 0x6a600b81a881eb 0x9064438617001d 0x195c32985c1014d) (w 0x1854305800e84ab 0x8f212ec84104aa 0x266414a80090496 0x6a435f86110c7a))) (q (q (w 0x1c243678a5d1e5e 0x18b2004c509042a 0x108c631824109b6 0x204213cc53d0cae) (w 0x89c1934285840e 0xa561b1814e851b 0x49e11d81271031 0xa163ae83bd0509)) (q (w 0x25e2151c367029d 0x182090c9550242 0x18600b800d0026 0x3a15ac2b912a9) (w 0x1f7c2ac81350c8e 0xd7c77641358f22 0xae63a68a131442 0xe3209ac7730269)))) (q (q (q (w 0x14d42d4802708a2 0xf344a640278a66 0x186c2e5821c858f 0x15640a28697001e) (w 0x51655589730fbe 0x2f3438c87651f52 0x312c0a2421d8352 0x2d5c7c887170eca)) (q (w 0x27f410e81a910b2 0xae414a80d1058e 0x5147768a38828b 0x28d20a2c2950e9a) (w 0x2eb40a28a8d079a 0x1ae2bc806a828b 0x29c6634145828a 0xae62ac817a843b))) (q (q (w 0xae451480950241 0x25630887e5164a 0x166c04a8c73098d 0x2eb430887e5164a) (w 0x1e0a04ac14501a2 0x25451c8765052a 0x15f426340958e9a 0x2f3204ac331012a)) (q (w 0x48604a89f9158a 0x5161d3812d132d 0xcc40cf80950242 0x4141148878812b) (w 0x295c48185130686 0x1d743b982ff050a 0x186c5298b708243 0x1f7c045865d001e))))) (q (q (w 0x1dcc46d875d0ab2 0x1b6103806c8573 0xae403081210355 0x3a090c061012a) (w 0x1842ea85c5094e 0x6ae30887e5164a 0x80c10380730499 0x49c4b4816b1012)) (w 0x2532030c0610c22 0x12c3a580351dda 0x3bec554404b80d6 0x1ce035874b02e2))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,4685909879624235917343),(3,16980287575),(4,42540468476321348054841368801700126760),(7,14631420108),(10,77380661380308377942892584),(12,77380144857960215316136109),(13,100609676443681),(14,1144053407936053374),(15,64877092053033),(16,96768164429864),(17,314474552821352054828417941533),(18,38387564191842029173121079),(19,2084424419136811421387095290827208362132157932728056324116),(20,139103321989303),(21,15101255893),(22,7932924201697455186054),(23,1008924528325951577),(24,77077286110168660109426740),(25,1008859099062337561),(26,132504036515864),(27,1153061707440644256),(28,139649050722388),(29,9445872500154973216928),(30,3925393985485532187203847015506620954735484948),(31,9445872510600132173981),(32,106115153920052),(33,1961687838644820449341805604379008460526850393944298348569),(34,138544371392568),(35,76473450434696401502257238),(36,105015642398744),(37,9408875428664354447384),(39,1144032511308537881),(40,13960249479),(41,1144053406526529648),(42,15033172057),(44,123155906043937),(45,72846045570350429480747041),(46,7932847631706153353351),(47,123153624596567),(48,42374030983496678026980402914174337064),(49,436896446344929305),(50,12885827648),(51,16107708528),(52,2576168112700718031724217452855328),(53,140202765656149),(54,1085462627079323688),(55,1085462629093507112),(56,9195020328),(57,631421964071232003732593614873),(58,172883050861754453946364628854679074504729),(59,9195003944),(60,9731907624),(61,139103321989175),(63,1139534415145435164),(65,954827998698676277),(66,1139543211977056444),(67,69824693149721),(68,86871888109601),(69,633902378470275652668515172404),(70,116558701961237),(71,869289846979493928),(72,1135034111972311080),(73,5192928282312693445347946916143266),(74,1148544363045322805),(75,123709689479364),(76,1040411787265081470),(78,37782916796574631043989524),(79,1085491219684401311),(80,16980295780),(82,1008875041846657048),(83,15101280465),(84,1148541615004549206),(86,118211392823431),(87,824246153117728854),(89,68009973429042745405259816),(90,531480287876939801),(91,8892339518569984729113),(92,5071206582755589413970742248382598),(93,106115691372568),(96,1491011),(97,96718751334932021088870425),(98,123708011634800),(100,7181353014),(101,93091568007182265675358227),(102,123151745294393),(103,633902378396466152879324528802),(104,1966310),(105,945896811412502722554310058062),(107,1013427578131193942),(108,1148538315798208669),(110,9298113876332685008950),(111,2535588430354003115126697197215773),(112,9408924972110694588512),(113,1153054009516753069),(114,1148552611329007782),(115,86321663205428),(117,117107988783156),(118,86321663090740),(119,117108525670534),(120,963870383600762936),(121,117107988668468),(122,64382863883806373038817333),(124,1085494518890553551),(125,130857387614374),(126,130857387475110),(128,990909030104014900),(129,421998986504385680278815897381602733481990),(130,1098981675117879348),(131,1396146124611698710),(133,2854842515468004562997050579441383273061908533),(134,14647012062339038109700),(135,139103723774005),(137,132506654990502),(138,609123627825693949460714111016),(139,67707778565886061436469312),(140,120960574447668),(144,631425893080150267528134262824),(147,968374534258720808),(148,8265109736052033847348),(149,42540468473847281733939415269549449256),(150,15100207189),(151,8892344059557907259444),(152,1148550409084174511),(153,74356059200793091890380840),(154,631425893485933588507073462429),(155,117656200593472),(156,9408708777334387671080),(157,1085473625350397992),(158,4685869359323895226399),(160,131953609867317),(161,1085469776657268776),(162,1035951623716372565),(163,1040455772025577512),(164,124826276897675129070723119),(165,55010736915379952298672181),(166,9408979023553701093428),(167,12885368856),(168,5152341173534926836467689682354326),(169,3579091736499086163988),(170,531480287272951833),(171,4353868498393769435161),(172,8080498149338322731155),(173,1148550411633877032),(174,968376734893375635),(176,5192928284126082179283936001097768),(177,102763306790159455309414420),(178,17047404663),(179,76170222797018131323084825),(180,792728653313507368),(183,1135023664799686749),(185,572020930256576553),(186,7822239228153448603702),(187,1139543211977121997),(188,1139480530552021017),(189,1139534415615680718),(190,309511609325593316669022961676),(191,572010482681241625),(192,1139528366354497600),(193,69824894378009),(194,77380661380299578292846751),(196,14227873881),(197,8228216244057733849112),(198,77380661420844620061180066),(200,37783322674486047780020292),(201,9335137992516717559984),(202,1148544913673740498),(203,37782510914146418796437529),(205,12885745728),(206,139102583947305),(207,15436611648),(208,9408879927316113047702),(211,37781219506949420338094105),(212,1335349),(213,1148550411231879325),(214,16107044928),(215,314474552895139031673011953689),(216,1139534415145738326),(217,1013430876330262687),(218,1148544913740849359),(219,314465182133594509408584589334),(220,940927521831035310835316924436),(221,77380661380285835135803432),(222,631425893670518148126872150178),(223,633902376256405119307027480616),(224,2576153250165031459983562138394644),(225,40047212550011432053880776452055957536),(227,794785313762075068886570934292),(228,139098758209588),(231,1085494518219137064),(236,69822587350205088104095784),(237,563003285439963189),(241,435603970127299843849701376495228788604960),(242,309521886338924840862033125405),(244,314474552489432272435614572573),(246,106114751766568),(247,69825498619960),(251,132503030833192),(253,7121298999746992775313),(254,9076883578784056729640),(256,64077754475566205757743129),(259,95118829191208),(260,69824894476341),(261,224307217989731),(262,216060880781411),(263,9445818456959310553295),(264,106114751782952),(265,106114751537192),(266,132504104607784),(267,1139534415010627648),(268,132503030603816),(270,8302025744948516880543),(271,8892312537111576248453),(272,10773348923201055662084),(273,97317987590184),(274,132503030849576),(275,90718635196456),(276,100617059360808),(277,96218475716648),(278,139103255052384),(279,94569074032693),(281,69824693051417),(282,127005338427432),(283,127004801294376),(284,127005875298344),(285,100616522227752),(286,96768164659240),(287,792724804889280552),(288,77379554494589265062920351),(289,34894767858756870447681648983888226573354873077804),(290,309515538777341538363645362201),(291,1040449725516734599),(292,9798992004),(293,1035927981531652230),(295,1785062513063979080228054243680278),(296,127007485730952),(297,9408924972108614131874),(298,1153045214564884640),(299,9408879915220948369448),(300,1085476375001964584),(301,117111142899764),(302,1153061707440627872),(303,80273342496853),(304,8302034746649542385821),(305,91270472073256),(306,1040435979809374248),(307,96768030212136),(308,9408979022453854183644),(309,15436333086),(310,1806001728584532012),(311,69823399128566813185818756),(312,58337644489916271792726056),(313,532372554315810976548017905704),(314,563003283292266521),(315,572025878058803225),(316,42540448221151261339671669089236426912),(317,8322211925),(318,102266259734690),(319,63777580441641),(320,1135024762163503129),(321,959372834509135924),(322,1139511322648936488),(323,32945590051500394952376348),(324,1085473624075337768),(325,72846303851792363083071528),(326,9002812830076719497256),(327,9408979022450968158381),(328,999917328065093779),(329,124807187431476),(330,12885368885),(331,1135024762163470361),(333,16913375373),(334,9445872500154502996125),(335,9335137974920974434356),(336,1067480119709958352),(337,12885434425),(339,1085473624209555496),(340,9408699765737154191400),(341,9408924972110090723521),(342,1085494518890553480),(343,77380587593326032367927348),(344,8302039252440206442526),(345,68175560081432),(346,1013416027352383512),(347,1013431426489106456),(348,631425893486001155146538827828),(349,117111814070405),(351,702640713216827416),(352,1022608294668062850242853929047),(353,1040455223410737285),(354,9445881522748464488607),(356,5172618633494152180603390147264674),(357,959348643239198744),(358,8265100725002743578676),(359,9408825884122060963997),(360,287221736372633977464543240212),(361,74356870965632472479989895),(363,130857386958888),(365,8523364153083968110728),(371,604181237950603195849439879221),(382,131954348843060),(383,12282388532),(384,12550823988),(385,12013690932),(388,1135024766794563636),(389,11363757329598631878681),(390,85771907293237),(391,73751411710929758876762136),(392,11363464596172608667668),(396,309512818362206001125912772628),(397,1153060608666992819),(398,100062269480985),(399,1148557009375518910),(400,103365100077108),(401,1098981675118133300),(402,1098981675118002228),(403,1098976176620339252),(405,1013428127551381666),(408,15436775508),(413,14093884496544566468639),(429,56630755106872),(438,262474118076930293647676858374),(441,954827997893296153),(443,117108525670452),(446,1153045214095073440),(448,2352920464969228040671787516952596),(450,96718677547955176494858271),(451,56630754844697),(457,693275741587137331949958537238),(460,1139516820543406132),(464,693275741697817789794676277265),(466,9408852904619977990301),(468,851275997957562420),(470,1139514621251829917),(471,106115557072948),(472,106115556941876),(473,77379554427031419408850968),(475,1148550411231936732),(480,14227767337),(481,7084410015748688412725),(484,15436316700),(487,2576168112700127735912759235444767),(489,69824693075993),(493,69825498357785),(496,8302021238599640678559),(500,563014830513266713),(501,1153061708313092311),(503,869299742987010207),(504,131956295262421),(508,68727396302904),(513,11437553313092724842521),(517,140202162692303),(520,1144019320927789214),(526,69827377692728),(527,1148550411634614491),(533,69823768121998931426541593),(537,16107700288),(541,1153054011261837488),(544,1139543211977195725),(547,950348591616016516),(556,38388006706510022328950809),(557,116561924366468),(559,38388006913682203868569632),(569,1035945575865442438),(570,14362222678),(572,117661971980372),(586,16107880534),(587,932334193106534532),(589,77077913330981370321977396),(591,69825767079992),(594,12214280245),(597,6752310062980900307046),(599,1040451373978804359),(602,29319919496377373091422237),(603,138554371514540),(604,126458064961577),(605,309512818362206003874893307924),(609,562996686424039449),(611,1884184),(612,572025877991718937),(613,66498779315106999467942022),(614,105565330546713),(616,314471831225602389870454767636),(620,1148535560240545856),(622,1139543210634780829),(623,990909030036832393),(629,1153060607929049303),(637,8523395679379462021252),(643,72845344589573134576918664),(648,138554371711148),(651,968380035039117471),(652,73753367331555736647417989),(655,14757800630218742456338),(661,74357940935342691024519315),(663,134702926586022),(668,76473782561672966346342588),(674,120960574849172),(678,1130537661654278292),(680,633901773896536665357279469592),(683,103367843577020005286076438),(684,1148557009375387855),(687,9298167940976811319452),(689,122060220711062),(691,1108010317332922518),(692,123709488226454),(696,56631358824473),(706,14757823148216879308818),(708,77380144655278989489971345),(709,1139532216122646624),(711,628947897159989211547749826710),(714,1099002018432000147),(718,106389051204313617334009887),(719,9408924951215812640820),(720,1531277205459083284),(722,76473561187221734990135458),(727,1035945567945400345),(728,117112150016204),(751,95118292983860),(752,4612235504314862706717),(754,869298643609600052),(756,116011228913830),(760,116554138837048),(771,4259615217133325877717608864581077478777798686),(787,14228004948),(801,1040432131183337631),(806,139652204839001),(813,64876890841141),(814,1884387),(816,77078356138425126470737972),(822,15436529718),(823,123709689479301),(824,1884273),(826,7896071240446439505981),(842,1139528367697559616),(846,138003139313814),(847,1711436585125765173),(851,14020088513050473570349),(859,131957301805228),(860,138554371571884),(862,314470019017617731374748778528),(863,9408924972110761697442),(879,1144045712428351662),(890,529902414494705247877689942041),(893,108312969576589),(913,1108007568553951367),(928,37783433354930146722947097),(942,16980549684),(943,16443416628),(959,118209782268051),(965,106390084249006641569308697),(970,1153060607929049247),(974,9335065932723589333078),(977,11843381719552337100862),(978,139101174472756),(979,2576158208877581997968002529034272),(980,4686035998006323879967),(993,963857191810539654),(998,1148550411634614448),(999,16913318012),(1005,1099003118413848724),(1021,631425591586592153365460287678),(1026,116558702256156),(1028,122060220588179),(1030,74357940782199408342237236),(1031,15384998937023700566036),(1032,1098981675453677620),(1033,9445881518898898518175),(1034,3547445),(1036,968374536339898420),(1039,1139511321575858228),(1041,2211045119104011747347490360803356),(1044,1013431975707672733),(1049,103363288014900),(1053,3252517),(1054,77078356093389130196861087),(1055,3186983),(1056,1153045213960839328),(1060,1783483730447679532),(1061,14362001449),(1063,1842030525603495980),(1065,38388006882151508784439321),(1066,77380550699843932397101228),(1067,9408969986661927780404),(1069,1098976177224319028),(1072,138552693194841),(1074,3547447),(1076,1153054010859307168),(1077,623995531359238160629116338228),(1087,123709353992340),(1089,14647120165776485146642),(1092,3285353),(1094,9408807852129016660127),(1095,126035018231867610875183154),(1096,130568490055422470280331314),(1098,127008492937426),(1103,9335151509363181977757),(1106,968361341596360756),(1108,76473819441644813566705826),(1109,16979361879),(1113,1148556459619655887),(1114,134698496589876),(1121,3514721),(1123,9039904516195934159002),(1126,2576175539735826751410799204818976),(1128,990909030104334388),(1132,1139516820878950452),(1136,132505447014536),(1141,968380035038961716),(1150,314474553264218049226603929629),(1151,9445602257235269116061),(1153,140200551833772),(1156,14362271844),(1158,7859114711802325475380),(1163,138552828133500),(1166,9408974489714014150812),(1167,8080642276071874658451),(1173,140204712927451),(1185,9076901570639692087446),(1197,309521886338924824917369618461),(1204,1148536114761687092),(1210,1148524020133584948),(1216,990910129816969268),(1217,8855437072709656502429),(1220,93697322468302865973043250),(1227,14362140758),(1233,117653516066873),(1239,9445872513898734166068),(1240,21103847425351937794003856275733348372),(1246,9445881510650816422063),(1250,106692315721923597861298232),(1253,118211795263540),(1254,66498779337645338905329716),(1260,1153060607525888052),(1261,9224385467181551575197),(1264,7859209280796557885492),(1265,4686035992508094652447),(1272,9371914363979785339006),(1273,135802303840308),(1276,15436791927),(1278,4612122914324849532953),(1281,123709421158424),(1282,572025878058819609),(1283,117661971980313),(1284,1013428127954034847),(1285,963886876409380920),(1286,77078356160951919358484642),(1297,1040455223410835663),(1302,849265253923603832262216835094),(1317,314471832406347149468475039769),(1319,48384350527513),(1320,1108009218089869462),(1324,314471831225602389870454898708),(1325,1736821),(1326,1153061708514320560),(1328,1085494518890553540),(1363,63777513340953),(1372,2576175539736011340464121482543136),(1376,2393485283571957786742675004956694),(1377,64877092315192),(1378,123159665344601),(1380,135802303709236),(1384,55011622525754514354896924),(1385,1098981673708707892),(1390,981902929958592674),(1391,702644564997996597),(1393,3383607),(1396,14093884498192760234015),(1397,3416445),(1398,2535588435190149223542019976560672),(1399,2535603292888878138225496202870816),(1400,7564052382712138514580),(1401,130857387319462),(1402,1148557009375371469),(1405,117110606028852),(1406,2576175539735826751410799204630559),(1407,9408924972109620846768),(1408,9445818447611515347106),(1412,1080950232232017972),(1413,1013427577191202902),(1414,3383679),(1418,117661971980374),(1421,4612082381927599218717),(1425,9408947493956987871391),(1426,1153054010859307228),(1427,572020930189393945),(1429,2393564522011669832017055712542742),(1430,2576168112700718175857000131002400),(1433,633902378027486230457500319903),(1434,7084369465202650300469),(1438,3416405),(1441,631425893670518139329705582754),(1446,127008023134358),(1451,3514709),(1452,105016045478050),(1453,14093884498194169970750),(1454,9445881522748867313852),(1455,122060220391559),(1458,963856087936049173),(1459,1040455773166428295),(1460,9408979022453115945148),(1480,968383332164452484),(1483,64877964755000),(1484,1040449723704950919),(1486,12544200349672429617172),(1488,1139531666433941652),(1490,53330005368857),(1491,1139543211977056432),(1494,5906030645),(1496,139102516387987),(1499,3416373),(1505,117111746961555),(1506,925720),(1507,1966104),(1510,64877092151349),(1513,1148522920622260386),(1516,1134960438653132824),(1521,1004416529646256264),(1523,1148557008301629628),(1526,8892402623948336406704),(1537,11400650854583918886972),(1538,2535603292888287675761057945911316),(1541,1884201),(1542,140200686117036),(1546,1108003719121903763),(1550,864782941971464232),(1553,1098995421161300116),(1556,2535603292888472296343975930331168),(1563,2576168112700238546999185020272672),(1565,314474552489432276835339001887),(1567,123708816556165),(1568,869283245211238424),(1574,14020097521899197399100),(1575,314474552489270129104798400543),(1579,7932964725840985636894),(1581,77380144857956366622785709),(1588,869298643609600157),(1589,93091900066591091609247764),(1591,1013427578131185728),(1599,8523395679381877997718),(1600,139103657705574),(1601,4612082381928203198493),(1605,5838905369),(1606,121510263652550),(1608,93090424309049696622772249),(1611,2793753),(1615,123709353599109),(1620,531473140246126647),(1624,75566940623001156706558099),(1627,8523260544995784310824),(1631,38388006895680449608409117),(1634,1144036915261579422),(1635,8302025743298779676831),(1640,1153054011731583152),(1643,819740899793092629),(1644,954848893044170884),(1645,17047617662),(1653,118210789040275),(1664,131953609973814),(1668,1153060607928934560),(1679,335896),(1683,466985),(1684,16913170549),(1690,123709487833223),(1691,1153054011731746992),(1693,1148541614467629206),(1696,16107044905),(1697,1966121),(1700,9445602263833748308143),(1711,12885426217),(1713,1085494518889906311),(1723,9076667379610442629270),(1728,69826773712952),(1736,16107618358),(1739,16107864148),(1741,2064501),(1754,9408979020804250935458),(1756,1085491219550183581),(1765,116556152111160),(1766,7932901679850289528979),(1768,2576175540340474259280834415018016),(1776,2576106208444534865831480120311828),(1792,7674638256169058181253),(1803,14020088509750529458235),(1809,118211594346631),(1822,130857387704535),(1823,1148550411634622679),(1829,17047142519),(1830,14362787959),(1831,127008023158934),(1836,623995532539951397781544075412),(1837,68725987008568),(1840,9076622340864584368191),(1842,124826276771579287373799446),(1848,127008492937429),(1851,1153027619290603581),(1852,127008023117960),(1853,114852565098911131977351237),(1854,8458074326609085509640164817412178),(1860,2576175539736011340464119670374431),(1864,77380661402830224773333190),(1866,1108018014988132518),(1867,64877024944153),(1871,106390084249006641368006681),(1872,106389051190801168647585809),(1888,132504439890055),(1889,13960265861),(1892,2352999702804366491168061698342932),(1901,1040455223410417811),(1903,127008694296791),(1909,37782658488101757654376473),(1910,63778587344952),(1911,436884901674262553),(1913,2576128490155799620174094440783916),(1926,132506252247176),(1936,17047535735),(1937,531488533610160153),(1943,1153054011597529264),(1946,1108003720128938134),(1948,64876890751001),(1953,64876890726425),(1955,63778184683576),(1963,9445881516150320775343),(1966,563014831117606968),(1970,531488533408841753),(1971,46733002727449),(1973,871547570167862407739535269919),(1975,68725315657753),(1979,1153054009650970799),(1983,68725382774839),(1984,68725382766617),(1990,63777580523575),(1992,64877092053017),(1995,563003285574262839),(1999,9445881521099398504670),(2005,1148522920622260288),(2010,1040435979809603750),(2014,1130507972356915350),(2019,96717644530285399425548319),(2025,139102651064525),(2028,47834460512281),(2029,314474552895283167754157989920),(2030,2576175540340953888138649257287712),(2033,119860593524760),(2042,1099002018432434381),(2043,124809670992077),(2045,531473140246044697),(2047,572004985794191385),(2054,6715317451105015078933),(2067,531480287273033783),(2075,531488533543059481),(2091,596756921153919078720158818454),(2117,54981286076437),(2118,17047535742),(2119,12214345785),(2121,9076883578784056729766),(2126,15436873824),(2129,860288145685758111),(2133,531480287273033753),(2173,7822356348138817650820),(2184,77380144799406273536245936),(2186,702630267588354072),(2202,841834289289466077568756391956),(2204,77078356138431724748464290),(2213,15033172009),(2219,10604126238),(2221,16107962464),(2224,17046683689),(2237,843800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac3a58eed1555 0x3bb4510416b86ce 0x3dfc1b3806b0e96 0x5ae1b3806b02d6) (w 0x39f20b8c36706b5 0x1aa40c8424d8e96 0x21cc1c28043089a 0x1e0c38a8717049a)) (q (w 0x9142ce8f6b098a 0x5c452a8a99138a 0x9ac84e87cf0b56 0xcb44b4801b0192) (w 0x153c3a582b902d6 0x254338807300d6 0x97a021c04b06ce 0x12e00b800d0026))) (q (q (w 0x13347bf40438086 0x10c0cf40739426 0x1f3c261866c8087 0xa8c01b8061098e) (w 0x25406887e50356 0xde0cf80430242 0x1d2c021c2a30f05 0x67c035803713f2)) (q (w 0xde1988037028a 0x18619e8b59047d 0x7ea04acd290f05 0x9c401040c98426) (w 0x32610980790192 0x99a090c12d01ad 0x28820a2c21300f2 0x19b20b5c7650ed2)))) (q (q (q (w 0x92a0b8c06b175a 0x4c4133823d00e2 0x38c0074131842a 0x29741fe81851026) (w 0x1c2a071c7730fce 0x143403c80ab0536 0x297407180a3040a 0x131c2d787e7042a)) (q (w 0x6ec21a8a0d18d2 0x1dd41fb813b0126 0x1f9c10a806b02e2 0x24e0d4803701a2) (w 0x24c09080c50011 0xdc06887e70dc2 0x4e409840098662 0x1043f38215085e))) (q (q (w 0x187c10240938dc2 0x1c2469b800f0a1a 0x24743678f5719a2 0x1f9c52e859f0bca) (w 0x26da051c3b10f4a 0x28c049404b8096 0xdc0688009042a 0x1ac0a040098096)) (q (w 0x1dc40d0834a806f 0x324489a80268127 0x1c6438b8bb7167a 0x4fc3c1915b104e) (w 0x2f1c06d809301fe 0x51c39f888d00b2 0x1d2c1af80370472 0x24219846700d6))))) (q (q (q (q (w 0xde0358bcc804f 0xda049ce4d1799 0xde01389470ece 0x456c4fe827b0929) (w 0x24fa01bc027006e 0xdc51987671f22 0x111a013c06b004e 0x34ec3378529095e)) (q (w 0xde76f8467032a 0x4b40258009092a 0xd2a013c0270157 0x16c0f140e38236) (w 0xfac162800f19a2 0x16e3c885590fbe 0x1f7c89c81bd16b9 0x32da08dc6c70ee2))) (q (q (w 0x5d40e34131975a 0x4d402d8b35201a 0x2eb40258a29143a 0x3ec11c806b0ee2) (w 0xd7c00480270d8e 0x4d60a58a1c80b7 0x4d40ed8f671291 0x3ec11c835f00b6)) (q (w 0x4c400480270d8e 0x2401386c701f6 0x39408d405b80d6 0x12c48b80930472) (w 0x251a049c06b0012 0x4c61af89fd1cb6 0x4c453d8a4f1291 0x16c03580270126)))) (q (q (q (w 0x1d9c14a8dca8127 0x1ac02d80931466 0x6d4281800e80b7 0x18447cf8737019e) (w 0x62049c41f0fca 0x1f4c0c680a903ee 0x1dc411c86790e6e 0x1e0a00cc7e50d8e)) (q (w 0x39343a5835f162a 0x16c049812d0032 0x31bc0258009004e 0x12c013805b0126) (w 0x1cfc0a340278012 0x119c6c8805b84ae 0x1ac5d68009004e 0x1cfc14782c8819f))) (q (q (w 0x95c4de852f0bd2 0x4c63f183f70472 0x4d67268f911279 0x2641648077011d) (w 0xc1c579846b0daa 0x16c29785e90e7e 0x4d41fb823904ae 0x9c004804b0f7e)) (q (w 0x1ac5d680cf00d6 0xfac155800e80b7 0x272047c6c70fce 0x24f204ec36301b6) (w 0x23c48b809d04a6 0x1a8c0258db519a2 0x85436387e70e06 0x9c004805b01c2)))))) (q (q (q (q (q (w 0x16e0358bad00d6 0x16c01bc0370241 0x9e004804b004e 0x49c7da82a90131) (w 0x364417f82390efe 0x16e01380090f7e 0x1f7c04583eb001d 0x244514408b8ab2)) (q (w 0x89c08a88108123 0x49c33c80990e52 0x27617f82390efe 0xea4192810515a1) (w 0x1fec1e58eeb12c6 0x287c4e28e9f0bd6 0x8d439b87290e7e 0x3740ad80fb1c7e))) (q (q (w 0x287449e82a303d6 0x22c048809d1426 0x12c3df805b0d8e 0x1ac01380090ee2) (w 0x1c403b809880b7 0x26626687828123 0x33e3b4806b1951 0x1d2c0678099127d)) (q (w 0x16c196876900d6 0x2663b88e9080b7 0x33e11282350041 0x8e414289031f69) (w 0x28cc4d180f105fe 0x1d2c004827b122e 0x3c602d806b004e 0x98c19080710f85)))) (q (q (q (w 0x2f4c2048207022a 0xbfc11c83471f6a 0x393402141218ee2 0x1d2c004804b0242) (w 0x10e02d806b004e 0x10c0908073127d 0x9c004804b01e2 0x95a021c05b00d6)) (q (w 0x3c8c4a5405b85fe 0x19c6c887690d16 0x10c02d806b0e96 0x23a02dc009004e) (w 0x8543f386c719a2 0x24021805b00e7 0x6fc06385a0811f 0x2bb445f837f167a))) (q (q (w 0x138c35185ab0c82 0x2bfc38181c502c2 0x3842cf814d09b2 0x1b8410a87e70d8e) (w 0x10c209808f00b6 0x243b8804b00d6 0x2ac013c0270e96 0x31bc4d18a0a8087)) (q (w 0x10c00c80931c9a 0x9c09680090096 0x240258027006e 0x286201bcd97004f) (w 0x8e407d4043975a 0x10c00480370d8e 0xa547a3405b804e 0x29ac3a6804b04a6))))) (q (q (q (q (w 0x16c5348009006e 0x6240138043004e 0x316a021c02714d6 0x2c8c59980990286) (w 0x107c36387710c32 0x11e45e6405b8fca 0x545348a310ece 0x10c01b87e50126)) (q (w 0x5601380090096 0x28c41aa808b0129 0x27450c876900e6 0x1dc400a80370d8e) (w 0x9c3df804b0012 0x12c0498a6b0312 0x10e0048037004e 0x10045e9814302d1))) (q (q (w 0x1ce17f82391f6a 0xd5402185f114d1 0x5401b80731432 0x22e013804b0012) (w 0x36d44a28d291e45 0x29a43b3808b1462 0xdc0398a190086 0x9c0258009002a)) (q (w 0x26013804308f2 0x2a432b40159a86 0x1f844958d09014e 0x302c18f8aa0804f) (w 0xde004868d002a 0x22021c253146d 0x422c25d408b9816 0x23e2d583650d1a)))) (q (q (q (w 0x2a8471f87290235 0x2434680150096 0x23c031894a812b 0x287c0458a8b012a) (w 0x1ac004868d0a9e 0x23c4848782811f 0x24346874b06ca 0x325c0b1408f80d6)) (q (w 0x1e0c49687170742 0x36c0cb837f0b12 0xd8458d8973129a 0x1f9c1fb8041006e) (w 0x45c50f80431472 0x54370804b0f7e 0x2434686890e96 0x7c020403780d6))) (q (q (w 0x243448a211472 0xdc26c876700d6 0x287a00fc0150dc2 0x12c047801f0086) (w 0x9fc004868d002a 0x7e004874b00d6 0x4b4045809314f9 0x24025868d003e)) (q (w 0xe2470b4015802a 0xde0ce8916803f 0x2600a83c10011 0x2d0c00ac5c7001d) (w 0x10e3b98af50ab2 0x922025c11d0491 0x3600b800d0026 0x22009c57f005d))))))) (q (q (q (q (q (q (w 0x2f0c56e401787e2 0x102c15d82cf1722 0x434083402f801a 0xc0c2958e5880d7) (w 0x2e444f0802f139a 0x272c39185610cba 0x1d7c02185210ee6 0x2dc7c8408b801a)) (q (w 0x10c3e7816b098e 0x22c00680170012 0xf22045c009002e 0x131c017c02f04ea) (w 0x1f3c29087730ac2 0x5c00680090086 0x39c40454043a13a 0x39c4021408b8012))) (q (q (w 0x27842b540438012 0x343af8521101a 0x924079828c811f 0xbfc093808f023e) (w 0x22c021849b0ebe 0x3400b87730012 0x302a00bc0090056 0x5e00480171ce2)) (q (w 0x2552021c4cd029d 0x119c263408b9fa6 0x2f1c229850108fa 0x188430d800f0012) (w 0x119c23e408f802e 0x114c6a18c0b0a02 0x186c00780090127 0x2b7a04ac0170c42)))) (q (q (q (w 0x1dc25884df0996 0x393c241847d095e 0x266006845308ce 0x14043e7802f08f9) (w 0x3f4c229809901a2 0x188430d800f0012 0x24049808f002e 0x5c310861b001e)) (q (w 0x2e441698248805f 0x234412d83770abe 0x272c7e984531846 0x14843b9802f0ebe) (w 0x186c00786110012 0xbe00680170c42 0x186c00780992139 0x5c308802f0c42))) (q (q (w 0xc2047c0950012 0x1884017808f059a 0x5e00480170c22 0x3e42017c2210195) (w 0xbe41c040319c96 0x4243868ac0811f 0x3541c782f705a2 0xc141a2409386ba)) (q (w 0x25600690a304fa 0x105a04ec61d001d 0x142466340ab8f46 0x294439789da816f) (w 0x1c343d340cb8a4e 0x3461ee835d0382 0x1104275820f001d 0xb9c2a340e18fd6))))) (q (q (q (q (w 0x28d42d58a4081e3 0x2f644a240fb9462 0x4261088d48820f 0x2512086c1f104e5) (w 0x32c10e4117a22a 0x14a408e856a8197 0x7b410880948243 0x2563bd810d024a)) (q (w 0x4363a98c0318d5 0x4d62ed85c9001d 0x115c24c8461043d 0x3a09cc2bb00ee) (w 0x9f209fc56914a2 0x341f74141801a 0x52e00688fe8287 0x17920a6c00d0759))) (q (q (w 0x346344161801a 0x5a6006849682c7 0x2b720b5c00d1219 0x348514171801a) (w 0x6360069056830b 0x20f20c8c00d1151 0x342d24195801a 0x67600682ae832f)) (q (w 0x13ea0d0c00d0655 0x3458041a9801a 0x6d6006829e8357 0x1afa0ddc00d04dd) (w 0x3405c41bd801a 0x4be006812e8173 0x3220dfc00d1721 0x3408d40c9801a)))) (q (q (q (w 0x28e00680a28237 0xb6a030c00d00c1 0x340ec41c7801a 0x4c6006813083b3) (w 0x452099c00d0265 0x3400c4115801a 0x16e006805a8033 0x64a006c00d00e5)) (q (w 0x1fac2758ba702e2 0x64e23382c280e7 0x820f1c1430861 0x26242c74021846e) (w 0x8c4488811310ca 0x119c3bb8c4f15d2 0x78a0fdc3e50eda 0x78e0a581f103da))) (q (q (w 0x3a0b4c0ad02d1 0x39dc6e841ed8b9a 0x84e0e985fd1d12 0x2a345108a091329) (w 0x87e2ba82c0843b 0x762110c7270a99 0x95c18380918122 0x29c1d242318f7e)) (q (w 0x142412e8278846b 0x208c3cf423f8fe2 0x632122c787189a 0x1f6c33c418d8472) (w 0x1dd4363823901ca 0x78c108816281cb 0x16e406f414b8296 0x78401140df8ea6)))))) (q (q (q (q (q (w 0x24f44a7802282c7 0x1c4124402392ae 0xf8400741e180ee 0x93637a8a7a8497) (w 0x2552129c57500a9 0x11ca12bc9330f52 0x1aa028c47d00a2 0xcb4060884906da)) (q (w 0x96e6408aaa80d7 0x29da0d8c1b11465 0x8a41a14217842e 0x6c60d88a8684bf) (w 0x9ae03d80291455 0x2552095c7e90255 0x2a22137c2b500f6 0x5c515427189b2))) (q (q (w 0x1cfc5cc42739436 0xa9c11e802d16ce 0x29fa016c239042a 0x2a1a11ecaad002e) (w 0x34a13ccabf002e 0x34e44185850916 0x28e451a8cb7043d 0x208c00f421f865a)) (q (w 0x267200fc74d0d3e 0x28ca13ec98f002e 0x2a5a13fca43002e 0x2ada146ca7b002e) (w 0x2992147ca81002e 0x290214dca49002e 0x2d9c124429f8302 0x47c1838d768553)))) (q (q (q (w 0x176400a42ab8ef6 0x2a2c0148aa0802b 0x6c60d88a7a8053 0x242157c21714d5) (w 0x8e454480918efe 0x9ac54b41318262 0x9ae13c81b1002e 0x1584242852903c1)) (q (w 0x1ddc76f80a70856 0x5c53e42b588ce 0xac15742b99546 0x15fc02a857d0362) (w 0x96c0158a6e8577 0x119c09285628583 0x281c1588a19131a 0xb0e2bf80550afa))) (q (q (w 0xb16430802b150d 0x2652027c04f1511 0xb1e51c8a8d013e 0xb2654280171579) (w 0x2912166c02b14e9 0x33ac32d81e1038e 0x292414d84670ec6 0x78214dc0c114aa)) (q (w 0x2862167c1d90efe 0x3a169ca3100a6 0x39c4311861d0132 0xdfc57888048133) (w 0x1d400780bd0126 0x288c5a68a19131a 0x30546758edb03ce 0x1e40f089250a52))))) (q (q (q (q (w 0x3b7c04b80a71cf2 0xb043bb84670056 0x15fc2be80550576 0xd8c3a687630306) (w 0x5c0278bac812f 0x9ca15dc09703cf 0x9e452182bb0262 0x4c604b823d002e)) (q (w 0x393c738851913e1 0x44d464842bb88ce 0x2cf43c187190e2e 0xd8c3a68827176e) (w 0x166c29c42d581b6 0xc5476482d986fe 0x3e443a687190e2e 0xb6e06d81eb06c6))) (q (q (w 0x21cc01e82d9082d 0x21645db8b571186 0xd2c2f583cb05b6 0xb541c980ff18fe) (w 0x1cf415d8a7901b6 0xae439b87290e7e 0x8e40a380fd19b6 0x4c40f581e704e6)) (q (w 0x13c13c828f06c6 0x8f400b84670eee 0x33ac018403d812e 0x3b7c0538e7903c2) (w 0x13c233803d152e 0xc600b8097047a 0x9240f0846b1615 0xf63ad8c9f0b2a)))) (q (q (q (w 0x3c0688795131d 0x2c940bb8e950bd6 0x2a1411c87790fd6 0x29f403a868b1436) (w 0x1fc5b2838f03ba 0x60c503858b007a 0x1d8c1ed81b114f6 0x2a1c53f83630e9a)) (q (w 0x1a2c15c40758062 0x46c04bca8500ff 0x34654480090eb6 0xdfc13e8b6505a1) (w 0x2f9c0ca803d038a 0x2eb42bf8055004e 0x2409b80d104e6 0x29fc54380751512))) (q (q (w 0x392018c74d0062 0x44c0ad813501de 0x36411a403d8472 0xc6645803080eb) (w 0x19bc0a3873d0375 0xac76f8a19014e 0x119c2bf857d00aa 0x71c03b89f081a3)) (q (w 0xac53640d99c9e 0x15f402a868d01cb 0x3be01881830afe 0x153c07ec68d0571) (w 0xc2077c03101de 0x3bc12d810f1096 0x15c4018c0ef052e 0x76004801c81df)))))))) (q (q (q (q (q (q (q (w 0xac08dc0551f21 0xf4c15741318eca 0x85a098c3630262 0x8b40d8812d000e) (w 0x9fa098c131026f 0x4dc2a7813104d6 0x4940f980ca8263 0x3e4407280548197)) (q (w 0xc434180ef0eca 0x1a0c050836307a6 0xac522415b8062 0xac53c41779492) (w 0x42a0cac017152e 0x3fd40c387330786 0x193c0548af510fe 0x1f840138299014e))) (q (q (w 0x2a241348b691256 0x8b4003875b0b16 0x56c7a18195003a 0x19ac07781310826) (w 0x902013c0310eca 0x2a1a053c2551082 0x1d9453b802b1d2e 0x9c0778a950062)) (q (w 0x9e2077c36307a6 0x1d9401380ef1d2e 0x2644b640278062 0x272018c95912e6) (w 0x5c4b6409d8c46 0x8e404840ef92f6 0x2441188a888123 0x8f413f8ba504e6)))) (q (q (q (w 0xf404b410b87b6 0x29e201ec24d1512 0x9cc01e801701b2 0x3bc08589fd1dde) (w 0x9c13a862f047a 0x2453c403d87b6 0xd8c72d803c81b3 0x5640b8403d804e)) (q (w 0xf2085cceb023e 0x29a01ec57f070e 0x29ec54487e903f2 0x6a2098c19501b2) (w 0x119c30981598cde 0x2a5c544815b9dbe 0x9f4098852d0012 0x28ca098c23d04fe))) (q (q (w 0x60c09841879b72 0xb1c53f4183807a 0x29ec0598a328353 0x4001806a8167) (w 0x29bc309898280d7 0x71e4b9899514fe 0x1a2c0f3c02b14f9 0x154116c68b14da)) (q (w 0x29ba118c57d007a 0x60a10eca7f043a 0xc08142358462 0x83441f88910a3e) (w 0x1a4446b88d51112 0x239c03580d28007 0x213c424826d1122 0xf7c00186ab0cbe))))) (q (q (q (q (w 0x2b8c58681490c0e 0x214440a84ad0b4e 0xe741858741021a 0x1d8c14d83630e9a) (w 0x2632001c2f70f0e 0x15f45038a31013e 0xac0c3803080d7 0xc601e805500d6)) (q (w 0x34451980c51435 0x6b40d480310006 0x60c2be8055046a 0xe01e8131004e) (w 0x119c15881591319 0x3a069c02b1dbe 0x6cc11085b113b6 0x6b2081c5d110fe))) (q (q (w 0x3540c180310462 0xac03540038006 0x263c0fc823e8063 0x1540188a691466) (w 0x27c54b40318afa 0x9dc00b827f04fa 0x1a140d680310166 0xf401380030f36)) (q (w 0xf4c53840039916 0xd8c540828f0056 0xf40018a8f1916 0x220c000802e8007) (w 0x2124105883b111e 0xcec00f868b109e 0x2bac48886a707a6 0x21942ff8605176e)))) (q (q (q (w 0x100c42981a710be 0xd8c3a682f707ca 0xb3a000c7870ec6 0x28d453d8a1d0472) (w 0xf4c116401f951a 0x9c1b18001003e 0x614d8003007a 0x28ca017c21517d9)) (q (w 0xbc018ca39056a 0x2d6c02a86bb0a12 0x100c43289110f06 0x1d8c1b1874d07ca) (w 0x286c0158a1880d7 0x286c068841c821b 0x7c01880c51442 0xd8c00081ad00d6))) (q (q (w 0x6001803d004e 0x28c200fc7630235 0xbc035ca330056 0x24441e98b5b0d76) (w 0xd8c1f2840310ca 0x1aa068c5090ec6 0xf4c08dc10d018a 0x6b400f80d10263)) (q (w 0x9c1b180010d0a 0x11d2000c003007a 0x1da47b28003832a 0x7e01e83630e9a) (w 0x24406b812b1511 0xa34370801f04e6 0x119c888401f807a 0x14243f8802b0123)))))) (q (q (q (q (q (w 0x6b413880d1842a 0xf4146827f003e 0x13e0278782803f 0x1d943428271002e) (w 0x1d34000801f047a 0x15f4538400186c6 0x2a04147802b083a 0x9c1b18001151e)) (q (w 0x40a000cc8b007a 0x1bb4034401f83e6 0x7440d783dd0dc6 0x1a63c3876306c6) (w 0x263c5b2801f14d1 0x71c069c0c701a6 0x322c000802700d2 0xc37080d501b6))) (q (q (w 0xe06d8c8b007a 0x2bac2ff86050489 0xf7443986930156 0x1d340e880c3035e) (w 0x35406d839106c6 0x29ba034c7870ec6 0x34c4ca8973003e 0x2a41db40d3818e)) (q (w 0xb242e88a8910fe 0x1a4077819501b2 0x9c14d800301a6 0x31c6458001007a) (w 0x263a001c0d501b6 0x31c0158b65003e 0x494414813e81a7 0x263450c877b03e6)))) (q (q (q (w 0x8044b58a690562 0x1a406a80d30207 0x464580db02ee 0xae2069c027007a) (w 0xc06980db8d06 0x107414640039916 0x9c1b1800300aa 0x912001cc8b007a)) (q (w 0x18142be8aeb02ee 0x82443986930bfe 0x1d3406181af0382 0x92a069c39106c6) (w 0x7843fa850911c2 0x7cc07480a70366 0x25b44c785d1003e 0x104c3cd81030056))) (q (q (w 0x29e11980d30f7e 0xc440dc86650485 0x17fc5868bb715d6 0x21c443984ad011e) (w 0x6bc1ee81c115fa 0xe441b1874d0186 0x23e0ee87870ec6 0x250a061cc8b03cd)) (q (w 0xf842a380af034a 0x16c422b860d0b32 0x21fc2a28221001e 0x3ef439680b88257) (w 0x68c46340b98696 0xf2c0e1414981e2 0x5240c680b903ee 0x8e41b1800f0b62))))) (q (q (q (q (w 0x19440b6830d0ef2 0xc053839103ba 0x9c01e80011916 0x3d473081c28173) (w 0x19e403b86f9015e 0x193c05c8ff711c2 0x2a1428481130256 0xd8c0b680c30d16)) (q (w 0x263c10e82390ef2 0x1344086808f0056 0x5dc1c8874d03ba 0x400180a70466) (w 0x2e66458027007a 0x1dc05780f50695 0x2ac00783cb11c2 0x1de3b185eb0c1a))) (q (q (w 0x2e4057c5c103d9 0x1a2c542811300ee 0x87411c87790186 0x4340b6878706c6) (w 0xe443a681dd09a2 0x29c047802b131e 0x322c1198177007a 0x265c01380010006)) (q (w 0x4fa03bcc8b0056 0x4940f08249187e 0x26343bd880916be 0x43403b8a690562) (w 0xe443a681dd09a2 0x5dc01e80a7011e 0x40018c8b0466 0x15420e4077804e)))) (q (q (q (w 0xf41b18077014f 0x22cc0574077804e 0xac04b40af876e 0x322c03b803d051a) (w 0x9f430c80af0173 0xac54480270f36 0x322c03b803d051a 0x14422980a88187)) (q (w 0x142445980af0032 0x9cc05c80198056 0xac54480c30126 0x1dc14680270f36) (w 0x40ee803d1916 0x19346418a7880a3 0x401380510012 0x6404b405180ee))) (q (q (w 0x263c0e882d104e6 0x2a241c8874d00ea 0x51a00cc02b0f36 0x93c23380ff0ace) (w 0x7447c887191e42 0x9cc3bd80cb133a 0x2a2425d8f670b36 0x64004864d14f2)) (q (w 0x1dc146805101de 0x41c88c8b0006 0x60138363007a 0x6b2001c02b1095) (w 0xc00040198d1e 0x3e4416184b8807b 0x15f464140518ec6 0x5dc047805080eb))))))) (q (q (q (q (q (q (w 0x3540ee84d100ea 0x34a028c3910e9a 0x8cc0bb810300d2 0x62028c62f00a2) (w 0x28c4534898d013e 0x15f458d401980a2 0x189c08d406986c6 0x144034801908b2)) (q (w 0xd8c1e9801880d3 0x660138001007a 0x1d6028868f0235 0x1a3c0d687f110d1) (w 0x7fc03a88530bd6 0x1440348a3112d6 0x41b1801907a6 0x15200cc03d004e))) (q (q (w 0x6420e803d8afe 0xd8c264802706c6 0x3f40004019804e 0x1d341b18aa70032) (w 0x3014333894a8003 0x24c4046811701be 0x5c4ab87870e9a 0x53c49f802b128a)) (q (w 0x12a00cc001013e 0x17140b885631d86 0x640f98261016e 0x6628486131a6a) (w 0x24fc0a7808915f9 0x45c2f0893d018a 0x25143c3874d1262 0x24f2013c0011266)))) (q (q (q (w 0x244c67581d508be 0x119c156807903c2 0x254c00c8933129a 0x1a0c000801712ae) (w 0xeca025c0011296 0x1463f881ff06fa 0x64013804b127e 0x1424015801712ae)) (q (w 0x24c200cc00112a6 0xe441ce893f00a2 0x44a985090032 0x9e04c84c68033) (w 0x95c7ae804b928a 0x255c3cd876306be 0x400c8949002e 0x9e000802680a3))) (q (q (w 0x145c133830703c1 0x3d7418c84a50436 0x9c4a28189011a 0x255c3b189310b66) (w 0x1a610a8001002e 0x25449e81db0095 0x644a4895300d2 0x12e0008051127e)) (q (w 0x24f4034c02d098d 0x24fc3b188fd07ca 0x12c49985fd00a2 0x5c4ab80191292) (w 0x7ea03ac00112a6 0x255c016893d05ee 0x44998949002e 0x1de000802d898e))))) (q (q (q (q (w 0x9240748bc30215 0x1dc2528e23011f 0x148403a89310272 0x14449f801912a6) (w 0x244a03ac04b0002 0x75c49880490192 0x7bc6148cbf094a 0x1d44a281070312)) (q (w 0x24fc02589330bfa 0x1e1c3cd874d00a2 0x644a4801712ae 0x9c4a3404b8002) (w 0xb449f40518002 0x23a016c001128e 0x14401684a50276 0xe4449f89470272))) (q (q (w 0xb6000839d1262 0x25140f780690949 0x12c1c8893f005a 0x5c4ab80191292) (w 0x660008953128e 0x29640bd81a11279 0xa74309808d01c2 0xac00b89570e9a)) (q (w 0x403982bd0fd6 0x26c42f5803a805b 0xac3a6808d0406 0x24fc49983dd029e) (w 0xee000801712ae 0x5341078085001d 0x12e3f584eb0bae 0x24c41c7802d0075)))) (q (q (q (w 0xaf411282190096 0x9bc3f58073127e 0x20a016c00112aa 0x144998763004e) (w 0x44a4801712ae 0x251c4a98019005a 0x6246c040058002 0x255c3a68051004f)) (q (w 0x12944a9802d1292 0x1401dc93f00a6 0x251c00b801912aa 0x54078404b8002) (w 0x14843ad8e4f0876 0x14625a8945098e 0x5c4ab85fd1262 0x3ddc00740698002))) (q (q (w 0x1d6c2ee803f032e 0x9c01fc4dd0fda 0x1294025893300d2 0x24fc10a80530fda) (w 0x5c4ab874d000a 0x64016894912aa 0x16000894712a6 0x14498838f0075)) (q (w 0x251c00b801912aa 0x17f4028403b8002 0x1fb4252803b1266 0xe3c49f821500a6) (w 0x255400b89571262 0x254c00c802d1292 0xee0028001128e 0x254c01a80530949)))))) (q (q (q (q (q (w 0x1bf42a8404b8002 0x13d40078793113e 0x2ec40f081bf090a 0x2514045875b0272) (w 0x255400b895703de 0xdfc000802d1292 0x24f40c48bac80a3 0x24fc10a8053007e)) (q (w 0x1401d804b00a2 0x644aa802d1292 0x44a3801712a6 0x660008bc4800b) (w 0x188c05682910491 0x171c00a845702e2 0x1d6c2908ba10a92 0x1600c8004805b))) (q (q (w 0x92200cc30701c5 0x7847868d6308ae 0x8e402480188077 0x238400740198ef2) (w 0x244c1f0807904a2 0x253c0118163038a 0x6449e85090f7e 0x25542a78a030076)) (q (w 0x660008005021e 0x7a011cc41047d 0x24fc00c893101d2 0xec08781990046) (w 0x2524002854f1406 0x8bc14540198002 0x63c489808100f2 0x2f40e281d50112)))) (q (q (q (w 0xe4405582b70f86 0x24fc089834b07ba 0x1de411c8049060e 0x180c4f1893d018a) (w 0x2c00880191266 0x153c4a48a030076 0x25543c386e10ece 0x396c0008005021e)) (q (w 0x4002810f12aa 0x8645e182028017 0xec459800f04ba 0x1f9402d81bd0f9a) (w 0x240528011883e 0x43c4aa800b12ae 0x45ea005c001000a 0x4005894d0002))) (q (q (w 0xaca005c001178e 0x2fc1a1401984f6 0x9943bc823903c2 0x12414a84c703b2) (w 0x1400c800b094a 0x60008d1f0002 0xb22002c6e11b21 0x3f4c016400b8d16)) (q (w 0x28b42ab8f8c803f 0x24fa011c57f0222 0x3ac193402d9f2e 0x4141403f8606) (w 0x1461668a848097 0xfa029c5771efd 0xac094403f8002 0x17f41e7405b8002))))) (q (q (q (q (w 0x22940b4813480d3 0x1ce00085210202 0x121203ac5b303d1 0x3dfc53b4077837e) (w 0x574124408186b2 0x21600083228107 0x177a044c001064d 0x4192408b8002)) (q (w 0x23e00083ae811b 0xdda049c0010641 0x407540958002 0x26600080f2812f) (w 0x1d7204fc0010605 0x43af40a58002 0x2de00082fe8153 0x1e9205cc0010601))) (q (q (w 0x440840bf8002 0x326000881e8187 0x20ca065c00102c1 0x442d40d38002) (w 0x37e000886a81ab 0x215a070c0011149 0x445a40e38002 0x3ae00088d881d3)) (q (w 0x412077c00102d5 0x44c040f18002 0x3d600089ae81e7 0x276207ec0011395) (w 0x418741018002 0x41600089f28207 0x2b4a085c0011591 0x40e4410f8002)))) (q (q (q (w 0x45e00086608223 0x46208dc0010339 0x403141198002 0x4a60008afa80c7) (w 0x2032095c00112e9 0x414341358002 0x4fe00082ca8273 0x6d20a3c0011031)) (q (w 0x418441498002 0x53e00082fc829b 0x39a020c0010081 0x447540e78002) (w 0x57600083b082b3 0x3b20b0c0011611 0x409740ed8002 0x58e0008398825f))) (q (q (w 0x89a0b4c0010525 0x400d416b8002 0x5de00082068037 0xa12051c0010145) (w 0x4036417b8002 0x49e000812680db 0x32099c0010265 0x72c46640018002)) (q (w 0x363a885b9072e 0xf4a076c0ed0491 0x13341e9418386b2 0x6360ae808c830f) (w 0x10720c7c57900a9 0x1c4010419586ce 0x3f1c12482bd0d1a 0x39941bf88710252))))))))) (q (q (q (q (q (q (q (q (w 0x25345a680ff036e 0xd542fe80fd22f6 0x24fc4a5893300b2 0x864a38521127a) (w 0x287451a8055204d 0x1d8c01080599516 0x5fc5144021928a 0x127c50f40ff9336)) (q (w 0x2e5c4c9419782fe 0x65e00981970333 0x676509817f130d 0x65e3b1908f032d) (w 0x68e50d817f131d 0x65c50c817f1319 0x65e010819d0346 0x28d402a8353172d))) (q (q (w 0x840cb8a8b143a 0x2d7c12440218ec6 0x2b40c5419781fa 0x3f4c04b813f032e) (w 0x3f403940ad803e 0x25543c3895b1262 0xd544a58749015a 0x251c4a2893d07ae)) (q (w 0x366c3c14073927e 0x25c04e81968317 0x62c00fc01f1fa6 0x1d8c00984cd013b) (w 0x372a0cbc02100e6 0x1d8c0cb857f099a 0x2e5a0cbc02100e6 0x29f41a9819d807a)))) (q (q (q (w 0x1cc3b181971436 0x4c3c141978042 0x28c4519874906b2 0x1cc0cb8a371426) (w 0x1d8c02c80210ec6 0x47c0a888088027 0x388c09f82490a8e 0x1efc054877b01fa)) (q (w 0x3c412440218a42 0x1a202cc0a90252 0x6643b18d810e1e 0xf4093805906fe) (w 0x6c05b802100c6 0x9a010c2a30ec6 0x860108a5b0546 0x1dec093813f0269))) (q (q (w 0x4944a5868d0152 0x25c04c8248804f 0x18c093813500d3 0x4943bd80a9004e) (w 0xa8c0c48dca804f 0x863b18021004e 0x2a404c816b0111 0x860108012804f)) (q (w 0x5944d1819d128d 0x863df802114fa 0x92404b811f0269 0x2a405b8127004e) (w 0xa8c5cb40738ef6 0x8454580550ec6 0x1cc031893e8043 0x845188a351466))))) (q (q (q (q (w 0x63c6c040138026 0x24fc84780130e96 0x7ba010c013030e 0x22c0c2411f8546) (w 0x49407083450492 0x22e093877b016e 0x92208fc11f0025 0x2522064c1110192)) (q (w 0x21e009811f010e 0x3f6c6e882a50271 0x74c2fe8e891fba 0x3244c380fb1482) (w 0x28d4296816d0116 0x8e41a1408b824e 0x2dc52583cb033e 0x30740a340fb8e96))) (q (q (w 0x259407d85fd18ae 0x28d449f80630116 0x1d8c0c7874b010e 0x843bd832d0026) (w 0x5944d18ac28043 0x14b40108a33158a 0x10b2009c7bf0026 0x860ae81f10286)) (q (w 0x8ac5e39093098d 0x5a412480b90282 0x5ac094808d0216 0x254025815d02ee) (w 0x8140a440878152 0x1ada045cbc71d82 0x2fc07a87bb0fda 0x14fc5f1801481eb)))) (q (q (q (w 0x42c082817701ea 0x2a479a85630d3a 0x2fc09481bf03c2 0x22c124401581fa) (w 0x2fc09480fd037e 0x1fb4217408b810e 0x24a07ac0bf042a 0x41612480fb82d6)) (q (w 0x22a085c129027e 0x1da045c955015a 0x1e841bf812903c2 0x1d448584e315d6) (w 0x3f42d9878715d2 0x42c12384c680eb 0x8ac15340778a42 0x27c48f40ad80e2))) (q (q (w 0x2a409f82491cb2 0x26c02e411f8a42 0x47c03881230456 0x1e6c04380770196) (w 0x16202ec0fd0116 0x2dc3bd81270266 0x17403a893280b3 0x21c498894b0e92)) (q (w 0x251402c893d0116 0x140bf915680bb 0x5402b82a700ce 0x3f47e981e10492) (w 0x1605f812900b2 0x1d8c1ac817f0331 0x16400280fe802b 0x37340af8e58800b)))))) (q (q (q (q (q (w 0x27202bc09f012e 0x8540104075807a 0x1de0f181770fe6 0x21e124809901f5) (w 0x143b1835900e9 0x28a203ac01300ba 0x1640028075003e 0x3362002c01300ba)) (q (w 0x5ec0788d770192 0x2dc3bd812701d6 0xd646e5401f817e 0x29dc00f8a1900eb) (w 0xf43b180e9000a 0x2812002c01300ba 0x1fcc109408b807a 0x1efc07980ad0b36))) (q (q (w 0x43c0b582490f36 0x12c0bb81410422 0x57404a808d0172 0x22c4c289630152) (w 0x1643a3803d0ec6 0x3f416b82488117 0xdfc33686bb0252 0x26142fe8e89165a)) (q (w 0x22c0ef85b3002a 0x1d1c3c3803d0ec6 0x57403b401580b2 0x4a408240778096) (w 0x236123866c8117 0x3f404680570491 0x3e0429080a90f36 0x1efc02c801500ee)))) (q (q (q (w 0x92200ac79b007a 0x49c0bb816b0556 0x1de345804080af 0x236536817f1432) (w 0x26340ac80811431 0x143cd8015011a 0x16009805d007a 0x5605480950319)) (q (w 0x287202ec129010d 0x1544a4805902aa 0x4c0028a8b14d6 0x18c68f40058ec6) (w 0x148a5800500b3 0x10ec0808fe2800b 0x131c10a87ed09ba 0x116a040c931178e))) (q (q (w 0x380403c82590a0e 0x138c10a84671226 0x2f1c26381c503ae 0x25540838dd11876) (w 0x14b43b189310102 0x38f2040c3e50bfa 0x255435d81630e7e 0x374435e84c7018e)) (q (w 0x2042d681cd1bc2 0x2061f285fd0ec6 0x1fcc10a806d0041 0x21e070814b03c2) (w 0x2360388237054d 0x5ac0fe80830281 0x1ddc049816902ee 0x22fc331880e8107))))) (q (q (q (q (w 0x2e7204cc63b15de 0x26e59e8aeb1cf6 0x3c42b5811d01ed 0x276394873f0e7a) (w 0x3bcc1cf807d02f9 0x10b40fa89131d42 0x253c19680c10796 0x27471e86bb16b6)) (q (w 0x2642f585ef0bf2 0x1ddc498852d0ec6 0x242c45f84c708ce 0x252c3c380c70136) (w 0x1b40a1407d8e96 0x71415f842d00f2 0x73c065808300fa 0x2f1c2638215011a))) (q (q (w 0x1efc4aa8107010e 0x1b203ec18f0a5a 0x2340a181770206 0x131c05f80a501ea) (w 0x204499807d178e 0x1f60098005031e 0x212040c7631ff5 0x50c0bb86b10636)) (q (w 0x2fc05287ed01ea 0x1d8c03a807c8107 0x1d6002818f0a5a 0x2ec1a18239098d) (w 0x1f649e80b70ef6 0x3a2457783e70271 0x1e1c0e985fd186e 0x1d8c51480dd130a)))) (q (q (q (w 0x24c37081608137 0x26c09380570082 0x15e209816d02ba 0x1e1c0e985fd0131) (w 0x287c66b8a29130a 0x14b40b7874b0082 0x1a2c0a78a1e8137 0x15c04d86e1013b)) (q (w 0x15e03e874b0a5a 0x43ea04dc0e701d9 0x5c4007816b09ea 0x1fb426e810104ce) (w 0x340408881e1042a 0x2ee052801f143e 0x37841e580f51b21 0x17f405d817519ae))) (q (q (w 0x29400f898503a6 0x1f40c7852d00ae 0x9240b58266803f 0x2342f5812103c2) (w 0x19b404c877708ce 0x287c3c3874b042a 0x340403e81df02b2 0x3740438cd712c6)) (q (w 0x63c29687bf1452 0x340202bc159143e 0x56450f80570106 0x4c0028075003e) (w 0x140c78080803f 0x2872002c01f1292 0x7c545800500ee 0x1648a540058026))))))) (q (q (q (q (q (q (w 0x1d8c0aa4005800a 0x144a3803d14fa 0x286c03b8a7c803f 0x160028013003e) (w 0x5dc05c80ad0281 0x12c0ae80150116 0x16ac6e84013812a 0x29b455081eb07ae)) (q (w 0x255200ac76d146e 0x7e51b88ab1f2e 0x153c34a8ac5204d 0x255400380050ed6) (w 0x2caa025c005003e 0x1dac7bf8dd1065e 0x12a02bc5730bea 0xa7a016c005005a))) (q (q (w 0x9ec2a783590046 0x14016835900a6 0xb600c80048047 0x1de405b80490685) (w 0x45ec4a6893d0472 0x2e5a016c023005a 0x602025caa10502 0x153c02588ab2156)) (q (w 0xb4129827b0ed6 0x10c20e4059800a 0x14129819480eb 0x354112885480ef) (w 0x1e2c4b2809501de 0x66c51c821f117a 0x1412985f50152 0x1ba03ec0b70f36)))) (q (q (q (w 0x8e47da818502ee 0x28c40ab819f130e 0x2dc03b8a3f00fa 0xb4129876b00ea) (w 0x1643cd87f7000a 0x1c4aa402d8f7e 0x12a037c00500b3 0x12e003876b0a9e)) (q (w 0x12a03ac0071481 0x12e002806f04a6 0x14016854f006e 0x1be2b98004806f) (w 0x357c037874702e5 0xafa016c037005a 0x32c55c80cf00f2 0x131c046810b06fe))) (q (q (w 0x15cc00989310b66 0x147b789530e8e 0x24f201bc02d0096 0x23402e406f8082) (w 0x16cc55c866d06fe 0x1d1c020896303be 0x94c03780670026 0x14016803700de)) (q (w 0x3dbc68f80138096 0xfa201bc04b000a 0x1bc12980130ed6 0x14016804b006e) (w 0x153c0bc89168027 0x9ec48b801905a6 0xb4209854f0f7e 0x24a01bc013000a))))) (q (q (q (q (w 0x57404d802102ee 0x2c437d84868043 0xafc03c850d028a 0x15c49981c50042) (w 0x854046893d027a 0x145434684c70082 0x254c4a281070ae6 0x54a02bc79b1296)) (q (w 0x844b18cd703be 0x19b44c28215011a 0x286450f81570d1a 0x17d43b580670082) (w 0x4c01b80571ede 0x2a82009c02d000a 0x153c34580218142 0x4a016c013000a))) (q (q (w 0x190c54c4037978a 0x1a144c9897101de 0x1d1c7ff81e5016e 0x1e1c2fa8a37143e) (w 0x8c01b82530d16 0x8e0168013000a 0x7a01bcf971461 0xdc012856d002a)) (q (w 0x2b1200ac79b0bea 0x1b8c7ed401f8a9e 0x29b450f801b1fba 0x542fa876b146e) (w 0xb4011801f0d16 0x281200ac013000a 0x4c0258bc504a6 0x4c370809d000a)))) (q (q (q (w 0x3f64536401b802a 0x7c0128166803f 0x1e6c370809d0a9e 0x5400d802d178a) (w 0x12009c0050026 0x29c002c01300be 0x560098a35019a 0x1402a8a051291)) (q (w 0x10450e40058026 0x1a2c00a8013000a 0x392002c0131516 0x144a580138afa) (w 0x372c0f38004802b 0x1ec51b8355002a 0x6e53e80050eda 0x372c50f862f00b5))) (q (q (w 0x543b18a370546 0x287c002862f0052 0x565508a7d0036 0x5600a854f0041) (w 0x5400280131409 0x5200dc94b14fa 0x29f44a58013032a 0x31451b401f800a)) (q (w 0x1400d8a1f003e 0x15dc20e80148037 0x287a00ac01b1296 0xd9c1ac8a37018a) (w 0x56002894b002a 0x6e002802b128d 0x119c0e78c8d0235 0x131c3f5801f8a12)))))) (q (q (q (q (q (w 0x255400d800512a6 0x8e4a380150d1a 0x2ac498837f15e1 0x24f405e85eb001a) (w 0xf740ea8b4d112a 0x244c2948ceb182a 0x1e40f08fe31266 0x3b7c3bb846702b6)) (q (w 0x131c15680f914c2 0x8c3c38763000a 0x6c4a28953128e 0xba006c0150d1a) (w 0x1044217401b8a12 0x12dc5304023811e 0x4bc01184c71e5e 0x1e6c3f887bf042a))) (q (q (w 0x1a34196800504de 0x24fc4a98015128e 0x31449e4025801a 0x34002893f004a) (w 0x1fac015801e801b 0x2e5c34182c50582 0x3400a800507a6 0x7e00a868d0ec6)) (q (w 0x802012c3d30019 0x1400f80250056 0x1cf4154401f801a 0x64c23381bb19d6) (w 0x43453780298a12 0x3400283d30056 0x7e00f80150d06 0x142479782a114dd)))) (q (q (q (w 0x1fc410a80050056 0x1a340c1800500d6 0x7c00680150d06 0x34002801f0262) (w 0x11c5038d80803f 0x1d240068005150e 0xb6196801f002a 0x19d42cd81dd1199)) (q (w 0xec2ca811912da 0x29fc0128a690152 0x3400286830d1a 0x28cc01680150e92) (w 0x32c02e4025803e 0xbc53f86cb011a 0x5428486830d1a 0x7c002802501ae))) (q (q (w 0x6ac3ce87b6804b 0x8e40c88fb51d2a 0x1a3412d817b0ef2 0x286c05b85090d06) (w 0x1454387eb014a 0xb600f8025002a 0xbe05485950075 0xbc01bc09701bd)) (q (w 0x1e0c50380a90076 0x29fc3bc82390686 0x3400286830d1a 0x2dc00a87490ec6) (w 0xb43cd80251436 0x9450d80c5003e 0x14200fc005003e 0x7c006800507a6))))) (q (q (q (q (w 0x6c08486de801b 0x1dec3df81a10266 0x6e00287f10052 0x349c01a80d1098d) (w 0x244336401f800a 0xc400d87f1042a 0xd9c1ac802b0a12 0x349c00a8683003e)) (q (w 0x2ca00dc005001a 0x18bc00d87811346 0x6e002800d1a4e 0x344a983670359) (w 0x88c382400d8036 0xadc28886c90226 0x25c08c803f01aa 0x2a4284803b013e))) (q (q (w 0x644a284c70f36 0x660068005025a 0x1d2400c8b270019 0x53403a4019802a) (w 0x153c3178217026e 0x3314592401b825a 0x142438585110d72 0x17200fc0050f7e)) (q (w 0x1fc409d801f011e 0x9610a8005025e 0x6600c868d0029 0xd9c00c84130069) (w 0x8c00f40298032 0x1efc3f8812f042a 0x1e6c021801f800a 0x2514693854f00b2)))) (q (q (q (w 0x1332011c005025a 0x1e6c693854f003e 0xa401180050036 0x3ed200fc00d0032) (w 0x32dc01d802f006e 0x67c05480b7065a 0x64693854f004a 0x343cd8029000a)) (q (w 0xa4002800d0036 0x3140024019803e 0x153c00f801918de 0x660148005001a) (w 0x104c4a982a3164d 0x6400680150e92 0x2f14006c019035a 0x66345800c802b))) (q (q (w 0xac6e5401f94fa 0x3434580050026 0x1600f8763002a 0x34032801506ce) (w 0x5618e894a8027 0x34002801f8d16 0x343708013029e 0x153c00c8020800b)) (q (w 0x13244a54013800a 0x343458013000a 0x1420982a2800b 0x3400f80048027) (w 0x1b840a78a36800b 0x1a2c0028013001a 0x4cc02e4005801a 0x84029894a801b)))))))) (q (q (q (q (q (w 0x2a8c15c8355002e 0x255a009c005143e 0x4a00cc947002e 0x1400c40138d06) (w 0x153c003801c8033 0x7600289550032 0x7e12480e31961 0x8a411d80ef027e)) (q (w 0x1244ab87750686 0x1405b80270152 0x8c004908c8047 0x19ac32e8413003a) (w 0x82012c0050026 0x4c20980730d06 0x2dc203825e8027 0x1a400f40218eea))) (q (q (w 0xa600280da803f 0x7a016c36707f1 0xb200fc7750152 0x1d9400980290aee) (w 0xdcc06c4013804a 0x1d9401283670026 0x1840614013800a 0xd0c026890302ee)) (q (w 0x3bc00f823b068e 0x1dd405b80a9004e 0x13c00c401f8042 0x1d2451583551c96) (w 0x255a00cc0051546 0x1d2400c9037000a 0x28ac5518e4b06aa 0x5c4a34019800a)))) (q (q (q (w 0x445e340218032 0x2400385731292 0x366c3c18013129a 0x24f4004800706aa) (w 0x6401080171c9a 0x1405a82b88043 0x240238010804b 0x94146800b002e)) (q (w 0x5c01083671c9a 0xae4009823d0032 0x15dc0c5400b800a 0xd9c0058011800e) (w 0x2400b8e4d0042 0x8c004400b8032 0x66002865d155a 0x6411c80491f69))) (q (q (w 0x2200cc0b7003a 0x1432e8aad003e 0x98c08a80d2803b 0x8e43bc80b702d6) (w 0x2a240b290368043 0x2a8c3a4802113e2 0x336c00283670002 0x7405b82390956)) (q (w 0x2c20980130032 0x1340344001800a 0x5dc042808900c2 0x400489030152) (w 0x7411c84ab1f6a 0x2c05b80130826 0x1340304001800a 0x2a401f80850492))))) (q (q (q (q (w 0x784144400b816e 0x336c00280011486 0x36401c80a9007e 0x392c1ac8f39000a) (w 0x4e00289571456 0x104002868b1545 0x1400980011486 0x1d40218e5a8027)) (q (w 0x6600280d90002 0x10bc038806d1819 0x8543f380a300ba 0x5c1388019003b) (w 0x40d680d90026 0x40324019800a 0x1fc00c40218032 0x5472d4023800a))) (q (q (w 0x8c003814d0d16 0x36400980170042 0x238200cc0050032 0x1914007811903c2) (w 0x2bc12e86150c16 0x740008a350fca 0x9c40038019035a 0x3640008013002e)) (q (w 0x554545400f800a 0x44a48033143a 0x6400980171c9a 0x6e00d81b0803b) (w 0x40da010c00500fd 0x1a2c3a3894b002a 0x400e801b0042 0x5c726800f0032)))) (q (q (q (w 0x5dc005400f8026 0x8e47da83471f56 0x2dc01387750002 0x7c095800c8003) (w 0x3c3ba80010cba 0x6002801301b2 0x4c000852d0011 0x400291608003)) (q (w 0x3668f80008017 0xda403180070089 0x452c000800d007a 0xc00040078002) (w 0x393469380108007 0x3400080030056 0x212c0004003800e 0x349c0068d9b154e))) (q (w 0x1c00181170056 0x46a080010016 0x4347800501b2 0x2400540018a5a) (w 0x2 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h60 h64 h76 h92 h100 h108 h114 h188
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3319,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z823,Z4039,Z823,Z823⟩,Z1592,Z2399⟩,⟨⟨Z287,Z3639,Z287,Z287⟩,⟨(R u21 Z1080 21),Z4127,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R (R u100 Z1867 100) u116 116),Z2646⟩,⟨⟨Z513,Z3876,Z513,Z513⟩,(R u121 Z1268 121),(R u100 Z2049 100),(R Z2906 u116 116)⟩,⟨⟨Z700,Z3963,Z700,Z700⟩,Z1501,(R u37 Z2278 37),(R u60 (R u52 Z3072 52) 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3412,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z906,Z4058,Z906,Z906⟩,Z1636,Z2425⟩,⟨⟨(R Z348 u69 69),Z3710,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u21 Z1140 21),(R Z4146 u114 114),(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z555,Z3903,Z555,Z555⟩,(R Z1335 u92 92),(R u121 Z2093 121),(R u57 Z2928 57)⟩,⟨⟨Z749,Z3982,Z749,Z749⟩,Z1521,Z2333,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,Z4077,Z979,Z979⟩,(R u37 (R u1 Z1678 1) 37),(R Z2461 u64 64)⟩,⟨⟨(R u65 Z449 65),Z3760,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1190,Z1958,Z2815⟩,⟨⟨Z589,(R Z3926 u76 76),Z589,Z589⟩,(R Z1388 u92 92),Z2163,(R u121 Z2944 121)⟩,⟨⟨Z774,(R Z4001 u114 114),Z774,Z774⟩,Z1546,Z2356,Z3227⟩⟩,⟨⟨⟨Z146,Z3575,Z146,Z146⟩,⟨(R Z1038 u116 116),Z4099,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u100 Z1796 100),(R u52 Z2544 52)⟩,⟨⟨Z479,Z3820,Z479,Z479⟩,Z1223,Z2009,Z2859⟩,⟨⟨Z660,Z3944,Z660,Z660⟩,(R u60 Z1409 60),(R Z2217 u108 108),Z2999⟩,⟨⟨Z791,Z4020,Z791,Z791⟩,Z1570,Z2376,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z830,Z4043,Z830,Z830⟩,Z1598,Z2409⟩,⟨⟨Z293,Z3661,Z293,Z293⟩,⟨(R u85 Z1103 85),Z4132,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 Z1873 37),(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨Z518,Z3881,Z518,Z518⟩,(R u121 Z1280 121),(R u100 Z2054 100),(R Z2910 u116 116)⟩,⟨⟨Z710,Z3967,Z710,Z710⟩,Z1507,(R u101 Z2307 101),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3434,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,Z4063,Z926,Z926⟩,Z1646,Z2430⟩,⟨⟨Z401,Z3718,Z401,Z401⟩,⟨(R u85 Z1156 85),Z4150,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u37 Z1908 37),Z2770⟩,⟨⟨(R Z559 u76 76),Z3909,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1339,(R u121 Z2106 121),(R u121 Z2932 121)⟩,⟨⟨Z755,Z3986,Z755,Z755⟩,Z1532,Z2340,Z3192⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3521,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z985,Z4083,Z985,Z985⟩,(R u101 (R u65 Z1704 65) 101),Z2471⟩,⟨⟨Z460,Z3767,Z460,Z460⟩,Z1197,(R u37 Z1962 37),Z2838⟩,⟨⟨Z619,(R Z3931 u76 76),Z619,Z619⟩,(R Z1392 u92 92),(R Z2167 u108 108),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z779,Z4006,Z779,Z779⟩,Z1551,Z2362,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z158,Z3598,Z158,Z158⟩,⟨(R u21 Z1044 21),Z4114,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u100 Z1800 100),Z2566⟩,⟨⟨Z492,Z3830,Z492,Z492⟩,Z1227,Z2025,(R u52 Z2866 52)⟩,⟨⟨(R Z669 u69 69),Z3948,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u60 Z1414 60),(R Z2221 u108 108),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z795,Z4025,Z795,Z795⟩,Z1574,Z2381,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3333,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4049,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1605,Z2414⟩,⟨⟨Z331,Z3668,Z331,Z331⟩,⟨(R u85 Z1107 85),Z4136,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1890 101),(R u52 (R Z2670 u36 36) 52)⟩,⟨⟨Z522,Z3886,Z522,Z522⟩,Z1309,Z2061,(R u57 Z2917 57)⟩,⟨⟨Z720,Z3972,Z720,Z720⟩,Z1513,(R u101 Z2316 101),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,Z4068,Z936,Z936⟩,(R Z1655 u92 92),Z2436⟩,⟨⟨Z405,Z3742,Z405,Z405⟩,⟨(R u85 Z1166 85),Z4155,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u101 Z1933 101),Z2794⟩,⟨⟨Z568,(R Z3918 u76 76),Z568,Z568⟩,Z1362,Z2138,(R u121 Z2936 121)⟩,⟨⟨Z762,Z3991,Z762,Z762⟩,Z1538,Z2344,Z3204⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3563,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u52 Z996 52),(R Z4087 u114 114),(R u52 Z996 52),(R u52 Z996 52)⟩,(R Z1735 u36 36),(R Z2483 u108 108)⟩,⟨⟨Z469,Z3780,Z469,Z469⟩,Z1215,(R u101 Z1985 101),Z2842⟩,⟨⟨(R Z643 u5 5),(R Z3935 u76 76),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u60 Z1398 60),Z2177,(R u57 Z2952 57)⟩,⟨⟨Z783,Z4010,Z783,Z783⟩,Z1557,Z2368,Z3257⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3614,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u85 Z1061 85),Z4118,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1811,Z2613⟩,⟨⟨Z504,Z3841,Z504,Z504⟩,Z1231,(R Z2034 u36 36),Z2887⟩,⟨⟨Z678,(R Z3953 u114 114),Z678,Z678⟩,(R u85 Z1475 85),Z2227,(R u121 Z3036 121)⟩,⟨⟨Z806,Z4029,Z806,Z806⟩,Z1583,Z2386,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3352,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4054,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1631 u64 64),Z2418⟩,⟨⟨Z336,Z3701,Z336,Z336⟩,⟨(R u85 Z1111 85),(R Z4141 u114 114),(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z532,Z3898,Z532,Z532⟩,Z1313,(R u57 Z2074 57),(R u57 Z2922 57)⟩,⟨⟨Z724,Z3977,Z724,Z724⟩,Z1517,Z2325,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3467,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,Z4072,Z969,Z969⟩,Z1659,Z2457⟩,⟨⟨(R u65 Z437 65),Z3752,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1171 85),Z4161,(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R u101 Z1938 101),(R Z2804 u114 114)⟩,⟨⟨Z578,(R Z3922 u76 76),Z578,Z578⟩,Z1366,Z2143,(R u121 Z2940 121)⟩,⟨⟨Z769,Z3997,Z769,Z769⟩,Z1542,Z2348,Z3208⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3569,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1016,Z4092,Z1016,Z1016⟩,Z1756,(R Z2487 u108 108)⟩,⟨⟨Z474,Z3797,Z474,Z474⟩,Z1219,(R u101 Z1996 101),Z2853⟩,⟨⟨Z651,Z3940,Z651,Z651⟩,(R u60 Z1404 60),Z2194,(R u57 Z2956 57)⟩,⟨⟨Z787,Z4016,Z787,Z787⟩,Z1561,Z2372,Z3261⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3618,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u85 Z1068 85),Z4123,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u100 Z1851 100),(R Z2642 u116 116)⟩,⟨⟨(R Z508 u76 76),Z3868,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u57 Z1242 57),Z2045,Z2894⟩,⟨⟨Z689,Z3959,Z689,Z689⟩,(R u85 Z1490 85),(R u60 Z2235 60),(R u121 Z3040 121)⟩,⟨⟨Z813,Z4034,Z813,Z813⟩,Z1587,Z2390,(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3321,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z824 u76 76),Z4040,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1595,Z2401⟩,⟨⟨Z288,Z3645,Z288,Z288⟩,⟨(R u21 Z1081 21),Z4128,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨Z515,Z3878,Z515,Z515⟩,(R u121 Z1271 121),Z2051,(R Z2907 u116 116)⟩,⟨⟨Z701,Z3964,Z701,Z701⟩,Z1503,(R u37 Z2281 37),(R (R (R u60 Z3075 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3417,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z920,Z4059,Z920,Z920⟩,Z1640,Z2426⟩,⟨⟨(R Z352 u69 69),Z3713,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u21 Z1142 21),(R Z4147 u114 114),(R u21 Z1142 21),(R u21 Z1142 21)⟩,Z1905,Z2753⟩,⟨⟨Z556,Z3905,Z556,Z556⟩,(R Z1336 u92 92),(R u121 Z2096 121),(R u57 Z2929 57)⟩,⟨⟨Z751,Z3983,Z751,Z751⟩,Z1527,Z2335,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3505,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z980,Z4078,Z980,Z980⟩,(R u101 (R u65 Z1692 65) 101),Z2464⟩,⟨⟨(R u65 Z450 65),Z3762,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1191,(R u37 Z1959 37),Z2826⟩,⟨⟨Z590,(R Z3927 u76 76),Z590,Z590⟩,(R Z1389 u92 92),(R Z2164 u108 108),(R u121 Z2945 121)⟩,⟨⟨Z775,(R Z4002 u114 114),Z775,Z775⟩,Z1547,Z2358,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z149,Z3578,Z149,Z149⟩,⟨(R (R Z1039 u92 92) u116 116),Z4100,(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,(R u100 Z1797 100),(R u52 Z2553 52)⟩,⟨⟨Z481,Z3821,Z481,Z481⟩,Z1224,Z2011,(R u52 Z2860 52)⟩,⟨⟨(R Z665 u69 69),Z3945,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u60 Z1410 60),(R Z2218 u108 108),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z792,Z4021,Z792,Z792⟩,Z1571,Z2377,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4044,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1599,Z2411⟩,⟨⟨(R Z298 u69 69),Z3663,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1104 85),(R Z4133 u114 114),(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 Z1879 37),(R u60 (R u52 Z2658 52) 60)⟩,⟨⟨Z519,Z3882,Z519,Z519⟩,Z1282,(R u100 Z2055 100),(R Z2911 u116 116)⟩,⟨⟨Z712,Z3968,Z712,Z712⟩,Z1510,(R u101 Z2310 101),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z932 u114 114),Z4064,(R Z932 u114 114),(R Z932 u114 114)⟩,Z1647,Z2432⟩,⟨⟨Z402,Z3719,Z402,Z402⟩,⟨(R u85 Z1157 85),Z4152,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u37 Z1910 37),Z2771⟩,⟨⟨(R Z560 u76 76),(R Z3910 u114 114),(R Z560 u76 76),(R Z560 u76 76)⟩,(R Z1340 u92 92),(R u121 Z2109 121),(R u121 Z2933 121)⟩,⟨⟨Z756,Z3987,Z756,Z756⟩,Z1533,Z2341,Z3194⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3522,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z988,Z4084,Z988,Z988⟩,Z1712,Z2475⟩,⟨⟨Z462,Z3774,Z462,Z462⟩,Z1199,(R u37 Z1969 37),Z2839⟩,⟨⟨Z621,(R (R Z3932 u76 76) u114 114),Z621,Z621⟩,Z1393,Z2168,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z780,Z4007,Z780,Z780⟩,Z1553,Z2365,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3608,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u21 Z1052 21),Z4115,(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R u100 Z1801 100),Z2594⟩,⟨⟨Z495,Z3833,Z495,Z495⟩,Z1228,Z2026,(R u52 Z2871 52)⟩,⟨⟨(R Z670 u69 69),Z3950,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1449 21),Z2222,(R u57 Z3011 57)⟩,⟨⟨Z796,(R Z4026 u114 114),Z796,Z796⟩,Z1577,Z2382,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4050,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1606,Z2415⟩,⟨⟨Z333,Z3670,Z333,Z333⟩,⟨(R u85 Z1108 85),Z4137,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1891 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z528,(R Z3895 u76 76),Z528,Z528⟩,Z1310,Z2064,(R u57 Z2918 57)⟩,⟨⟨Z721,(R Z3973 u114 114),Z721,Z721⟩,Z1514,(R u101 Z2317 101),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z959,Z4069,Z959,Z959⟩,Z1656,Z2442⟩,⟨⟨(R u1 Z408 1),Z3745,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1167 85),Z4158,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u101 Z1934 101),Z2795⟩,⟨⟨Z569,(R Z3919 u76 76),Z569,Z569⟩,Z1363,Z2140,(R u121 Z2937 121)⟩,⟨⟨Z763,Z3992,Z763,Z763⟩,Z1539,Z2345,Z3205⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u52 Z999 52),(R Z4088 u114 114),(R u52 Z999 52),(R u52 Z999 52)⟩,(R u100 Z1749 100),(R Z2484 u108 108)⟩,⟨⟨Z470,Z3783,Z470,Z470⟩,Z1216,(R u101 Z1986 101),Z2849⟩,⟨⟨Z645,(R Z3936 u76 76),Z645,Z645⟩,Z1400,Z2191,(R u57 Z2953 57)⟩,⟨⟨Z784,Z4013,Z784,Z784⟩,Z1558,Z2369,Z3258⟩⟩,⟨⟨⟨Z179,Z3615,Z179,Z179⟩,⟨(R u85 Z1062 85),Z4119,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1817,Z2632⟩,⟨⟨Z505,Z3854,Z505,Z505⟩,Z1232,(R u100 Z2042 100),Z2888⟩,⟨⟨Z681,Z3954,Z681,Z681⟩,(R u85 Z1481 85),(R u60 Z2229 60),(R u121 Z3037 121)⟩,⟨⟨Z807,Z4030,Z807,Z807⟩,Z1584,Z2387,(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3359,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z883,Z4055,Z883,Z883⟩,(R Z1632 u64 64),Z2420⟩,⟨⟨Z343,Z3703,Z343,Z343⟩,⟨(R u85 Z1112 85),(R Z4142 u114 114),(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 Z1896 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z550,Z3899,Z550,Z550⟩,Z1314,(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨⟨Z734,Z3979,Z734,Z734⟩,Z1518,Z2329,Z3158⟩⟩,⟨⟨⟨Z87,Z3491,Z87,Z87⟩,⟨Z970,Z4073,Z970,Z970⟩,(R u37 (R u1 Z1666 1) 37),(R Z2458 u64 64)⟩,⟨⟨(R u65 Z440 65),Z3756,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1180,Z4163,Z1180,Z1180⟩,(R u101 Z1939 101),Z2806⟩,⟨⟨Z586,(R Z3923 u76 76),Z586,Z586⟩,Z1379,Z2150,(R u121 Z2941 121)⟩,⟨⟨Z771,Z3998,Z771,Z771⟩,Z1543,Z2349,Z3209⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3570,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,Z4093,Z1018,Z1018⟩,(R Z1763 u114 114),Z2511⟩,⟨⟨Z475,Z3810,Z475,Z475⟩,Z1220,(R u101 Z1998 101),Z2855⟩,⟨⟨Z654,Z3941,Z654,Z654⟩,Z1405,Z2195,(R u121 Z2978 121)⟩,⟨⟨Z788,Z4017,Z788,Z788⟩,Z1562,Z2373,Z3262⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3619,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u85 Z1069 85),Z4124,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u100 Z1857 100),(R Z2643 u116 116)⟩,⟨⟨(R Z509 u76 76),Z3873,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u57 Z1245 57),Z2046,Z2895⟩,⟨⟨Z694,Z3960,Z694,Z694⟩,(R u85 Z1493 85),Z2236,(R u121 Z3041 121)⟩,⟨⟨Z817,Z4035,Z817,Z817⟩,Z1588,Z2391,(R Z3316 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3322,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z825 u76 76),Z4041,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1596,Z2402⟩,⟨⟨Z289,Z3649,Z289,Z289⟩,⟨(R u21 Z1083 21),Z4129,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨Z516,Z3879,Z516,Z516⟩,(R u121 Z1274 121),Z2052,(R Z2908 u116 116)⟩,⟨⟨Z702,Z3965,Z702,Z702⟩,Z1504,(R u37 Z2287 37),Z3105⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z921,Z4060,Z921,Z921⟩,Z1641,Z2427⟩,⟨⟨Z377,Z3715,Z377,Z377⟩,⟨(R u21 Z1144 21),Z4148,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u37 Z1906 37),Z2764⟩,⟨⟨Z557,Z3907,Z557,Z557⟩,(R Z1337 u92 92),(R u121 Z2100 121),(R u121 Z2930 121)⟩,⟨⟨Z753,Z3984,Z753,Z753⟩,Z1529,Z2336,Z3183⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3517,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z982,Z4081,Z982,Z982⟩,(R u101 (R u65 Z1698 65) 101),Z2465⟩,⟨⟨Z455,Z3763,Z455,Z455⟩,Z1193,(R u37 Z1960 37),Z2829⟩,⟨⟨Z591,(R Z3929 u76 76),Z591,Z591⟩,(R Z1390 u92 92),(R Z2165 u108 108),Z2946⟩,⟨⟨Z777,Z4003,Z777,Z777⟩,Z1548,Z2359,(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z152,Z3579,Z152,Z152⟩,⟨(R (R Z1040 u92 92) u116 116),Z4101,(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,(R u100 Z1798 100),(R u52 Z2554 52)⟩,⟨⟨Z484,Z3823,Z484,Z484⟩,Z1225,Z2019,Z2862⟩,⟨⟨(R Z666 u69 69),Z3946,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u60 Z1412 60),(R Z2219 u108 108),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z793,Z4023,Z793,Z793⟩,Z1572,Z2378,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4046,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1600,Z2412⟩,⟨⟨Z308,Z3665,Z308,Z308⟩,⟨(R u85 Z1105 85),Z4134,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u37 (R Z1888 u5 5) 37),(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨Z520,Z3883,Z520,Z520⟩,Z1288,(R u100 Z2056 100),(R u57 Z2914 57)⟩,⟨⟨Z718,Z3970,Z718,Z718⟩,Z1511,(R u101 Z2311 101),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z933 u114 114),Z4065,(R Z933 u114 114),(R Z933 u114 114)⟩,(R Z1653 u92 92),Z2434⟩,⟨⟨Z403,Z3722,Z403,Z403⟩,⟨(R u85 Z1158 85),Z4153,(R u85 Z1158 85),(R u85 Z1158 85)⟩,(R u37 Z1913 37),Z2776⟩,⟨⟨(R Z561 u76 76),Z3911,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1341,Z2117,(R u121 Z2934 121)⟩,⟨⟨Z757,Z3988,Z757,Z757⟩,Z1536,Z2342,Z3199⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3524,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,Z4085,Z989,Z989⟩,Z1729,Z2476⟩,⟨⟨Z463,Z3776,Z463,Z463⟩,Z1213,(R u37 Z1970 37),Z2840⟩,⟨⟨Z622,(R Z3933 u76 76),Z622,Z622⟩,Z1395,(R Z2169 u108 108),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z781,Z4008,Z781,Z781⟩,Z1554,Z2366,Z3237⟩⟩,⟨⟨⟨Z173,Z3610,Z173,Z173⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z4116 u114 114),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1808,(R u52 Z2601 52)⟩,⟨⟨Z502,Z3835,Z502,Z502⟩,Z1229,Z2031,(R u52 Z2872 52)⟩,⟨⟨Z671,Z3951,Z671,Z671⟩,(R u21 Z1461 21),Z2224,(R u57 Z3012 57)⟩,⟨⟨Z797,Z4027,Z797,Z797⟩,Z1580,Z2383,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3339,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4051,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1628 u64 64),Z2416⟩,⟨⟨Z334,Z3689,Z334,Z334⟩,⟨(R u85 Z1109 85),Z4139,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1892 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z529,Z3896,Z529,Z529⟩,Z1311,(R u57 Z2067 57),(R u57 Z2919 57)⟩,⟨⟨Z722,Z3974,Z722,Z722⟩,Z1515,(R u101 Z2320 101),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z967,Z4070,Z967,Z967⟩,(R Z1657 u92 92),Z2448⟩,⟨⟨Z429,Z3746,Z429,Z429⟩,⟨(R u85 Z1168 85),Z4159,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u101 Z1936 101),Z2799⟩,⟨⟨Z572,(R Z3920 u76 76),Z572,Z572⟩,Z1364,Z2141,(R u121 Z2938 121)⟩,⟨⟨Z766,Z3995,Z766,Z766⟩,Z1540,Z2346,Z3206⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u52 Z1002 52),Z4089,(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R u100 Z1751 100),Z2485⟩,⟨⟨Z471,Z3793,Z471,Z471⟩,Z1217,(R u101 Z1987 101),Z2850⟩,⟨⟨Z647,(R Z3938 u76 76),Z647,Z647⟩,(R u60 Z1401 60),Z2192,(R u57 Z2954 57)⟩,⟨⟨Z785,Z4014,Z785,Z785⟩,Z1559,Z2370,Z3259⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3616,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u85 Z1064 85),Z4120,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u100 Z1845 100),Z2639⟩,⟨⟨(R Z506 u76 76),Z3861,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1235,(R u100 Z2043 100),Z2889⟩,⟨⟨Z684,Z3955,Z684,Z684⟩,(R u85 Z1482 85),Z2230,(R u121 Z3038 121)⟩,⟨⟨Z811,Z4032,Z811,Z811⟩,Z1585,Z2388,(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3395,Z35,Z35⟩,⟨Z898,Z4056,Z898,Z898⟩,Z1634,Z2421⟩,⟨⟨Z346,Z3707,Z346,Z346⟩,⟨Z1128,(R Z4143 u114 114),Z1128,Z1128⟩,(R u101 Z1898 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z551,Z3900,Z551,Z551⟩,Z1331,(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨⟨Z747,Z3980,Z747,Z747⟩,Z1519,Z2330,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3495,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z971,Z4074,Z971,Z971⟩,(R u37 (R u1 Z1672 1) 37),(R Z2459 u64 64)⟩,⟨⟨(R u65 Z443 65),Z3758,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1182,Z4164,Z1182,Z1182⟩,(R u101 Z1941 101),Z2811⟩,⟨⟨Z587,(R Z3924 u76 76),Z587,Z587⟩,Z1384,Z2160,(R u121 Z2942 121)⟩,⟨⟨Z772,Z3999,Z772,Z772⟩,Z1544,Z2351,Z3210⟩⟩,⟨⟨⟨Z139,Z3572,Z139,Z139⟩,⟨(R Z1036 u92 92),Z4095,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1765,(R Z2537 u114 114)⟩,⟨⟨Z476,Z3816,Z476,Z476⟩,Z1221,(R u101 Z1999 101),Z2856⟩,⟨⟨Z656,Z3942,Z656,Z656⟩,Z1406,Z2196,(R u121 Z2979 121)⟩,⟨⟨Z789,Z4018,Z789,Z789⟩,Z1563,Z2374,Z3263⟩⟩,⟨⟨⟨Z261,Z3620,Z261,Z261⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z4125 u114 114),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z2644 u116 116)⟩,⟨⟨(R Z511 u76 76),Z3874,(R Z511 u76 76),(R Z511 u76 76)⟩,(R u57 Z1251 57),Z2047,Z2899⟩,⟨⟨Z697,Z3961,Z697,Z697⟩,Z1496,(R u60 Z2239 60),(R Z3050 u124 124)⟩,⟨⟨Z818,Z4036,Z818,Z818⟩,Z1589,Z2392,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3323,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z829 u76 76),(R Z4042 u114 114),(R Z829 u76 76),(R Z829 u76 76)⟩,Z1597,Z2404⟩,⟨⟨Z290,Z3651,Z290,Z290⟩,⟨(R u21 Z1085 21),Z4131,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u52 Z2654 52)⟩,⟨⟨Z517,Z3880,Z517,Z517⟩,(R u121 Z1277 121),Z2053,Z2909⟩,⟨⟨Z709,Z3966,Z709,Z709⟩,Z1506,(R u101 Z2304 101),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z923,Z4061,Z923,Z923⟩,Z1642,Z2428⟩,⟨⟨Z400,Z3716,Z400,Z400⟩,⟨(R u21 Z1145 21),Z4149,(R u21 Z1145 21),(R u21 Z1145 21)⟩,(R u37 Z1907 37),Z2768⟩,⟨⟨Z558,Z3908,Z558,Z558⟩,(R Z1338 u92 92),(R u121 Z2102 121),(R u121 Z2931 121)⟩,⟨⟨Z754,Z3985,Z754,Z754⟩,Z1530,Z2339,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3519,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z983,Z4082,Z983,Z983⟩,(R u101 (R u65 Z1703 65) 101),Z2470⟩,⟨⟨Z459,Z3764,Z459,Z459⟩,Z1196,(R u37 Z1961 37),Z2837⟩,⟨⟨Z618,(R Z3930 u76 76),Z618,Z618⟩,(R Z1391 u92 92),(R Z2166 u108 108),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z778,Z4004,Z778,Z778⟩,Z1550,Z2361,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z155,Z3596,Z155,Z155⟩,⟨(R (R Z1041 u92 92) u116 116),Z4102,(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,(R u100 Z1799 100),(R u52 Z2557 52)⟩,⟨⟨Z491,Z3825,Z491,Z491⟩,Z1226,Z2020,(R u52 Z2865 52)⟩,⟨⟨(R Z668 u69 69),Z3947,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u60 Z1413 60),(R Z2220 u108 108),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z794,Z4024,Z794,Z794⟩,Z1573,Z2379,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3331,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4048,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1603,Z2413⟩,⟨⟨Z309,Z3666,Z309,Z309⟩,⟨(R u85 Z1106 85),Z4135,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1889 101),(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨Z521,Z3885,Z521,Z521⟩,Z1302,Z2057,(R u57 Z2915 57)⟩,⟨⟨Z719,Z3971,Z719,Z719⟩,Z1512,(R u101 Z2313 101),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3449,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z934 u114 114),Z4066,(R Z934 u114 114),(R Z934 u114 114)⟩,(R Z1654 u92 92),Z2435⟩,⟨⟨Z404,Z3724,Z404,Z404⟩,⟨(R u85 Z1159 85),Z4154,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u101 Z1932 101),Z2793⟩,⟨⟨(R Z563 u76 76),Z3914,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1347,Z2118,(R u121 Z2935 121)⟩,⟨⟨Z761,Z3990,Z761,Z761⟩,Z1537,Z2343,Z3200⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3525,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u52 Z993 52),Z4086,(R u52 Z993 52),(R u52 Z993 52)⟩,Z1732,(R Z2482 u108 108)⟩,⟨⟨Z465,Z3778,Z465,Z465⟩,Z1214,(R u37 Z1972 37),Z2841⟩,⟨⟨(R Z642 u5 5),(R Z3934 u76 76),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1397,Z2170,(R u57 Z2951 57)⟩,⟨⟨Z782,Z4009,Z782,Z782⟩,Z1556,Z2367,Z3245⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3613,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u85 Z1060 85),Z4117,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1809,(R u52 Z2604 52)⟩,⟨⟨Z503,Z3840,Z503,Z503⟩,Z1230,(R Z2032 u36 36),(R u52 Z2878 52)⟩,⟨⟨Z672,Z3952,Z672,Z672⟩,Z1470,(R u60 Z2226 60),(R u57 Z3015 57)⟩,⟨⟨Z805,Z4028,Z805,Z805⟩,Z1582,Z2385,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3341,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4052,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R Z1629 u64 64),Z2417⟩,⟨⟨Z335,Z3690,Z335,Z335⟩,⟨(R u85 Z1110 85),Z4140,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z531,Z3897,Z531,Z531⟩,Z1312,(R u57 Z2070 57),(R u57 Z2921 57)⟩,⟨⟨Z723,Z3975,Z723,Z723⟩,Z1516,(R u101 Z2322 101),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3465,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z968,(R Z4071 u114 114),Z968,Z968⟩,(R Z1658 u92 92),(R Z2456 u64 64)⟩,⟨⟨(R u65 Z434 65),Z3749,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1170 85),Z4160,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u101 Z1937 101),(R Z2802 u114 114)⟩,⟨⟨Z577,(R Z3921 u76 76),Z577,Z577⟩,Z1365,Z2142,(R u121 Z2939 121)⟩,⟨⟨Z768,Z3996,Z768,Z768⟩,Z1541,Z2347,Z3207⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3568,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u52 Z1008 52),Z4090,(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R u100 Z1753 100),(R Z2486 u108 108)⟩,⟨⟨Z472,Z3794,Z472,Z472⟩,Z1218,(R u101 Z1995 101),Z2852⟩,⟨⟨Z648,(R Z3939 u76 76),Z648,Z648⟩,(R u60 Z1403 60),Z2193,(R u57 Z2955 57)⟩,⟨⟨Z786,Z4015,Z786,Z786⟩,Z1560,Z2371,Z3260⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3617,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u85 Z1066 85),Z4122,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u100 Z1848 100),(R Z2641 u116 116)⟩,⟨⟨(R Z507 u76 76),Z3866,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u57 Z1239 57),(R u100 Z2044 100),Z2893⟩,⟨⟨Z687,Z3957,Z687,Z687⟩,(R u85 Z1487 85),(R u60 Z2233 60),(R u121 Z3039 121)⟩,⟨⟨Z812,Z4033,Z812,Z812⟩,Z1586,Z2389,(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3408,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z901,(R Z4057 u114 114),Z901,Z901⟩,Z1635,Z2424⟩,⟨⟨(R Z347 u69 69),Z3708,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u21 Z1133 21),(R Z4144 u114 114),(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u101 Z1901 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z554,Z3901,Z554,Z554⟩,Z1334,Z2086,(R u57 Z2927 57)⟩,⟨⟨Z748,Z3981,Z748,Z748⟩,Z1520,Z2332,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z972,Z4075,Z972,Z972⟩,(R u37 (R u1 Z1677 1) 37),(R Z2460 u64 64)⟩,⟨⟨(R u65 Z446 65),Z3759,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1187,Z4167,Z1187,Z1187⟩,Z1957,Z2814⟩,⟨⟨Z588,(R Z3925 u76 76),Z588,Z588⟩,Z1385,Z2161,(R u121 Z2943 121)⟩,⟨⟨Z773,Z4000,Z773,Z773⟩,Z1545,Z2354,Z3211⟩⟩,⟨⟨⟨Z141,Z3574,Z141,Z141⟩,⟨(R (R Z1037 u92 92) u116 116),Z4096,(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,(R Z1788 u36 36),(R u52 Z2542 52)⟩,⟨⟨Z478,Z3817,Z478,Z478⟩,Z1222,(R u101 Z2000 101),Z2858⟩,⟨⟨Z657,Z3943,Z657,Z657⟩,(R u60 Z1407 60),Z2214,(R u121 Z2982 121)⟩,⟨⟨Z790,Z4019,Z790,Z790⟩,Z1566,Z2375,Z3292⟩⟩,⟨⟨⟨Z284,Z3635,Z284,Z284⟩,⟨Z1076,Z4126,Z1076,Z1076⟩,(R (R u100 Z1866 100) u108 108),(R Z2645 u116 116)⟩,⟨⟨Z512,Z3875,Z512,Z512⟩,(R u121 Z1265 121),(R u100 Z2048 100),Z2900⟩,⟨⟨Z698,Z3962,Z698,Z698⟩,Z1500,(R u60 Z2242 60),(R u60 (R u52 Z3061 52) 60)⟩,⟨⟨Z819,Z4037,Z819,Z819⟩,Z1591,Z2398,Z3318⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
