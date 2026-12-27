import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2104498 : Store4 := (node (node (node (node (node (lf 57349) (lf 59380608049220) (lf 57349) (lf 57349)) (node (lf 1433767) (lf 1126034062429536434) (lf 1433767) (lf 1433767)) (node (lf 1548349) (lf 3309885) (lf 1548349) (lf 1548349)) (lf 7449862223)) (node (node (lf 22541666230281) (lf 57731139051561) (lf 22541666230281) (lf 22541666230281)) (node (lf 7315267629) (lf 141304224768189) (lf 7315267629) (lf 7315267629)) (node (lf 35738289143856) (lf 3178845) (lf 35738289143856) (lf 35738289143856)) (lf 1745107)) (node (node (lf 46732801155093) (lf 13429788193594314162220) (lf 46732801155093) (lf 46732801155093)) (node (lf 91882494649641645491191824) (lf 1157563658807279808) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 954875284611965060) (lf 1245208) (lf 954875284611965060) (lf 954875284611965060)) (lf 14564368585)) (node (node (lf 53330676293657) (lf 508967238281003056) (lf 53330676293657) (lf 53330676293657)) (node (lf 9002839869819446395028) (lf 3277079) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 647245) (lf 123158187999296) (lf 647245) (lf 647245)) (lf 139103053766869))) (node (node (node (lf 2483101701) (lf 9003074085041039229124) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 16443547861) (lf 26940786647049) (lf 26940786647049)) (node (lf 11658630518499585720364) (lf 3178821) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 13893165199)) (node (node (lf 110511187370117) (lf 7047028777) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288719399) (lf 9335178535360133824700) (lf 3288719399) (lf 3288719399)) (node (lf 1153027620096901296) (lf 3211615) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 51132995510293)) (node (node (lf 117110136283269) (lf 132507057627309) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751766697) (lf 3227907) (lf 106114751766697) (lf 106114751766697)) (node (lf 1646791) (lf 138548666662936) (lf 1646791) (lf 1646791)) (lf 14564270233)) (node (node (lf 55528894308389) (lf 9445818464107210014896) (lf 55528894308389) (lf 55528894308389)) (node (lf 12349489318) (lf 3326247) (lf 12349489318) (lf 12349489318)) (node (lf 14631420108) (lf 123158724870216) (lf 14631420108) (lf 14631420108)) (lf 53332690051153))) (node (node (node (lf 13221798021) (lf 16040648871) (lf 13221798021) (lf 13221798021)) (node (lf 468400752277356552) (lf 2056411) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 139100906021045) (lf 3342661) (lf 139100906021045) (lf 139100906021045)) (lf 53331750395977)) (node (node (lf 44533509398541) (lf 16175145161) (lf 44533509398541) (lf 44533509398541)) (node (lf 16040452263) (lf 2097390) (lf 16040452263) (lf 16040452263)) (node (lf 55530236715013) (lf 3309933) (lf 55530236715013) (lf 55530236715013)) (lf 9003002018649834406036)) (node (node (lf 17593863946260) (lf 1974511) (lf 17593863946260) (lf 17593863946260)) (node (lf 1482931) (lf 3318163) (lf 1482931) (lf 1482931)) (node (lf 1630343) (lf 1638472) (lf 1630343) (lf 1630343)) (lf 53332555817045)) (node (node (lf 125905424130181) (lf 2007251) (lf 125905424130181) (lf 125905424130181)) (node (lf 12416622761) (lf 3309867) (lf 12416622761) (lf 12416622761)) (node (lf 6241755205) (lf 125358553464916) (lf 6241755205) (lf 6241755205)) (lf 53332488618016))) (node (node (node (lf 1122313) (lf 1908841) (lf 1122313) (lf 1122313)) (node (lf 1532077) (lf 8389492828) (lf 1532077) (lf 1532077)) (node (lf 139100905971885) (lf 3211601) (lf 139100905971885) (lf 139100905971885)) (lf 101553901283135817486237712)) (node (node (lf 1220629) (lf 68727060930661) (lf 1220629) (lf 1220629)) (node (lf 35737416605737) (lf 17249050817) (lf 35737416605737) (lf 35737416605737)) (node (lf 11953940561512800755716) (lf 3187075) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 14497235142)) (node (node (lf 972878684850651272) (lf 1958095) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1482805) (lf 3195157) (lf 1482805) (lf 1482805)) (node (lf 468414498119122952) (lf 1966192) (lf 468414498119122952) (lf 468414498119122952)) (lf 68725987057749)) (node (node (lf 161631296610310) (lf 2056371) (lf 161631296610310) (lf 161631296610310)) (node (lf 12416524441) (lf 3309873) (lf 12416524441) (lf 12416524441)) (node (lf 14832771277) (lf 138553498501216) (lf 14832771277) (lf 14832771277)) (lf 1153045214162190496)))) (node (node (node (node (lf 141838207991812) (lf 59380608049188) (lf 141838207991812) (lf 141838207991812)) (node (lf 1368199) (lf 16980549861) (lf 1368199) (lf 1368199)) (node (lf 68723839311931) (lf 3326269) (lf 68723839311931) (lf 68723839311931)) (lf 14027448519)) (node (node (lf 40134926082057) (lf 7584161865) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315365933) (lf 139105067180221) (lf 7315365933) (lf 7315365933)) (node (lf 35738289045536) (lf 3244381) (lf 35738289045536) (lf 35738289045536)) (lf 1794259)) (node (node (lf 10182981059645083369476) (lf 13429788191944442740780) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106114751783081) (lf 3162371) (lf 106114751783081) (lf 106114751783081)) (node (lf 1630279) (lf 105563317338136) (lf 1630279) (lf 1630279)) (lf 14564368537)) (node (node (lf 123708011454617) (lf 508967238012370992) (lf 123708011454617) (lf 123708011454617)) (node (lf 9002857884217955877012) (lf 3293463) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 745549) (lf 125357211287616) (lf 745549) (lf 745549)) (lf 139103053717709))) (node (node (node (lf 4630683653) (lf 9003074085041039229092) (lf 4630683653) (lf 4630683653)) (node (lf 468400752277372964) (lf 16443547829) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 11658900734477227950124) (lf 3195205) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 16040714383)) (node (node (lf 95117487743109) (lf 16175145189) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228243495) (lf 17181917422) (lf 4228243495) (lf 4228243495)) (node (lf 1613893) (lf 3318163) (lf 1613893) (lf 1613893)) (lf 6174711876)) (node (node (lf 152833659912198) (lf 139104127590573) (lf 152833659912198) (lf 152833659912198)) (node (lf 97318390276241) (lf 3252619) (lf 97318390276241) (lf 97318390276241)) (node (lf 13490512007) (lf 1376296) (lf 13490512007) (lf 13490512007)) (lf 1008925627771322520)) (node (node (lf 55528088969221) (lf 8892402629997261095088) (lf 55528088969221) (lf 55528088969221)) (node (lf 1507494) (lf 3162411) (lf 1507494) (lf 1507494)) (node (lf 5436448837) (lf 125357748158536) (lf 5436448837) (lf 5436448837)) (lf 53332555735073))) (node (node (node (lf 2617434119) (lf 130857454813382) (lf 2617434119) (lf 2617434119)) (node (lf 385069) (lf 2056379) (lf 385069) (lf 385069)) (node (lf 106115557138605) (lf 3162443) (lf 106115557138605) (lf 106115557138605)) (lf 62128917192781)) (node (node (lf 7674638256168252833928) (lf 16175145129) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1071953480082833550) (lf 2048238) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 55531042086981) (lf 3342701) (lf 55531042086981) (lf 55531042086981)) (lf 9003002017000365523092)) (node (node (lf 17593863946248) (lf 16175194319) (lf 17593863946248) (lf 17593863946248)) (node (lf 12148170899) (lf 3326211) (lf 12148170899) (lf 12148170899)) (node (lf 1646665) (lf 1736788) (lf 1646665) (lf 1646665)) (lf 68725987057755)) (node (node (lf 125906229502117) (lf 2007219) (lf 125906229502117) (lf 125906229502117)) (node (lf 12416622745) (lf 3326251) (lf 12416622745) (lf 12416622745)) (node (lf 7315497029) (lf 131955623329876) (lf 7315497029) (lf 7315497029)) (lf 141302345441489))) (node (node (node (lf 22541666164743) (lf 7584161893) (lf 22541666164743) (lf 22541666164743)) (node (lf 1532079) (lf 8389361724) (lf 1532079) (lf 1532079)) (node (lf 174826577149998) (lf 3244369) (lf 174826577149998) (lf 174826577149998)) (lf 132506252353741)) (node (node (lf 29138736029715) (lf 68726792429645) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446957) (lf 17248952545) (lf 62126769446957) (lf 62126769446957)) (node (lf 125908377247941) (lf 3219847) (lf 125908377247941) (lf 125908377247941)) (lf 1769670)) (node (node (lf 1310862) (lf 1958063) (lf 1310862) (lf 1310862)) (node (lf 4026966036) (lf 3293461) (lf 4026966036) (lf 4026966036)) (node (lf 468418346611163144) (lf 2064508) (lf 468418346611163144) (lf 468418346611163144)) (lf 68725987057741)) (node (node (lf 11745435815) (lf 1859795) (lf 11745435815) (lf 11745435815)) (node (lf 106115288703145) (lf 3178813) (lf 106115288703145) (lf 106115288703145)) (node (lf 15906480325) (lf 131956697071716) (lf 15906480325) (lf 15906480325)) (lf 1876195)))) (node (node (node (node (lf 9798992004) (lf 57181383196708) (lf 9798992004) (lf 9798992004)) (node (lf 1384489) (lf 16980549845) (lf 1384489) (lf 1384489)) (node (lf 68723839311925) (lf 3211583) (lf 68723839311925) (lf 68723839311925)) (lf 16040730831)) (node (node (lf 110511187370119) (lf 7584161833) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906250925) (lf 9445872513900345131196) (lf 15906250925) (lf 15906250925)) (node (lf 35738154827808) (lf 3293533) (lf 35738154827808) (lf 35738154827808)) (lf 1728659)) (node (node (lf 117110136283283) (lf 132507057823949) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318524493969) (lf 3187075) (lf 97318524493969) (lf 97318524493969)) (node (lf 13893181639) (lf 109961363914776) (lf 13893181639) (lf 13893181639)) (lf 15101272265)) (node (node (lf 1351717) (lf 508966138500743216) (lf 1351717) (lf 1351717)) (node (lf 9002857885867424645268) (lf 3211559) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 745551) (lf 131954281152576) (lf 745551) (lf 745551)) (lf 192420910940238))) (node (node (node (lf 2508919334607006007301) (lf 9003056068993060733092) (lf 2508919334607006007301) (lf 2508919334607006007301)) (node (lf 468396903785332744) (lf 16443416757) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 106115557187765) (lf 3227973) (lf 106115557187765) (lf 106115557187765)) (lf 53331750412361)) (node (node (lf 11745239183) (lf 15638241481) (lf 11745239183) (lf 11745239183)) (node (lf 11879702695) (lf 17181917422) (lf 11879702695) (lf 11879702695)) (node (lf 55530505183301) (lf 3178861) (lf 55530505183301) (lf 55530505183301)) (lf 6174711828)) (node (node (lf 1253401) (lf 1135039063399170220) (lf 1253401) (lf 1253401)) (node (lf 132504104607917) (lf 3260675) (lf 132504104607917) (lf 132504104607917)) (node (lf 13490512007) (lf 1474612) (lf 13490512007) (lf 13490512007)) (lf 6376104027)) (node (node (lf 125905692598437) (lf 9445818464106941382832) (lf 125905692598437) (lf 125905692598437)) (node (lf 1458342) (lf 3195179) (lf 1458342) (lf 1458342)) (node (lf 6241787981) (lf 131954818023496) (lf 6241787981) (lf 6241787981)) (lf 53332622934048))) (node (node (node (lf 4764917767) (lf 130857454813350) (lf 4764917767) (lf 4764917767)) (node (lf 483375) (lf 16846119099) (lf 483375) (lf 483375)) (node (lf 139101174472885) (lf 3195211) (lf 139101174472885) (lf 139101174472885)) (lf 62128917192777)) (node (node (lf 1543675923) (lf 15638012073) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 17249050865) (lf 1450033) (lf 1450033)) (node (lf 55531042021381) (lf 3285391) (lf 55531042021381) (lf 55531042021381)) (lf 14497235142)) (node (node (lf 17593863929864) (lf 16175194287) (lf 17593863929864) (lf 17593863929864)) (node (lf 1532083) (lf 3350935) (lf 1532083) (lf 1532083)) (node (lf 44535120437257) (lf 1835104) (lf 44535120437257) (lf 44535120437257)) (lf 68725718605909)) (node (node (lf 125906229436549) (lf 2056419) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953526441) (lf 3178801) (lf 12953526441) (lf 12953526441)) (node (lf 7315628109) (lf 138552693194836) (lf 7315628109) (lf 7315628109)) (lf 141302345441441))) (node (node (node (lf 40133852209159) (lf 7047258185) (lf 40133852209159) (lf 40133852209159)) (node (lf 12483674284) (lf 68726725247036) (lf 12483674284) (lf 12483674284)) (node (lf 1581121) (lf 3260753) (lf 1581121) (lf 1581121)) (lf 132505178579089)) (node (node (lf 46730922074131) (lf 68726792429613) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737416572945) (lf 17248952513) (lf 35737416572945) (lf 35737416572945)) (node (lf 125907840311429) (lf 1179664) (lf 125907840311429) (lf 125907840311429)) (lf 1720518)) (node (node (lf 1318945) (lf 1974385) (lf 1318945) (lf 1318945)) (node (lf 3557064724) (lf 3162391) (lf 3557064724) (lf 3557064724)) (node (lf 468418346611146760) (lf 109964048269376) (lf 468418346611146760) (lf 468418346611146760)) (lf 68725718556749)) (node (node (lf 1384615) (lf 1859763) (lf 1384615) (lf 1384615)) (node (lf 864792845361676440) (lf 3195197) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6376005711) (lf 138553766936676) (lf 6376005711) (lf 6376005711)) (lf 1876069)))) (node (node (node (node (lf 1089541) (lf 486445941139210276) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 16980549813) (lf 26940786663433) (lf 26940786663433)) (node (lf 68723839311917) (lf 3350935) (lf 68723839311917) (lf 68723839311917)) (lf 16040714439)) (node (node (lf 92918464454789) (lf 62129453998121) (lf 92918464454789) (lf 92918464454789)) (node (lf 15906349229) (lf 9445872513900345000124) (lf 15906349229) (lf 15906349229)) (node (lf 869298094524989600) (lf 3162463) (lf 869298094524989600) (lf 869298094524989600)) (lf 1744981)) (node (node (lf 99516071190661) (lf 132507057823917) (lf 99516071190661) (lf 99516071190661)) (node (lf 132504104607919) (lf 3195139) (lf 132504104607919) (lf 132504104607919)) (node (lf 13893181639) (lf 125354526933016) (lf 13893181639) (lf 13893181639)) (lf 15101272217)) (node (node (lf 55528357437477) (lf 9445818464107210014928) (lf 55528357437477) (lf 55528357437477)) (node (lf 1507506) (lf 3309863) (lf 1507506) (lf 1507506)) (node (lf 181425459019852) (lf 138551351017536) (lf 181425459019852) (lf 181425459019852)) (lf 1843297))) (node (node (node (lf 13221666949) (lf 15637995687) (lf 13221666949) (lf 13221666949)) (node (lf 468400752277372936) (lf 2072827) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 139101174472891) (lf 3293509) (lf 139101174472891) (lf 139101174472891)) (lf 62128917192783)) (node (node (lf 927837190414786694) (lf 15638241449) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11745419407) (lf 2097402) (lf 11745419407) (lf 11745419407)) (node (lf 55531042054213) (lf 3195245) (lf 55531042054213) (lf 55531042054213)) (lf 5704810516)) (node (node (lf 18143619751945) (lf 1957999) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030833297) (lf 3293443) (lf 132503030833297) (lf 132503030833297)) (node (lf 1695943) (lf 1572928) (lf 1695943) (lf 1695943)) (lf 1810525)) (node (node (lf 125906229469349) (lf 2056437) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953526453) (lf 3244331) (lf 12953526453) (lf 12953526453)) (node (lf 7315529805) (lf 138551887888456) (lf 7315529805) (lf 7315529805)) (lf 53332622835744))) (node (node (node (lf 11208351879) (lf 127558517047462) (lf 11208351879) (lf 11208351879)) (node (lf 163831125229612) (lf 2072701) (lf 163831125229612) (lf 163831125229612)) (node (lf 139101174472877) (lf 3342667) (lf 139101174472877) (lf 139101174472877)) (lf 53331750363153)) (node (node (lf 14161191059) (lf 1941613) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622121) (lf 17249050849) (lf 35737416622121) (lf 35737416622121)) (node (lf 11953868503918762827780) (lf 3252619) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1769682)) (node (node (lf 119309428072601) (lf 16175194287) (lf 119309428072601) (lf 119309428072601)) (node (lf 1466515) (lf 3178773) (lf 1466515) (lf 1466515)) (node (lf 468418346611163204) (lf 1867876) (lf 468418346611163204) (lf 468418346611163204)) (lf 53332555767885)) (node (node (lf 1368103) (lf 2056403) (lf 1368103) (lf 1368103)) (node (lf 12953526425) (lf 3211569) (lf 12953526425) (lf 12953526425)) (node (lf 14027432133) (lf 125359358771296) (lf 14027432133) (lf 14027432133)) (lf 1153045214430691488))) (node (node (node (lf 22541666164741) (lf 7047258153) (lf 22541666164741) (lf 22541666164741)) (node (lf 4094042157) (lf 68726725247036) (lf 4094042157) (lf 4094042157)) (node (lf 35738221944865) (lf 3293521) (lf 35738221944865) (lf 35738221944865)) (lf 132505178546321)) (node (node (lf 46730922074117) (lf 13429734148748914294828) (lf 46730922074117) (lf 46730922074117)) (node (lf 62126769446953) (lf 17248821441) (lf 62126769446953) (lf 62126769446953)) (node (lf 125908377182341) (lf 138548129792016) (lf 125908377182341) (lf 125908377182341)) (lf 15101272277)) (node (node (lf 53328528744465) (lf 508967238281003088) (lf 53328528744465) (lf 53328528744465)) (node (lf 6936804533563976614036) (lf 3227927) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8560226109437932765320) (lf 116561118134336) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 12839492372788973043788)) (node (node (lf 11342766215) (lf 1728691) (lf 11342766215) (lf 11342766215)) (node (lf 4228358203) (lf 3277117) (lf 4228358203) (lf 4228358203)) (node (lf 6375989319) (lf 138554572243056) (lf 6375989319) (lf 6375989319)) (lf 59930162274341)))))
set_option maxRecDepth 65536 in
private def p2104498 : Prog := (q (q (q (q (q (q (q (q (w 0x37e06f827301c9 0x852072c0d101cd 0x9dc155438184fa 0x5160a281ba8707) (w 0xe1614782b9054d 0x7da1c3c33b0629 0x5240dc41f7857e 0xa9614782a48373)) (q (w 0xaa20a5c14b0375 0xb8a1c4c1cf046e 0xb5417942d185a2 0xcdc16f42e3812e) (w 0xbce06b800485bf 0xa02178c2f1012d 0xa3c1554295852a 0xe3608c809c8717))) (q (q (w 0xe321c7c1cf0365 0xb54169438d8222 0x35606a828085a7 0x5a216ac19503e1) (w 0x9b413481830492 0x9b405282668723 0x99e149809c814b 0x6aa1c9c227011d)) (q (w 0xb240014395825e 0x8840ac42c98596 0xa560d182948443 0xa6a110c0230441) (w 0x8c1a842cb820a 0x654113815a872f 0x6540ab43998046 0xbbe17780968737)))) (q (q (q (w 0xd3a086c10d0139 0xb0c001439d80c2 0x4fc10642c3858a 0xb160d081b6827f) (w 0x7940b383870651 0x2be057802e8653 0xe4a086c1130219 0x8c04743878046)) (q (w 0xc2e19d830a8727 0x7ec10a439f8632 0x6fe0df82c48743 0xdea162c2d30005) (w 0x3a2169c225043e 0x1d407043a38106 0x99c15640e18516 0x45c087809c874b))) (q (q (w 0x45e0fd8212821f 0xac4157825704cd 0xdbc097837c84af 0x5e00b80ae874f) (w 0x392057c0ef01c9 0xa2409f40e581e6 0xb3e1678002827f 0xa163c2c70005)) (q (w 0xbac04b4003859a 0x25e1768096859b 0x59a175c31302cd 0xc5c0b342ed862a) (w 0xb7619c82dc82cf 0xb32189c339064d 0xce417542cd8672 0xb6619d82d885d7))))) (q (q (q (q (w 0xcba17ec33b05f9 0xcec16343158676 0x25e19d8096858f 0xc32176c33b05d9) (w 0xcd418e430d866e 0xe19a8002862f 0xc3a16dc32b05b5 0xcac18f430f8656)) (q (w 0xc7e1958324863b 0xba2167c32b059d 0xc1c18142e9860e 0x8a410f836a8607) (w 0x86c111836a860f 0x88e03082d48437 0xaba16ac19303e1 0x93c1304325851e))) (q (q (w 0xa96152838b046e 0xc9e03280770115 0xcae16682fb0215 0xcbe00182e10095) (w 0xcd60f8838904c9 0x25e04b83050235 0x49208dc0670655 0x7ac0d64305817e)) (q (w 0xc170404f809e 0xf4009832e8007 0x154029808f007e 0xb860e881aa83d7) (w 0x89415c82870549 0x23c0278262854b 0x3b41598077049e 0x1e2027c28f01a2)))) (q (q (q (w 0xb3c04582e70156 0x6b40d5803d03fe 0x98411b82a9039e 0xb3e12782b28553) (w 0x7ac00f801b0552 0x13c1ab8287051e 0xaa4091834e8553 0x8941a982a5009e)) (q (w 0xa960eb82d4809f 0xe74154c2b90649 0x80c035813685cf 0x28c19543378402) (w 0xcee0e081b68673 0x6541b5c1a106a2 0xa1c112828f066a 0x992027c04f05ce))) (q (q (w 0x6540ae809103fe 0x4941a742e78046 0x4541ce83358202 0x2bc1ce404f809e) (w 0xfc09a800c8713 0xd3a006c06b003e 0x13e02780af017e 0x7c40958039071d)) (q (w 0x8c0ca815d00aa 0x52e0a58004826b 0x5760d880450092 0xe3e11c81d90531) (w 0x2bc1b3836306be 0xd5a1cec04f017e 0xe3e027835b071e 0xc261758309066d)))))) (q (q (q (q (q (w 0x63c0c9829903a6 0xdc411c82e704ca 0xe74027838f06ea 0x6041844265844a) (w 0x8e40d381ef04be 0x6060d0828d026a 0x63c11c81a70611 0x6c60e081b0831f)) (q (w 0x74c0ed818f0301 0x4d41ad82390532 0x8940d0828d0712 0x13e132804f06ae) (w 0x244103801f026d 0x60606880e2826b 0x6c02980130119 0x99615a8324831f))) (q (q (w 0xb9e1ad804f06b2 0x902184c01f0119 0xb5c02142418142 0x68419d43378586) (w 0xdc615a838a8677 0xdce19d826506e5 0xdb2005c00b00a9 0x4c4001438f84ca)) (q (w 0xd40c782070096 0xe011805300aa 0x95a058c0b10719 0xaf407781290226) (w 0x8ec1ca81988227 0x30417c831d0532 0x27c14f412982fa 0x662098c23d013f)))) (q (q (q (w 0x6ac17f812f062e 0x7c40be829b0212 0x4ce09981aa847b 0x4c409480950479) (w 0x662094c13303e2 0x6ac178812f063a 0x8f60be829b0206 0x7c2081c1030535)) (q (w 0x4c409480b7047a 0x63c19741298266 0xf414c81ab03fe 0xc402a8053001a) (w 0x360f881290042 0xd402180010095 0x664011805500a6 0xc7414c823b0003))) (q (q (w 0xbd417c82d905ba 0x5f409880c105ee 0xa341af403183e2 0x37c06880ef01c6) (w 0x154046803900ca 0xc6417e81088183 0x40406080230332 0x7c40be80d90536)) (q (w 0x42611d82988183 0xc404a80a90181 0xe24084813101b2 0xb4418e80008063) (w 0x4240be82f105b6 0x662000c10303e2 0x2dc0004095873e 0xe2409880d90062))))) (q (q (q (q (w 0xc61b583528003 0x7c40068001032e 0xb9c02780d90712 0x3603281808003) (w 0x6000838903d9 0xfe00f803f00a9 0xb12005c01f0015 0x1ac02a8053006a)) (q (w 0x4541ad40a98112 0x45619283668183 0x9b2094c16b026d 0x2a4184413184a2) (w 0x2a619683330586 0x4ce0b281630331 0x58e0b88175040d 0x6c20b8c03d03bd))) (q (q (w 0x9e415341978342 0x74402141b181c6 0xad415c836483a3 0xb5c18981e48477) (w 0x7340b081d70086 0x73419441d7806a 0xdfc15e8366847b 0x30406f423b8476)) (q (w 0x2bc08a40c181de 0x5d410040df8476 0x45614381b081df 0xdfc0bac2510561) (w 0x9b614683748363 0x4dc186832303bd 0xa340cb429f8352 0x37a0cbc36f06ea)))) (q (q (q (w 0xad41ac40df809e 0x8c40cf826a856b 0xdfc19f836f04a2 0x2d411b82b5058b) (w 0x8c40a4821285a3 0x6a410042db84a2 0x65c1b9838e8403 0xe40e782d10402)) (q (w 0x46412b8358832f 0x65c08ac1b1022a 0x8f40bf815b0233 0x40e7804f03d2) (w 0x15401c8065017a 0x65e06f80610112 0xc6416c81d105d9 0x2c415941d18332))) (q (q (w 0x60415080d101da 0x6840d94181850e 0x6041ba828d03d3 0x54110812b0352) (w 0xd401c81cf065e 0x14c02a806b00ca 0xe2a0c0c0610112 0x452058c0ed0162)) (q (w 0x73c06c81d10302 0xe40358065017a 0x2240298055006a 0x63408c411580c2) (w 0x13c0cb81ef022a 0x19405e8001039e 0x18404480550072 0x75c0f7411581be))))))) (q (q (q (q (q (q (w 0x14c02a811502da 0x406c808900d6 0x8f208ac0df00c2 0x904103411982c6) (w 0xc641858315026e 0x7bc0e88199007a 0x8c02881630232 0x5c208cc053003e)) (q (w 0x90419880a9063e 0x4640b2829f040e 0x144011801f010e 0x1460b1818f00a6) (w 0xd416382e500f1 0x80a043c08d00aa 0x2d415a82c5046e 0xa3c05882a6811b))) (q (q (w 0x34404681b1050e 0x63c0e780870046 0x18405e80b700a2 0x2c102405181b2) (w 0x13c08a80510017 0x14606f80610002 0xc2043c0af069d 0x634175408d83b2)) (q (w 0xb5c00a808d02b6 0x15401a8043066e 0x1ac043806100a6 0x74c0ed80d90112) (w 0xd419b401583b2 0x4600880048087 0x10c046802300a9 0x63c0ec80d90016)))) (q (q (q (w 0x8c046400b80c2 0x54030800b00a6 0xd5c043800100a2 0x2e050809e8003) (w 0x49409180ff012d 0xacc12882c0802b 0x8c0184051855e 0x54055808f0063)) (q (w 0x5609281070246 0xcaa044c12b03d1 0x236091812501fe 0x4d403c82e90621) (w 0x22c0b1818f0006 0x49404680670146 0x1ac00f80908007 0x73409981ee803f))) (q (q (w 0x5b40f281ee80d7 0xc7c03581df02c2 0xbfc1808313062e 0x8c010810b05f6) (w 0x36404980ab011e 0xc092812301fe 0x80a001c0d9002a 0x3fc19580670146)) (q (w 0x57a00ac0d903b2 0xcfc0a4819f0462 0xa9a035c37f06de 0x1ac143828f056a) (w 0xb0c01e81af0256 0x64011801b0042 0x24c08581eb05f6 0x4040e780d9002a))))) (q (q (q (q (w 0x7c092812301fe 0x13c000800303b2 0x15400980428007 0x9b200ac08f00a6) (w 0x7c00a4019850e 0x12602480048087 0xd4a001c003010d 0xe4006406b851a)) (q (w 0xa006c0550122 0x6840ae40038712 0x1e61a883530382 0x36403c80230085) (w 0xc6a021c06b0002 0x6b40cc803d0592 0xa6a00dc01b0042 0x6aa01ec00d0202))) (q (q (w 0xcd4006406b82d6 0x5f4035803f0036 0x1e602781f103da 0x72c0ac81430375) (w 0x1e40a98023025e 0xc00081e7009a 0xa6203cc043034e 0x6c04881ab03fe)) (q (w 0x46a046c17d007e 0x24404780ff0156 0xd9c00d81250246 0x7b4035817d011a) (w 0x6da049c03f03e2 0xa1c04981530396 0x79c026807904e2 0xc000804f01b2)))) (q (q (q (w 0x30203cc043034e 0x24402a80650072 0x1ac0be808d0036 0x13c01f81f103da) (w 0x1e402180030002 0xe240018043072a 0xbbc16f804a8087 0x4c09181030156)) (q (w 0x14c02a8035011e 0xd7c146803c8027 0xc404880670026 0x252009c0030002) (w 0xce2018c12902d6 0x3fc04582070156 0xc5c09981e4806b 0x42c17d82ff0626))) (q (q (w 0x3fc0be803500ce 0x40400680210062 0x7c06c81250246 0x640f881ed02fa) (w 0x7040a28168801b 0xd741b381e303c2 0x4027800d06be 0x3600980030086)) (q (w 0x36400680230029 0x360578001003e 0x1ac0be801b03d5 0xe5401f81f103da) (w 0x340018001009e 0xa62000c3570712 0x87c1ab400382de 0x2e417840018002)))))) (q (q (q (q (q (w 0x20410a400d816e 0x33412b401384aa 0xaca00ac2bd0226 0x31c1d2401984ea) (w 0x6f200dc2bd019a 0x7640d5401f8286 0xc608381248043 0x12201ac1490375)) (q (w 0xc3c198403d808a 0x6a01fc23f0272 0x71c0db401b84a2 0x12615c838a8087) (w 0x492025c19503dd 0x6b2027c1070016 0x7ec1404053839a 0x9640a3821280ab))) (q (q (w 0x1ae12882aa80cf 0x1e60d081c3036d 0x6e2046c22902b1 0x9fc0764091834a) (w 0x25603e80e88127 0x6ea04fc0f701d5 0x5dc13540a1838e 0x2c604083a08153)) (q (w 0x502060c1fb05b5 0x9dc0de40c782f6 0x7240dc40cd8566 0x2460e4809081bf) (w 0xc2074c1dd0211 0x77400140318176 0xdec10e836c8007 0x96c15940bb8436)))) (q (q (q (w 0x42615b8324820f 0x6da089c19504c5 0x3dc0734115834a 0x85a08cc27f01ef) (w 0x3cc070411b82a2 0x7640d640e1808e 0x4a61158214824b 0xa62099c1510379)) (q (w 0x764165413583aa 0x4e60ea81aa826f 0x64409680ef03e1 0x5f40bf815681df) (w 0x16a0a0c12b025b 0xaec1584017802e 0x344076414584a2 0x54e03a8004828f))) (q (q (w 0x5a2041c083042d 0x94409441578336 0x3941a1412983f6 0x7ec115820882b3) (w 0x57e020834082bb 0x58615b82bb06fd 0x85204ac0d10129 0x3c063416384aa)) (q (w 0x122063c20d0416 0x2c2024c10f04b6 0x34407040b184b6 0x256078809481c3) (w 0xd02078c27901d9 0x78c0b4410f80c2 0x1241c2416583c2 0x4ee09d81688093))))) (q (q (q (q (w 0x8220b5c22d06a1 0x8440de416d845a 0xabc158827701e2 0x4be097802082df) (w 0x4c10983910139 0xab413a82910526 0x4e15e82510036 0x44a00dc253022d)) (q (w 0x5cc11f4117844e 0x56e00f815a82e3 0x5de12c814f0425 0x7e206dc10501b5) (w 0x62c066417f838e 0x5fa066c05b0312 0xf40d9417f857e 0x7da0c0c28d039e))) (q (q (w 0x53c00d418980c6 0x7b40be81988037 0xaec098418b83e2 0x76400181f08263) (w 0x576122815c8007 0x6140c183830369 0x616193820a8307 0x5d200dc22b0035)) (q (w 0x5340414175857a 0x6941338280829b 0x26c14581fb01a2 0xa440b440998132) (w 0xdc063828100ce 0x5ec05380e3008a 0x274039820d0416 0xa2c06881fb0102)))) (q (q (q (w 0x38a01bc1470132 0xa2c039820b014e 0x31c0a68004808b 0x1cc022820d001e) (w 0xdc14580d103f6 0x1d409f8004808b 0x19e0fd8037000a 0x20a011c0230119)) (q (w 0x94c126407382a2 0x38c10581690222 0x140078011027a 0x832007c28b03f6) (w 0x27414a800f02a6 0x85c1098081008a 0x19c01b828b01a2 0x932007c1fb00e6))) (q (q (w 0xa0404081630546 0x5a414a81a3013a 0x82c063813d01c6 0x1140028075041a) (w 0x19c01b828b01a2 0x53c0a481fb00e6 0x8ac1ac400f801e 0x83c0a34011801e)) (q (w 0x6940de4037801e 0xe8c0024037806e 0x11606880e101e6 0x3b403b83870681) (w 0x3b2033c0bf01a2 0x114033407380ee 0x3a008c011006e 0xd2a008c01102d6)))))))) (q (q (q (q (q (q (q (w 0x440078037845e 0xa2402a400f810e 0x116031817e8023 0x1aa01dc03b01b9) (w 0x85202ac2bb0522 0x18e13a8267015a 0xaba033c1c90069 0x8fc09a40758522)) (q (w 0x352041c33302ce 0xaca043c09d04ce 0xb02046c1bd0422 0x4341a64099851e) (w 0x7fc0b9803e8137 0x27602080dc807f 0xd3200ac0150699 0x41a640a7815e))) (q (q (w 0x2b612c838a8003 0xd32024c1650091 0x34c1a640af8302 0x11415f8182818f) (w 0x356071834c81a7 0xd32023c0470699 0xa2c1a640dd851a 0x38e07d834c81c3)) (q (w 0xd32079c0f30699 0x1bc1a640d181a2 0x36606c80fc80df 0xd32072c0e50699) (w 0x51c1a6403d807a 0x3f60ac834c81f7 0xd3204ac0950699 0x264158400f801e)))) (q (q (q (w 0x6fc1bc40998566 0x3c000410d86ea 0x1140bc81888223 0x4f61818332808b) (w 0x35201ac1c50069 0x1bc1a540398072 0x246048800480df 0x34a023c0470295)) (q (w 0x43c1aa40d3838e 0xd41cb808e81ab 0xd041ac82d3017e 0x3b403b80d5028a) (w 0x2541a5800f01a2 0xe9c086410f81ca 0x25604a834a821b 0xd2a022c1c70089))) (q (q (w 0x32c1a540c98192 0x30e061834a8197 0xd2a0a3c2330695 0x3d41a5414b846a) (w 0x38e071834a81eb 0xd2a062c0c50695 0x3e41a54027804e 0x1ee03d834a81f3)) (q (w 0xd2a03fc07f0695 0x1b41a5407d80fa 0x1c6038834a80db 0xe2042c08501b1) (w 0x1f410b403980ca 0x3b4066801680cb 0x32c0138032802f 0x9e404640278056))))) (q (q (q (q (w 0xae08c809f01ee 0x1402d8027005d 0x61c04281f302a2 0x10c0db81bd03ea) (w 0x14415782b3010e 0x9f413f80d7020e 0x3b407d80f104e6 0x3c086402781d6)) (q (w 0x39c01180850222 0x50c0a4827906de 0x9c03e81bd011a 0xe1c1b740238692) (w 0x84405f81bb038a 0x14415782b302c2 0x1dc1a4802304ee 0x8e1b3802700fa))) (q (q (w 0x14415982110141 0x9240ce826a805f 0x2640b48017019e 0x844107814f00ae) (w 0x10c0db81bd01ce 0x9dc13c829104ce 0x9c0408023005e 0xa40128090802f)) (q (w 0x1c409f402380b2 0x122012c03703f6 0x18a013c285015a 0xa61288131014a) (w 0x34c022807502d1 0x92c036820a8067 0x9fc07340458506 0x5ba024c04301f2)))) (q (q (q (w 0x99c1674057857e 0x2d406480c30226 0xb040b74059824e 0x18e0ed82d480b7) (w 0xd741b1812f06cd 0x1f407c80ea80db 0x24c04340718682 0x2c40fd8283008a)) (q (w 0x6da01bc07d006e 0x1340e580ed04fe 0xd02022c07d00e2 0x36c00b40498092) (w 0x11402480410212 0x9f40764041869e 0x5240a5807d00ca 0xdc41ad40418082))) (q (q (w 0xe04076404584a2 0x1260a3825100fa 0x9d4014817702ad 0xa602a82bb00d6) (w 0x13607a807d01d5 0x57c09240418082 0xce15f803280ab 0xd8a020c0410129)) (q (w 0xea032c35d025e 0x1041a9403b83fe 0xb406280b28083 0x45a016c25b00f6) (w 0x10405f828f059e 0xaa41a7835106aa 0x47400b406b80ce 0x5c0158366802f)))))) (q (q (q (q (q (w 0xac02d401780d6 0x23200bc017052e 0x39c015c0eb04fe 0xd6c14782a9010a) (w 0x5c02a80170082 0x3b200bc35906aa 0x10c13b827f005e 0xbe00b81090066)) (q (w 0x21407382790055 0xce020811d0057 0x5c0198057069d 0xbe0728017805e) (w 0x28c121813d0215 0x3fc159824f04c2 0x2fc18282a50246 0x7f400083408067))) (q (q (w 0x89401780d50066 0xce14780170082 0xd5401982a9069d 0xe4029403386b6) (w 0xca404b80ab0116 0x5f4157826f04f2 0x48c0f681f10202 0x2fc0188003060a)) (q (w 0xc60ec82250206 0x3cc0118115008d 0x5c05340238392 0x3c01180648073) (w 0x19c1ae4023814e 0xb0401881f1032a 0xa5c0208017014e 0x5b2018c03303b2)))) (q (q (q (w 0x8e41a381fb01c2 0x4e409a812b046e 0x6540c983450652 0x7640f681f102fa) (w 0x44400b80330062 0x8a018c041002e 0xc40198017021e 0xe408883428047)) (q (w 0x5c0188023021e 0xe4a011c3550082 0x34405f835100e6 0xc4053834e8063) (w 0xbc02082250682 0xd640118035002e 0xa5c02d401786a6 0x5c132836e8047))) (q (q (w 0xdf2017c0410452 0x10410f801704ca 0xce02280168063 0xd61b480c106ed) (w 0xe61aa81370065 0x10e16d827b01bd 0x5c0078307068e 0xfa007c041043e)) (q (w 0xb8409a800902aa 0x2ac194808b011e 0xc0f6809702fa 0x40c08781f1009e) (w 0x764020801704ba 0x3a004c0330072 0x104004800f8222 0xd72004c3550072))))) (q (q (q (q (w 0xe600983630182 0xd3a00ac015002d 0x26004801702ea 0x76401081710539) (w 0xfe0a280168043 0xa400b40098012 0x41408740298432 0x2409181210066)) (q (w 0x8ec192835a8013 0x612022c01704ba 0xa641158129046e 0xa5c00b804100da) (w 0x6413782db03b2 0x5c1b0825100a2 0x260048045052e 0xfc0048175002d))) (q (q (w 0xbc06080308013 0x4dc0074019802e 0x8a410f8019006a 0x3e00b80410012) (w 0x8a410c8039002d 0x3c017c041043e 0x2600480290012 0x7c40c5818d0105)) (q (w 0xcb4010811f0006 0xbc416682e3063a 0x62a001c1d90206 0x4bc006831d021e) (w 0xc081813701d2 0x2e405b80bd03b2 0x400a80fc801b 0x2f405b80028003)))) (q (q (q (w 0x5a2001c1d90016 0x2e137829102ba 0x2c0b482470151 0x2c4028829104ce) (w 0x8ac00d82970026 0x5c00480b504a2 0x10c1a1400b8066 0x8c41a8400f86ba)) (q (w 0x8dc00782bd04d2 0x4bc0348203013a 0x3412880b506ae 0x97402080090066) (w 0x2c000800b002e 0x5c12e8041001a 0x61aa80330012 0x974001400b8032))) (q (q (w 0x24000821f002e 0x4017800b0082 0xd4c00b814506aa 0xe1a080790003) (w 0x50c01e80890735 0xae4013400981ba 0x3b40a882f28017 0x684006c07d037a)) (q (w 0xec161400f8002 0x93c190812d04be 0x7415981df0652 0x12c0ad80ef039a) (w 0xd5c1a881950446 0x69c030800f000e 0xa3c001833b0342 0xd541a78001006e))))))) (q (q (q (w 0x134011835900b6 0x32003c001037e 0x68400380bb004a 0x6f2003c0010676) (w 0x1c11181cf0012 0xd4400081a10266 0xc1aa80010676 0xca2004c34f06b2)) (q (w 0x18c0e680af0282 0x360ca804b03e2 0x16419e802d0135 0xd6c006805d00be) (w 0x4cc005800701c6 0xcec1a880010342 0x2400183550002 0x1fc08d400986b2))) (q (q (w 0xa4400880c7000a 0x7ec0bb820d0276 0x86405d802500de 0x1c06e81bf0012) (w 0x12400081a10676 0x68400f8398800b 0x14000800306a2 0xd54000833b06b2)) (q (w 0x403c802a8007 0xe0018175000a 0x403c81110681 0xe1aa8003000a) (w 0x181bf0001 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2104498 : (runProg 5 (evenMask 217) (s2104498,get4 s2104498 0) p2104498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h44 h59 h60 h64 h78 h79 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u91 := (R (R (R Z3945 u14 14) u27 27) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u107 := (R (R (R Z3951 u14 14) u43 43) u78 78)
  have u115 := (R (R (R Z3954 u14 14) u51 51) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u127 := (R (R (R Z3960 u14 14) u63 63) u78 78)
  have u75 := (R u107 (R u91 (R u79 Z557 79) 91) 107)
  have u95 := (R u127 (R u91 (R u79 Z1598 79) 91) 127)
  have u111 := (R u127 (R u107 (R u79 Z2427 79) 107) 127)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2104498 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z2562 u49 49) u58 58) u178 178),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u115 (R u91 Z980 91) 115),(R (R u121 Z2945 121) u123 123),(R u115 (R u91 Z980 91) 115),(R u115 (R u91 Z980 91) 115)⟩,⟨Z1500,Z3603,Z1500,Z1500⟩,(R u37 Z1972 37)⟩,⟨⟨Z158,Z2663,Z158,Z158⟩,⟨(R u21 Z1080 21),Z3188,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z3742,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩,(R u121 (R u107 Z2093 107) 121)⟩,⟨⟨Z475,(R Z2777 u53 53),Z475,Z475⟩,⟨Z1206,(R Z3316 u124 124),Z1206,Z1206⟩,⟨(R Z1760 u97 97),(R (R Z3918 u14 14) u78 78),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u107 Z2251 107)⟩,⟨⟨Z796,(R (R Z2881 u64 64) u184 184),Z796,Z796⟩,⟨Z1338,Z3427,Z1338,Z1338⟩,⟨(R u37 Z1873 37),Z4070,(R u37 Z1873 37),(R u37 Z1873 37)⟩,Z2361⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2588,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1001,(R u121 Z2980 121),Z1001,Z1001⟩,⟨(R Z1521 u14 14),Z3632,(R Z1521 u14 14),(R Z1521 u14 14)⟩,(R u101 Z1997 101)⟩,⟨⟨Z182,(R u60 Z2667 60),Z182,Z182⟩,⟨(R u21 Z1130 21),Z3209,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R Z1654 u95 95),Z3752,(R Z1654 u95 95),(R Z1654 u95 95)⟩,Z2135⟩,⟨⟨Z505,Z2795,Z505,Z505⟩,⟨Z1219,Z3321,Z1219,Z1219⟩,⟨(R u115 (R u107 Z1799 107) 115),Z3938,(R u115 (R u107 Z1799 107) 115),(R u115 (R u107 Z1799 107) 115)⟩,(R u107 Z2258 107)⟩,⟨⟨Z898,Z2907,Z898,Z898⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),Z3506,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z4105,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,Z2437⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u115 Z2639 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u127 (R u121 Z3143 121) 127),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1533,Z3641,Z1533,Z1533⟩,Z2022⟩,⟨⟨Z369,(R u115 Z2679 115),Z369,Z369⟩,⟨(R u85 Z1168 85),(R u127 (R (R (R Z3262 u95 95) u111 111) u123 123) 127),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1728,Z3816,Z1728,Z1728⟩,Z2166⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u127 (R u115 Z2837 115) 127),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z3326,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u115 (R u107 Z1811 107) 115),(R (R Z3949 u14 14) u78 78),(R u115 (R u107 Z1811 107) 115),(R u115 (R u107 Z1811 107) 115)⟩,Z2330⟩,⟨⟨Z925,(R u121 Z2933 121),Z925,Z925⟩,⟨(R u91 Z1422 91),Z3524,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z1910 37),Z4116,(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩⟩,⟨⟨⟨Z141,Z2647,Z141,Z141⟩,⟨(R u85 Z1062 85),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1544,Z3690,Z1544,Z1544⟩,Z2034⟩,⟨⟨Z459,Z2764,Z459,Z459⟩,⟨Z1193,(R u127 Z3294 127),Z1193,Z1193⟩,⟨(R Z1735 u33 33),Z3866,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R (R u107 (R Z2220 u75 75) 107) u123 123)⟩,⟨⟨(R Z615 u75 75),(R u127 (R u115 Z2849 115) 127),(R Z615 u75 75),(R Z615 u75 75)⟩,⟨Z1288,Z3413,Z1288,Z1288⟩,⟨(R (R Z1842 u44 44) u164 164),(R (R Z3957 u14 14) u78 78),(R (R Z1842 u44 44) u164 164),(R (R Z1842 u44 44) u164 164)⟩,Z2341⟩,⟨⟨(R (R (R Z962 u17 17) u27 27) u51 51),(R u121 Z2941 121),(R (R (R Z962 u17 17) u27 27) u51 51),(R (R (R Z962 u17 17) u27 27) u51 51)⟩,⟨(R u91 Z1428 91),Z3550,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z1933 101),Z4139,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R Z2486 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z2563 u49 49) u58 58) u178 178),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u115 (R u91 Z982 91) 115),(R u121 Z2977 121),(R u115 (R u91 Z982 91) 115),(R u115 (R u91 Z982 91) 115)⟩,⟨Z1504,Z3604,Z1504,Z1504⟩,(R u101 Z1985 101)⟩,⟨⟨Z161,(R u60 Z2664 60),Z161,Z161⟩,⟨(R u21 Z1085 21),Z3193,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z3745,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,(R u121 (R u107 Z2102 107) 121)⟩,⟨⟨(R Z484 u14 14),(R Z2778 u53 53),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1213,Z3317,Z1213,Z1213⟩,⟨Z1765,Z3925,Z1765,Z1765⟩,(R u107 Z2253 107)⟩,⟨⟨Z822,(R (R Z2884 u64 64) u184 184),Z822,Z822⟩,⟨Z1339,Z3428,Z1339,Z1339⟩,⟨(R u37 Z1875 37),Z4071,(R u37 Z1875 37),(R u37 Z1875 37)⟩,Z2372⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2589,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u121 Z2981 121),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R Z1525 u14 14),Z3633,(R Z1525 u14 14),(R Z1525 u14 14)⟩,(R u101 Z2000 101)⟩,⟨⟨Z285,(R u115 Z2674 115),Z285,Z285⟩,⟨(R u21 Z1140 21),(R u127 (R (R Z3258 u111 111) u123 123) 127),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1712,Z3756,Z1712,Z1712⟩,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170)⟩,⟨⟨(R (R (R Z538 u15 15) u27 27) u43 43),Z2797,(R (R (R Z538 u15 15) u27 27) u43 43),(R (R (R Z538 u15 15) u27 27) u43 43)⟩,⟨Z1220,Z3322,Z1220,Z1220⟩,⟨(R u107 Z1800 107),(R (R Z3943 u14 14) u78 78),(R u107 Z1800 107),(R u107 Z1800 107)⟩,(R Z2275 u124 124)⟩,⟨⟨Z899,Z2908,Z899,Z899⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),Z3517,(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123)⟩,⟨(R u37 Z1906 37),Z4106,(R u37 Z1906 37),(R u37 Z1906 37)⟩,Z2450⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R u115 Z2641 115) u123 123),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 Z1044 21),(R u127 (R u121 Z3144 121) 127),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1537,Z3661,Z1537,Z1537⟩,Z2025⟩,⟨⟨Z405,(R u115 Z2680 115),Z405,Z405⟩,⟨(R Z1180 u95 95),(R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1729,Z3817,Z1729,Z1729⟩,Z2168⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u115 Z2838 115),(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u121 Z1271 121),Z3327,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1818,(R (R Z3950 u14 14) u78 78),Z1818,Z1818⟩,Z2332⟩,⟨⟨Z927,(R u121 Z2934 121),Z927,Z927⟩,⟨(R u91 Z1423 91),Z3525,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z1911 37),Z4120,(R u37 Z1911 37),(R u37 Z1911 37)⟩,Z2478⟩⟩,⟨⟨⟨Z149,(R u60 Z2658 60),Z149,Z149⟩,⟨(R u85 Z1066 85),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R (R (R Z1579 u15 15) u27 27) u63 63),Z3691,(R (R (R Z1579 u15 15) u27 27) u63 63),(R (R (R Z1579 u15 15) u27 27) u63 63)⟩,Z2051⟩,⟨⟨Z462,Z2770,Z462,Z462⟩,⟨Z1197,(R u127 Z3298 127),Z1197,Z1197⟩,⟨Z1755,Z3868,Z1755,Z1755⟩,(R (R (R u107 (R Z2221 u75 75) 107) u111 111) u123 123)⟩,⟨⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),(R u127 (R u115 Z2850 115) 127),(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z3418,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154)⟩,⟨(R (R Z1843 u44 44) u164 164),(R (R Z3959 u14 14) u78 78),(R (R Z1843 u44 44) u164 164),(R (R Z1843 u44 44) u164 164)⟩,Z2343⟩,⟨⟨(R u115 Z969 115),(R u121 Z2942 121),(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1431,Z3598,Z1431,Z1431⟩,⟨(R u101 Z1937 101),Z4144,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 (R u115 Z2516 115) 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z2565 u49 49) u58 58) u178 178),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z989,(R u121 Z2978 121),Z989,Z989⟩,⟨Z1513,Z3608,Z1513,Z1513⟩,(R u101 Z1987 101)⟩,⟨⟨Z176,(R u60 Z2665 60),Z176,Z176⟩,⟨(R u85 Z1106 85),Z3206,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z3747,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩,(R u121 (R u107 Z2106 107) 121)⟩,⟨⟨Z495,Z2791,Z495,Z495⟩,⟨Z1214,Z3318,Z1214,Z1214⟩,⟨(R u107 Z1796 107),Z3928,(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u107 Z2254 107)⟩,⟨⟨Z883,(R (R Z2885 u64 64) u184 184),Z883,Z883⟩,⟨Z1340,Z3500,Z1340,Z1340⟩,⟨(R u37 Z1879 37),Z4075,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R (R Z2408 u15 15) u43 43) u63 63)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z2591,(R Z61 u130 130),(R Z61 u130 130)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u121 Z2982 121),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1527,Z3635,Z1527,Z1527⟩,Z2016⟩,⟨⟨(R u79 Z334 79),(R u115 Z2676 115),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u85 Z1156 85),(R u127 (R (R Z3259 u95 95) u123 123) 127),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1724,Z3810,Z1724,Z1724⟩,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170)⟩,⟨⟨Z565,(R Z2803 u117 117),Z565,Z565⟩,⟨Z1223,Z3323,Z1223,Z1223⟩,⟨(R u115 Z1801 115),(R (R Z3944 u14 14) u78 78),(R u115 Z1801 115),(R u115 Z1801 115)⟩,(R u37 Z2278 37)⟩,⟨⟨Z922,Z2910,Z922,Z922⟩,⟨(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),Z3519,(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123)⟩,⟨(R u37 Z1907 37),Z4110,(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R u115 Z2642 115) u123 123),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1050 21),(R u121 Z3150 121),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1539,Z3663,Z1539,Z1539⟩,Z2028⟩,⟨⟨(R u1 Z408 1),(R u115 Z2683 115),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1182,(R u127 Z3292 127),Z1182,Z1182⟩,⟨Z1732,Z3823,Z1732,Z1732⟩,(R (R (R u107 Z2217 107) u111 111) u123 123)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u115 Z2839 115),(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z3328,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z1831,(R (R Z3952 u14 14) u78 78),Z1831,Z1831⟩,Z2335⟩,⟨⟨Z929,(R u121 Z2939 121),Z929,Z929⟩,⟨(R u91 Z1425 91),Z3545,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z1913 37),Z4122,(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2480⟩⟩,⟨⟨⟨Z150,(R u60 Z2661 60),Z150,Z150⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z3182 u61 61) u64 64) u190 190),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1606,Z3692,Z1606,Z1606⟩,Z2053⟩,⟨⟨Z463,Z2771,Z463,Z463⟩,⟨Z1199,(R u127 Z3299 127),Z1199,Z1199⟩,⟨Z1757,(R (R Z3896 u14 14) u78 78),Z1757,Z1757⟩,(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123)⟩,⟨⟨Z777,Z2859,Z777,Z777⟩,⟨(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z3422,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154)⟩,⟨(R (R Z1844 u44 44) u164 164),Z4067,(R (R Z1844 u44 44) u164 164),(R (R Z1844 u44 44) u164 164)⟩,Z2346⟩,⟨⟨(R u115 (R u91 Z971 91) 115),(R u121 Z2943 121),(R u115 (R u91 Z971 91) 115),(R u115 (R u91 Z971 91) 115)⟩,⟨(R Z1446 u124 124),Z3599,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u37 Z1960 37),Z4146,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2541⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z2567 u58 58) u178 178),Z35,Z35⟩,⟨Z995,(R u121 Z2979 121),Z995,Z995⟩,⟨Z1515,Z3613,Z1515,Z1515⟩,(R u101 Z1996 101)⟩,⟨⟨Z179,Z2666,Z179,Z179⟩,⟨(R u85 Z1111 85),Z3207,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R Z1653 u95 95),Z3750,(R Z1653 u95 95),(R Z1653 u95 95)⟩,Z2117⟩,⟨⟨Z499,Z2792,Z499,Z499⟩,⟨Z1217,Z3319,Z1217,Z1217⟩,⟨(R u115 Z1797 115),Z3932,(R u115 Z1797 115),(R u115 Z1797 115)⟩,(R u107 Z2256 107)⟩,⟨⟨Z896,Z2906,Z896,Z896⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),Z3505,(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z4077,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,Z2435⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u115 Z2630 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u127 (R u121 Z3132 121) 127),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨Z1530,Z3639,Z1530,Z1530⟩,Z2019⟩,⟨⟨(R Z349 u69 69),(R u115 Z2677 115),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1167 85),(R u127 (R (R (R Z3260 u95 95) u111 111) u123 123) 127),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1726,Z3811,Z1726,Z1726⟩,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170)⟩,⟨⟨Z576,Z2806,Z576,Z576⟩,⟨Z1224,Z3325,Z1224,Z1224⟩,⟨(R u115 (R u107 Z1808 107) 115),(R (R Z3946 u14 14) u78 78),(R u115 (R u107 Z1808 107) 115),(R u115 (R u107 Z1808 107) 115)⟩,Z2329⟩,⟨⟨Z924,(R u121 Z2931 121),Z924,Z924⟩,⟨(R u91 Z1421 91),Z3521,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z1908 37),Z4112,(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u115 Z2644 115) u123 123),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3158,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1541,Z3670,Z1541,Z1541⟩,Z2029⟩,⟨⟨(R u65 Z441 65),Z2753,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1187,(R u127 Z3293 127),Z1187,Z1187⟩,⟨(R Z1734 u33 33),Z3854,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R (R (R u107 (R Z2219 u75 75) 107) u111 111) u123 123)⟩,⟨⟨Z610,(R u127 Z2841 127),Z610,Z610⟩,⟨(R u121 (R u91 Z1277 91) 121),Z3412,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z1839 u44 44) u164 164),(R (R Z3953 u14 14) u78 78),(R (R Z1839 u44 44) u164 164),(R (R Z1839 u44 44) u164 164)⟩,Z2340⟩,⟨⟨Z936,(R u121 Z2940 121),Z936,Z936⟩,⟨(R u91 Z1426 91),Z3546,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z1932 101),Z4133,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R Z2484 u111 111)⟩⟩,⟨⟨⟨Z155,(R u60 Z2662 60),Z155,Z155⟩,⟨(R u21 Z1078 21),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1620,Z3694,Z1620,Z1620⟩,Z2056⟩,⟨⟨Z474,(R Z2776 u53 53),Z474,Z474⟩,⟨Z1200,(R u127 Z3300 127),Z1200,Z1200⟩,⟨Z1758,Z3916,Z1758,Z1758⟩,(R u107 Z2250 107)⟩,⟨⟨Z795,(R (R Z2880 u64 64) u184 184),Z795,Z795⟩,⟨Z1335,Z3425,Z1335,Z1335⟩,⟨Z1867,Z4068,Z1867,Z1867⟩,(R Z2354 u14 14)⟩,⟨⟨(R u115 Z972 115),(R u121 Z2944 121),(R u115 Z972 115),(R u115 Z972 115)⟩,⟨(R u21 Z1449 21),Z3602,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 Z1969 37),Z4163,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2560⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2104498 ok2104498)
