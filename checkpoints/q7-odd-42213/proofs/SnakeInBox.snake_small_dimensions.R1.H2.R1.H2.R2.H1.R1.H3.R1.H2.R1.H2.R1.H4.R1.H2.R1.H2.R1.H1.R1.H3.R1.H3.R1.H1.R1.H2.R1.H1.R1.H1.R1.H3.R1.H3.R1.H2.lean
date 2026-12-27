import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 1106053) (lf 16040960233) (lf 1106053) (lf 1106053)) (node (lf 12685025453) (lf 123154966773776) (lf 12685025453) (lf 12685025453)) (node (lf 12819226783) (lf 125358687682646) (lf 12819226783) (lf 12819226783)) (lf 68725987057749)) (node (node (lf 13490069641) (lf 16712114405) (lf 13490069641) (lf 13490069641)) (node (lf 1450157) (lf 117659019165736) (lf 1450157) (lf 1450157)) (node (lf 7822338331541218279556) (lf 15772467302) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 140202699579551)) (node (node (lf 14429905047) (lf 2039929) (lf 14429905047) (lf 14429905047)) (node (lf 105015642742935) (lf 109963377180726) (lf 105015642742935) (lf 105015642742935)) (lf 14027432077) (lf 1908841)) (node (node (lf 127005875314855) (lf 140203706269886) (lf 127005875314855) (lf 127005875314855)) (node (lf 12685107357) (lf 1925315) (lf 12685107357) (lf 12685107357)) (lf 186922681532436) (lf 1925347))) (node (node (node (lf 1597587) (lf 130857723298000) (lf 1597587) (lf 1597587)) (node (lf 11879702695) (lf 13087506460) (lf 11879702695) (lf 11879702695)) (node (lf 140200551833775) (lf 138552827412566) (lf 140200551833775) (lf 140200551833775)) (lf 139103053766869)) (node (node (lf 792713258540826760) (lf 16980549845) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12148170899) (lf 136350717116456) (lf 12148170899) (lf 12148170899)) (node (lf 14027399367) (lf 16644923512) (lf 14027399367) (lf 14027399367)) (lf 15504023779)) (node (node (lf 1286173) (lf 16980598971) (lf 1286173) (lf 1286173)) (node (lf 104465886920854) (lf 125356540198966) (lf 104465886920854) (lf 104465886920854)) (lf 14027448519) (lf 15638257893)) (node (node (lf 1035927981531652230) (lf 8389599329) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16980091061) (lf 117661166649416) (lf 16980091061) (lf 16980091061)) (lf 14430036119) (lf 16980484301))) (node (node (node (lf 13221798021) (lf 129757943038128) (lf 13221798021) (lf 13221798021)) (node (lf 16040452263) (lf 126454307012636) (lf 16040452263) (lf 16040452263)) (node (lf 1556668) (lf 15772418144) (lf 1556668) (lf 1556668)) (lf 139103053652125)) (node (node (lf 46732801187861) (lf 991335) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387141674337476628) (lf 117659824472116) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 1794253) (lf 139654620758136) (lf 1794253) (lf 1794253)) (lf 9003074085041039229092)) (node (node (lf 53328528777233) (lf 1139548161054703836) (lf 53328528777233) (lf 53328528777233)) (node (lf 66524279136297) (lf 138550679928886) (lf 66524279136297) (lf 66524279136297)) (lf 15101206735) (lf 128108608430249)) (node (node (lf 1044931881915957384) (lf 3490133) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 139100905971885) (lf 117661971955796) (lf 139100905971885) (lf 139100905971885)) (lf 1761481) (lf 9298226494919463764140))) (node (node (node (lf 13356032135) (lf 2056419) (lf 13356032135) (lf 13356032135)) (node (lf 11879702697) (lf 123155906297886) (lf 11879702697) (lf 11879702697)) (node (lf 1614019) (lf 126459138850916) (lf 1614019) (lf 1614019)) (lf 140202833862871)) (node (node (lf 12282159251) (lf 1040439) (lf 12282159251) (lf 12282159251)) (node (lf 1098981675319574692) (lf 136351522422836) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1925339) (lf 131407143297191)) (node (node (lf 1026915284316102788) (lf 1139544861982818492) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 16845889723) (lf 14362894422) (lf 16845889723) (lf 16845889723)) (lf 8043744303020015894674) (lf 16712016041)) (node (node (lf 1925293) (lf 3482023) (lf 1925293) (lf 1925293)) (node (lf 12819325087) (lf 136353669906516) (lf 12819325087) (lf 12819325087)) (lf 2040033) (lf 17114718415)))) (node (node (node (node (lf 1597573) (lf 16040960177) (lf 1597573) (lf 1597573)) (node (lf 15906250925) (lf 136349106503696) (lf 15906250925) (lf 15906250925)) (node (lf 17114325167) (lf 126458199326806) (lf 17114325167) (lf 17114325167)) (lf 53332555767837)) (node (node (lf 918820095555379332) (lf 16712114389) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1450153) (lf 123156577386536) (lf 1450153) (lf 1450153)) (node (lf 127008023109831) (lf 136354877866086) (lf 127008023109831) (lf 127008023109831)) (lf 1843297)) (node (node (lf 118209782145159) (lf 16712106216) (lf 118209782145159) (lf 118209782145159)) (node (lf 104465887019174) (lf 116560447045686) (lf 104465887019174) (lf 104465887019174)) (lf 14832738501) (lf 57731273498697)) (node (node (lf 127005875364007) (lf 8523849849) (lf 127005875364007) (lf 127005875364007)) (node (lf 16980091067) (lf 16644595832) (lf 16980091067) (lf 16980091067)) (lf 1531274456545656852) (lf 2056427))) (node (node (node (lf 106662426886276) (lf 130857723297968) (lf 106662426886276) (lf 106662426886276)) (node (lf 12819243183) (lf 109961632350236) (lf 12819243183) (lf 12819243183)) (node (lf 9371806279240076607646) (lf 139652339056726) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 139103053766813)) (node (node (lf 936845489248256136) (lf 16980549813) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12550856883) (lf 138549740404776) (lf 12550856883) (lf 12550856883)) (node (lf 13490512009) (lf 16913358972) (lf 13490512009) (lf 13490512009)) (lf 1603338648727093284)) (node (node (lf 18144022470673) (lf 17114816731) (lf 18144022470673) (lf 18144022470673)) (node (lf 855784546461073558) (lf 126456051843126) (lf 855784546461073558) (lf 855784546461073558)) (lf 14966972615) (lf 136904835916005)) (node (node (lf 1384489) (lf 3506485) (lf 1384489) (lf 1384489)) (node (lf 12684992669) (lf 126457259802696) (lf 12684992669) (lf 12684992669)) (lf 999917328870719638) (lf 16980484269))) (node (node (node (lf 11208302727) (lf 2056437) (lf 11208302727) (lf 11208302727)) (node (lf 12819226767) (lf 136349911810076) (lf 12819226767) (lf 12819226767)) (node (lf 12752224432) (lf 136354475212896) (lf 12752224432) (lf 12752224432)) (lf 8265136760400524181660)) (node (node (lf 12147925139) (lf 991319) (lf 12147925139) (lf 12147925139)) (node (lf 1387139475112755220) (lf 123157382692916) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1695939) (lf 139654889193596) (lf 1695939) (lf 1695939)) (lf 1892455)) (node (node (lf 1351717) (lf 1139548161054703804) (lf 1351717) (lf 1351717)) (node (lf 66524279119913) (lf 139650191573046) (lf 66524279119913) (lf 66524279119913)) (lf 15101206733) (lf 16712016101)) (node (node (lf 1044931881915941000) (lf 3408225) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 139100905906333) (lf 123159530176596) (lf 139100905906333) (lf 139100905906333)) (lf 2040023) (lf 17114718439))) (node (node (node (lf 11342520455) (lf 2056371) (lf 11342520455) (lf 11342520455)) (node (lf 11879702673) (lf 136350046027806) (lf 11879702673) (lf 11879702673)) (node (lf 1630403) (lf 136354743648356) (lf 1630403) (lf 1630403)) (lf 140202833862863)) (node (node (lf 14429642899) (lf 843863) (lf 14429642899) (lf 14429642899)) (node (lf 1098981675319574676) (lf 138550545711156) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1053962173398220994) (lf 1071984270166999238)) (node (node (lf 1026919682362613892) (lf 140204511707358) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 9224227824150620029082) (lf 15033983072) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1744981) (lf 15638012073)) (node (node (lf 1532079) (lf 3416479) (lf 1532079) (lf 1532079)) (node (lf 17114325179) (lf 138552693194836) (lf 17114325179) (lf 17114325179)) (lf 2040009) (lf 17114718383)))) (node (node (node (node (lf 1204359) (lf 16040927409) (lf 1204359) (lf 1204359)) (node (lf 12684992677) (lf 86871887822876) (lf 12684992677) (lf 12684992677)) (node (lf 17114325151) (lf 15772336214) (lf 17114325151) (lf 17114325151)) (lf 68725718556701)) (node (node (lf 918828892453707908) (lf 16712114357) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12282405043) (lf 126455112319016) (lf 12282405043) (lf 12282405043)) (node (lf 7896134315035445444742) (lf 138553901154406) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 12986944728738600452128)) (node (node (lf 10067542152) (lf 17114833147) (lf 10067542152) (lf 10067542152)) (node (lf 104465887019158) (lf 117659958689846) (lf 104465887019158) (lf 104465887019158)) (lf 15906611405) (lf 66527500738601)) (node (node (lf 819750800968704134) (lf 8523849825) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 139100906021021) (lf 16913031292) (lf 139100906021021) (lf 139100906021021)) (lf 1531274456545656852) (lf 1941613))) (node (node (node (lf 11074117765) (lf 130857723101360) (lf 11074117765) (lf 11074117765)) (node (lf 16040468655) (lf 117658213859356) (lf 16040468655) (lf 16040468655)) (node (lf 12819341489) (lf 125359358771296) (lf 12819341489) (lf 12819341489)) (lf 123709890863261)) (node (node (lf 10403111059) (lf 16443547829) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 139649252048936) (lf 12282388627) (lf 12282388627)) (node (lf 1695949) (lf 17047576702) (lf 1695949) (lf 1695949)) (lf 13134568226422339960868)) (node (node (lf 53328528793629) (lf 17114816699) (lf 53328528793629) (lf 53328528793629)) (node (lf 31339772813353) (lf 15772074038) (lf 31339772813353) (lf 31339772813353)) (lf 53331750363153) (lf 16712016103)) (node (node (lf 792726454291169416) (lf 3391829) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16980091053) (lf 136352864600136) (lf 16980091053) (lf 16980091053)) (lf 1761493) (lf 15906480301))) (node (node (node (lf 11208417415) (lf 2007267) (lf 11208417415) (lf 11208417415)) (node (lf 16040583343) (lf 138548935098396) (lf 16040583343) (lf 16040583343)) (node (lf 1556656) (lf 138553498501216) (lf 1556656) (lf 1556656)) (lf 69825498701855)) (node (node (lf 12147925125) (lf 991287) (lf 12147925125) (lf 12147925125)) (node (lf 11363464596172608667668) (lf 126455917625396) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1925327) (lf 131407277777063)) (node (node (lf 55528894308389) (lf 1139548161054572732) (lf 55528894308389) (lf 55528894308389)) (node (lf 12685107379) (lf 13423370312) (lf 12685107379) (lf 12685107379)) (lf 14027399313) (lf 15638241481)) (node (node (lf 1433773) (lf 3514795) (lf 1433773) (lf 1433773)) (node (lf 9298010295745849426076) (lf 126458065109076) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1843413) (lf 16040911055))) (node (node (node (lf 11342520453) (lf 1126034062429536434) (lf 11342520453) (lf 11342520453)) (node (lf 1450159) (lf 98967321215016) (lf 1450159) (lf 1450159)) (node (lf 55531042054213) (lf 138553766936676) (lf 55531042054213) (lf 55531042054213)) (lf 140202699612375)) (node (node (lf 12282159239) (lf 843831) (lf 12282159239) (lf 12282159239)) (node (lf 1098981675319459988) (lf 139650057355316) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 14832771277) (lf 1071984270166999206)) (node (node (lf 100617059377319) (lf 140204511707326) (lf 100617059377319) (lf 100617059377319)) (node (lf 68723570810909) (lf 15302418532) (lf 68723570810909) (lf 68723570810909)) (lf 186923151433796) (lf 1941739)) (node (node (lf 128655344124076) (lf 85771570872336) (lf 128655344124076) (lf 128655344124076)) (node (lf 12819292335) (lf 139652204838996) (lf 12819292335) (lf 12819292335)) (lf 14967087323) (lf 140203773452495)))) (node (node (node (node (lf 1597575) (lf 15906709681) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488437388) (lf 100066027552796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 140200551866551) (lf 136353804124246) (lf 140200551866551) (lf 140200551866551)) (lf 123709890977949)) (node (node (lf 927837191354310790) (lf 16980549861) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12550840499) (lf 15771959336) (lf 12550840499) (lf 12550840499)) (node (lf 8486430125394151096454) (lf 139653412798566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 123709958095056)) (node (node (lf 981871590655615122) (lf 16980599003) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 100617260679318) (lf 123157516910646) (lf 100617260679318) (lf 100617260679318)) (lf 14832738445) (lf 57731139051561)) (node (node (lf 1035923583082487942) (lf 8523817057) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12685058221) (lf 17047249022) (lf 12685058221) (lf 12685058221)) (lf 1761367) (lf 16980484325))) (node (node (node (lf 11074183301) (lf 130857454665904) (lf 11074183301) (lf 11074183301)) (node (lf 12819226791) (lf 123155772080156) (lf 12819226791) (lf 12819226791)) (node (lf 12752224432) (lf 126458870415456) (lf 12752224432) (lf 12752224432)) (lf 139103053717709)) (node (node (lf 14161207443) (lf 1040505) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 100067638165556) (lf 1482805) (lf 1482805)) (node (lf 1679555) (lf 138555109113976) (lf 1679555) (lf 1679555)) (lf 9003074085041039229124)) (node (node (lf 53328528793617) (lf 2072701) (lf 53328528793617) (lf 53328528793617)) (node (lf 66524279136309) (lf 136351656640566) (lf 66524279136309) (lf 66524279136309)) (lf 14027448521) (lf 15638257833)) (node (node (lf 1044931881915957412) (lf 3473749) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16980091037) (lf 139651399532616) (lf 16980091037) (lf 16980091037)) (lf 1843415) (lf 139104127590573))) (node (node (node (lf 13355901063) (lf 2007219) (lf 13355901063) (lf 13355901063)) (node (lf 11879702697) (lf 139648446742556) (lf 11879702697) (lf 11879702697)) (node (lf 1540272) (lf 139653010145376) (lf 1540272) (lf 1540272)) (lf 140202833862875)) (node (node (lf 14295670933) (lf 1040471) (lf 14295670933) (lf 14295670933)) (node (lf 846776247694688404) (lf 15772057652) (lf 846776247694688404) (lf 846776247694688404)) (lf 1794243) (lf 128108608413863)) (node (node (lf 125906229502117) (lf 1139548160517701820) (lf 125906229502117) (lf 125906229502117)) (node (lf 16845873339) (lf 14228676692) (lf 16845873339) (lf 16845873339)) (lf 14698602707) (lf 136904835899561)) (node (node (lf 1532077) (lf 3457381) (lf 1532077) (lf 1532077)) (node (lf 12819325111) (lf 15772319828) (lf 12819325111) (lf 12819325111)) (lf 2040021) (lf 16040911023))) (node (node (node (lf 11342585993) (lf 16980582645) (lf 11342585993) (lf 11342585993)) (node (lf 11879686313) (lf 100066832859176) (lf 11879686313) (lf 11879686313)) (node (lf 125907840344261) (lf 139653278580836) (lf 125907840344261) (lf 125907840344261)) (lf 140202699579599)) (node (node (lf 14429642887) (lf 712759) (lf 14429642887) (lf 14429642887)) (node (lf 1499191) (lf 13087719478) (lf 1499191) (lf 1499191)) (lf 15906513101) (lf 1044962122311188646)) (node (node (lf 100616656707719) (lf 140204511576254) (lf 100616656707719) (lf 100616656707719)) (node (lf 12685107381) (lf 15436636262) (lf 12685107381) (lf 12685107381)) (lf 186923151433748) (lf 1958123)) (node (node (lf 11879686309) (lf 86871082516496) (lf 11879686309) (lf 11879686309)) (node (lf 17114325175) (lf 123159664394326) (lf 17114325175) (lf 17114325175)) (lf 1810525) (lf 140203773452463)))))
set_option maxRecDepth 65536 in
private def p2570404 : Prog := (q (q (q (q (q (q (q (q (w 0x2de05b82170179 0x1f219ac0a50189 0x95a19bc0fb0206 0x32a12bc2590426) (w 0x1f4084825d0122 0x24612b80e501e6 0x32e114824504a1 0x396112822b065d)) (q (w 0x3ce07c810100f9 0x8ac07cc24504a9 0x9ec136410181d2 0x9b6122825284b3) (w 0xbf204fc09f00f9 0x45a13dc2f7066e 0x79c12b43398146 0x85c10d82528677))) (q (q (w 0x87c11482f8867b 0xd0602f80c6867f 0x43a1a1c3370229 0x3fc08843458146) (w 0xd2611b8330868f 0x2a1a5c07f00f9 0x7a412b42e385c6 0x9d4135434d8322)) (q (w 0x2ce059834f84e2 0x5ec183435182c2 0x5cc174435382e2 0x9ba174c35305da) (w 0x5841a9c27704f2 0x41c03e41618356 0x9c613a827086ab 0x94213ac0a300e5)))) (q (q (q (w 0x452048c091042e 0x3bc08b42518146 0xd66122825a86af 0x71e02a81c70355) (w 0x4ea1adc0f70221 0x83c105814903da 0x20c104435d8236 0x82610481f1041e)) (q (w 0x5721afc24d00f9 0x894121415d823a 0x23c044810e86c3 0x83c09f81f086c7) (w 0x29405c41f18416 0x37e06f807c86cb 0xd7a1b3c0ff04b9 0x91412e435f83c6))) (q (q (w 0xc2411b833286d3 0x90c109821f04b6 0x6408d81250296 0x5ec0db81b902e6) (w 0x37e07380de8297 0xaf2017c02f02b1 0x524104436b84ca 0x5ec0928135025a)) (q (w 0x46c121822102e6 0x93c0dc81b70032 0x4fc105412d8296 0x1fc08b4135841e) (w 0x3c0a4c059027f 0xbc10e414b8176 0x78c09c81e105c2 0x6de0c2815e805f))))) (q (q (q (q (w 0x94c10d807f0171 0x73412140838106 0x45c03f80b68373 0x3fc0cc825e8413) (w 0x3a419580de841f 0x384075807c86db 0x29c02c80b881c3 0x52c05c405980ee)) (q (w 0x5c00c80c680ef 0x52e04e8114802f 0xdbe018818502c5 0x45408b80fd01c1) (w 0x1f4070835a86e3 0xd6e1b880a1013a 0x44408b80a101e5 0x22401e806686e7))) (q (q (w 0x30a1bac0c3018a 0x6d607f825d036a 0x9da1b7c26f06dd 0x22408a437784f2) (w 0x3f4050807c86f3 0xdee088811701ee 0xdbc13c8277038d 0x3fc06141c7823a)) (q (w 0x9e605280c284ef 0x37a1bec2630659 0x5d4017437f86f2 0x294020837901be) (w 0xb341bf402f866a 0xdfa017c0d1005e 0xbe088802f0652 0x114052801300c9)))) (q (q (q (w 0x28408b437f8176 0xe0e11f82ce8703 0xe1e0b78385860e 0xd9407b813f00f9) (w 0x23c19480df070e 0x30400a80648713 0x28419b40c1811e 0xb3413182d30717)) (q (w 0xe2e1c58116871b 0x1641c7c1e704a5 0xe2c1b9810b01b2 0x408b838d05a2) (w 0x23c166806501be 0x94c195406580d6 0x1fc03e81e303ba 0x42e1b68365022e))) (q (q (w 0xb8410e816f02b1 0x1f40f1813903c2 0x45c019803700fe 0x1fe052837f06ca) (w 0x42c03f837d01bd 0x34403280ff01ee 0xbc04780c10712 0x4fc1b2402f80d6)) (q (w 0x3f4032c07d01be 0x1fe13c830501ee 0x3dc07e82630215 0x3dc19480648183) (w 0x192060c0c101fa 0x3dc07e80c1065a 0xbc05282770186 0x30613182d280cb)))))) (q (q (q (q (q (w 0x42e19480d10599 0xcdc073838d022d 0x1da060c0c10273 0x1f405380d9071e) (w 0x1de08b808b0106 0x30606082d101d2 0x45c09fc08b0695 0x2f605d80bd014e)) (q (w 0x30603580d10181 0xe0a06cc0d9071d 0x37a060c10b0182 0x5660888115013a) (w 0x19603280c10216 0xc1c068807f0589 0xbe017816f00ca 0x19607480770221))) (q (q (w 0x194197407785a2 0x42c035807701a2 0xcdc0a5406582f2 0x1fe0f9825a80ef) (w 0x972060c179070d 0x56210ec115011a 0x34413182d30272 0x3060bc810b0182)) (q (w 0x8ac07280d105a1 0x30a032c0c100ca 0xdea060c0fd06f2 0x29406080e581be) (w 0x1940bc83290217 0xdf410983668273 0x29406080e503be 0x1940bc8139005e)))) (q (q (q (w 0xcac1b6837a81cb 0x294017822b0182 0xbe0bc806501ca 0x30c0fd81f300cd) (w 0x41c06b806584ba 0x35e08483548183 0xcd2044c0890191 0xd7c12e40e581fe)) (q (w 0x1f407e814a820f 0xadc09cc0ed01c6 0x3120a5c02f01a6 0x2ac0608159807a) (w 0x20407f809d00fa 0xaf407f80c1822a 0xaec15b806b04c6 0x52e069802f0296))) (q (q (w 0x9e607680e300f9 0xbc06982b706f5 0xc40db414b8296 0x1d403d80f4836f) (w 0x9e4046836880f7 0x3d610d825c811b 0xcc407f80c10221 0x52c194806b046e)) (q (w 0xade0d481ba8183 0x22607e80890229 0x52c060816f060d 0x34415740c182f2) (w 0x33416740d18572 0x5e406880cd81a6 0xd22017c02f0182 0x7ec1af40c18466))))) (q (q (q (q (w 0xe02068c26104be 0x774129414b81ce 0x44405d80bd0436 0x46c09340bd81d2) (w 0x46e08d8124824f 0x20a090c1190241 0x1e41ae408381e2 0x246122809080f3)) (q (w 0x2a092c1330015 0x4bc00541198232 0x4ce09b800a825f 0x2a09bc2dd0015) (w 0xb5c00541dd85aa 0xb5e172800a85ab 0x2a16ec2e70015 0xafc00542d985b2))) (q (q (w 0xb7e16f800a857f 0x2a16dc2db0015 0x2409d400b8512 0xe001813a8013) (w 0x20a003c0070275 0x43404640838456 0x43602a81ac811b 0xc003800905c5)) (q (w 0x1840df413b8652 0x85c0ac8064835b 0x40c08a40658426 0x2360888279011a) (w 0xa604580930051 0x164053800f0171 0x444041808b00fa 0x97a02cc0bd022e)))) (q (q (q (w 0x8ac02c40b9848a 0x67409d405981d2 0x68408280b882b3 0x6860f5826c820b) (w 0xd92109c0a50175 0x982144c22b01d2 0x4408c42e183e6 0x8ac07881a08233)) (q (w 0x7dc03181bc81e3 0xc00382d88343 0x4ea172c3050012 0x3420c8c1910316) (w 0xcdc08340d1866e 0x94a083c0a1013a 0x1c08c42498492 0x28404e807c8233))) (q (q (w 0xcd6078833685cf 0x32e0f4818f0195 0x6f202ec05d0185 0x1f2096c1bb025a) (w 0x45c045808301b2 0x36611382a701d2 0x63e19b80e70411 0x23205ec22b0179)) (q (w 0x4e41bd408d81fe 0x442104c2a70273 0xa9c074805901b2 0x33c0bc82a881b3) (w 0x3641a4c29d019f 0x58a06cc209053e 0x7cc083416384e2 0xdd4067829e8413))))))) (q (q (q (q (q (q (w 0x44406f829d01aa 0x82404e82e701f6 0xd2414f40cf854e 0x45c07f810301be) (w 0x33e15380cf022a 0xab40bc82630551 0x33e06c82ab019e 0x9b206cc16f0541)) (q (w 0x7ec13c810f0406 0x80e03280fb86d2 0x442138c2650559 0x80a14ec14b066e) (w 0x9a415682ab01fe 0x80e15482a704ce 0x90c0e6823b0549 0x19613880ff00ca))) (q (q (w 0xa8403281390555 0xa8c10182a702e6 0x5cc1504065819e 0x33e11a823f0552) (w 0x6c2032c065053e 0x74c12142038352 0x7fc07a827684e3 0x54033406380c6)) (q (w 0x3d60e58242802b 0x5820e5c22104e1 0x4740b24161823a 0x2c61a780b084e3) (w 0x89c12280ed04a5 0x89405d41ef83de 0x9de0f9812c84a7 0xa9e0e68243042a)))) (q (q (q (w 0x4521a4c0e90671 0x26604c806f011e 0xe3a124c1e70491 0x87c121434b844e) (w 0x90a1aac1cd069f 0x66412d435d8442 0xc00482d486db 0x27a17bc2f7000e)) (q (w 0x35c1b4409f812e 0x17607e805c86eb 0x6aa1bcc0430681 0x7cc1b4437d823a) (w 0xe0e0ec824286ff 0xa740a5807701bd 0x52e07f825080ef 0x9e20aec35302b9))) (q (q (w 0x73413b41fb83f6 0xa760f4826c84ef 0xd32008c0110241 0x87c136412181de) (w 0x9261138248869b 0x462031c10900c5 0x7641a741098012 0x460a180108233)) (q (w 0xc2a0a1c15702d5 0x8d4169415784ca 0xd4e133833282d7 0xd4a195c32b00ee) (w 0x8d4162435384d2 0xe141c4c233070f 0xe3613183168717 0x14613f80510509))))) (q (q (q (q (w 0x144026804f04f9 0x5dc0b68306809b 0x13c0b982f0809f 0x38408b40518482) (w 0x7ee0fd836884fb 0x4b213fc0410189 0x4b60f081df039a 0xb320f0c1c90379)) (q (w 0x8ec1824285846a 0x30c00a80c4859b 0xda602080c8802b 0xdb2017c02f00c9) (w 0xb321b6c1df03c6 0x4b6096832102e6 0x77e0ef81e306cd 0x78e096822f0651))) (q (q (w 0xb3609682330651 0xcb4166836d0609 0xaa0f1c31103c6 0x77c19640218042) (w 0x78c096832904ce 0x4b60968329050a 0x1620efc0ff0189 0x3f403e4059825a)) (q (w 0x78e09680c501ee 0xa160968139058d 0xade0e481f3056d 0x4b414b835b05a5) (w 0xb360968342852f 0xc1616480ff0171 0x7860d481f303c1 0x6ba188c0ff04bd)))) (q (q (q (w 0x63c08843218392 0x6a4190418f825a 0xc8609683368353 0x24203ec12d00f9) (w 0x4b40794091825a 0x7c609681f081e7 0x38206fc12d01bd 0x4b41b840e1825a)) (q (w 0xcb609683728653 0x4fa085c12d0215 0x4b406b413f825a 0xcde096837a81af) (w 0xa13cc12d04f1 0x4b40034003825a 0x260968008800f 0x342083c12d020d))) (q (q (w 0x4b407d40d1825a 0xb9e09682e681f7 0xcd203bc12d00ed 0x4b41044335825a) (w 0x4e609681388413 0xd6a046c12d0119 0x4b41ba4343825a 0x27e096809e86b7)) (q (w 0x9f2084c12d0211 0x4b40fd427d825a 0x2400382de825b 0xc8408841fb8006) (w 0x45c075832085bf 0xd9e05180eb822a 0x27a1b6c0ff0229 0x27e08b811101ee)))))) (q (q (q (q (q (w 0xc00480070015 0x3f407b807c8017 0x5460a881a681ef 0x27c194809701c1) (w 0x29402e80de812f 0x27e0eb836080bb 0xc92070c17f02b9 0x75c1ae41a78476)) (q (w 0xca60bc830e83af 0xb4a1aec09503e1 0xd72169c2cb054e 0x4ac038435d80ea) (w 0xbba038c061035a 0x4741a8412b82f6 0x2cc0af41ad80aa 0x1540b040b380aa))) (q (q (w 0x7340e9831882bf 0xd5c102810682c3 0x90c0bd82ef0516 0x72c18f4107843e) (w 0x81611d832683a7 0xa2e10f8243039a 0x7940bf815d0219 0x43608e826d01f2)) (q (w 0x9e419081ff04b9 0x91407680ef0522 0x57615382a481df 0x87c0ae810d02c1) (w 0x3be10f824301de 0xb7a086c20706ad 0xc8410e415d83de 0x796076816184f2)))) (q (q (q (w 0x41c145823b01dd 0x96a077c1190062 0x3e40c9817d0402 0x91410f826d053a) (w 0xbbc12281e501f3 0x56c121817902f6 0x1260838049043e 0x124156815f03a5)) (q (w 0x3b412281608093 0x9b408680f8820f 0x3e60bc821f0486 0x3b410f832101f5) (w 0x12407cc15b01f2 0x12611b811901de 0x72c02c82370579 0x12607c80490232))) (q (q (w 0x30e06183630029 0x12602481c1069d 0x3be1bf81eb01ad 0xb3a07cc17d0275) (w 0x124119823f0272 0x20c124807c8093 0x3a408881170116 0x84202cc34900b2)) (q (w 0xb9c08f8109029e 0x20e0d881af048e 0x20a032c0d300c9 0x89c1a582490432) (w 0x25408a408383ce 0x20e0ea80828117 0x25610581f704f1 0x97a084c24905cd))))) (q (q (q (q (w 0xd6c06b81f901f2 0x9b412a81eb03d2 0x72410140d7848a 0x4360ce814281f3) (w 0xa1a038c1d100e1 0x274089411f8062 0x3e611380f88227 0x45408b808f04f1)) (q (w 0x35c07f812c811f 0x3cc173811481af 0xe2a071c0ed01c6 0x8cc114816701ae) (w 0x7ac1a640d78182 0x35a079c1070642 0x8ec17a40d782ee 0x50e11a82c2825b))) (q (q (w 0x4b2071c0e30659 0xbe41aa80d70092 0x35e02480d70466 0x3ea096c09d04f1) (w 0x1e403e40f381e6 0x92c12681a10376 0x7cc104825d0432 0x5c08d407981fe)) (q (w 0x6fc06381f502d2 0x59c1c54017837a 0xc405881b68237 0x7ac07682568163) (w 0xc1c024833e829f 0x5860cb831082bf 0xbda0b4c22f0615 0xcba0bec2e50092)))) (q (q (q (w 0x48c0dd419784ca 0x640f0412383fa 0x12416141a1856e 0x99417d41af858a) (w 0x6de15382fc8363 0x1f41af80d50369 0x18c08a81110102 0xd540d8406381fe)) (q (w 0x3560bc82f3036e 0x6c60bc826505e5 0x4540dac0ab05cd 0xcdc03d814b002a) (w 0x93c0d882fd01fe 0x561a180d50216 0x5600a813905f5 0xac206ac1d904e9))) (q (q (w 0x79c07c41b181ae 0x44409f811681f3 0xcc01a82d8827f 0xe401e82d8836f) (w 0x2c606e80b0807b 0x2ae0f180ab00f9 0xac20ddc0d70575 0x6ee0dd81bd82e6)) (q (w 0xa9c15a823b0379 0x6ec0bc82b306d6 0x8720dfc2b9037b 0x6d408741c18206) (w 0x3d611080f4821f 0xaca0dac233037d 0xaba0e8c2bb04d2 0x7420e9c1bf046a)))))))) (q (q (q (q (q (q (q (w 0x86c10b820f01f6 0x74c07f8041018a 0x6d415882bd037e 0x27413c8108818b) (w 0x3ee0b781b0813b 0x93c0dd82670571 0x42407d82b28213 0x7e40cf835881f7)) (q (w 0xaec07d80c48213 0x5a2062c1bf04d2 0x15c1b240fb8182 0x15e11680f701be) (w 0x79c0d4801101f1 0x3de10f815e8023 0xf207cc24101f5 0x92c0b0403d8082))) (q (q (w 0x15e07e805681f7 0xc22079c21f01e5 0x5a07ec16f0466 0xcba00bc06100e2) (w 0x2b40ef40618466 0xa9c0d340398072 0x18603082370666 0xc240b7832b0629)) (q (w 0x5cc197407180c2 0x1c6030830900e2 0xac2056c0c50565 0x6f415c823302de) (w 0x4c03440ad815a 0x92009c06f00e6 0x26c014802b0282 0x22c0f8402580ea)))) (q (q (q (w 0xae05181d9013e 0xc1c03b82630615 0xce406f80e70056 0xe22015c05900e2) (w 0x1dc056406f8272 0x8340f682cc80eb 0x1de0a981f30412 0x1dc045c2310605)) (q (w 0x26e0cd815080ef 0x26c17280fb0711 0x52c1c3407780ee 0x98407f83868137) (w 0x61c172819b03f2 0x2c4146409f831a 0xbc2017c02f013e 0x1dc04d802f02ea))) (q (q (w 0xbe03a806f0612 0xc2411a808d0589 0xbe01782ff04d2 0x3e202cc0590159) (w 0x3a4056402f805e 0x2360cf815880ef 0x8ec09582a705d5 0x9040bd82e9046e)) (q (w 0x27e03083088137 0x36a058c0f30615 0x1f603e832106be 0x22a061c10f0185) (w 0x8cc185408b8466 0x36e08580ac818b 0xb12031c06300f1 0x5e418a407982e6))))) (q (q (q (q (w 0xd0c0e3828e81bf 0x6e406f822305e6 0xc34163809b06aa 0x85c00b40df81ea) (w 0x5e1c180a3042a 0xb1c0e680df0546 0x37c1b080ac81bf 0x58c13540df839a)) (q (w 0x15406e8031016a 0x5e406f40b5830a 0x6cc169826501bb 0x59c0bb81ae81bf) (w 0x1e603c80df05a2 0xab200bc1cd002e 0x99418f8297038e 0x2b407a80150136))) (q (q (w 0x9dc00b807906c2 0x27c0e680dd042a 0x6e40b9821f0446 0x5cc185823f002b) (w 0x5c11c8014802f 0x94c0564015854e 0xa9411d82a0802f 0x30a03cc173002a)) (q (w 0x9a4155837f020e 0xa7c07f80790552 0x362067c2ad019e 0x36603c82a90466) (w 0x442067c0cf0546 0x33a06ec115025a 0x1e415440cf84ce 0x36406782a280f3)))) (q (q (q (w 0x2a4056407980f2 0x2ee05d80ac8153 0x2b2067c0e70159 0x2dc0564037806e) (w 0xce01980ac816f 0x2b201ac0350159 0x8ac05640d9844a 0x29605280ac81bf)) (q (w 0x16a053c0a70159 0x394056405b815e 0x1ee057807a81cb 0x2b2057c0bd0159) (w 0x3c405640bd8512 0x3a610980ac81cf 0x2b2078c1010159 0x63c05640f3866a))) (q (q (w 0x17602e80ac81eb 0x2b202bc0570159 0x6dc056407180e2 0xae01580ac81f3) (w 0x2b617c801505e9 0x3ee05680490605 0xdfc080c23d05e9 0x664179826905f6)) (q (w 0x42e17e80d104f6 0x43e125819d04b5 0x2b417c823b00a1 0x1260248060815b) (w 0x8ec19180630181 0x2aa030c233059e 0xdb419840638112 0x3b4040832f04ca)))))) (q (q (q (q (q (w 0x99409c832e8103 0x18c04083470662 0xc1c020816f0626 0x392030c061059e) (w 0x5e41834063807a 0x3e401e83408103 0x17407480a5006a 0xe0c183405d81b2)) (q (w 0x2ae1bb81aa8113 0x4740e1805306de 0x54181809b01aa 0x77c0ab40c1860e) (w 0xc2410b808105fe 0x25c14640d581ee 0x35401e801d0182 0x88417883090602))) (q (q (w 0x174044822301ee 0x75c183405d860e 0x9f41ae82508113 0x26400940978146) (w 0x4c029837c8027 0xc40b2826f06ee 0x28c0ec8097051a 0x60408e81c30056)) (q (w 0x20417f805105d2 0x541818301049e 0x4e02e8089060e 0xc1c00981190611) (w 0x5411e83028027 0x964138402b860e 0xbfc03a815680bb 0x22602c83090102)))) (q (q (q (w 0xc02028c051060d 0x2c40e58309038e 0xac16240978542 0x25c13283090272) (w 0xbfc04480510136 0x4e18380130102 0xc0c1a1823d0589 0x4c1468307002a)) (q (w 0x30a015c02f0027 0x35c0094051868a 0xd4c1c683148103 0x25e19083448113) (w 0x202037c16f00dd 0x9ba040c06f02de 0x9c408e81c30156 0x2ae0b983128133))) (q (q (w 0x2ba039c07300f1 0xc4c03a8089006a 0xac0b7802b02e6 0x37c03b80ba806b) (w 0x98c03a83168163 0x2a405880bb80e2 0xd40b782db0066 0xac0b780ab0056)) (q (w 0x3c40a2826c8067 0x2ea01ac0df00ee 0x5cc189811100ee 0x2ae11a83128153) (w 0x2f404440b182e6 0x18c02b83790292 0x405882c7014a 0xcc05481730626))))) (q (q (q (q (w 0xc841c640018056 0x403b80cf00e2 0xac0b983130152 0x9a4000c02b02de) (w 0x15e02c80708067 0x99402b40338066 0x401581730662 0xfc17140018066)) (q (w 0x1d400040338076 0x15e13180c48003 0x40b3838502ce 0x2bc03880f5002e) (w 0x2dc06d813f014e 0x5e41198384802f 0xa0202cc00102ce 0x13414c828f0096))) (q (q (w 0xcc400a82048097 0xc3a026c31704d2 0x98c18980150476 0x1dc038804d04ca) (w 0x403a8059002e 0x36c08d401781b6 0x1660008179009b 0x2031c26500e1)) (q (w 0x8cc18940778476 0x6e00d8078814b 0x18a026c04d0001 0x9040b3803701f6) (w 0x1641878001002e 0x6026801500ee 0x540008075064d 0xb2a000c077009a)))) (q (q (q (w 0x71c03c823f0296 0x400a81cb0632 0xd0c11f82ca802f 0x26c00a80170522) (w 0x8ec19440178476 0x9941024037802a 0x5e01b8017002a 0x5c009c1730025)) (q (w 0x12400940178482 0x9040568241002e 0x94403c401382ee 0xde09e820c802f) (w 0x1fa024c0150155 0x1360cf81230432 0x3fc024c049058d 0x12410d827e80b3))) (q (q (w 0x12602c81f304ba 0x12417f80150149 0x10e02180c8802b 0x12603281ad00f1) (w 0x24202cc0a1010d 0x8bc0fd82dd01de 0x8d415f803d0462 0x35c0978133024a)) (q (w 0xc400581ab01c2 0x5c40ee8049023a 0x4cc09280d705b2 0x4dc02a81c5025e) (w 0x5b416a400b80f2 0x2e06b82d90016 0xb5c06b816d05b1 0x1260ed8078807b))))))) (q (q (q (q (q (q (w 0xd9c04b8193029d 0xb74083815d0016 0x4cc01e81a304ce 0xb6a005c12f05ae) (w 0x2e16b800b0102 0x5f400581730275 0x4bc16b8133007a 0x40c089400b824a)) (q (w 0x461138010807b 0x1e2012c0930049 0x73c03c40558146 0x7e00f807880c7) (w 0x1e200ec01d00f1 0x1b403c405f80be 0x19e035806680cb 0x202dc06b00b5))) (q (q (w 0x9a4171400b8016 0xb6a005c00b02e6 0x142005c00b02de 0x2c16c405181fe) (w 0x4c171400b8466 0x17c021400b8016 0x17e08e80b48087 0x45a035c231061d)) (q (w 0x8d4142406d80aa 0x22400a806a80eb 0x41c0ae401580ea 0x49c01d810c80d7) (w 0xc40c180b280eb 0x8c4148407781a6 0x16c02c832106fe 0x8d4028828680f3)))) (q (q (q (w 0x1e402a820d03e6 0x51c09e80350242 0xc6203cc1e904ae 0xdfc03c80770462) (w 0xd402d80590642 0x1e60f48257028e 0x31c03c810b0585 0x1f41bf802d00ce)) (q (w 0x1b402d80590642 0xd412b833d028e 0x2c03580cb03d2 0xb612281c1020e) (w 0x16401181550041 0x432010c0a100b6 0x124108803b0252 0x7ac0c580750042))) (q (q (w 0x344079814f0142 0x240ce80b900fe 0x7040838027005a 0x424122800b020a) (w 0x41c036402180d6 0xb0c03b82868047 0x8e06581210046 0xc0ce838101a1)) (q (w 0x8d416481070046 0xbc010806b0212 0x8e00a826701ae 0x8e011810700a1) (w 0xd4001819d01a1 0x84084802301ce 0x5413380d7005e 0x82401b82568047))))) (q (q (q (q (w 0xc013c1e9020e 0x8401181f3021e 0x35c017810904ce 0x9c0034021802a) (w 0x8e08481f3021e 0xb2c08f80990581 0x8d41824027846a 0x1f2013c027005b)) (q (w 0x48419e80470702 0x704082813103d2 0x19201ac107048a 0x434013801900a6) (w 0x50c01f801b02e2 0x28412283110046 0x62c0bf80b901e6 0x674068814f0312))) (q (q (w 0x1dc11a82868033 0x6c08082c28037 0x62c0c48019005a 0xc4406880f3029e) (w 0xd4003819d0172 0x8c0028109048a 0x35c017806b0042 0x8c41924005802a)) (q (w 0x9a407582090033 0x10a00dc005002a 0x8d4168402181fe 0x8604f80210047) (w 0x9e18e807700e1 0x8401381a10031 0x14134801b052a 0x8cc0154019802a)))) (q (q (q (w 0x6417d816d0037 0x6600a800504d2 0x70412e81f300cd 0xda402081df0436) (w 0x9a404f802301fe 0x8600c8015000a 0x1b2013c07b0079 0xe4011402b8042)) (q (w 0x76134801d0016 0x74032836d00d1 0x154075802700c6 0x8c00e80728047) (w 0xc8400b401d80aa 0x84000801d010a 0x54002802b0032 0xcec0418010800b))) (q (q (w 0x5aa008c1e7012a 0x99c00280890272 0x7240084005802a 0x240054011813a) (w 0x12001c003000e 0x5bc002400780de 0x140b783888013 0x26004808a8017)) (q (w 0x2417081990035 0x26002800b01fe 0x140b7805701f9 0xa002c009000e) (w 0x4d40f9810f009a 0x1540f980630007 0x48404680d0800f 0x13c17c4009829e)))))) (q (q (q (q (w 0xb3a00ac1670017 0xd0c00bc3310472 0x540c182930012 0x66189817f065e) (w 0xc4c00c81810015 0x2e009816f02ce 0x9200cc0bf00c1 0x1140328279001e)) (q (w 0x7c04780dd022e 0x34014400f80aa 0x45c019806504f2 0x7c007808f01ba) (w 0x8f4167400d80aa 0x13a00dc323001f 0x174139401d82ce 0xc400881a50636))) (q (q (w 0x6540a6801502b6 0x3414d82830096 0xc4c149800b01c6 0xcc40cb80070662) (w 0xc6a003c313000e 0x56c0188011035a 0x2e1768293002a 0x7240f982090005)) (q (w 0x17c132831b0662 0x2c197801d05f2 0xa4c00d8007019a 0x5bc00c831305da) (w 0x644004400382e2 0xd0c00740078212 0x5a004c3230006 0x1e0018139000e)))) (w 0x994198820901d5 0x1c19780030012 0xe2c009816f0626 0x400280130032)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2570404 : (runProg 5 (evenMask 217) (s2570404,get4 s2570404 0) p2570404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h41 h58 h59 h64 h76 h80 h81 h92 h96 h108 h120
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u65 := Z2
  have u85 := Z1043
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u128 := (R u64 Z3264 64)
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z2886 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1104 85),Z3909,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u96 Z1587 96),Z4125,(R u96 Z1587 96),(R u96 Z1587 96)⟩,Z2341⟩,⟨⟨(R u76 Z185 76),(R u121 Z2974 121),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z4024,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z1760,Z4149,Z1760,Z1760⟩,Z2427⟩,⟨⟨(R u76 Z548 76),Z3052,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1384,Z4053,Z1384,Z1384⟩,(R u101 Z1935 101),Z2647⟩,⟨⟨Z971,(R (R Z3262 u123 123) u128 128),Z971,Z971⟩,⟨(R u96 Z1529 96),Z4094,(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u120 Z2906 120) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1156 85),Z3948,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1597,Z4131,Z1597,Z1597⟩,Z2361⟩,⟨⟨(R Z400 u80 80),(R u121 Z2978 121),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u121 Z1271 121),Z4031,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z1849 108),Z4157,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u121 Z2516 121)⟩,⟨⟨Z671,(R u121 Z3138 121),Z671,Z671⟩,⟨(R (R Z1392 u92 92) u123 123),Z4057,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,(R u101 Z1985 101),(R u120 Z2674 120)⟩,⟨⟨(R Z988 u81 81),(R u64 Z3276 64),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u96 Z1539 96),Z4104,(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u108 Z2205 108),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u120 Z2911 120) u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1168 85),Z3954,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z4136,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128)⟩,Z2375⟩,⟨⟨Z478,(R u59 (R u57 Z3001 57) 59),Z478,Z478⟩,⟨(R (R Z1311 u25 25) u58 58),Z4040,(R (R Z1311 u25 25) u58 58),(R (R Z1311 u25 25) u58 58)⟩,⟨(R u101 Z1891 101),Z4166,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2589⟩,⟨⟨Z792,(R Z3205 u128 128),Z792,Z792⟩,⟨Z1403,Z4063,Z1403,Z1403⟩,(R u120 Z2045 120),Z2683⟩,⟨⟨(R Z1040 u92 92),Z3713,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1544,Z4114,Z1544,Z1544⟩,(R u108 (R u76 Z2258 76) 108),Z2804⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u121 Z2939 121),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u120 Z1215 120),Z3972,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4141,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2414⟩,⟨⟨(R u76 Z541 76),(R u59 (R u57 Z3012 57) 59),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1336 u92 92),Z4047,(R Z1336 u92 92),(R Z1336 u92 92)⟩,(R u101 Z1901 101),Z2639⟩,⟨⟨(R Z932 u81 81),(R Z3210 u128 128),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u85 Z1488 85),Z4084,(R u85 Z1488 85),(R u85 Z1488 85)⟩,Z2112,(R u120 Z2691 120)⟩,⟨⟨(R u85 Z1064 85),Z3830,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u96 Z1582 96),Z4121,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R u108 (R u76 Z2268 76) 108),(R u120 Z2840 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2889 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1106 85),Z3915,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u96 Z1588 96),Z4126,(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2342⟩,⟨⟨(R Z295 u69 69),(R u121 Z2975 121),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z4025,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z1808,Z4151,Z1808,Z1808⟩,Z2435⟩,⟨⟨Z558,(R (R (R Z3100 u92 92) u123 123) u128 128),Z558,Z558⟩,⟨(R (R Z1389 u92 92) u123 123),Z4054,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,(R u101 Z1936 101),Z2650⟩,⟨⟨Z980,(R u64 Z3265 64),Z980,Z980⟩,⟨(R u96 Z1530 96),Z4098,(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R (R Z2142 u41 41) u58 58),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R u120 Z2907 120) u128 128),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u85 Z1157 85),Z3949,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1605,Z4132,Z1605,Z1605⟩,Z2365⟩,⟨⟨(R Z404 u80 80),(R u121 Z2979 121),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u121 Z1274 121),Z4032,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z1853 108),Z4159,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z779,(R u121 Z3143 121),Z779,Z779⟩,⟨(R Z1393 u123 123),Z4058,(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R u101 Z1995 101),Z2675⟩,⟨⟨Z989,Z3569,Z989,Z989⟩,⟨(R u96 Z1540 96),Z4107,(R u96 Z1540 96),(R u96 Z1540 96)⟩,(R Z2222 u123 123),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u121 Z2931 121),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1169 85),Z3958,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z4138,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,Z2377⟩,⟨⟨(R u76 Z488 76),(R u59 (R u57 Z3002 57) 59),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1312 u25 25) u58 58),Z4041,(R (R Z1312 u25 25) u58 58),(R (R Z1312 u25 25) u58 58)⟩,⟨(R u101 Z1894 101),Z4167,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2594⟩,⟨⟨Z883,(R Z3206 u128 128),Z883,Z883⟩,⟨Z1409,Z4064,Z1409,Z1409⟩,(R u120 Z2051 120),(R u120 Z2684 120)⟩,⟨⟨(R Z1041 u92 92),Z3759,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1546,Z4115,Z1546,Z1546⟩,(R u108 (R u76 Z2259 76) 108),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R u121 Z2941 121),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u96 Z1216 96),Z3978,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4145,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2416⟩,⟨⟨(R u76 Z542 76),(R u59 (R u57 Z3013 57) 59),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R Z1337 u92 92),Z4048,(R Z1337 u92 92),(R Z1337 u92 92)⟩,(R u101 (R Z1904 u69 69) 101),(R Z2641 u123 123)⟩,⟨⟨(R Z933 u81 81),(R (R Z3258 u123 123) u128 128),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1496,Z4086,Z1496,Z1496⟩,Z2117,(R u120 Z2692 120)⟩,⟨⟨(R u85 Z1066 85),Z3875,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u96 Z1583 96),Z4122,(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u108 (R u76 Z2269 76) 108),(R u120 Z2841 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2892 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1107 85),Z3940,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u96 Z1589 96),Z4128,(R u96 Z1589 96),(R u96 Z1589 96)⟩,Z2348⟩,⟨⟨(R Z298 u69 69),(R u121 Z2976 121),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1265 121),Z4027,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1813,Z4152,Z1813,Z1813⟩,(R Z2457 u44 44)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u121 Z3132 121),(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R (R Z1390 u92 92) u123 123),Z4055,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,(R u101 Z1939 101),Z2662⟩,⟨⟨(R Z983 u81 81),(R u64 Z3267 64),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1536,Z4100,Z1536,Z1536⟩,(R (R Z2143 u44 44) u58 58),Z2753⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R u120 Z2909 120) u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1159 85),Z3951,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u96 Z1634 96),Z4133,(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2370⟩,⟨⟨(R u65 Z443 65),(R u121 Z2981 121),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 Z1277 121),Z4033,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u101 Z1889 101),Z4161,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z2567 u58 58)⟩,⟨⟨Z781,(R u121 Z3144 121),Z781,Z781⟩,⟨Z1396,Z4060,Z1396,Z1396⟩,Z2029,(R u120 Z2678 120)⟩,⟨⟨(R Z1036 u92 92),Z3708,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u96 Z1541 96),Z4111,(R u96 Z1541 96),(R u96 Z1541 96)⟩,(R u108 (R u76 Z2253 76) 108),(R u120 Z2795 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u121 Z2932 121),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1170 85),Z3959,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z4139,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128)⟩,Z2392⟩,⟨⟨(R u76 Z499 76),(R u59 (R u57 Z3003 57) 59),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1314 u58 58),Z4043,(R Z1314 u58 58),(R Z1314 u58 58)⟩,(R u101 Z1896 101),Z2627⟩,⟨⟨Z898,(R Z3207 u128 128),Z898,Z898⟩,⟨(R u85 Z1478 85),Z4080,(R u85 Z1478 85),(R u85 Z1478 85)⟩,(R u120 Z2056 120),(R u120 Z2685 120)⟩,⟨⟨(R u85 Z1060 85),Z3763,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1551,Z4117,Z1551,Z1551⟩,(R u108 (R u76 Z2262 76) 108),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R u121 Z2945 121) u123 123),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z4017,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z1726,Z4146,Z1726,Z1726⟩,Z2420⟩,⟨⟨(R u76 Z546 76),(R u59 (R u57 Z3014 57) 59),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1340 u92 92),Z4049,(R Z1340 u92 92),(R Z1340 u92 92)⟩,(R u101 Z1933 101),(R Z2642 u123 123)⟩,⟨⟨Z967,(R (R Z3259 u123 123) u128 128),Z967,Z967⟩,⟨Z1519,Z4088,Z1519,Z1519⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z3896,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R u96 Z1584 96),Z4123,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u101 Z2304 101),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2898 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1128,Z3945,Z1128,Z1128⟩,⟨Z1592,Z4130,Z1592,Z1592⟩,Z2359⟩,⟨⟨(R Z352 u69 69),(R u121 Z2977 121),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u121 Z1268 121),Z4029,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1814,Z4153,Z1814,Z1814⟩,(R (R Z2485 u80 80) u128 128)⟩,⟨⟨(R Z666 u69 69),(R u121 Z3137 121),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R Z1391 u92 92) u123 123),Z4056,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,(R u101 Z1940 101),Z2663⟩,⟨⟨(R Z985 u81 81),(R u64 Z3270 64),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u96 Z1537 96),Z4102,(R u96 Z1537 96),(R u96 Z1537 96)⟩,Z2170,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R u120 Z2910 120) u128 128),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1166 85),Z3952,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),Z4134,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,Z2372⟩,⟨⟨(R u65 Z447 65),(R u59 (R u57 Z3000 57) 59),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1288,Z4034,Z1288,Z1288⟩,⟨(R u101 Z1890 101),Z4165,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2588⟩,⟨⟨Z786,Z3158,Z786,Z786⟩,⟨Z1398,Z4062,Z1398,Z1398⟩,(R u120 Z2043 120),(R u120 Z2680 120)⟩,⟨⟨(R Z1037 u92 92),Z3712,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u96 Z1542 96),Z4113,(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R u108 (R u76 Z2256 76) 108),Z2797⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u121 Z2934 121),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 Z1213 96),Z3960,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z4140,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128)⟩,Z2411⟩,⟨⟨(R u76 Z501 76),(R u59 (R u57 Z3011 57) 59),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1335 u92 92),Z4045,(R Z1335 u92 92),(R Z1335 u92 92)⟩,(R u101 Z1898 101),Z2630⟩,⟨⟨Z927,(R Z3208 u128 128),Z927,Z927⟩,⟨(R u85 Z1482 85),Z4082,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u121 Z2102 121),Z2688⟩,⟨⟨(R u85 Z1062 85),Z3780,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u96 Z1580 96),Z4119,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u108 (R u76 Z2265 76) 108),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R u121 Z2973 121),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u96 Z1219 96),Z4018,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1750,Z4147,Z1750,Z1750⟩,Z2425⟩,⟨⟨(R u76 Z547 76),(R u59 (R u57 Z3015 57) 59),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1341,Z4052,Z1341,Z1341⟩,(R u101 Z1934 101),(R Z2644 u123 123)⟩,⟨⟨Z970,(R (R Z3260 u123 123) u128 128),Z970,Z970⟩,⟨(R u96 Z1527 96),Z4090,(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u85 Z1103 85),Z3897,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u96 Z1586 96),Z4124,(R u96 Z1586 96),(R u96 Z1586 96)⟩,Z2329,Z2850⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2570404 ok2570404)
