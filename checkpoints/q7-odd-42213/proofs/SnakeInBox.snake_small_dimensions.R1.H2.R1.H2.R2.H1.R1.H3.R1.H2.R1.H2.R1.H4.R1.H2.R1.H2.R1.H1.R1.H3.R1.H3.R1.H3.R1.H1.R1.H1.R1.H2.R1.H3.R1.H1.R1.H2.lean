import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2512867 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12214362166) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298439) (lf 62128917192777) (lf 210015244632126)) (node (node (lf 918828891648401540) (lf 123159664394326) (lf 918828891648401540) (lf 918828891648401540)) (lf 6863008549520194945170) (lf 68725987057741) (lf 3522871)) (node (lf 47830433718279) (lf 35738356211759) (lf 1612349146718330950) (lf 3539327)) (node (lf 8191210140627843104910) (lf 118211393151111) (lf 69826438291535) (lf 126454441230366))) (node (node (node (lf 11074084997) (lf 116561118134336) (lf 11074084997) (lf 11074084997)) (lf 1532079) (lf 132506252353737) (lf 3252619)) (node (node (lf 7674638256168252850312) (lf 15301697636) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282388631) (lf 52232909938719) (lf 3244363)) (node (lf 118209782210711) (lf 1441187619047604256) (lf 62129454243913) (lf 9664708624)) (node (lf 53330676293649) (lf 1044949476249747652) (lf 13577312605488242360368) (lf 14227767331))) (node (node (node (lf 11208302727) (lf 15033172035) (lf 11208302727) (lf 11208302727)) (lf 8707709976289488437388) (lf 117112082825364) (lf 3277079)) (node (node (lf 46730922074131) (lf 138554572243056) (lf 46730922074131) (lf 46730922074131)) (lf 4228358203) (lf 1008928926440472734) (lf 3375457)) (node (lf 102815008792731) (lf 42336097181701) (lf 16175145161) (lf 126454038577176)) (node (lf 7084274890716363292816) (lf 6241787981) (lf 1859763) (lf 12080971828))) (node (node (node (lf 110510650499207) (lf 125357748158536) (lf 110510650499207) (lf 110510650499207)) (lf 62126769446959) (lf 9076798001593970114710) (lf 3162411)) (node (lf 117108257235077) (lf 35738221912093) (lf 140752589553824) (lf 3441009)) (node (lf 103914654638235) (lf 1630279) (lf 139104396091621) (lf 125354795368476)) (node (lf 6641602578041397330052) (lf 14027448519) (lf 2105577) (lf 100067638165556)))) (node (node (node (node (lf 1597573) (lf 117659958689846) (lf 1597573) (lf 1597573)) (lf 11342766217) (lf 123709085573321) (lf 17249050849)) (node (node (lf 96217938927759) (lf 15772336214) (lf 96217938927759) (lf 96217938927759)) (lf 12148170901) (lf 105181121531399715726983196) (lf 3440961)) (node (lf 47832446984199) (lf 69823350956063) (lf 1612349146650951718) (lf 11275468816)) (node (lf 35736342749213) (lf 8486430125394151096454) (lf 132507192058031) (lf 1376291))) (node (node (node (lf 11074183301) (lf 126456722931776) (lf 11074183301) (lf 11074183301)) (lf 1053944579064430754) (lf 8855378520966094717072) (lf 3350935)) (node (node (lf 10134659219) (lf 15301853284) (lf 10134659219) (lf 10134659219)) (lf 1499317) (lf 69825364353055) (lf 3391829)) (node (lf 1253401) (lf 17248559265) (lf 128108608659657) (lf 10939990040)) (node (lf 123705863954589) (lf 1044949476249731208) (lf 132507057856689) (lf 15033172003))) (node (node (node (lf 13355901063) (lf 15435874371) (lf 13355901063) (lf 13355901063)) (lf 3288719375) (lf 188022797295686) (lf 3473689)) (node (lf 29138736029701) (lf 12685107355) (lf 1585320401457348640) (lf 3490145)) (node (lf 981871590655615122) (lf 125907840344261) (lf 8855486620552901755048) (lf 138548666662936)) (node (lf 1351843) (lf 14027432133) (lf 1024085) (lf 1597608))) (node (node (node (lf 92918464454789) (lf 131954818023496) (lf 92918464454789) (lf 92918464454789)) (lf 97318524493969) (lf 14967070931) (lf 3309867)) (node (lf 117110136348821) (lf 95509714816837451367415836) (lf 130307766132933) (lf 3252619)) (node (lf 846764701413228692) (lf 56629748359175) (lf 139104396091565) (lf 10470015004)) (node (lf 8412526040113556504708) (lf 14966972615) (lf 16846119099) (lf 109963242962996)))) (node (node (node (node (lf 1335443) (lf 12214689846) (lf 1335443) (lf 1335443)) (lf 15637815465) (lf 123709085573265) (lf 17248952545)) (node (node (lf 927837190414786694) (lf 125359358771296) (lf 927837190414786694) (lf 927837190414786694)) (lf 846776247694688404) (lf 53332690034775) (lf 3547567)) (node (lf 118208171548823) (lf 106115691307167) (lf 9076870068535266394278) (lf 9664225296)) (node (lf 35736342749201) (lf 57729259970569) (lf 1080995317913600174) (lf 12214255651))) (node (node (node (lf 1105927) (lf 138551351017536) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 14698602707) (lf 3547567)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 1581237) (lf 123710025162959) (lf 3490135)) (node (lf 1261021641035644936) (lf 581699) (lf 15638257865) (lf 105563317338136)) (node (lf 123705863954577) (lf 1679555) (lf 9445818463007429755056) (lf 15436374118))) (node (node (node (lf 13745036271623) (lf 16107724912) (lf 13745036271623) (lf 13745036271623)) (lf 12819226791) (lf 1540282755446259734) (lf 3375389)) (node (lf 83418980732527781374738436) (lf 9224227824150620029082) (lf 141302345490641) (lf 3424615)) (node (lf 1286173) (lf 125907571875973) (lf 1958123) (lf 98966515908636)) (node (lf 1351717) (lf 13758931085) (lf 696373) (lf 15033761888))) (node (node (node (lf 110512261177481) (lf 123159530176596) (lf 110512261177481) (lf 110512261177481)) (lf 97318390276241) (lf 16846119067) (lf 3391797)) (node (lf 7822230220957885309060) (lf 139101174472861) (lf 1062977070778040484) (lf 3391869)) (node (lf 1302559) (lf 98531217821735768159698950) (lf 139104127393965) (lf 100066161770526)) (node (lf 56628540137479) (lf 14966972559) (lf 141304224768237) (lf 125356405981236)))) (node (node (node (node (lf 1409359877) (lf 12214845494) (lf 1409359877) (lf 1409359877)) (lf 1433773) (lf 114912724066449) (lf 3162371)) (node (node (lf 6493974569610265067656) (lf 131956428636256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 170428463505430) (lf 53332690001951) (lf 3424585)) (node (lf 118208171532435) (lf 1581121) (lf 9076870067985174806694) (lf 123154966773776)) (node (lf 53330676293661) (lf 12101532530700077006856) (lf 62129856716849) (lf 1597475))) (node (node (node (lf 2617434119) (lf 14227767363) (lf 2617434119) (lf 2617434119)) (lf 11611185293) (lf 1531274456545656852) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 16912449643) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1581225) (lf 122609976598687) (lf 3293533)) (node (lf 720660063086346376) (lf 1859779) (lf 132506789388457) (lf 116558433779736)) (node (lf 123708011454621) (lf 1925327) (lf 2056419) (lf 16912449571))) (node (node (node (lf 40133852274697) (lf 1597566) (lf 40133852274697) (lf 40133852274697)) (lf 16040452239) (lf 999917328870719638) (lf 3522847)) (node (lf 117108525670547) (lf 68723839311931) (lf 123709957996704) (lf 3309933)) (node (lf 85837127537679366701088780) (lf 7822338331541218279556) (lf 68727060930637) (lf 109961632350236)) (node (lf 125906229469349) (lf 5436465223) (lf 16577781975) (lf 1925288))) (node (node (node (lf 86321394720901) (lf 15772319828) (lf 86321394720901) (lf 86321394720901)) (lf 8855301943827497320616) (lf 53332555816989) (lf 3359031)) (node (lf 47830433718291) (lf 7084401006900703232156) (lf 1892455) (lf 3408255)) (node (lf 122606218076311) (lf 127008023060679) (lf 69826572574823) (lf 116558836432926)) (node (lf 127005875314855) (lf 53331750412361) (lf 140754468946108) (lf 131953475846196))))) (node (node (node (node (node (lf 1106053) (lf 13087719478) (lf 1106053) (lf 1106053)) (lf 6715398561535624495238) (lf 53331750363153) (lf 210015244501054)) (node (node (lf 918828892453707908) (lf 125358687682646) (lf 918828892453707908) (lf 918828892453707908)) (lf 1482805) (lf 53332555702301) (lf 3277117)) (node (lf 47832447000599) (lf 35738356211743) (lf 1612349146718330918) (lf 83572547584016)) (node (lf 8191210140627843072142) (lf 127007486173319) (lf 69826438291503) (lf 131951999451166))) (node (node (node (lf 13221568645) (lf 117660629778496) (lf 13221568645) (lf 13221568645)) (lf 1925295) (lf 123709085524113) (lf 3260675)) (node (node (lf 7674638256168252833928) (lf 15772450916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819292327) (lf 69825364451359) (lf 3260747)) (node (lf 118209782145159) (lf 1441187618913386528) (lf 62129454227529) (lf 85772107743256)) (node (lf 88521357631641) (lf 936859236700815496) (lf 141303419363565) (lf 14228414548))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 117112082825364) (lf 3375385)) (node (node (lf 15944596496389) (lf 16107159664) (lf 15944596496389) (lf 15944596496389)) (lf 4094124059) (lf 1004422578034032798) (lf 3408225)) (node (lf 120407194837147) (lf 55531042054213) (lf 16175145129) (lf 10201423896)) (node (lf 1335331) (lf 5436448781) (lf 1728691) (lf 12215189558))) (node (node (node (lf 110511187370119) (lf 126457259802696) (lf 110511187370119) (lf 110511187370119)) (lf 62126769446957) (lf 1794139) (lf 3195179)) (node (lf 117110136316053) (lf 68723839311917) (lf 15504023779) (lf 3457393)) (node (lf 86322065875085) (lf 56630151028807) (lf 132507057823949) (lf 126454307012636)) (node (lf 8412526040113757855906) (lf 14966989007) (lf 17181884648) (lf 105565196386356)))) (node (node (node (node (lf 1204359) (lf 123157516910646) (lf 1204359) (lf 1204359)) (lf 11342749833) (lf 132505178595529) (lf 17249050817)) (node (node (lf 113810124972175) (lf 131955757547606) (lf 113810124972175) (lf 113810124972175)) (lf 12685058213) (lf 105181121517887267174711324) (lf 3473729)) (node (lf 84023517546408279781031942) (lf 69823216705591) (lf 128108608413863) (lf 98965710602256)) (node (lf 18144022437905) (lf 8486466154191170060422) (lf 132507191861423) (lf 1376419))) (node (node (node (lf 13221666949) (lf 12885778496) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 14430150867) (lf 3416479)) (node (node (lf 10403094675) (lf 15435915366) (lf 10403094675) (lf 10403094675)) (lf 1581239) (lf 105784551419033653416149022) (lf 3359063)) (node (lf 18143619768341) (lf 9445602264933595480224) (lf 128108608659625) (lf 11275534360)) (node (lf 88521357598865) (lf 745549) (lf 141303419347153) (lf 15033720928))) (node (node (node (lf 13356032135) (lf 15436636262) (lf 13356032135) (lf 13356032135)) (lf 7449485359) (lf 188022797295638) (lf 3490073)) (node (lf 46730922074117) (lf 12819325083) (lf 12986944728738600452128) (lf 3514795)) (node (lf 981886983952629915) (lf 112713432342661) (lf 893035) (lf 10201579544)) (node (lf 1368227) (lf 15906513101) (lf 1024053) (lf 13423149128))) (node (node (node (lf 110510650499205) (lf 138551887888456) (lf 110510650499205) (lf 110510650499205)) (lf 132503030849705) (lf 16846151899) (lf 3326251)) (node (lf 117110136283269) (lf 139100906021045) (lf 128108474179749) (lf 3449251)) (node (lf 846764701413228684) (lf 56630687948871) (lf 139104127590605) (lf 10940039198)) (node (lf 1368103) (lf 16040714439) (lf 1135045110511911098) (lf 116560312827956)))) (node (node (node (node (lf 1597587) (lf 15772074038) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 132505178595473) (lf 17248952513)) (node (node (lf 927837191354310790) (lf 126458870415456) (lf 927837191354310790) (lf 927837191354310790)) (lf 1499191) (lf 69825498701915) (lf 3227975)) (node (lf 118207768879239) (lf 105015642808479) (lf 8781695141208057757862) (lf 109960827043856)) (node (lf 53330676293663) (lf 12101532530700077023300) (lf 1076488969238724782) (lf 12215148598))) (node (node (node (lf 1543577607) (lf 12885934144) (lf 1543577607) (lf 1543577607)) (lf 12685025453) (lf 14430134419) (lf 3383707)) (node (node (lf 14161207443) (lf 15436071014) (lf 14161207443) (lf 14161207443)) (lf 12148088985) (lf 123710025162911) (lf 3539287)) (node (lf 1261025489527685128) (lf 1614019) (lf 15638257833) (lf 10201096216)) (node (lf 123708011454623) (lf 1794253) (lf 2056439) (lf 1335403))) (node (node (node (lf 40133852209159) (lf 16912449603) (lf 40133852209159) (lf 40133852209159)) (lf 11745419407) (lf 122609976631495) (lf 3391773)) (node (lf 83418980840616371454885892) (lf 1548349) (lf 123710025113761) (lf 3457383)) (node (lf 51131384569883) (lf 125908377247941) (lf 1925347) (lf 100066027552796)) (node (lf 10773348923200854310916) (lf 15906480269) (lf 2023655) (lf 15302197348))) (node (node (node (lf 7379454317793297612932) (lf 125358553464916) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 132503030833321) (lf 1126021967331868826) (lf 3424565)) (node (lf 1237015) (lf 139100905971885) (lf 1044961022799544484) (lf 3416479)) (node (lf 86441664369572614550798358) (lf 118211393167559) (lf 8855504637150434525356) (lf 105563719991326)) (node (lf 10847144907794593103878) (lf 16040714383) (lf 141304224768189) (lf 126455917625396)))) (node (node (node (node (lf 2483101701) (lf 12885450816) (lf 2483101701) (lf 2483101701)) (lf 1417379) (lf 132506252353741) (lf 3187075)) (node (node (lf 7674566190327676371080) (lf 138553498501216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 170427993604118) (lf 69825498701903) (lf 3457353)) (node (lf 118209782145171) (lf 1441187619047702576) (lf 1908841) (lf 126453501706256)) (node (lf 35736342700049) (lf 114912455614661) (lf 62129454063665) (lf 1335363))) (node (node (node (lf 4765048839) (lf 14228676692) (lf 4765048839) (lf 4765048839)) (lf 15906218149) (lf 117112149942421) (lf 3178773)) (node (node (lf 1220629) (lf 16913358972) (lf 1220629) (lf 1220629)) (lf 1581209) (lf 1008928926708973774) (lf 3342685)) (node (lf 1269787) (lf 1613893) (lf 15638241481) (lf 117657945423896)) (node (lf 123705863905425) (lf 1794243) (lf 2056403) (lf 16912769148))) (node (node (node (lf 9740205138888510980100) (lf 116561655005256) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8781505959783715618958) (lf 1108007568553951382) (lf 3178789)) (node (lf 117110136283283) (lf 35738221977645) (lf 140752589668512) (lf 3342701)) (node (lf 85837127663781805736280084) (lf 8412634141899923931268) (lf 68727060930605) (lf 116558702215196)) (node (lf 125905424130181) (lf 7449747535) (lf 16577781943) (lf 16107503728))) (node (node (node (lf 112709673787525) (lf 131955623329876) (lf 112709673787525) (lf 112709673787525)) (lf 12148170899) (lf 53332555767885) (lf 3424567)) (node (lf 30238650343447) (lf 1564735) (lf 61029942616103) (lf 3441023)) (node (lf 7010483411371519295630) (lf 118210990497927) (lf 62129856897103) (lf 117658348077086)) (node (lf 127004935774343) (lf 62128917192783) (lf 139105000063164) (lf 138550545711156))))) (node (node (node (node (node (lf 1204357) (lf 109963377180726) (lf 1204357) (lf 1204357)) (lf 11342766245) (lf 62127843385361) (lf 1720444884026638398)) (node (node (lf 87420906365063) (lf 126458199326806) (lf 87420906365063) (lf 87420906365063)) (lf 1387141674136010772) (lf 68725987057693) (lf 3375425)) (node (lf 47832446984211) (lf 69823350956087) (lf 1612345848116068390) (lf 85771570872336)) (node (lf 1318945) (lf 127008023044231) (lf 69826438094895) (lf 138549069316126))) (node (node (node (lf 11074117765) (lf 123158187999296) (lf 11074117765) (lf 11074117765)) (lf 1532067) (lf 132506252353681) (lf 3293443)) (node (node (lf 1543675923) (lf 131956697071716) (lf 1543675923) (lf 1543675923)) (lf 12282290327) (lf 69825364418639) (lf 3293515)) (node (lf 6715326495144419672198) (lf 17248559295) (lf 132506789404901) (lf 86871619387416)) (node (lf 88521357631633) (lf 1044945627757707400) (lf 141303419363537) (lf 14362001443))) (node (node (node (lf 13355835527) (lf 15301640259) (lf 13355835527) (lf 13355835527)) (lf 3288719399) (lf 14295793812) (lf 3408153)) (node (node (lf 29139004497941) (lf 16912466044) (lf 29139004497941) (lf 29139004497941)) (lf 4228341787) (lf 1843297) (lf 3440993)) (node (lf 120407060603027) (lf 46734143692805) (lf 132506789159081) (lf 15771828248)) (node (lf 303139) (lf 6241755205) (lf 1126035161941164210) (lf 12886278208))) (node (node (node (lf 110512261111943) (lf 13422649416) (lf 110512261111943) (lf 110512261111943)) (lf 62126769446929) (lf 6376104027) (lf 3244331)) (node (lf 99516339626117) (lf 68723839311901) (lf 8634112179769926238370) (lf 3482023)) (node (lf 88521223348365) (lf 56630687899719) (lf 132507057823917) (lf 131951865233436)) (node (lf 8412490009117514285188) (lf 16040730831) (lf 16980599003) (lf 12080144436)))) (node (node (node (node (lf 1335431) (lf 125356540198966) (lf 1335431) (lf 1335431)) (lf 15637749925) (lf 114912858284177) (lf 141304224686305)) (node (node (lf 96217938911367) (lf 138552827412566) (lf 96217938911367) (lf 96217938911367)) (lf 12685058197) (lf 105181121531399715324264476) (lf 3506497)) (node (lf 87421443301523) (lf 69823216672799) (lf 127008828350631) (lf 100065222246416)) (node (lf 35736342749209) (lf 8486466157489704943750) (lf 131407143362735) (lf 12080021539))) (node (node (node (lf 13221798021) (lf 15772155968) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 14698586323) (lf 3449251)) (node (node (lf 12013707411) (lf 15772467302) (lf 12013707411) (lf 12013707411)) (lf 1499305) (lf 123710025195735) (lf 3424599)) (node (lf 18143619751945) (lf 1597507) (lf 16175145191) (lf 98966247473176)) (node (lf 123705863954585) (lf 12175328519692063703106) (lf 9445818464107210014896) (lf 15301640227))) (node (node (node (lf 7305658333200028598407) (lf 1925187) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702695) (lf 188022327394326) (lf 3522841)) (node (lf 46732801155093) (lf 12550824091) (lf 1585320401457250336) (lf 3539297)) (node (lf 981886983818403986) (lf 125908377215173) (lf 909419) (lf 10469269532)) (node (lf 1466531) (lf 14027432077) (lf 827477) (lf 14228455508))) (node (node (node (lf 110511187370117) (lf 13422805064) (lf 110511187370117) (lf 110511187370117)) (lf 106114751783057) (lf 14967070875) (lf 3178801)) (node (lf 6641530511650192507012) (lf 139100906021021) (lf 130307497435301) (lf 3187075)) (node (lf 846763051944411276) (lf 56630687883271) (lf 139104127590573) (lf 11275583518)) (node (lf 30239724199943) (lf 13893165199) (lf 2072701) (lf 117659824472116)))) (node (node (node (node (lf 873787397950718084) (lf 131953610063926) (lf 873787397950718084) (lf 873787397950718084)) (lf 385069) (lf 123709085556937) (lf 17248821441)) (node (node (lf 114910844559503) (lf 15033262176) (lf 114910844559503) (lf 114910844559503)) (lf 1396149973036613654) (lf 53332690001999) (lf 3293511)) (node (lf 118209782161559) (lf 864796144299327662) (lf 9076843046387410583718) (lf 116557896908816)) (node (lf 35736342732825) (lf 12101424440460528091144) (lf 1974385) (lf 12885426211))) (node (node (node (lf 2617319431) (lf 13422362691) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 14698569875) (lf 3178761)) (node (node (lf 12013756563) (lf 16107044971) (lf 12013756563) (lf 12013756563)) (lf 1482921) (lf 123710025097375) (lf 3178845)) (node (lf 1261025489527668744) (lf 1630403) (lf 16175145189) (lf 13087473688)) (node (lf 123705863938201) (lf 1695939) (lf 2023651) (lf 1925283))) (node (node (node (lf 13745036271621) (lf 16913031292) (lf 13745036271621) (lf 13745036271621)) (lf 16040452263) (lf 118211661586583) (lf 3440925)) (node (lf 86321931657363) (lf 35738222026805) (lf 141302345490593) (lf 3506535)) (node (lf 51131384602653) (lf 125907840311429) (lf 2056427) (lf 105563585773596)) (node (lf 99517413531813) (lf 1062963875027648652) (lf 2023639) (lf 15436415078))) (node (node (node (lf 1155085) (lf 126458065109076) (lf 1155085) (lf 1155085)) (lf 132503030800529) (lf 53332555817045) (lf 3506485)) (node (lf 17044108140563) (lf 139100905971869) (lf 1062975421309026468) (lf 3359103)) (node (lf 86441664369572614550798350) (lf 127007486189767) (lf 9298240007368015970476) (lf 10603749406)) (node (lf 96218610196615) (lf 8781650092566125265038) (lf 140754468946156) (lf 12080472116)))) (node (node (node (node (lf 4630683653) (lf 13087801408) (lf 4630683653) (lf 4630683653)) (lf 1532077) (lf 123709085556881) (lf 3219847)) (node (node (lf 7674638247921714299016) (lf 15033417824) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396149973036613654) (lf 69825498701855) (lf 3490121)) (node (lf 100615985488007) (lf 1441187619047702560) (lf 62129454243941) (lf 131951059927056)) (node (lf 53328528744465) (lf 110514274869385) (lf 13577312605488510992464) (lf 1597603))) (node (node (node (lf 9597689991) (lf 14362001475) (lf 9597689991) (lf 9597689991)) (lf 15906349229) (lf 14295908548) (lf 3227925)) (node (node (lf 15944596496403) (lf 1032299) (lf 15944596496403) (lf 15944596496403)) (lf 1384601) (lf 1008928926708973726) (lf 3211615)) (node (lf 10404369013426366930962) (lf 46734412161093) (lf 15638241449) (lf 123155503644696)) (node (lf 123708011454617) (lf 1053962173398220994) (lf 2056371) (lf 1032227))) (node (node (node (lf 84122371432583) (lf 117661166649416) (lf 84122371432583) (lf 84122371432583)) (lf 1450033) (lf 1108003719927611542) (lf 3227943)) (node (lf 86321931657349) (lf 35738221977629) (lf 1153045214564843680) (lf 3285391)) (node (lf 85837127663781805736230924) (lf 8412670170696942895236) (lf 62129722466349) (lf 117658213859356)) (node (lf 125906229502117) (lf 6375989319) (lf 16577650871) (lf 16912810108))) (node (node (node (lf 95118293082253) (lf 138552693194836) (lf 95118293082253) (lf 95118293082253)) (lf 12282388627) (lf 68725987057749) (lf 3473719)) (node (lf 47830836387863) (lf 35738356244535) (lf 57731273252903) (lf 3473791)) (node (lf 8191075032088930599054) (lf 127007083520135) (lf 69826572574799) (lf 123155906297886)) (node (lf 127005875364007) (lf 53331750395977) (lf 140754468831420) (lf 12080627764))))) (node (node (node (node (node (lf 1335429) (lf 116560447045686) (lf 1335429) (lf 1335429)) (lf 11879653543) (lf 62128917192721) (lf 17249050865)) (node (node (lf 113809185431687) (lf 14362173526) (lf 113809185431687) (lf 113809185431687)) (lf 12148170917) (lf 68725718556701) (lf 3408193)) (node (lf 47832447049751) (lf 69823350956079) (lf 13208364209916567142438) (lf 86871082516496)) (node (lf 18144022470681) (lf 7896134315035445444742) (lf 132507192058063) (lf 10604232734))) (node (node (node (lf 13221601413) (lf 125357211287616) (lf 13221601413) (lf 13221601413)) (lf 1925307) (lf 8855446076609906966728) (lf 3326211)) (node (node (lf 1812127763) (lf 138553766936676) (lf 1812127763) (lf 1812127763)) (lf 9076653868811560468630) (lf 69825364418591) (lf 3342667)) (node (lf 7896026202252887867526) (lf 12953559201) (lf 15638257893) (lf 10200834072)) (node (lf 106113677910173) (lf 1044949476249747592) (lf 132507057856721) (lf 14362632278))) (node (node (node (lf 11208417415) (lf 15302418532) (lf 11208417415) (lf 11208417415)) (lf 4228259887) (lf 1761367) (lf 3424537)) (node (lf 46731190542357) (lf 12819341499) (lf 1585320401457348688) (lf 3473761)) (node (lf 837756402579759250) (lf 117111747322053) (lf 15638012073) (lf 131951596797976)) (node (lf 319523) (lf 7315628109) (lf 1024101) (lf 1376323))) (node (node (node (lf 84122371432581) (lf 15772221512) (lf 84122371432581) (lf 84122371432581)) (lf 11216124826914795126800) (lf 6241869851) (lf 3260715)) (node (lf 117108525670533) (lf 68723570810909) (lf 1876069) (lf 3539313)) (node (lf 103914654638229) (lf 47833655336967) (lf 139104396091597) (lf 138548935098396)) (node (lf 8412526037914533249156) (lf 14027448463) (lf 16980598971) (lf 13087703092)))) (node (node (node (node (lf 1597575) (lf 126456051843126) (lf 1597575) (lf 1597575)) (lf 11879653513) (lf 132506252353743) (lf 141304224555201)) (node (node (lf 113810124955783) (lf 14362329174) (lf 113810124955783) (lf 113810124955783)) (lf 12148056213) (lf 1826911) (lf 3522881)) (node (lf 87421443301511) (lf 69823216607263) (lf 9076870068535266394310) (lf 105562780467216)) (node (lf 53328528793625) (lf 1646665) (lf 1080995317913796814) (lf 12080930868))) (node (node (node (lf 7231862348606289805445) (lf 131954281152576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 14295916691) (lf 3514795)) (node (node (lf 14161191059) (lf 131956831289446) (lf 14161191059) (lf 14161191059)) (lf 1499289) (lf 123710025195679) (lf 3473751)) (node (lf 1261025489527685140) (lf 565315) (lf 132506789404873) (lf 100065759117336)) (node (lf 106113677910161) (lf 1695949) (lf 9445818464106941382832) (lf 15302156388))) (node (node (node (lf 1122313) (lf 16107044931) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 1540282755446259734) (lf 3244315)) (node (lf 46732801187861) (lf 16845856923) (lf 1585320401323032608) (lf 3359079)) (node (lf 981886983952621714) (lf 117111478853765) (lf 1941739) (lf 11275567132)) (node (lf 1859747) (lf 15906480325) (lf 827445) (lf 14362673238))) (node (node (node (lf 110512261111941) (lf 117661971955796) (lf 110512261111941) (lf 110512261111941)) (lf 132503030849681) (lf 14698569883) (lf 3375413)) (node (lf 7822230220957885309074) (lf 139101174472885) (lf 1062977070778040516) (lf 3219847)) (node (lf 846764701413179532) (lf 98530627489893313900199942) (lf 130307497500845) (lf 98966650126366)) (node (lf 56628540203047) (lf 16040845519) (lf 1711436585126035516) (lf 123157382692916)))) (node (node (node (node (lf 1089541) (lf 138550679928886) (lf 1089541) (lf 1089541)) (lf 10994736881380318609442) (lf 132505178579145) (lf 1157563658807279808)) (node (node (lf 97317584773257) (lf 15772418144) (lf 97317584773257) (lf 97317584773257)) (lf 170428463505446) (lf 69825498701911) (lf 3375433)) (node (lf 100615985488019) (lf 864796144299262110) (lf 9076870068535266164902) (lf 117657408552976)) (node (lf 53328528777241) (lf 12101532530700077023240) (lf 62129856913457) (lf 12886237248))) (node (node (node (lf 4764803079) (lf 13423370312) (lf 4764803079) (lf 4764803079)) (lf 12684992677) (lf 1744981) (lf 3227913)) (node (node (lf 14161240211) (lf 16108052592) (lf 14161240211) (lf 14161240211)) (lf 1482905) (lf 122610245099679) (lf 3277149)) (node (lf 10805780629) (lf 1728707) (lf 132506789388489) (lf 109961363914776)) (node (lf 123705863938193) (lf 1794255) (lf 2023635) (lf 16107462768))) (node (node (node (lf 40133852209157) (lf 1032259) (lf 40133852209157) (lf 40133852209157)) (lf 16040583343) (lf 1108007568553951430) (lf 3522845)) (node (lf 117108257235091) (lf 35738222026781) (lf 140752589668560) (lf 3539303)) (node (lf 85835946946058649289785356) (lf 125908377182341) (lf 1941613) (lf 10469531676)) (node (lf 125905692598437) (lf 1695823) (lf 2023607) (lf 1376363))) (node (node (node (lf 9887797121270329483268) (lf 14227955796) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7084346957107568115856) (lf 68725987057755) (lf 3522869)) (node (lf 30238247673875) (lf 139100905906333) (lf 1062977070777794724) (lf 3383707)) (node (lf 88521357615255) (lf 113812943986823) (lf 1957999) (lf 109961766567966)) (node (lf 127005338443943) (lf 1712209) (lf 1153060609606910140) (lf 15772057652)))) (node (node (node (node (lf 10000343173) (lf 109964048269376) (lf 10000343173) (lf 10000343173)) (lf 1433763) (lf 132505178579089) (lf 3227907)) (node (node (lf 7674638256168252850316) (lf 126459138850916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12282388647) (lf 69825364451415) (lf 3539273)) (node (lf 118208171532423) (lf 11806208975238779502624) (lf 57731273498697) (lf 138548129792016)) (node (lf 53330676293657) (lf 128106595131529) (lf 13577312605488510795824) (lf 13423108168))) (node (node (node (lf 10134560903) (lf 14362894422) (lf 10134560903) (lf 10134560903)) (lf 15906218125) (lf 14295908500) (lf 3211543)) (node (node (lf 29138736029715) (lf 1925246) (lf 29138736029715) (lf 29138736029715)) (lf 864791196094234776) (lf 1008928926708908190) (lf 3318163)) (node (lf 87421711769747) (lf 55530505183301) (lf 128108474212521) (lf 125354526933016)) (node (lf 123708011454609) (lf 1679437) (lf 1859795) (lf 1335422))) (node (node (node (lf 92918464454791) (lf 123158724870216) (lf 92918464454791) (lf 92918464454791)) (lf 35737416622097) (lf 1108007568553853078) (lf 3309863)) (node (lf 117108525703317) (lf 68723839311925) (lf 1153045214564843680) (lf 3375473)) (node (lf 88521223397525) (lf 8412670172895966150788) (lf 110016824868412175078228012) (lf 123155772080156)) (node (lf 125906229436549) (lf 7449862223) (lf 2105591) (lf 1376382))) (node (node (node (lf 112710479126669) (lf 14228111444) (lf 112710479126669) (lf 112710479126669)) (lf 12550824083) (lf 53332555767837) (lf 3506487)) (node (lf 30238247673863) (lf 69823350956091) (lf 61029808136231) (lf 3506559)) (node (lf 8191210140627843104918) (lf 127008023109831) (lf 69826572574767) (lf 125354929586206)) (node (lf 127005338427527) (lf 62128917192781) (lf 210015244632158) (lf 105565330604086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x624463c3030639 0x232e1b284489193 0x233632386eb0d89 0x113a467c30d0c05) (w 0x4cc32186330d56 0x234e24c844e91a3 0x19e246ac6f70d55 0x236632188d78dee)) (q (w 0x237609788db8532 0x127446748df819a 0x1bc637986f091c3 0x186430d865b03a5) (w 0x40c09741d38002 0x238e2bc86008cb7 0xef404180870139 0x1584015835a91cb))) (q (q (w 0x17942fa843d087e 0x2ac0a348e7885a 0x2354321415f82be 0x180a475c44b11d3) (w 0x23b6356862d0df6 0x23be25a84af0779 0x10fc01580d90029 0x16ec21f48f1887a)) (q (w 0xa6247ac5f511e7 0x17641c448f7820e 0x1bd247cc45908b6 0x23b422548fb8dee) (w 0x23fe08384a711fb 0x116622c85b708bd 0x110222fc4b106e6 0x234a480c0eb069e)))) (q (q (q (w 0xaf43e248d381fa 0x1fec2b087f09207 0x158443949058ff2 0x2092483c87b10fa) (w 0x20c2484c60b0c12 0x242e484889b0c2a 0x194a486c5b30be9 0xaec481490f8de6)) (q (w 0x231430588329207 0x244e37b86c09223 0x245e26689158dea 0x1332339c6eb0ce5) (w 0x1b2426649198d82 0x1aba48dc68d0c5e 0x1aa248ec6d30dca 0x10e4361891f8de6))) (q (q (w 0x1f1429e88269243 0x24962b084ee9247 0x1aaa493c53f09dd 0x1b0c26749139226) (w 0x1122494c6530c56 0x24b6319892b8d56 0x1b22497c3790a29 0x24ce34689318d96)) (q (w 0x24d637f89310995 0x1cc249bc37908b9 0x24e6481872b0572 0x1bfa49dc4b308b5) (w 0x245c301493d8c5e 0x25061a3843c927f 0x250e15b82bd0f81 0x7540ec88a30451))))) (q (q (q (q (w 0xdec22c41d58392 0x251e1828602928b 0x1a124a4c6f70d09 0xc8414b894b91ae) (w 0x253e15e874e929b 0x13824a8c3470889 0x24a40ac49538842 0x24a62ea888e82b3)) (q (w 0x25563e680e30f81 0x17f24abc6f70dbd 0x1afc35249598ac2 0x256e10b83ad0cd2) (w 0x19aa4aec0db0029 0x10fa335c2170c52 0xbd42fc495f8856 0x258e2f3822892c3))) (q (q (w 0x25961d283c9074d 0x1f2a379c6f30ce1 0xdec22e4967857a 0x25264a486f492d3) (w 0x13542fc496b8642 0x1b3e37b86ce89ab 0x11ca4b6c2bd0fbd 0x19a410b496f8bca)) (q (w 0x1bd64ab86f48cd3 0x51621a814508e5 0x112a4abc94911c5 0x1b044b8c6330d56) (w 0xa024bac4cd12e7 0xae415882030442 0x252c18e49778396 0x13cc2e7886092f3)))) (q (q (q (w 0xac07580290fd2 0x23e421f80a9002a 0x25724bdc42b0396 0x904114495d81d6) (w 0x1f2c0fb8207040a 0x171c43585e70be6 0xd4c1e783d110c2 0x2b42e2846b077a)) (q (w 0x10fc21e802b002a 0x216c21585e312f6 0x174c19a8867070e 0x1434285804b0396) (w 0x223430588228be7 0x11124bdc2e705ba 0x8ec0f0897d8052 0xd3427784f3040a))) (q (q (w 0x72c3f685cf1106 0x10b44a883bc92ff 0x260e4ae8981887e 0x25fe44481cb12fe) (w 0x541a380e70889 0x23c4216842f077a 0x260619a8980930b 0x261e07080d70029)) (q (w 0x10fa4c0c3351302 0x11ac2f54987930e 0xa524c4c2230442 0x10ac4c342959296) (w 0x2536182894c930f 0xa5a4c5c305052d 0x1d224c6c30512f2 0x7e43e6498f8b96)))))) (q (q (q (q (q (w 0xfa423684ba9323 0x260225dc18302f6 0x260602581cb06ea 0x17124c9c34d09e5) (w 0xab439549958bd2 0x26662e5872c932f 0xb744cdc1991319 0x1d2430587310e96)) (q (w 0x266639681eb1332 0x1cba4c1c1cb1305 0x178c4cc899d932e 0x267e2e7873e9333) (w 0x261439189831331 0x72c2e9833506ea 0x26663a2850b0096 0x182c398899b0e95))) (q (q (w 0x265c39785e3131e 0x182c3a4499b83d6 0x266c16e82e70e62 0x2a400a42e78bc6) (w 0x10f421f845b0056 0x2686215846b1337 0xafc4bb80ad087d 0x174c1734977853e)) (q (w 0x25da173c72d0a16 0x8842f549778856 0x1c924d1c1cb0406 0x10ac47849a58326) (w 0x12c0e58335070e 0x18bc3588448934f 0x125c14b89a98cfe 0x1cbc3a589ab860a)))) (q (q (q (w 0x1cec49c872b03f2 0xb9c39189a706fe 0xb9e4cc81eb06c2 0x1bec356c6eb0d59) (w 0xad439549998892 0xc82173c2e7135b 0x1bac34c49af8612 0x19ea4d9c6c51363)) (q (w 0x26d637d867b8dd6 0x24aa4dbc603052e 0x8ec2ba492b892e 0x11224dcc4ef09e6) (w 0x50c23949bb892e 0x26fe2b584ee937b 0x17124e0c56b09e1 0x54114827f0bce))) (q (q (w 0x13bc278835503ae 0xbdc11449c38ad6 0xac1ea49c585da 0xef411480150ae2) (w 0x5ac0a181410156 0x5124e3c9c502de 0x1e41de80150bca 0x6940a2c9c700fe)) (q (w 0x540148240938f 0x5ac2f380ab0452 0xf3404a85fb02de 0x27140a284270796) (w 0x72c12980910126 0x25648a86028123 0x516184849d127d 0x60c0be82cb0629))))) (q (q (q (q (w 0xc5646b86968597 0x1ac2313c6290c4d 0x272633f86298d96 0xa1e143829f057d) (w 0x26da4e5c0b1024d 0x26b439649cd860a 0x273e2f285c4935b 0x179c1de85710451)) (q (w 0x27142fe85f90bca 0x274e2e8873893a3 0xb9c39c85d11359 0x24ce499831c85cf) (w 0xae43e749ad8992 0x275e20084ce93ab 0x1faa4ecc9130991 0x1ac422649db8b96))) (q (q (w 0x277614e867f0c5e 0xa6a4efc2b50f99 0x2786358862f0cfe 0xb7c4c649e3889e) (w 0x40c4f149e5833e 0x279e318869e93c7 0x1a724f4c49713c5 0x278c3ff469d8d96)) (q (w 0x27b62e985e293d7 0x18c432649ef8a16 0x27c607981328c9b 0x1d424f9c4070999) (w 0x187c00049f5818e 0x26ac3e7461f8c42 0x27de01681e08c43 0x27e63f483430fe1)))) (q (q (q (w 0x1f024fdc0f3025d 0x1a024fec7e103f2 0x7dc11449ff8c62 0x18c631886769403) (w 0x1f8c33bc2b90f81 0x281620087da9407 0x85a503c4010725 0x7e440c46658cca)) (q (w 0x1a841d64a098fbe 0x1b8e37286e28d43 0x26cc1c94a0b8d8e 0xd0c29184cf141b) (w 0x28463e98a0f8802 0x284e1a185230725 0x285646286071185 0x1ff250bc2b50fb9))) (q (q (w 0x28663ef82b50ba2 0x1f4a143c205050d 0x8dc0f14a1b8b9a 0x284c3ed41e38516) (w 0x18b434c87cb0fa6 0x28760cf84cd0d8a 0xaa450fc5d10f81 0x1cc04e4a21840a)) (q (w 0x288e01683c907a2 0x1d3a512c69d0725 0x283c04c847f034a 0x7943e98021004a) (w 0x1db43848a2309de 0x10044a6814504ca 0x9343e587db0f86 0x2884101821904a6))))))) (q (q (q (q (q (q (w 0x17142aa85e5077a 0x12c0e585d3066a 0x28641bf850d0a16 0x8143e2819f050e) (w 0xde44f7860b0c0e 0x516173836103d6 0x17ea508ca110f95 0x5401684ef03c6)) (q (w 0xcd40a285bb0866 0x1434285804b0396 0x15ac50d4145840a 0x17c42e28431077a) (w 0x81414381450a9e 0xdfc28685d3066a 0x1fe20a2c9ef0c16 0x17443f841e38ba2))) (q (q (w 0x17443f142878b9a 0x3ec18688de9443 0x289e30385e29447 0x78e2e9850b03c6) (w 0x78a514c5cd1209 0x24416541e3856a 0x20b43aa87730123 0x6140cf8197031e)) (q (w 0x1b9434d4a2b898a 0x242516c6490d37 0x3344fa4091834a 0x2d605a828093eb) (w 0x8a2517c5d10fc1 0x15b423985c5059a 0x270c27883bd0be2 0x28ce51681349463)))) (q (q (q (w 0x3345098a2d025d 0x20143f0880d0802 0x10044f38a12946b 0xa743f487f10d02) (w 0x67c51a830511be 0x13c42a78a308d03 0x284c18a829a93cf 0x207c3ff88270802)) (q (w 0x23e407989e70d02 0x1dba4f3c361066a 0x1a0407780fb0122 0x13141b084f3005e) (w 0x542ca843703d6 0x1fdc19a804b0396 0x283c23f87508123 0x28c3f88093034a))) (q (q (w 0x2441e48355013a 0x72c00a836100f6 0xcd402585951456 0x9944a6407b8fd2) (w 0xef403d870b0123 0x28ac0f585d10fee 0x288419a804b0b2a 0x10cc2188455145e)) (q (w 0x12c0f581cb13ce 0xdfc1bc850d0a16 0x262a03dc1f703f2 0x279e31986818cf2) (w 0x283e0cf84cd0d82 0x1dcc510c18f1445 0x28ae5178a0f0fc6 0x28ac20084070e25))))) (q (q (q (q (w 0xef425b8093013a 0x153c1ac8027084e 0xa1c27884f31382 0x82415a807b091e) (w 0x7ac2628335040e 0xde421b850d0096 0x7dc0fc814506fe 0x16542e9850b0572)) (q (w 0x178c1738a1903c6 0x1c2203dc50b0ba6 0x3cc1328183034a 0x78e18288df129a) (w 0x60c0d280910e11 0x69403c816e8123 0x5413280e50e12 0xbd40488119129a))) (q (q (w 0x12743b681e30f82 0x100419a819f141e 0x1aa421c40918f8a 0x13cc361833b0c56) (w 0x11fc0638a11099e 0x396200819f0e9e 0x1db20f1c6890641 0x8a424e82d10282)) (q (w 0xef44e08571143a 0xd842dd84310bf6 0x1f644e283350b2a 0x17c42788a1c850f) (w 0xa1c47c85c5091e 0x274415182a5053e 0x72c2e9833503fa 0x10042ca837f0096)))) (q (q (q (w 0x142c286837901ca 0x242143c3610fb2 0x94c1288a0f091e 0x39414382030f86) (w 0x12c0f581cb06c2 0x10041bc850d0a16 0x5141738a190f8a 0x164384409180f6)) (q (w 0x24430585e281cb 0x133a048c50b0ba6 0x15b42784145919a 0xde404887ca850f) (w 0x181c3ed409180f6 0x65c3aa42d18bc6 0x174c1684571833e 0x1ee03d80910a16))) (q (q (w 0x24630d86190001 0xb462e88a170ff5 0x1e1230cc1f90fb9 0xae43ee46a99442) (w 0x172403d82d093a3 0x28464f0844c80f7 0xd8440b8a1d8206 0x2234173861903d6)) (q (w 0x23a4226461980f6 0x20c2510c1030cb6 0x24f42ff4a2b93a2 0x65c264493d8d62) (w 0x18662e48618945f 0xa6a518c1f90f89 0x7ac4f54a358206 0x17b4488849705ce)))))) (q (q (q (q (q (w 0x1864305807b1046 0x18643058a3106c2 0x28de0fc87de9463 0x1a2451cc6eb0c8d) (w 0x1ff44d589fc9477 0x27f60f583610fda 0x28f63a989ab0ed1 0x12ec4f8c04f13e1)) (q (w 0x101c38681a50142 0x190c36084cd07ee 0x20543b886ab0c66 0xd8424b89ab1376) (w 0x28fe3ef819f098a 0x1f0c520c3030539 0x3f4358862f0cfe 0x9441268a3f11a6))) (q (q (w 0x28f415a820304a6 0x7ac0e583610552 0x28c42e889fd0096 0xb9c03d86190c0e) (w 0x125c4ec89ba849b 0x11fc0638a211412 0x28c40cf8361049a 0xad43e7424d85ce)) (q (w 0x28c42e889fd049a 0x11fc3a9407b80f6 0x174c03d85e2849b 0x2874447407b8a16) (w 0x94e07e877084a3 0x4d230cc2b50f89 0xefc21346b180ae 0x1ad43bc848b138e)))) (q (q (q (w 0x186c2478493093a 0x1b043308a0f099e 0x1d6c10b87150802 0x99413085f30c66) (w 0x19e416d82dd05aa 0x26344a6837906fe 0xc140fb886f052e 0xcd440382bf1356)) (q (w 0x7ac0e584c506c2 0x21dc3d085ed0096 0x181c43d887f10f2 0xb9c3058821033e) (w 0x264403d87eb13de 0x1ad603d89df00f6 0x69416589f10141 0x18cc3ae87170c86))) (q (q (w 0x19e44bd825d04ca 0xa5c4c6894d03ee 0xfb41f083050f9e 0x2024445877b033e) (w 0xcd441183870fda 0x125c247804b03d6 0x2ec21f497b893a 0x10ac4cd4991825e)) (q (w 0x12c0e585d3066a 0x25ec1ba897e9337 0x142c02583351336 0x123c303860b0a1a) (w 0x10ac47c497b892e 0xa943e7837906fe 0x23e60fc804b066a 0x25ee247849712f6))))) (q (q (q (q (w 0x133436086331255 0xd844e3c4011257 0x1f6c3e287cb033e 0x148c50684cc93b3) (w 0x1f4c2b887db0802 0xef421e833b06a6 0x17142aa85e5134e 0x1f3c1f484530be6)) (q (w 0xd8419a89d911f2 0x181c305807b0a1a 0xb9c4f786b512f6 0x114e2e9829f03f2) (w 0x17142f289410779 0x13341fb83a88be7 0x18cc22286c1003e 0xef400a86ab068e))) (q (q (w 0x17cc216842f1376 0xcd43e287d9033e 0xde41ba87cf06c2 0x174c0fc829f08a6) (w 0x1434285804b0396 0x27bc35a897b0c16 0x1664266401f85ce 0x17ce2e7880c88a7)) (q (w 0xd844f589ab0fc2 0xde41ba899312fe 0x142c02581eb066a 0x23e6305897b0a1a) (w 0x1d944bfc401141d 0x27663a987550eb2 0xb743fc84010fd1 0x283c3198685063a)))) (q (q (q (w 0x55a340c3050d02 0x18fc03b810b014e 0x186c30e83bf0c72 0x12dc3308663077a) (w 0xc1c1318771042e 0xcc02c830905fe 0x4d418e83230036 0x191c3468285025e)) (q (w 0x18b431786530ce2 0x1b0c36286c90c56 0xb740628401099a 0x201440a837f1336) (w 0x1e4440888130fc2 0x15c419a86811012 0x182c303897b13b2 0x173c413407783d6))) (q (q (w 0x12dc1de89c302af 0x19e414d80fb0ee6 0x266c26686c10c66 0x207c200837f0856) (w 0x1ffc3f1882f1046 0xcd42b88077105a 0x12c0f581cb0ba6 0x25ec303850d0a16)) (q (w 0x222a03bc1f70c16 0x2174404882312fe 0xcd403b88f10856 0x182c02581eb0396) (w 0x81447c897b0c0e 0x20144e3881480ef 0x1dc4f5819f1356 0xd8415f820511f2)))))))) (q (q (q (q (q (q (q (w 0x1ad44bd860703d6 0xb9c4f7860b003e 0x3fc13181d2803f 0xc8c00d85cf01ee) (w 0x1a34142812f026a 0x18b431786710c8e 0x1b0c36286c90c56 0xb740cf8401099a)) (q (w 0x21b44d38769018a 0x278c447837906fe 0x215c3de81eb06c2 0x123c4cd82508037) (w 0x7ac1b088190036 0x24443fe8a150d6a 0xb9c4f785ed003e 0x260a00dc01f146e))) (q (q (w 0xad43ef401f86ea 0x12c19a801e80ef 0xcd44af8386803f 0x1f3c24b892a83a7) (w 0x1f2c0e9840106fe 0x1f643ed819f003e 0x12c4ae83610f8a 0x1dc15a83350396)) (q (w 0x182c30386b50036 0x1f4a00dc2e713de 0x26ac3ef401f8b8e 0x1f144af83610f9e) (w 0x7ac15482b10f86 0xcd40e5804b12ba 0xd5c2794251856a 0x1876355844c8c37)))) (q (q (q (w 0x94603d825113bd 0x276a315c0c90269 0x6c03d887d04a2 0x18cc33c829a80f7) (w 0x18be2e58a2a8c5b 0x25dc2e289a11345 0x172c40b46338572 0xb7447887668c73)) (q (w 0x67c31c89e5131a 0x7ac0e583350c5e 0x6c173842b0096 0x27a440b462f80f6) (w 0x4fc0b4463f911a 0xcd44c283868c8f 0x18fa329c04b0396 0x7ac1b0862f0b96))) (q (q (w 0x269a317c01b05ce 0x231231fc65306f2 0x18bc00d86538b96 0x19c62e588308c5f) (w 0x19e622789130999 0x28b40994681892e 0x1ad62e587dc8d57 0x1b2631781f90036)) (q (w 0x1f7a478c3570889 0x171247cc7cf092e 0x2e2489c42f04fa 0x1b243e040b9827e) (w 0x272c0c1492b84a2 0x63c17d876f0302 0x113c34088ed030a 0x1ff43fc84970802))))) (q (q (q (q (w 0x1fb43f081030c26 0x1f8c4d587fc8307 0x1fb43f487e10306 0x7ac49581f90c5e) (w 0x944173804b06c2 0xdd41bf83ed07d2 0x1a0615687dc8307 0x1f020c1c18313dd)) (q (w 0x26343fe492b855a 0x1fec0cb81eb05ca 0x257431987e292bb 0x18fc3a8892b0fc2) (w 0xe1c21586c90fee 0xb9c28683350396 0x1ec0c182510036 0x1fc2319c5d30096))) (q (q (w 0xea41a6895d8b8e 0x4cc267804f07ee 0x65c24286430d82 0x18fc30e87510dee) (w 0x1fb43fd87f70206 0xb9c1b0862f0fc2 0xde40c182510036 0x6e03d850b0c66)) (q (w 0x6c15682510f81 0x1ee4a1801b8d92 0x21f20c1c4010cf1 0xabc00d42518ba2) (w 0x27044fb84ee85cf 0xd64279461d8ad6 0x1714140800503c2 0x18be30e83bd0bca)))) (q (q (q (w 0x28404c83cd084d 0x18bc21883bc879b 0xc541c9461d8c3a 0xd0c200898b0a46) (w 0x1f143ed87df0fa6 0x18743e689670f86 0x8641108223130e 0xaf415d86070406)) (q (w 0x72c0f5837f0bc6 0x12c19a83610ba6 0xa0c00d850d0a16 0x1f0a18ac2e700f6) (w 0xaf400d450b8c42 0x187630385ae8a1b 0xd840f5850d0a15 0x23fa18ac31505ce))) (q (q (w 0x1744410450d861a 0x6c18a89028c43 0x18be2e8887e862b 0xc5600d831512d9) (w 0xaf43ef83610a15 0x6c173831506f2 0x88c4c0862103d6 0xc5415e82bb0406)) (q (w 0x1ec00d804b0396 0xaf43ee42e785ce 0x6e2e582e70036 0x1712173c42b08b5) (w 0x1ea18ac2cf059a 0x17243f5401b8036 0xa5614a832080f7 0x1362285c5d110e1)))))) (q (q (q (q (q (w 0xf3c27846338966 0x194a364c4f30c7f 0x6c37bc89d0c12 0x1dc3fe490393de) (w 0x2882481c90312cf 0xea24bbc0c7032a 0x10ac220497b8042 0x260615a87d092ff)) (q (w 0x260e25383090c05 0x26162d783cb0b59 0x261e1b284a7089d 0x17fa4cdc0890141) (w 0x1bd42d049a18af2 0x269e37586fa9347 0xc5e10c821d062d 0x174c29384e30a29))) (q (q (w 0x270e25884569357 0x271e21884ad08ad 0x177408d843308b9 0x27661f585909397) (w 0x1382370c6eb0dc1 0x269c36849db882a 0x1fdc477876e934f 0x1b9436948ef8fce)) (q (w 0x103c25884de8da7 0x277e25684da8dcb 0x1a624f2c3f709c1 0x15842fb46998dc2) (w 0x21ec2bc88748dc3 0x222c1b2886893d3 0x27be021851493d7 0x24f8c3cb09c1)))) (q (q (q (w 0x12b422c46278c4e 0x25264a4860493ef 0x15e42d08699072d 0xdf41d34699880a) (w 0x1bfc314845093fb 0x1a3e348868e9413 0x1812507c08b07e9 0x1bac3684a1d934e)) (q (w 0x1bae271850e8da3 0x17d232cc6910cb1 0xc244b54a2189d2 0x8e40f24a319306) (w 0xa02012c1c9004a 0x15542f54239839a 0x164e2a885928503 0xe322c7c5510b1d))) (q (q (w 0xcd41c4438d866a 0x139619c84e48713 0xd7a1c3c335070d 0xccc1ac435f8666) (w 0xd6e199835a86b3 0x80a1aec33306b9 0xcd41c542038396 0x16462a885908717)) (q (w 0x15d22b9c54f0ae5 0x7240f245758a9e 0x7860e481e083cb 0x7a20f3c1c903cd) (w 0x17542f141e98392 0x2d616680b48bd7 0x157a166c55113b1 0x71c0f9455f8a96))))) (q (q (q (q (w 0xdbe198836e83e7 0x261a1b8c33106e1 0xeec473498781fa 0x1a66290869891cf) (w 0x2472c00f11c9 0x188c00046258c4a 0x188e33082168003 0x85a330c663042d)) (q (w 0x1a8c1d642178cce 0x199e35283ac8cc7 0x192a1d6c6a70759 0x1a4432b464b8d96) (w 0x188e37686228caf 0x18da330c6ef0cc1 0x1ba431e46378dd2 0x1976374865c8c7b))) (q (q (w 0x2348c6e90d25 0x1b7410b40018dba 0x198e36e8662842f 0x1ae2349c6bf0d29) (w 0x1afc31246958d7e 0x199e35f86668c4b 0x521dac3b50029 0xccc00a4337866e)) (q (w 0x1a8e3cc80148667 0x52196c32d0029 0xce400a4335866a 0xec61d880148673) (w 0x521ddc3bb0029 0x211c00a46a58f92 0x1ae641b80148d4f 0x5235fc83b0029)))) (q (q (q (w 0x215400a46cb903a 0x1ba642c80148dbb 0x52376c8510029 0x200c00a46ef907e) (w 0x1f2642580148f33 0x5239ac7350029 0x1f9c00a48039086 0x4e00983bc802b)) (q (w 0xef23cec79d0779 0x3c1de40098012 0xef63da879c801f 0x2d2272c1cf09c9) (w 0x70c35140b5839a 0xcb63cd832c8387 0x1a9219cc1cf0671 0x1ebc35346a38f16))) (q (q (w 0x1a9e3cf86b88d4b 0x1b2a35cc7a30d7d 0x1eec36e46bf8f2e 0x1b763df86e88d97) (w 0x1bba374c7b70dd9 0x1e4c3cc46ed8f4e 0x1e663d887c88ddf 0x200a39ac7290e69)) (q (w 0x1e3c00a479d8f56 0x1ed61d988e6802b 0xcda3e4c00311c9 0x111421787e7869e) (w 0xb7c3b34803887e 0xd341d4481d85ba 0x23da41bc4210a6e 0x27fc14c483b8606))))))) (q (q (q (q (q (q (w 0xbe2421c701107f 0x17d42d885e704e6 0x211e29c85610bfa 0x212e2b9823d0bf1) (w 0x10fc22283cf0b76 0x384351485191ea 0x15141d3485581ae 0xd943f948598842)) (q (w 0x15e43f948e58fd2 0xc0c40c48e78ff2 0xb943a849d98612 0x212c2fa4a3785be) (w 0x28f60cf89d69097 0xe6251fc0f308b9 0x8ec2b94a438802 0x17e411a8962948b))) (q (q (w 0x3dc30f49638bfa 0x29262498602948f 0x292e1fd83ff0759 0x26f2526c5bb08b9) (w 0x293e2f284b70862 0x608580010c81 0x42e33386d90abd 0x2924320c9150991)) (q (w 0xa6236cc4750926 0x124c2644a5181ee 0x1a0a52ac47514a7 0x294a10bc2e9042e) (w 0xf4404142e988f2 0x1c3c0d287548107 0xc3424e86048d07 0x295e1bb83a294a7)))) (q (q (q (w 0x10fa52cc0e9087d 0x2f43124a5b81d6 0x297e2bc850094bb 0x2400780130d7d) (w 0x2400786dc94c3 0x155c2ce4a63917e 0x21403e809894cb 0x29a61ff84ce94cf)) (q (w 0xa62523c0ff148d 0x47c4a24a6b81f6 0x29b632c8172928b 0x25a2537c8fb0c05) (w 0x12e422c4969823e 0x91c125860094e3 0x17641bc84568497 0xf741ef850094e7))) (q (q (w 0x4f609e817487bb 0x122a0bac3f90d41 0x187c35b80c1017a 0x17e21efc6a10cc6) (w 0x17fa53ac2910b7a 0xde4287454d8a9a 0x13341ed85fe94ef 0xbfc18e4a798936)) (q (w 0x29f6016833294f7 0x1a9209ec2490279 0x9260048013001e 0x1b2a53fc42b126d) (w 0x72453e4a8181d6 0x2a0e09082a694fb 0x27a530c82d14c1 0xcd2542c08b0826))))) (q (q (q (q (w 0xb6453d4a878026 0x2400786ec94f7 0xe62544c8890026 0x11724d9c4cd1366) (w 0x2a2e2ee837b0246 0x4d2546c68f0639 0x23ec3024a3b9476 0x2a464a48320951f)) (q (w 0xa62549c5e70bf5 0x1a6c1cc4a9591ae 0x10ac5394a978c92 0x2a662bb85fe94e7) (w 0x10fa470c9b511c1 0x179c2fb4a9b81b6 0x190632086028bef 0x199a54ec00906b5))) (q (q (w 0xa7254fc49b0926 0x1a8246cc13311b2 0x298a550c49b0926 0x1b02531c8bf0026) (w 0xd8451f4a8f951e 0x2a8e3808604947f 0x2982552c5770c09 0x109a553c4b70972)) (q (w 0x11f42644aa987c2 0x4d446684cc9557 0x11842df8514955b 0xdcc1bd8a8688c3) (w 0x2abe54a8684950f 0xea2558c42b1201 0x115a559c4190696 0xe9a55ac3730972)))) (q (q (q (w 0x273c1de4ab7881a 0x2ae619c8335039a 0x80a55dc3051529 0x2af628a850f04aa) (w 0x24fa0f1ca3903c5 0x2aca49fc457091e 0x154c2724ab380d6 0xe9c01183a0957f)) (q (w 0x2b0e1af83a09583 0xc1455d86850641 0x2b1e06d8440958b 0xe8a564c8fb0c01) (w 0x1ae035834b0832 0xcda1a5c9570641 0x24542ff43a38866 0x27a565c4c9122b))) (q (q (w 0x262137c26f0112 0xc245484acd810a 0x3ec3bd4acf893a 0x2b4e1f2859095a3) (w 0x2b5607d83030531 0x133256bc3cf06b5 0xec1b743dd87ba 0xc040f7829686df)) (q (w 0x291c0f8829a95b3 0x2b6e33486650c4a 0xf741ed83d90a01 0xcbc1c9883487b7) (w 0x3ec52043dd8662 0x143c48185109483 0x2b761a681e49207 0x2b7e0ce84030999)))))) (q (q (q (q (q (w 0x137a570c8cb0f95 0x1f32571c4b50812 0x173c3e94ae5943e 0x1f4c2e787c095cf) (w 0x2bae2e387dc95d3 0x272a576c3e90719 0x23ec4714aef86f2 0x2bce30685f495e3)) (q (w 0x17d257ac4a70895 0x17243ee4af78ac2 0x2bee2e487cc95f3 0x140257ec01f0fb9) (w 0x255257fc6fb0da2 0xd9434c4b018b96 0x2c0e02183888d33 0x25d24f7c04113dd))) (q (q (w 0x25cc26449758802 0x1bec368850292e7 0x23544654b058c0a 0x2c2602186a2960f) (w 0x1f32031c063066d 0x286c3e64b0b8ba2 0x2c3e2e687cc961b 0x100424c83650cf1)) (q (w 0x116c1f483889623 0x1754219845d1627 0x15ec1b18500962b 0x15ee2bc860486c7) (w 0x2b7258bc309093a 0x3743514add869e 0x6c28840d581aa 0x12642664b198a1e)))) (q (q (q (w 0xd844dd4b1b8326 0x149c27184ee963b 0x45c08e86a2963f 0x476215845c822f) (w 0x1a8a56ecadd0889 0x2c62590c0eb01b6 0x2c8e2e9852709c6 0x1672282c91d0a09)) (q (w 0xcec21e46f58dea 0x2c96215843c923b 0x10f2185c30b0c01 0x16434c4b27869a) (w 0x2ca61b2844c8d33 0x18020a9c15302e5 0x48c08e4b2b934e 0x2cbe21084de965b))) (q (q (w 0x1c42598c1030899 0xfdc212839500b2 0x1712599c32f0662 0xaf43e34b3589c6) (w 0x20e41a7843c966f 0xc1442b4b398ba2 0x2ce62378b389677 0x2cd459ec5cf1089)) (q (w 0x11c41db8b390712 0x115c1968283016a 0x2d62ea846f08da 0x2d259cc5d11071) (w 0x11b4237845b0162 0x185426d40b58baa 0x10f4015843e967f 0x2d0e15c87c69683))))) (q (q (q (q (w 0xad43e34b459036 0x2d45a4c7e5168f 0x2d2e2e887e4816b 0x20ec3ab81430ee9) (w 0xad43f24b4d818a 0x4bc3e38b4d169f 0x19344ff8103033e 0x2d361988b310d66)) (q (w 0x65c5a8c0c5025d 0xbbc17887e50eae 0x2d3440d860b0bf2 0x1acc326810308e2) (w 0x4ba238c3311662 0x171c4224b4d833e 0x2d562e58b4896a7 0x20f42388b5790a6))) (q (q (w 0x2d6621f883888e3 0x206a5adc0bb019a 0x4bc0c28b3f1676 0x2d1c3f2829916b6) (w 0x27fc32684711082 0x11bc1988b310d66 0x11be41e810308da 0x1142238c3030641)) (q (w 0x10e25adc4a711da 0x23b25aec0c708fe 0x2d8624b8b5f860a 0x2cc4305881b10ae) (w 0x172c3f24b638662 0x2d9e59b873296cb 0x2d640080b508de 0x2822237c5771645)))) (q (q (q (w 0xcc40838983094e 0x2da61988b309413 0x135a41fc83f0d65 0xd3c2224b6b8842) (w 0x20d25b7c0e716db 0xdd42874b718842 0x98c16d832296e7 0x26ec24b88ec96eb)) (q (w 0x1aca5bcc33116ef 0xd5c54e4a6d94da 0x2df62ec8a7696f7 0x2d6e083833116b5) (w 0xcc4536ca6d08a1 0x4c004832c96ff 0x11725c1c40f1703 0x8ec0f04b858bb2))) (q (q (w 0x2e2609f8756970f 0x17e249bc5d9126d 0x106c5c14b8b85e2 0x2e3627684429707) (w 0xe925c7c34d0881 0x2b045614b9186f2 0x2ac073832c9587 0x2cce5998b709727)) (q (w 0x2dc62bc8b2b0a01 0x1dd25cac103107d 0x10ac5a04b899712 0xcb45bc883d172f) (w 0x2dea5ccc857060a 0x200c22284b50796 0x6a45c984db09c2 0x17d4164814f029a))))))))) (q (q (q (q (q (q (q (q (w 0x18245a085bb0bf2 0xcb6196884d0f36 0xcb61968b991081 0x1812401c5d11691) (w 0x1bfc19084cd0b32 0x2354314868f0d82 0x2dee4dd84970d66 0x206c19688031071)) (q (w 0x2d2a196c801016a 0x20fc5b4480385ea 0x18244b04b4b8206 0xcb65a1832c9727) (w 0x4ba26fc41109bd 0xfa422e4b9991d2 0x175422d4b9b88b6 0x67c1818640973b))) (q (q (w 0x2d244af8b38973f 0x173441c4ba18156 0x17344224ba3908a 0x2e8e2b58ba2974b) (w 0x64c5c4c1991711 0x2d6c5c48b7a974f 0x181c420884f10ae 0x2cec19885f90c12)) (q (w 0x2dee30485f89677 0x206c5d08b3b1079 0x25dc3994b3b9686 0xcc42e887e5056e) (w 0x2d6c3ba4b8996b2 0x2dc5c48757027e 0x17f25c4c3050156 0x12c4009895f1746)))) (q (q (q (w 0x18245c4883d08b6 0x2c405b80ab109a 0x11741f484be9713 0x1dd45ad883d08b6) (w 0xb745a44b5b90ae 0x180c380868f063a 0xc1441e8b9d091e 0x2d6c09f875716ee)) (q (w 0xc145c48841174e 0x215c05880b70662 0x2dde5cc845096b7 0x2ce63f2843f1671) (w 0x2d6c40d80b70562 0x2cee59d80ab0b66 0x2d6e3e3853d1749 0x2d725c4c53113d9))) (q (q (w 0xc1418e8687123e 0x65449d88571082 0x175419787570296 0x2ac4af88391006) (w 0xb2416980b1016e 0xbd44bb87568297 0x2d6419885d10fca 0x2dc055814b107a)) (q (w 0x206c1778b388297 0x2cec59b87330296 0x200419680ab016e 0x84a05acb57016a) (w 0x1f1a05bc1d104ba 0x2abc18e414b8a8e 0xcb64268b8285df 0x2dc23abc9a911ed))))) (q (q (q (q (w 0x14cc3e348038662 0x15e457f89a09277 0xad45b249778662 0x174c29685e29353) (w 0xc342538b7e95ff 0x2cee29389ec9673 0x11425accb5310a5 0x2d9619884518206)) (q (w 0x1f1a5b8c30d14d5 0x172c4294b838a7a 0x116a5d0c7e51733 0x2d4a5d1c4570092) (w 0x2d4e42987c70a7a 0x53452c85cf0fc9 0x2c42284e5062a 0x10ac2ea8ba308da))) (q (q (w 0x5365c1884d016a 0x10f418ac3cf0ae5 0x87416482cf0bf6 0x149c22e8179029e) (w 0x11b40a683850a5a 0x2d4005842b1746 0x11620a6cb530baa 0xb3e08f81798702)) (q (w 0x5360a68b5b1071 0x2e8a1c0c521109d 0x1402272c5d50856 0x215c2bc8305143a) (w 0x181c305884f1036 0xd3403283a4943b 0x20d4422883906f6 0xafc290851d0ba2)))) (q (q (q (w 0x178c303860b109e 0x200a5a9c7e50baa 0x206c42b8803860a 0x181c3058b53109e) (w 0x2d4e09488010bd6 0x2d4a50ec3311439 0x2d544298b67168e 0x16425a9c14d016a)) (q (w 0x145428781ff07de 0x14540fd87c696b7 0xf8c218800e974b 0xe9c4b2845d08b2) (w 0x2e9e02080470baa 0x2ea62ea86110bc5 0x11b428b83ef097d 0x11745d1811f008e))) (q (q (w 0x2eae2df83850baa 0x178c5abc60916ad 0x2d6a5d5c5d51756 0x145402384591752) (w 0x13c25d6c5d5070a 0x2eac5d24baf8ac2 0x5345a98849070a 0x11720a6c5d5016a)) (q (w 0xc0c40d4b53808e 0x41c0c281b916fe 0x174c49d85e296ff 0x15be2b781e09277) (w 0x2e8630582b11741 0x125c5d08b5f1035 0x21025afc3311376 0x2d7e42b8b5f16ae)))))) (q (q (q (q (q (w 0x24ea5d0c1a909b5 0x53441e880116be 0x206c29088029277 0x184430a8857109e) (w 0xa2e14584f09007 0x1f925afc48f09ad 0x2e0e5a38b83167a 0x11142db84e90bc5)) (q (w 0x10fc4288ba591ea 0x15842b3835a9757 0xf8c20d800e9763 0x2ece26d84e108da) (w 0x1c445dac0590265 0xe4a388c1850362 0x2ecc1fb83818702 0x193434d871109c2))) (q (q (w 0x40c59886b30d5e 0x1c46197884d0662 0x213c42b852112ed 0x6b426d8bb3091e) (w 0x1c4642687110e66 0x138423683e30985 0x282442b497789b6 0x1dd40de8a099036)) (q (w 0x11b45bf81489767 0x5263ba813b091e 0x135c1fb8b330701 0x2cc4357869b0292) (w 0x1c444bb8bb30e66 0x2c19783311006 0x52641e88491082 0x25dc0c28b3910ad)))) (q (q (q (w 0x1dd408388410276 0x18545044381907a 0x210441e87750702 0xaf45a587328703) (w 0x53441e83050f8e 0x11b459f46af9002 0x6cc57189db001e 0x11b4357881a88db)) (q (w 0x20d45ab8381109a 0x53449d88410292 0x2d642b8801016a 0x2de20a4c34d09dd) (w 0x215c5a1881b060a 0x20040a6883d0703 0xaf439940b5816a 0x214a236cb69029b))) (q (q (w 0x125c4a346af9352 0x24ee24b89a08e23 0x27ca4bbc42b1281 0x37c21f49a9833a) (w 0xea2599c42b1413 0x16ec5d14b398816 0x5842fc4b3f8b66 0x27c64f885fc9687)) (q (w 0x25125a5c1950639 0x63418e4b578966 0xcb6007832c96f3 0x2e025bfc42f087d) (w 0x15842fb4b81801e 0x103c426832c8bef 0x21364268b80865b 0x2e3a0bcc11302f1))))) (q (q (q (q (w 0x138c2794b81885e 0x2ede256896e9767 0x2ee621e85bb0be9 0x130a5ddc3c90796) (w 0x18245cc44c3835a 0x19f43698a5e9733 0x150c5358849109e 0x178c3ba851b0a66)) (q (w 0x2e6419885d50966 0x2d92369c857060a 0x1b4c15f4b65972a 0x215c1828b65107a) (w 0x200439982830632 0x2cdc26b8b45091e 0xa62369cb491732 0x2d160818b37860a))) (q (q (w 0xaf415c87331036 0x175442b883d0f8e 0x18a423687c69693 0x20f44008b490cfe) (w 0x2cf2236c5e30baa 0x2e0c2364b3d8a7a 0x99420285a088db 0x1d5e18687569693)) (q (w 0xcc425788570eea 0x2cf42f14775891e 0x2cf63e382b50fca 0x1f1c59e8b99169d) (w 0x1b5434e83dc967b 0xe3c34ec5210a02 0x212442b85790662 0x11cc42646d58ba6)))) (q (q (q (w 0x2d436a88350812 0x16dc2d986d307ee 0x11cc19646d5967a 0x1b4c05a86d5109e) (w 0xcb659e85b70b66 0xcb41f187751099 0x200459e85d5107a 0x2c7c5ac432d8da6)) (q (w 0x11b430488031092 0x10541e483cb106a 0xcb640086d3065a 0x1a5c3678a5f10ad) (w 0x100428d833107ba 0xcb4420814b106a 0x52e3e385331092 0x125c400893d16d1))) (q (q (w 0x215c2bc832d1082 0x52c2f185d31092 0x20f20a6c7c7029a 0x52e0a5814d0bd6) (w 0x21242bb8b2316b1 0x18a437f893b0bfe 0x210424b83310892 0x52c3058857065a)) (q (w 0x185c5b18b66829b 0xcb44208595029a 0x2a8a0a6c8010296 0x13342cc844993fe) (w 0x3cc04a8ac50532 0x10ac5398937091e 0x2d1c3f285d11072 0xc141968841033e))))))) (q (q (q (q (q (q (w 0x52c305881b10ae 0x214c0a6883d1002 0x2e9c28a446d96aa 0x14c41bc85d5157a) (w 0x11b62368b668da7 0x287404a859b0999 0xc1422b848f1522 0xaf4399819f0af2)) (q (w 0x20e4215832d1082 0x175415a87e50ba2 0x206c23688490f8e 0x214c0a588570c16) (w 0x53441e880116aa 0x211428e8a1c8dab 0x10f4239834d091e 0x1b541b9884d0bca))) (q (q (w 0x174441c89770856 0x21243e382b50fca 0x53441e80b508da 0x20040a58b5510a6) (w 0xcc42bc869c816b 0xc143004331906a 0x1cca34ec80108db 0x123c15e84cd033e)) (q (w 0x14cc58c85bf08b6 0x1a6c363883d0baa 0x1a5c47d869d0aee 0x534305881b07ba) (w 0x20d420083311092 0x2d544298857016a 0x1f1c19688410296 0x1a7407982988d3b)))) (q (q (q (w 0xc141ee869f13fe 0x20d4200860b1036 0x200405a832d1082 0x52c5aa885310ae) (w 0x2ec1bf81d287bb 0x123c5a684571746 0x27fc32587010c0a 0xc142ea82990cfe)) (q (w 0x245c30241d38856 0x3cc22d848f0d3b 0xaf4399819f03a6 0x1f942e888390856) (w 0x21145918577056a 0x21241ee85230f8e 0x2d441a84010662 0x182c40d8857060a))) (q (q (w 0x21044008b5510a6 0x20f42ea814b065a 0x138c36940b5829a 0x21041c088008297) (w 0x1fc051414d865a 0xbd44ac41d3883e 0x17ac30386ae865b 0x1f1c2a1814d107a)) (q (w 0x16b205ac0b5109e 0x16b20a6c5b107ca 0x66418e43818b16 0x1abe24c84c887bb) (w 0x2c9236ac38908ad 0x10c422d4733869a 0x13cc5c384ee8eeb 0xea2401c5bf1003))))) (q (q (q (q (w 0x35c5c0481b8842 0x21162ee82a69083 0x24e2426c3b3097d 0x196a49dc7ff0206) (w 0x4c35c493d819a 0x287643c800f0012 0x116422d83850745 0x93c2c843a38bb2)) (q (w 0xf1c23283ac849f 0x29fe2ec8a7e9547 0x8dc59ec02d03c1 0x16e411bc4f109de) (w 0x181c2b089590bea 0x283e2068a0e968f 0x26921b1c52106c5 0x271454949a5833e))) (q (q (w 0x4c39a4a938452 0x1cd63a28009001e 0x3a5a7c431176d 0xa625aac409082a) (w 0x2d8e46b8b598206 0x17d411e82c70451 0xa2411c42c78bf2 0x125c2254b65815a)) (q (w 0x2e0615a878896d3 0x1e225c1c5cb0f19 0x1c044714b87857a 0x260a5ccc9ff172b) (w 0x260a5d3c68511f6 0x2725dbc6290dfe 0x112a0b2c0a102ca 0x16fc4c94bbd891e)))) (q (q (q (w 0x18a45b487bc977f 0x77c4e04bc18cfe 0x29de2718a769383 0x17fa51ac1c71469) (w 0xfac1c34bc3892e 0x2e045c14bc58a22 0x1abe0c786ae9707 0x1e225e3c2b90f11)) (q (w 0xf2c1d44bc9855a 0x2f361e584ee9797 0x2f3e5c085d10f19 0x8fe1e9823f0ae5) (w 0x1c9a1e9c47b14d1 0x262c51a87950576 0x2ec142866f11ae 0x10fc3c887bd05a6))) (q (q (w 0x16cc2db85d70bf2 0x7140e386090bc6 0x2f3c3d08b810f1a 0x2f020e2cb830f72) (w 0x1e4251aca350206 0x110a51aca351792 0x2d845b44a698b76 0x1ea25e4c1031783)) (q (w 0x273251ac1c5146a 0xabc3c849cd838e 0x125c51a8727139a 0x1e540e287a90f7a) (w 0x18c436b41c5978e 0x14f42e787ac946b 0x7145c0878d0f5b 0x9a44cd41c58f12)))))) (q (q (q (q (q (w 0x2f1e1f184e09337 0x13325e7c3c10915 0x123c2724bd187ee 0x2d0406c89cd0386) (w 0x263416e874d12be 0x1ee430487a9033e 0x2e043c681c71706 0xab43c885eb0856)) (q (w 0x7143d282b90f2a 0x1e243d687bd0f12 0x1c9a0e1cb810f1a 0x1e820e1c1c3170e) (w 0x2e043c681c30ba2 0x71601683588387 0x71e2b3841b0b61 0x2e72393c9a71341))) (q (q (w 0x174c58c474d8856 0x1e362e98b348f13 0x2a8a3c8c5dd1659 0x147452f47958a96) (w 0x1e960058b148f43 0x2b3a085c54b0215 0x1407847a98326 0xedc26040ef81de)) (q (w 0x16d428b40f1897a 0x10bc54d44bd8a26 0x144e29a8b468983 0x11d623a847b0759) (w 0x30e0e180c314b9 0x145e07488f312c1 0x1eb62fe823f02dd 0x5bc00281a9029d)))) (q (q (q (w 0x9601281e502da 0x17f20a7c5e512c1 0x23a4598416d879e 0x1ee621184e083cb) (w 0x11361b280f90899 0xa5a3dec8eb025d 0xd9428042c18582 0x926451824891d3)) (q (w 0xbce2b482f30bf9 0x223a475c0f90895 0x1e1a479c49d0932 0x23ce479877b092e) (w 0x258620084030e39 0x21a24e6c10715e9 0x136a52ec4070806 0x8bc0854a5f978e))) (q (q (w 0x2682085c59d0b42 0x2abc18d4917922e 0x10c22c4a9b860a 0x268c3024aa3807e) (w 0x17fe24f85fe9347 0x112a557c1b102f9 0x22250c0fd0942 0x17d2567c41d0822)) (q (w 0x110a57ac84b0ada 0x6340994b158b7e 0xf042644b1981fa 0x17545134b2d899a) (w 0x2460e18090944f 0x187a313c1c30c4d 0x70c312461f8386 0x19a60e186688c4b))))) (q (q (q (q (w 0x1992335c1c30cd5 0x70c31146658386 0x19860e186608c47 0x256a000c1c30001) (w 0x70c10b495b8386 0xf7e0e183de842f 0x2b6a523c1c3148d 0xc245bc41c38386)) (q (w 0x2d1e06c86a295b7 0x180a5bcc34f0749 0xeb25c0c309093a 0x197c0f94b83965a) (w 0x198c35b465f8c4a 0x29da35bcbcf0cc7 0x173c4524a778a52 0x2a365468700970f))) (q (q (w 0x2e060c983091702 0x2e762bc851d1609 0x18d602d80910c69 0x187c334864f0279) (w 0x10042d0413d8c4a 0x2f1e24b86048c9f 0x1ef25e7c5d31165 0x3c3ce4bd38206)) (q (w 0x2f5644b80130012 0x17d25ebc6270759 0x61c51145bd8b7a 0x334062875a9447) (w 0x28060e58a0097b3 0x2f6e1d1838908b1 0x2f760c680fd0f79 0x2f7e10c822105f1)))) (q (q (q (w 0x17640fd83850a29 0x125424886a097c3 0x2f9619e8bd697c7 0x2f9e1a780e10889) (w 0x5262a9854f0291 0x1754272842b0da9 0x156e2ad895a8dab 0x13ba5f4c3650725)) (q (w 0xcd259ec4f1167a 0x2b12015c02b0156 0x113a562c19f0206 0x1a125b0c49716c2) (w 0xd845094a6f94de 0x228c0ea84f09427 0x154c2a782270446 0x88e4ff829683ab))) (q (q (w 0x89e16a82db0cd5 0xc8214bc5d10fed 0x2bc436f4beb833e 0x4e25f7c64f17db) (w 0x2d4a581c45d1606 0x7543ec4b538096 0x228e2e788a283ab 0x1f625f8c2ad0fb1)) (q (w 0xaf43ec4bf38572 0x15542fa88ba97eb 0x25e45ac454f8a9e 0xad42e587f68aab) (w 0x18122a7c7d90a9e 0x125c08183051086 0x25e45f8881292f3 0x15443c488ad0af2)))))))) (q (q (q (q (q (q (q (w 0x22fc30388b70aa6 0x2fcc4168bf50e8a 0x204e2a78609112e 0x228a5f8c2b50fb1) (w 0x5265f887f70292 0x67c4568917117d 0x2fcc4168bf50e8a 0x181c45b88670802)) (q (w 0x22240a486d5091e 0x182444b87891026 0xee42a985510a9e 0x21e45f882968293) (w 0x171c0ea41498292 0x52445d85cb0fee 0x75646a8b288293 0x26da14bc6cf11d1))) (q (q (w 0x25e424b8b6109fe 0xa121dcc103060a 0x1ab4465454f83a2 0x154624b8bc30df6) (w 0x154e24e818f122d 0x251a3a2ca3b0645 0x204e18281031086 0x20b61b289991341)) (q (w 0xad429e88a30fed 0xe220a4c7d90292 0x15c52347d9808a 0x114624b84508fef) (w 0x1362433c2ff0c01 0x11dc52548798846 0x189a444c4c9099a 0xc6a44bc0f90202)))) (q (q (q (w 0x2682451c2e304c6 0x121451748ad91f6 0x22ee23d84ce916f 0x22fe08180350535) (w 0x232e18382ff0cd1 0x141a474c0e711e1 0x183419648f183d6 0x266655284bc865b)) (q (w 0x1324dbc2010a29 0x16e42774a2f810a 0x2f0e29284ee954b 0x782082c1050531) (w 0x138c5e14bf18ada 0x8a60a482289787 0x27123e4c1490f91 0x5244dc49c58292))) (q (q (w 0x260a480089373 0x3a4b1c14912c5 0x524009400f8292 0x2a760a48a9c8027) (w 0xb1a543c149150d 0x52436942c78292 0x52e0a4814a8da7 0x2a4a5aac14916a9)) (q (w 0x5245674a938292 0x5260a48a00959f 0x19a2500c0090029 0x4c3774bf38602) (w 0x4c3654bf58012 0x4c007879897ef 0x69c3824bf98012 0x28020d3c683035e))))) (q (q (q (q (w 0x13c20d7c013001e 0x159629c81d70aca 0x1a0e00480130d45 0x2fda382c52b1765) (w 0x19a2500c009001e 0x1d3a5d9c2d505b6 0x33c3964bf785ca 0x15ca067c9f50e46)) (q (w 0x5bc2fd807d00fe 0x9ac139822893eb 0x2fee2a2821304e7 0x1f40a0c1410451) (w 0x5a64e2816f02d2 0x2ff60d481b90ee5 0x2ffe38488790f95 0x2360fa808d0099))) (q (q (w 0x16ba600c1a113e5 0x1a0a601c4210a8a 0x3c5fa4683801e 0x301623f876897eb) (w 0x2f92603c0a90029 0x32c3134345868a 0x15845524be58182 0x1452552caf70a72)) (q (w 0x14425e2c533178a 0x282c2d04c09859a 0x302e37f89a09417 0xa1a582c5791609) (w 0x1624288428783ae 0x14162828b308b13 0x3036306842509c1 0x2bda533c05f14cd)))) (q (q (q (w 0x14e42784c0f8c1a 0x15b41144c118ac2 0x138426184d69827 0x17d41d783b30796) (w 0x1a3c37344c39096 0x18042bb8510982b 0x15462bc8550982f 0x189260cc6fd11c5)) (q (w 0x299a60dc79d0062 0xdac33c4a6784e2 0x156a33cc49507f6 0x305419045598ab2) (w 0x30762e687f08ab7 0x2c8c58f857714c9 0x206208808094cb 0x16413281e30265))) (q (q (w 0x307e130832083c7 0x1ff254bca970265 0xd644dc4c21860a 0x23fc5d0876e9847) (w 0x1ff44a180cf0c12 0x17243fd87ef091e 0x23fe15a82ad0fc2 0x23fc612c8fd0ff9)) (q (w 0x1f844a1872d0206 0x136a47fc2b5055a 0x17243fd8609030a 0x40c46e848f0fde) (w 0x23fc61289430e5a 0x1f844a1872d0206 0x1f8461082b5055a 0xad415c87e3055a)))))) (q (q (q (q (q (w 0x308634d839691ff 0x1ff20f1c19b03c5 0x40c3f188ff1782 0xad43f0872d0572) (w 0x190a47fc2ad1286 0x5242c441d583aa 0x20fc59445898452 0x2ca62e888fe907f)) (q (w 0x4c2612c0530261 0xf841c64c27809e 0x12f2614c3a50752 0xd943d04c2b8aee) (w 0x76c1a884f6985b 0xd9c5eb4c2f8a7e 0x30c62da84f297af 0x66c02c82650e89))) (q (q (w 0xc4e18982a68e8b 0xc72619c41b09c1 0x6340974a3b9476 0x63418188de986b) (w 0x150c29988ae91bf 0x2f162e98bc4986f 0x30aa61cc9a70af5 0x101c2d04c2b86c2)) (q (w 0x68413283209877 0x9c41348228987b 0x68448d8c3c987f 0x98c1914c41880e) (w 0x97e12f8a909887 0x31160f8836d1421 0x15ea5f9c2fd17e5 0x5540a94c478612)))) (q (q (q (w 0x2714139838082a7 0x9cc0a6415585da 0x14e42b081550bee 0x5562538bdc829b) (w 0x101c1328a0b1801 0x30440e3835e8bef 0x2b041d0820b041e 0x30d20e3c42110b2)) (q (w 0x30443db4a0b81fa 0x2a643c44bdd8392 0x27864f0844a9823 0x284261ac1091889) (w 0x144428781eb06c2 0xfbc1f982ca9423 0x12ec4d54c458b1a 0x164412a825704b2))) (q (q (w 0xac450f4257988a 0xcbe19783449893 0x178a1a2c4af17e9 0xae46244bf58a76) (w 0x174430c87e29893 0x17443f94c499892 0x13bc5f884f29897 0xd440ef84f297e3)) (q (w 0x313e0238514989b 0x1c161a881db0e09 0x1452628c5d10e59 0xa40f34c539812) (w 0x2400786a698ab 0xd244df4c578026 0x31662b385b0937f 0x2dca2b4c5690451))))) (q (q (q (q (w 0x8dc3704b738b0e 0x181c2b085b30b6a 0x6543af42378a6a 0x317600181e098b7) (w 0x251a62fc5e50bf5 0x5b40e24c6191f6 0x1b842dc84ef09e2 0x71629a85610c0e)) (q (w 0x3042370c5e50d05 0x12d426b4c118b72 0x212a632c40918c7 0x18945d946e18dc2) (w 0x304e2f38c1298cf 0x15ea634c56b0be9 0x95c5914c6b936a 0x31b61e5884a84af))) (q (q (w 0x27142fc8c130bf9 0x31b663685f49827 0x2fc20fec1fd0625 0x31be002831386b2) (w 0x2eca638cc150635 0x2d8c3214c7384c2 0x106403f83d498eb 0xc8a1eac56b0692)) (q (w 0x7f263bc1a11236 0x9c04141fd8bb6 0x29de2ec8a768107 0x2f72319c1a90c65) (w 0x18445974bdd839e 0x2dce2978b72965f 0x1562230c5d908c1 0x3ec46f45598a96)))) (q (q (q (w 0x71e30681c691bf 0x71a533c1a514cd 0x18245c441c78a8a 0x31e615b872a8a8b) (w 0xd16632834509ad 0x654632c8db0cb5 0x123c3048ba10e9e 0x40c5e088fd0fa2)) (q (w 0x1db415487c3060a 0x287c63c8c4902aa 0xaa43e141558fbe 0x31f6208868298f7) (w 0x53c2fe84dd0ad6 0x9845f54c7f85ea 0x245648a84cc9903 0x17e42fe85e70ad1))) (q (q (w 0xab43f04569938a 0x321615e872c9907 0x1cba0aacb2902a9 0x4d2594c2bd055a) (w 0x311a643c19b00b2 0xc1447b89b5094e 0x12f41f3859091ef 0x7ec026808d074e)) (q (w 0x40c632408d86fa 0x32260ca812e98cb 0x1d3a316c62d0c85 0x67c39140c7818e) (w 0x2f043ef4c8b8332 0x31243e18c8d8206 0x287c3e882a90e56 0xd4429d83a4991f))))))) (q (q (q (q (q (q (w 0x323c15b8a1e9923 0x19e0338138991f 0x29d42f3823b0049 0x2e4c17a814f0bfa) (w 0x31c39540258c12 0x2ec01282b7018f 0x9650f8c8f02aa 0x240e531858d1205)) (q (w 0x12d40b7808109b9 0x1cd428687250352 0x6c463f40818e96 0x23f4384876d091e) (w 0x1f6c18281e30a1a 0x20408187df0f96 0x7740ef8bf50ad6 0x53c53a85b30bfa))) (q (q (w 0x18245c9832d05ea 0x2ec63d80c71892 0x9450f8c8f02aa 0x1f2a012ca1f056e) (w 0x31e30480819712 0x4ca0a7c57f1521 0xcb646b8a39117e 0xc142c1844915b1)) (q (w 0x13763038afe8893 0x55406688ff0049 0xad401282bd18a2 0x15cc5494025804a) (w 0x15fe25784da82ab 0xcd247fc3050f85 0xbec3024a1f86fa 0x12f42e08577054e)))) (q (q (q (w 0x112c1b080f30a2a 0x176c46a88fb1376 0x2419c4a75892e 0x19a25c9c00f0026) (w 0x1ef20a7c8cb029e 0xb6c0a74c4981f2 0x10bc05c4c5185aa 0xa9c10086a301b2)) (q (w 0x314205cc1170bb6 0x18242f1420198e6 0x1f4263fc89118a3 0x31c3e84c8f98a2) (w 0x8ec0148adc818f 0xd344c984ef17e2 0x2fc620884d895bb 0x111c3ef88f91229))) (q (q (w 0x15dc3ed8401033e 0x2b743c487cb0a26 0x1f342e98527191e 0x1cac57484e3004a) (w 0x2dfe06c8b7e922b 0x1f12466c8cd025d 0x245648a87c30556 0x324e1ab897d0c35)) (q (w 0x9b6195826d12c5 0xcae18e8c730641 0x39c0b74c739196 0x14a44c94c9580f2) (w 0x3b421f4c9789c6 0x119e2338a4a9933 0x310a64dc2ad1229 0x1a3c3128c730402))))) (q (q (q (q (w 0x133455686cd00ae 0x178a621c19f0802 0x17ca64ec5d30a66 0x17ca64fc205192e) (w 0x1c41d48ca1869a 0x13344f983f70e1a 0x5c37749f3902a 0x8043a9862516fe)) (q (w 0x328e40880b505ba 0x328c19180b70509 0x18c409a804f011a 0x27cc366868f0c9a) (w 0x1dc46218805193e 0x2d407980fd0202 0x14cc01288071022 0x125c0cf8c49102a))) (q (q (w 0x206424b87bd1032 0x1ffc0cf8c9d0c0e 0x245464d87e11016 0x27ce5d38ada816f) (w 0x31425d3cc210c91 0x2dc610c5d30a66 0x2de48a82b9122a 0x186a621c2631195)) (q (w 0x19a264dc4e303b6 0xc8a64ec2d705c2 0x2da2621c31d1886 0x8545d94c9f91aa) (w 0x189410acc731886 0x245405b8b2898e7 0x245606c8014816f 0x3142323c0d90c8d)))) (q (q (q (w 0x104450e4b298ba6 0x15dc2718a109947 0x14cc2e7860118fe 0xc144ff87010ba6) (w 0x31fe0818b37169a 0x12ea652c10312e1 0xbec5e28049008a 0x23b40f584e31356)) (q (w 0x173c22589e1104e 0x209424b818f0ee6 0x4bc0c2844718fe 0x2092022c38f0206) (w 0x235c46a8b3716d2 0x40c61080450c86 0x2d3444e4045816e 0xf141ca4ca78206))) (q (q (w 0xff40f984cf06ce 0x1254332895b0cba 0x8ac19143c58922 0x112a115c2db050a) (w 0x19740f988bf078a 0x40c14980b50cca 0x67c11588bd078b 0xbf4081829b09f2)) (q (w 0x1b3444e8b590602 0x235c46a869b0d1a 0x1924325864d0de6 0x308465386450c86) (w 0x11441980b7008a 0x31fe63f80b6808b 0x2dc63f8c21194d 0x7cc01d8b3098ff)))))) (q (q (q (q (q (w 0xa6c45e86650cba 0xc0417e8103166e 0x22740cf822b16b2 0x23543468b371842) (w 0x190c32586f311ae 0x40c27c8c7f0c8a 0x287c4d54c7f816e 0x278441381eb0e0a)) (q (w 0x32924f0c7970b9e 0x2dfc4f04a1f892e 0x287c321812f0ae2 0x20944f68911092e) (w 0x2084610881f0a66 0x40c2f6804518fe 0x180a022c0b7004a 0x6024f0c9ff0e02))) (q (q (w 0xf941f1825b0282 0x60650f86428283 0x1ff2022c2b90089 0x1fbc5a68643143e) (w 0x14cc15c8c510fc6 0x2dc08180450ba6 0x2dc14982be808b 0x10743704c7f808a)) (q (w 0x149c29684e114be 0x1640c28c8f0e12 0x174c0818131025e 0x2eec34146e1898a) (w 0x6cc2bf84e114be 0x273430587cd0eda 0x190c46a8c7f004a 0x1143ef80b7008a)))) (q (q (q (w 0x329437080c6994b 0x31fc3058045016e 0x27845ac40c7898a 0x1d3c178826d05f6) (w 0x1640c281970e12 0x1e2c0818131025e 0x1f7c3058181092e 0x31fc05b80450fa2)) (q (w 0x182c0228081018e 0x14cc395404598fe 0x26aa063c5d318a2 0x1ab42e7873f163a) (w 0x27fc4c581eb0df6 0x1cf439887110e02 0x2dc022872d018e 0x2dc15c872a816f))) (q (q (w 0x116022874b008a 0x2de2d985b9182d 0xcca063cbfd0ea9 0xd4c1de800f0026) (w 0xcdc221418186ae 0x3c0048a9d0026 0x7e453a46e1877a 0x1c4619d8b1483f3)) (q (w 0x324080812b18e5 0xcfc5eb49e1817e 0x29a219fc399072e 0x10b44de4a6986b6) (w 0x2da254ec5e5137b 0x7e43af4b158206 0xab440541f98ea6 0x2da458ec5331652))))) (q (q (q (q (w 0x1c44024b6991aa 0x10040d281691336 0x3004266870d07ee 0x278424b868d1262) (w 0x1ffc40588150ee2 0xab405a87931022 0x7e45b480fd0256 0x2ca415c80c50176)) (q (w 0x1f9c22241f98a66 0x2014018843f16fe 0x133410a84010c4a 0x1d4c3ff8815033e) (w 0xab405a87931022 0x1a143608b1d092e 0x32406280bb03f2 0x137415c8045017e))) (q (q (w 0x7e4156880683f3 0x2cec42841f9804a 0x2ec3e887938c12 0x323a3f3c1f9008a) (w 0x7e42e987e70a5a 0x2784200891a8fcf 0x1f1c3e287db0f96 0x23ec2a6812b092e)) (q (w 0x2e22a6cc9f092e 0xa8c3a7876d16da 0x15342988a75053e 0x31405d8c9f01fa) (w 0x10b41de83348173 0xdf41a78347085e 0xe9c1d4843f06ea 0xfdc3e582a38a62)))) (q (q (q (w 0x4cc266804f140a 0x1b0432180bb033e 0x153605c84970f8a 0x20d6432883513c1) (w 0x14544f781cb066d 0x8c1ce85bf085e 0x14c4151843f088a 0x100441a42a38ba6)) (q (w 0x7f42e1843e906b 0x1e0c38e81a502d2 0x207a0fec7b70eca 0x29740fe8401106a) (w 0x4ac26683f70546 0x1b042a680f301fa 0x31405d80b90d0a 0x7e402287c3092e))) (q (q (w 0x1f0a05cc4dd0fce 0xaac40a412b8556 0x7e409580b883fb 0x2e60fc80250f9a) (w 0xe5c44883611355 0x1802095c895067e 0x166430041f98b2e 0x129424f81f90256)) (q (w 0x32543238c1a8257 0x69444a82d31766 0x1554096812a83f3 0x90c0fb81f91536) (w 0x78c38c81a502d2 0x2d405f80c90176 0x3143af87ab0526 0x27343be867d0d36)))))))))) (q (q (q (w 0x18a44ff87010896 0x20941828b370cfe 0x2f52095c1030572 0x16fc1a38a1107ca) (w 0x217c151843f088a 0x112c2478a9d0256 0x19fc31489cd0efa 0x14cc15c8825166e)) (q (w 0x1d7c08185d30176 0x11405c87d1018a 0x11405d87931132 0x2f1438883948257) (w 0xa6c32f803106ce 0x7dc58a86b313fe 0x1c3c3b981690486 0x15c40cf818f0f2e))) (q (w 0x10042668185025a 0x2d408180bb088e 0xe3c34b82b90526 0x13e450f86c115be) (w 0x2f04417412d892e 0x40c05f80c9025a 0x67c229412d8572 0x78e24b8979158a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,212945636025492529259076435972),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,810728206269186100),(13,127006949040225),(15,15302197373),(18,16979255381),(21,7342691439533838475398),(34,9335092931777203462164),(49,63778253305456582278062212),(51,5903647236803349586053),(53,923348437818286213),(59,1482878),(61,116560313163828),(64,140752991879240),(65,108313439338637),(70,4868352778877511753253117848780935),(72,1751936540138848260),(74,194072325898302),(90,1491011),(91,115461677083684206663426110),(92,5132021612429292727807363592396825),(97,14942159953224739758086),(99,8301899612812734611484),(103,810733705034899477),(106,756691059329900678),(114,756683907134595081),(119,954862087519273109),(120,123160269340830),(130,1396163717401862163),(133,500916249433740747871160036878566971506754),(139,824251101457080452),(142,1108003720128938134),(149,344405636849627307808663921728335552880665),(150,23112671044175027227249353435565120335129660825621),(158,1753254225954763819422961832527388271059811970501207703556),(160,284510456374389121731173684360022534103182),(162,1265564827779727392),(164,1040433780048076967),(165,8523427204579471048872),(166,633901773564567407697119690909),(167,67128589932964404224782479367636090912),(169,708130115659372115451963482134),(170,626470203840213424454034014365),(171,125357210992693),(172,240188175866838092727716053004),(175,837758051981418645),(178,62870636581021727692275848),(180,626450254129021398712042291345),(182,1153060606586691772),(186,980480551227314684194674253890),(188,999917328669024391),(192,1031444175731146949),(193,279803768798001336046537932822),(211,725166955476254736),(215,981897982156111924),(225,421967749342159459622661945971799740268548),(226,9335137994715539505340),(227,626470505997975948301331644585),(233,72845344589573134576918664),(234,1265568125979009046),(240,810742502202318980),(241,871548175221081535660612313113),(242,1265559328744988697),(243,1026919682362613892),(244,1026919682631049348),(249,1324114368627269638),(254,131954348261430),(256,8194407950801318875095517702299680),(257,819750800968704134),(266,1000352270494138392211066626080),(267,307041168527758110209454997532),(273,238048428613670),(275,15089914069593136472110),(276,102266259734690),(277,96725429056282854917668884),(283,9335165022911514181800),(284,837769598330101906),(287,131957302001805),(292,1026940575633997924),(293,210015244132399),(294,6715317457704702353462),(295,131957436039345),(296,138552693194805),(297,6715326459403781218327),(299,326709458347705675429117816860507527888993),(303,314470018906806646047871598609),(310,633901771793504325789705044113),(311,72845455265533977341075596),(313,1085469776657326242),(320,138555311210682),(323,9335097462319832473769),(325,8707908163813707849909),(330,19647332212727234408218646),(331,15237506058024617959497),(337,1040448625871233172),(352,1396149423549374502),(355,9445872513896787853474),(357,549703412597448901392638066830),(358,131957435981998),(359,999917328669073543),(360,16912449621),(371,1108007568553975958),(372,12987079838376621506589),(375,2398355985748178763798),(377,1153060609002479789),(389,1720444884026351671),(393,42041541452770861791971978035911262340),(394,1080994217999245484),(395,105565935476894),(405,1000352269977598010409617891360),(406,1042470337879146586326182313991),(407,262470492295739760873408970758),(408,7379269648765816537155),(409,887298196832829572),(410,896305396087570564),(411,950348591616016516),(412,124804368744580),(418,633893309866232403139719585846),(421,38387564200831634563792928),(428,954875284611965060),(429,1026932878649892996),(430,1026937276696404100),(431,1026937276964839556),(433,1612350795918467145),(439,12027664488512367419431),(440,12027736550504854511622),(448,77380144848956864486310063),(451,963883583378350214),(452,1035941177416278150),(453,1035945575462789254),(454,1035945575865442438),(465,8523395679379461947524),(470,15053020595190753755202),(472,923326993851793540),(474,932334193106534532),(476,38387195238940657437827097),(477,986377388634980484),(478,119860593524899),(482,17678415186215854310023962796461111390268975513883868683042841),(486,4868332964281059952614886513688712),(489,12987016787981436035104),(490,9335083938325132976273),(493,108211847831768195266109472),(494,11806353092076257116189),(495,168797668150216573936684183442075429158916),(548,4685936917165254303791),(550,12618036865012607426579),(552,103367843486942513972305945),(556,122060220711062),(559,1013428127551529110),(560,70126220933327874010955926),(563,1010193228122421061514877747227),(566,1720444884026400823),(567,127008961847393),(568,11806208971389683367967),(570,123314344747336099095494722),(592,1540281106178498585),(605,554661822473859659052858130574),(606,1071984270166769830),(608,14295670931),(609,633901773896658352168423309465),(618,9335178524913900683425),(622,16980517095),(623,9445746397715132317841),(626,122060220833927),(642,31435871731111196889497625),(645,123159530176565),(646,69824827285535),(649,1139543212245287080),(651,1153060607123431581),(674,139103724904649),(679,1387199398966370324),(680,4685981958111478079561),(681,38387564200849227957657625),(682,26296534932603932728623129),(684,309519165997544756919495245870),(685,1661864000788758560),(687,13429788191944442740780),(690,1085493419445690537),(692,9445872508947844579485),(695,71637304344289428509073540),(696,864776896871931929),(697,1080994217999302828),(698,1135039063399170220),(701,14093884491596093440062),(703,1153045214363123871),(708,4990069519723467428909853051265186),(711,131957436235982),(712,131957436039342),(713,131407076245678),(734,140754468831411),(757,17181769943),(761,125356539822133),(763,34156213156237184156049425),(767,1720444884026613847),(780,12886384704),(781,8560320698775009263749),(782,9335137999664684073136),(783,1787965337157812228),(784,116561117970485),(785,1751958533056086060),(786,1823994134176776196),(787,1842008532686258180),(788,3514711),(789,10330415389651463372805),(790,154485075001366),(791,14228111413),(792,3547445),(793,1013428127618293917),(794,21763099804354644795244548),(795,3252489),(796,138550679355445),(798,3252501),(799,8560320698774472663204),(800,4685909895569302077472),(805,3514649),(806,3547417),(807,111225344864159682557190192),(809,16912465973),(811,3547421),(812,3547423),(813,10330568524683647590420),(814,3252519),(815,30830043577577798159613956),(816,1769972931565568044),(817,12876304794493026664514),(818,1783483730447679532),(819,14942340130748496445506),(820,1819512527466643500),(821,1842030525603495980),(824,138551350526005),(825,3449141),(827,12953485364),(828,34155954870289456265691158),(829,3449143),(832,16912932988),(833,119860593524904),(839,3547457),(840,3252551),(841,3318087),(842,3318109),(844,314470925933311835585707712529),(845,3481929),(846,38387453493361538668937248),(848,14610298737421724516418),(849,92368775725188),(850,1026900988382969956),(851,900800198816596040),(852,5111558447560605129192228503592985),(853,1481701871268839432),(854,3449175),(855,12986944727638752878617),(856,10330505461644010881029),(858,16912810037),(859,20605184100368234344513846969725632540),(860,954843394345042004),(863,864771401797632064),(868,1044961022799618212),(869,1134987379439861884),(871,3383655),(872,3449191),(873,8523413693780588937384),(874,8486502191235465855176),(876,4685909893919564873760),(878,80273342496894),(880,68916815457829984342179988),(881,3481969),(882,9445818456958974943392),(884,1080944183911415920),(885,9076870068535266418886),(886,963850593599782998),(887,819735405523927094),(888,3416445),(889,3416373),(890,14130714927699797540944),(891,141295700672565),(898,1040457421494231173),(915,1616862092798517342),(921,125908511531209),(922,981897982155882520),(930,34154847921514998585786385),(934,122060220833942),(939,4685896380920652816415),(954,1108007568822427798),(964,1071984270166999137),(966,1126026915805282482),(968,968391031162069127),(969,9335133492216296284308),(970,15053034108739421585474),(972,1035908187637710950),(974,1008886589873487968),(976,13208440776058035019846),(978,1035946125218201747),(980,4685968444011913281567),(982,633901773527669405504108732564),(986,9445872508950864896200),(988,1153045213155164305),(990,3468379716618840883220),(996,4422080338314117699579800034803847),(1004,1035941177416278159),(1019,119988581118654520838250505),(1024,70126147164355531113824388),(1025,70126147096801536703266948),(1033,4685896380920317272089),(1037,8892375602350102446216),(1038,1134992872366907445),(1046,4685981958111276752969),(1051,8892362091552025682056),(1053,1396163717603188767),(1055,3800421132488084480022),(1056,1031441426146336915),(1057,210560637919254),(1058,7932955736241568268438),(1059,5192923329040936208371049727074460),(1061,9445872513900076630220),(1062,1008928925903593630),(1064,9445872508401713062036),(1066,959359089875525766),(1068,8892344063958369771656),(1075,1720444884026400827),(1084,1013431975439237265),(1092,8276094665860639745236720700375072),(1099,15089828501747556081668),(1105,11806479219254303899693),(1110,1860056472676524126),(1115,12987070831177568067609),(1117,12986944723789992796192),(1119,11437373169105750794247),(1123,11806208974138932199455),(1124,11806208974138932191261),(1125,14905541226988472623148),(1126,1589788262325731348),(1127,1720444882952577055),(1128,28412966809682178847457288),(1129,12618009843414641926169),(1130,3383639),(1131,3383607),(1132,18740379517029239962648584),(1133,154485544902678),(1134,2287643980713353723924),(1135,3136239256746529644569),(1136,1400689309610598431),(1137,1720444884228038718),(1138,8486403092793753395252),(1139,8855473082259450224692),(1140,125908376854661),(1141,1540282755445891091),(1142,188574767759422),(1143,8302039248048467902494),(1144,13208620918393929523270),(1145,117658348167263),(1146,1153060608667197588),(1147,38387564200843729393082399),(1148,117659019255903),(1149,3383679),(1150,572008835561537558),(1151,819747499681521727),(1152,959382182841196677),(1153,609136625549358439172559724670),(1154,8744567407048492089396),(1155,8744711522236567945300),(1156,141304223498304),(1157,141295566454848),(1158,140754468921580),(1159,3416349),(1160,141295700901952),(1161,9224480046622218576019),(1162,64381941429492603098791988),(1163,38387564200849228897583136),(1164,1855536379099480096),(1166,14295908421),(1167,3416405),(1168,1589821251701473300),(1169,128105990357056),(1170,9335137996365948010692),(1171,8707894651363880632489),(1172,16576921686),(1173,12282396724),(1174,227055460081734),(1175,74357498236005668642955430),(1176,3514721),(1177,1589806406750928928),(1178,14130642861308592652320),(1179,1040449725517078678),(1180,524312),(1181,864791189852258327),(1182,84628017489329076144701465),(1183,4990005140191114650240935453507616),(1184,117112082899145),(1185,1253428),(1186,999917328266420359),(1187,1720444882952658999),(1188,1445725306757038142),(1189,2629943),(1190,4685765758937796493344),(1191,10470236188),(1192,117111747322004),(1193,1153054010859135136),(1194,756688860037677108),(1195,1445725306958438462),(1196,1153060609002873020),(1197,262470492037476332793191841836),(1198,125356406186036),(1199,14430150804),(1200,1080943081916342345),(1201,9445872479810987868322),(1202,1044947826982305928),(1203,1032244),(1204,9076766473647195152519),(1205,1724914395571945504),(1206,1253502),(1207,1139532766213980314),(1208,227055460081686),(1209,3579091739247999451158),(1210,34155733495849772466307094),(1211,118211795853513),(1212,38387453493357689371549721),(1213,8560226109437798293637),(1214,117111143047301),(1215,118211795779732),(1216,15033868384),(1217,1720444882482896927),(1218,9445818464106941358256),(1219,103367843513964111937658905),(1220,138555311251631),(1221,1396185707835744294),(1222,4685765761687045324832),(1223,138548666081304),(1224,10331136063448847425558),(1225,8560320698775009566884),(1226,9076816018191502762162),(1227,12282167320),(1228,945856316234855744563084771390),(1229,62870599741582824055120008),(1230,10200989720),(1231,125354526547992),(1232,1720444884228038750),(1233,314470926191642825358326612016),(1234,711652310518341665),(1235,3137895),(1236,12987016787982039588881),(1237,127008962560166),(1238,29319919527907518889558048),(1239,11806488200064138477599),(1240,3449161),(1241,257520848090832965900827885576),(1242,3137847),(1243,74357498236005667501957255),(1244,76171182117838041390874820),(1245,1540300898059345990),(1246,9224371956382870790301),(1247,9335097462319832735945),(1248,76473118411324069772697733),(1249,9076811512392852299974),(1250,1139514621251829917),(1251,1108009218089869510),(1252,2810167),(1253,118210789040275),(1255,9335160511064878760114),(1256,16913014908),(1257,116558433525784),(1258,14362878038),(1259,12987016787981905764384),(1260,100059920719903),(1261,1153045213423935648),(1262,3210048754887929675798),(1263,1153045214363574432),(1265,3468379737511575207961),(1266,140752589160529),(1267,1860056469454905382),(1268,8855473099851636269140),(1269,8855401035659521876039),(1270,17181769959),(1271,9076843046387410083975),(1272,9445872500153832145056),(1273,4685864843627962032153),(1274,5132068672287477046336167588561041),(1275,1013430327111630998),(1276,8412616116498780954676),(1277,1261090910939324436),(1278,8560329696077853819015),(1279,3547447),(1280,1135026966690889852),(1281,12080119860),(1282,1080956276055875657),(1283,99136086640987943144570948),(1284,117112082505881),(1285,10330568530181138620436),(1286,13023869734385554604100),(1287,71939277553794800009076881),(1288,609138438975003871652071530518),(1289,99139259521503217662427209),(1290,141295700902000),(1291,16912916604),(1292,1032277),(1293,15302197333),(1294,981901280825409620),(1295,15237582615368918556697),(1296,9445872513899606876357),(1297,38386530966984125564821529),(1298,15827774833589406449732),(1299,139104396050647),(1300,8744567407048491966516),(1301,16912449600),(1302,2695449),(1303,59847953106111429574983815),(1304,4685864843627156733983),(1305,1481701871268823048),(1306,2941237),(1307,810733703222796349),(1308,3449113),(1309,19647332235236435579535368),(1310,106389641527147772022104089),(1311,1108003719926571031),(1312,11437274089914821238809),(1313,99136086640987943144554504),(1314,1080994217999302821),(1315,14647012062339038109700),(1316,1720444883154198590),(1317,123314603042287727034376258),(1318,1130538760830238870),(1319,1139531116677685405),(1320,1396149973036507155),(1321,14093884489946423025695),(1322,12987079838376621940768),(1323,7674777890300112208007),(1324,117112082702493),(1325,117112082702469),(1327,140752589545632),(1328,981897982156210240),(1329,119860593524862),(1330,911193692829614180575921053776),(1331,6383334645262242160775),(1332,75868507855494476507283588),(1333,1396149973036556313),(1334,232759024105051520956086042646),(1335,176480139853886),(1336,968387732626989206),(1337,1040453574143418569),(1339,1071983720276877513),(1340,14094897809208430420000),(1341,11806488233050628382752),(1342,108312969494662),(1343,1040449725718405270),(1344,76170185763930494244798588),(1345,74356870862035935812698271),(1346,72845418376549429549342860),(1347,65894390187793823386845316),(1348,981902380337037398),(1349,968389382095954055),(1350,1724914395572043808),(1351,1589840494832894014),(1352,38387453479834795660148768),(1353,9335115446478148223133),(1354,227053312335894),(1355,257515709381282286892631638024),(1356,210022760964190),(1358,9335052420825128099997),(1359,122408425186410819356295234),(1360,119688342092277903713206338),(1361,122060220211335),(1362,9445872508951535845545),(1363,8228216242957416915008),(1364,8855446076609772716231),(1365,12987070831177568526368),(1366,29319919473846178935898120),(1367,68010268423848631332905102),(1368,968391031363379333),(1369,1044947826981871749),(1370,9076766473647598149791),(1371,8560221605838304977032),(1372,5132058759699407531524040141357188),(1373,1860056469454905366),(1374,609136625549358428175966994566),(1375,15436906723),(1376,1044949476249747589),(1377,70126110207823587592184006),(1379,959382182505652371),(1380,227057674862654),(1381,4685968444013859799072),(1382,53198639737299335484866695),(1383,1013429776952729733),(1384,7895918079571503816727),(1385,131957436063918),(1386,1396151622303997977),(1387,1067478469435760772),(1388,1396172513696210991),(1389,11806488200064943775769),(1390,626467786025566783977328902312),(1392,12618473758708697120855),(1393,9445746389468392456351),(1394,14228553896),(1395,15302197301),(1396,15302295720),(1397,16912810085),(1398,1035950524204638342),(1399,1040449724912951443),(1400,1860056472676524094),(1401,1139548160853377249),(1402,9445872513900076433581),(1403,1153060609606951141),(1404,16912810069),(1405,14228455549),(1406,16913301672),(1407,17181843687),(1408,756688860038013012),(1409,40878426356972696075192227474720342164),(1410,38387564205356127059689510),(1411,1860043277261791305),(1412,896308694622478468),(1413,14228455477),(1414,15302557864),(1415,14228455525),(1416,279805582297411222430007156758),(1417,609136020496080754009288392838),(1418,12618144956902162227225),(1419,115457101755155197662339103),(1420,10330568530181138620424),(1421,12986944724889504325663),(1423,129757876101316),(1424,959366237707739270),(1425,130857387728993),(1426,14430150852),(1427,125908377288905),(1428,139103792062689),(1429,197370860912702),(1430,1585320401457225760),(1431,1085491220154228896),(1432,1540278906014588953),(1433,118211795460249),(1434,9224480049372071608498),(1435,1396185707835744278),(1436,8892375592454497796232),(1437,17181761765),(1438,71335183677961894102401192),(1439,138003609215111),(1440,14295908485),(1441,9445872513894774448283),(1442,11437553330685716389913),(1443,7859069666459330330756),(1444,111225344864159680946511889),(1445,11806208975238779346969),(1446,10330613566177009647636),(1447,1139534415481462938),(1448,10330415389651731947542),(1449,1108003719927357575),(1450,1013429776953188487),(1451,1013428127148531847),(1452,1396163717401862169),(1453,609139043437913678975786860679),(1454,12544222866020157857817),(1455,140752589553759),(1456,38386973832966430800666646),(1457,1860034479021023257),(1458,102266796662933),(1459,548888),(1461,1153054010859307209),(1463,117111478526085),(1464,1396185707164459033),(1465,9076883578784056991945),(1466,11806425149669690941472),(1467,28412966809682178847457300),(1468,8560248627436069126277),(1469,139104999973052),(1470,8781695141208057897161),(1471,14295474323),(1472,572010483352567839),(1473,8276094660117651752209828521984032),(1474,1040449725517054102),(1475,131956697071669),(1476,17181761737),(1477,1153060609606557853),(1478,8744788132365077880980),(1479,1031441426750709908),(1480,8560329699926145007752),(1481,124809201172684),(1482,1945624865596563518),(1483,14430150789),(1484,1400689310684733502),(1485,1108003719927685270),(1486,38387564200851427920691238),(1487,314466089898014497342797111321),(1488,1153045214564442269),(1489,1108007568553951367),(1490,9445872502353392459924),(1491,10367538587771379171336),(1492,132506722246871),(1493,1153060608935633044),(1494,8560329705975069728903),(1495,9335137996365948010660),(1496,9335137999112780685444),(1497,14905446628856040955950),(1498,10330505461644010897425),(1499,1544804497015447583),(1500,1153060608667197636),(1501,1153060607123661005),(1502,188031454339094),(1503,8560320691628049768612),(1504,4685909891719199383574),(1505,1085497268072390852),(1506,69823804974946434319433862),(1507,14093884489946423287870),(1508,4685909891719199383577),(1509,8744801638765309755528),(1510,8560320698774741164228),(1511,16576921702),(1512,1585381974309847072),(1513,3468379729263694389268),(1514,1008926177124515936),(1516,954848886466486293),(1517,549710364806472495737670254724),(1518,1139536611148849264),(1519,864795044384989340),(1520,8560329705974398263431),(1521,119687567288493311217205314),(1522,15089819494548301324294),(1523,117111478493317),(1524,99135754595085519656919108),(1525,11806353092076257017881),(1526,1661898089072222270),(1527,2576145827361938065877154839117872),(1528,1013431975841890449),(1529,14905446628856175190060),(1530,140753999012041),(1531,756690507694350397),(1532,1035947774888738918),(1533,596747854320938922644857962632),(1535,8302034724656289218576),(1537,77380144857960215047700649),(1538,702630817612669013),(1539,6641507992001781465140),(1540,609139043437913678974176051366),(1541,1927610467087081566),(1542,1139543211976687761),(1543,1139548160853319905),(1544,115461677083684204045934686),(1545,9445872502350774812829),(1546,3023169),(1548,1909596068577599550),(1550,125356405858356),(1551,11806425149670294937632),(1552,139103724904617),(1553,5111761501465225093730987721425028),(1554,10330505457795518857223),(1555,1261083213888143380),(1556,70126184003803232857030790),(1557,1044962118283944007),(1558,108203546837467422882717769),(1559,1062975419631083653),(1560,1112516666678870180),(1561,1153054010859167904),(1562,56630687752199),(1563,128104446951526),(1564,13245334264205454065726),(1565,111225344864159682556985361),(1566,11806425167262682431505),(1567,837766848812695697),(1568,4169401061503622692881),(1569,1000352270494138392211066683424),(1570,591805161882311353947127013526),(1571,115457101755155197461012511),(1572,3468379716618840866835),(1573,126455917625429),(1574,8560320698774204096645),(1575,74357498236005667501695111),(1576,139104731594977),(1577,74357793388417197140197542),(1578,1026919682362613909),(1579,981897982156275784),(1580,77380587593332631719747760),(1581,8264843959344669401113),(1582,810742502202318983),(1583,139104060399804),(1584,1860056471401144375),(1585,1153045213625311391),(1586,3210012722241076404244),(1587,2150098845719558045365482201071620),(1588,1153060609606852813),(1589,11474446833129337110590),(1590,9445872513900076630225),(1591,42041541452770861791971978035911262355),(1592,1661864000788856880),(1594,1265559328208117785),(1595,29319919473864323226796049),(1596,12148080664),(1597,12148080694),(1598,8302016732800721682577),(1600,96718234970215894479134745),(1601,98967388340276),(1602,98967388323864),(1603,10330505479785952739345),(1604,10330469431197724491796),(1605,702645111263600673),(1606,6198542905763382616089),(1608,1031434828875104389),(1609,1044961022799683717),(1610,7859159740101682143365),(1611,1040457422299799716),(1612,64383048337723666600181892),(1613,8560329707623531487365),(1614,14905446628856040898589),(1615,1860056471602651158),(1616,7859218307239480049717),(1617,68010121088617062100770900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2512867,get4 s2512867 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2512867 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143c530858d15a5 0xe6c2df842d068e 0x207c151843f088a 0xae409681f98ba6) (w 0x40c5e080bb0a66 0x40c5e087c4825b 0x1e2c609433f825a 0x1eb459181810b1a)) (q (w 0x287c36084cd030a 0x17e42dd85e50886 0x2ec200874f05e2 0x182c0968497018a) (w 0xcfe09687db067e 0x7e60fc8531103d 0xcfc0fc860b0101 0x2ec0958bc1025a))) (q (q (w 0x137405c8103008a 0x21c461087cc8103 0x1f32095c081004a 0x2f04096c8210572) (w 0x20405c81030256 0x66c5da4081804a 0x4ae26e87928173 0x6ba0fcc49712e9)) (q (w 0x10b41a3878907ca 0x111429882a30b7e 0x4ac3f787e9087e 0xc44136433f8fd6) (w 0x1c2c30582f102d2 0x63c0ce87e30ede 0xcfc0fc8185033e 0x4ac3f7878f0ea2)))) (q (q (q (w 0x40c05d80250fd6 0x78a136c92b0fc2 0x182c3f18a1f0d82 0x7e43f485310bc6) (w 0x1f84081826d032e 0x4ac3f785d31256 0x78e05d80250fd6 0x1fe20fcc92b0fc1)) (q (w 0x20402281e309ba 0x27d403f8a688103 0x94a0b7c16f192a 0xf641ef41e38206) (w 0x4cc2668b2d006e 0x63c46984a10d5e 0x215c479878701fa 0x1f7a129c447117a))) (q (q (w 0x109a136c081055a 0x155403f82fb0282 0x266c0fb8bb30132 0x22410c824304d2) (w 0x189439081a502d2 0x1efc027805300b2 0x22740cf8857117a 0x2dd41e24243871e)) (q (w 0x2d6414d82fd0602 0x235434d868d0d9a 0x1924325864d11ae 0x13e412181330c86) (w 0x67c4618103117a 0x240c5694243913a 0x16fc21683471422 0x21b4151843f088a))))) (q (q (q (q (w 0x14cc15c88330486 0x1f7c081812b0ba6 0x1da405d80bf0192 0x9b440c8045018a) (w 0x24c412942438102 0x1f7a129c64b0c52 0xcfe41983118572 0x1e1c129867f1076)) (q (w 0x9b440c84dd0486 0x32404085ed113a 0x21fc02280bb0256 0x1ff4121c081004a) (w 0x18ec06840818102 0x199a048cb670122 0x2cb426682e907f6 0x5a2068c199042a))) (q (q (w 0xba40ba4169834a 0x265a0bacb2d099a 0x30ac4dd42538102 0x23ec4c5860503d6) (w 0xc1424b88d711aa 0xe64291873e84db 0x61400e801904ae 0x1b0406884cd0122)) (q (w 0x1c9413686850d2e 0x3cc0848107014a 0x14cc15c87311782 0x125c3a18b67088e) (w 0x4ac39e84010e96 0x1d1c05d80250e72 0x114129872b0e5e 0xcda00ec0810e5a)))) (q (q (q (w 0x23421f8b7f002e 0x34403887230122 0x1a1436087030e4a 0x3cc0848107014a) (w 0xc145e0826d1882 0x1cc44cb872f057e 0x1cdc2988b890c16 0x1cb45b38747003a)) (q (w 0x1cf424b87430e52 0x2ec01287390256 0x1374040874b008a 0x1161328708803b) (w 0x21404d40818fb6 0xc3408388fc811b 0xf241f2800e8137 0x3462e78890814b))) (q (q (w 0x42619b83330879 0x3c0048013077a 0x138452f87b50836 0x10f2129c60d12a6) (w 0x2eec2dd825786b6 0x4dc29384e10986 0x3144304854501c2 0x9b626e85d30256)) (q (w 0x10f21b3c42d087d 0x3143de43c5885a 0x114e081819707b3 0x110a24fc8d71075) (w 0x24007833701da 0x15ac0c083bd0026 0x2d0456b843c8887 0x15042f144a18bea)))))) (q (q (q (q (q (w 0x130e5d38134894b 0x12862d985b70941 0x6021cbc6ab072d 0x153657b8aa50bca) (w 0x18622cbc9430e55 0x4c07645998562 0x6f60de82528c33 0x106c37080090c31)) (q (w 0x254c2708a5f0f6a 0x6f60de82f1064e 0x8a2129c5bb0879 0x179c14382730702) (w 0x9ce29c85610b72 0x1b821c0c4a70ead 0x18663da88f50ace 0x95a1c5c38b07e9))) (q (q (w 0xcdc21e43f59682 0x7fc1c185188c77 0x102426b45198b1a 0x1aae05480ec8c8f) (w 0xa2a357c41509ad 0x2bdc4ac85130b72 0xfd2145c5350ac2 0x17e42b385138b76)) (q (w 0x13820dec1bd0bfa 0x17e463686e1864e 0x2eec370816c8e23 0x1c442dd83f5087a) (w 0x2b5c12941bd837a 0x3ac370c5fd0bf2 0x103c6314711851a 0x8c1f8809c8e87)))) (q (q (q (w 0x2b5c04184d70382 0x103c52f87430b52 0xbcc30c88f5088a 0x31b45dd85128107) (w 0x16a62d98c5085e7 0x10fa30cc53515ee 0x28841e24743974a 0x13a412947578bca)) (q (w 0x2ee2274c5fd0bf2 0xcda3c9c1810886 0x31a400787ad877a 0x10f45bf88e90b76) (w 0x16a23c9c1810f26 0x27922d4c5f909d2 0x31d450547e7830a 0x14843ea48358606))) (q (q (w 0x1d0241dc7db0f96 0x133a432c763032e 0x23d61fe88d38906 0x10fc09c842f00c5) (w 0x43419948fd97ce 0x2f9c47e8445021e 0x65c32d410d81be 0x196e0818804821f)) (q (w 0x2fca129c2530bf1 0x23f6191831d04c6 0x122a469c3ff11a5 0x23ec53c46638cc6) (w 0x246e06f84449207 0x25d620c840d0d05 0x292a086c1a30219 0x68e26684c908f2))))) (q (q (q (q (w 0x23f464e8301183d 0x2ecc47e49978cce 0x234c4cb499b8cce 0x27360818b509377) (w 0x278606480bf0c4d 0x264a315c62b0c49 0x743a049e58a7e 0xf2c1e484ee93eb)) (q (w 0x40c5e088b29417 0x288600483369423 0x136252ec48f1059 0x38440141bb8376) (w 0x29a60618c9c81c3 0x29d61d480430741 0xa5a43cc1b710f1 0xc145b142978af2))) (q (q (w 0x17ec522829094f3 0x30c3588624948b 0x1ac627682908187 0x20a440f882d105d) (w 0x20b43ef4a9b892e 0x99c311866c958b 0x188e63c8ae884cf 0x31ec336c10316c1)) (q (w 0x16641b287d10fbe 0x190a311cae90c46 0x188c3ea4adf960e 0x20c62846238f96) (w 0xac438884a110a2 0x188c5748517056e 0x2bfc041c6230c12 0x23fc3ef46238c0e)))) (q (q (q (w 0x17ec1e78a4491ff 0x296422285bb0b86 0x246258ec0e905ea 0x1f7c47c87c3143e) (w 0x322c223872b140a 0x7458e82a90f96 0xadc5744a058106 0x188e31187d1140a)) (q (w 0x188c00e82b10f89 0xaec3e24a058106 0x72311c623140a 0x1824095871104da) (w 0x20e3118083088e 0x15ca095c71110a1 0xab43eb426d82da 0x10ac22b46239022))) (q (q (w 0x1bae2c386ea940b 0x2302574c5310a1d 0x10f258ec89b0c22 0x2fc2070c44501c2) (w 0x172c4a14b51896a 0x229c41b886a96b3 0x133241bc89b10fa 0x12c1014b638342)) (q (w 0x51a5b3c5110a1e 0x5dc05882c902c2 0x10a20bbc5f90163 0x2da61d983b70f6a) (w 0x2da42108b2718d9 0x2dd62168b6d8bca 0x169c51385cd1105 0xecc1db8429181e))))))) (q (q (q (q (q (q (w 0x167a5d2c5e50bea 0xc141908ba7982a 0x2214404857904ca 0x24a4411888b0e2e) (w 0x31b45fa85d50bae 0x155c1fb8b890842 0x2da44374bb58bea 0x10a45d285a7144e)) (q (w 0x17d41d983b7176a 0x40c4034ba58bca 0x147c1b285d7072e 0x16448388750bc6) (w 0x13742d387390e2a 0x10a45b4885b0b2a 0xfdc2f683b3076e 0x15e45d3831e920f))) (q (q (w 0x21ec43f830504ca 0x201c410871510ea 0x2fd42db85d716da 0x241c5c4842118da) (w 0xb4c2ab8ba5004a 0x6142f285f90bea 0x6b40d984d707ee 0x212a18fc4db0362)) (q (w 0xe22483c5e50766 0x2c40a384590016 0x2d3a058c5f90592 0x51e2f284db1686) (w 0x1dd25a1c2a50a21 0x2c605885d902ee 0xedc0584177969e 0x2d3c18f84db0bca)))) (q (q (q (w 0xc9c5d240b1828e 0x17942fc8185084a 0x1b9c3478ada828f 0x223c29085790b3a) (w 0x6fc59d8823110a 0x51c21485731116 0x17d41698557047a 0x1dec39d885d0bf2)) (q (w 0x17941d983b70162 0xc7c26b83f709b6 0xc9c2fc4147804a 0x6fe2118185176a) (w 0x135c26d85e5028e 0x17940df4147804a 0x6fe01284d709b6 0x5dc212c2bd0f9d))) (q (q (w 0x940a381b5037e 0xc7c26d85e5076e 0x11cc164815e828f 0x57e2f2842d087e) (w 0x169c636853d0f99 0x5de2fa84d70bc6 0x129c083836514d9 0x201c43a813b061a)) (q (w 0x175c2e9847310fe 0x21bc42d81770b6e 0x2c42fc815f0ef2 0xc7c26d81850bca) (w 0xacc3e640b1828e 0x58419381c105f2 0xc7c26d84730592 0x2bd40a3842316ea))))) (q (q (q (q (w 0x135c05884210766 0x2fd20a3c5e50bf2 0x179463681470b6e 0x2c626b80b10842) (w 0xc1418e8a790d09 0x7340e785c4828f 0x1e1c463881882bf 0x12b405841619066)) (q (w 0x1fac01287ec82ef 0xace2e8886e837f 0xc7e38a805910b5 0x115a0dec60f0379) (w 0x2e5c64c45a786e6 0x12c4323460f8856 0x231e01287ce8dcf 0xcda2d3c4b10b4d))) (q (q (w 0x231c3e64a6d9582 0x2a240128a1c918f 0x30c42df845694f3 0x3c1c44ac189e6) (w 0x10743414af587c2 0xef41998b24969f 0x2b3c50e800f0026 0x2eec2144acf883a)) (q (w 0x137e25884de96d3 0x1f0a526c5b31499 0x15f43024b6d8572 0x14845f44b758936) (w 0x2e9e2298938974b 0x660998019025d 0x2ed60f8836d0a09 0x189a5dcc30505dd)))) (q (q (q (w 0x235c51c8a510032 0x84a313c6850d12 0x2f5e0ed84f30046 0x174c27185270a1d) (w 0x2fc60c0843c97d3 0x2ff619a833708ad 0x2bfa600c2bd0d45 0x944034c178c22)) (q (w 0x1b6c2af4c1b9012 0x29bc18e455f8cd6 0x307e16e8b808db7 0x1b02610c52709e5) (w 0xd940c14b07960e 0x30ae2e788728307 0x30c606281d51911 0x318e0e581cf0a29))) (q (q (w 0x2002639c5330f81 0x4460048018a6a 0x1a8a600c00d000e 0x14f43514c758a66) (w 0x31fe2e7801498f3 0x1ca2647c5cf0d49 0x107426c47299802 0x13d62b584f4992b)) (q (w 0xda60f883690a0d 0x73c0e485371325 0x32662e887a28a0f 0x1b22652c5c70d49) (w 0x2dd2364c1cf0392 0x30621b1c363134e 0xad43c74c19860a 0x13341e384651336)))))) (q (q (q (q (q (w 0x1bfc347893113ae 0x1b8c2ce88e30e02 0xc143d9879b1832 0x67c20085790f16) (w 0x193a232c5210e52 0xd8c232455b8ab6 0xc142bc855b04c2 0xd8e2908729033e)) (q (w 0x119627886c90ae9 0x3400382ad0ddd 0x2a7c465479b8022 0x1fde3fb81348f67) (w 0x1bbc4cdc2ad0d45 0x34003801106c6 0x2a7e24b87be86c7 0x1c3cc83630f7d))) (q (q (w 0x14421b1c00d0022 0x34003801118ea 0x31d260cc1cf0396 0x329e00680070022) (w 0x306465382cd18c5 0x2a7c37685d506c6 0x3400380110b2a 0x18143df4363843e)) (q (w 0x2a7e2e98c190aee 0x2a7c3cc857b0f7d 0xd8c26686c111f6 0x100400680070022) (w 0x1a8a1b1c729033e 0x1c0088a9f856a 0x1daa60cc78f001a 0xc1418486ef1506)))) (q (q (q (w 0x3400381cd0022 0x7363df82fb0396 0x1dae1b187b10ba6 0x1ec43b58bc50d45) (w 0x72c00680070022 0x1efa3b5c38f039e 0x7323b5c76b0aa2 0x1c3b586ed0baa)) (q (w 0x7361b1800d0022 0x11921b1c2b90f15 0x31e40e781c90436 0x248426344658f5e) (w 0x57c1db82808ed7 0x10ac11285d50daa 0x7341b187969243 0x140c1b78500839b))) (q (q (w 0x14ec4c98c9886df 0x1e7c0e781c90f5e 0x1bb20e6c5cf039a 0x264c3d180250bd6) (w 0x7360e68c188a03 0x3400380110a01 0x72629d81cf0392 0xa02280c5c70f75)) (q (w 0x57c1128921095a 0x26aa0afc5d50856 0x140e2e985271812 0x73c0e5859518a5) (w 0x13820e5c5d3043e 0x72a3d1c16d02ce 0x34003801118ea 0x165428084648397))))) (q (q (q (q (w 0x119600680070022 0x1e4c17c816714bd 0x152427487570e86 0x18242eb82a918a2) (w 0x1d0c14685a889d3 0x136a095c6090256 0x59c3df87a714ba 0x16a429e80ed0bd6)) (q (w 0x1e6439481290e86 0x3400380110396 0x11941c7812b0c12 0x14062ca81cd0f56) (w 0x3b427081670dc1 0xafa370c85105e6 0x4ac370850109d2 0x4410d8595071e))) (q (q (w 0x1ca40948225000e 0x119430481cb06c6 0x94a095c1cd0f56 0x31fa0e5c5fd04da) (w 0x1a9442881cb051a 0x1654095879f0392 0x3400380110436 0x7343d584650c12)) (q (w 0x1c00680151932 0x1c0088a9f0022 0xd4098412b801a 0x72e2ea84568393) (w 0x1c040e6c9ff166d 0x9b62e886b8844b 0x521b1c67b0531 0x123c5fe4465856a)))) (q (q (q (w 0x143a274c5d50256 0x15ec2bb87990a66 0x4ac19a83390c0a 0x117407983628a03) (w 0x13a428086fb0baa 0x266c37783050d46 0x4ac19b83350baa 0x210c2bd44e98dba)) (q (w 0x30406586248a03 0x143c12a85908183 0x1a441b7467b8a2a 0xae453046b98d42) (w 0xec41dd83b509d2 0x180a1d8c6a30256 0x1b2a274c0f31086 0x14c455e47ab8b8e))) (q (q (w 0x24862e586ca8f5f 0x1194136812b0211 0x9b62e987ae8213 0x72084c1090d45) (w 0x12c45d14465857a 0x266e2568ba28f5f 0x23252ecbcd1371 0xdd4561408d80c2)) (q (w 0x10745314bc58a62 0x2f8c2254bcd8822 0x246048861f0206 0x133a604c5c71151) (w 0x13ac0f344818902 0xd340f344eb805a 0x111260cc43d1682 0x13ae275853b18aa)))))))) (q (q (q (q (q (q (q (w 0x200a4bec02d12f9 0x30642758c55869a 0x2620f3c97d03ce 0x13ba04cc0a307ce) (w 0x2e3a275c5350ac6 0x12dc3ba4c1998aa 0x31d62e788a898ab 0x2852488c5cb1221)) (q (w 0x7540974c7f8b96 0x23145c685f483ab 0x16cc2e785cb1152 0xd3463a4b8d8b6e) (w 0x2ec0ea886d087a 0x2f3c40c8103171a 0x1d2c2db85d71252 0x2f3e10685e2971b))) (q (q (w 0x14c0f8862d0265 0x7bc18089dc8c5b 0x2e345e743018206 0x2f3e15c8832971b) (w 0x66c5e74c99833e 0x13842578bcd0e42 0x326444e818509b6 0x24445c6c74b171a)) (q (w 0x1bda488c7df12da 0x1bdc5c64bcd833e 0x46408f86dc8def 0xb401484409933) (w 0x31d44b34ca78856 0xffc2ae859e9953 0xa6c598809109fe 0x1a2c46b88d50dc6)))) (q (q (q (w 0x2fcc47e82630d0a 0x744598c350c4a 0x31406488c5142a 0x22f414285cb017e) (w 0x1d2c2aa828310ae 0x189447e8c7e8123 0x4cc00c80bf117e 0x235c3258687025e)) (q (w 0x24433786750de6 0x3cc64c888f0123 0xa6e3a58857117a 0x215c45e81030121) (w 0x12dc5f840918e96 0x223c215874d0972 0x2f340e8829b0122 0x244437b874b171a))) (q (q (w 0x76c156881912da 0x21fc4b387df1952 0xa6e25c81808123 0x32643a68a4f087a) (w 0x75443643ff8856 0x10fc21e80bb069a 0x7541bb886c89ff 0x111404780bb009a)) (q (w 0x82c2b584ed14c6 0x16ec21685fb040a 0x40c5bf86dd09fe 0xab440c83ff111e) (w 0x324633404d83b6 0x18b40ea8301017e 0xe92047c10306ca 0x13436e803f0092))))) (q (q (q (q (w 0x23c436834d16fe 0xffc447801d1166 0xb7c16e88c50ed2 0xab440c809105a6) (w 0x2f3465481db0a7a 0x215c45e8b8d1222 0x25b43a587df0506 0x2c62026c87f12ce)) (q (w 0x2fc06486430c6a 0x20d424f8c410062 0x2dfc40c89d90dba 0x22cc58882ad12fa) (w 0x215c07e8499003a 0x28543a5818d0506 0x23e304889d0bda 0xe4a048c73318e9))) (q (q (w 0x19344d8812f147e 0x100426686cd0d8a 0x2ec048886d0a42 0x10ac21e833b12be) (w 0xfbc10c85908123 0xe144d584bd03d2 0x123c04888b30a66 0x2dfc36e84e516a6)) (q (w 0x223c494842b194e 0x181c50a889d011e 0x6342f682830c12 0x8342f5408f8e96) (w 0x17e42d985e28123 0x20644ec855505a6 0x244447820d055a 0x2f3c3a5818d011e)))) (q (q (q (w 0x194c3c3896d0fbe 0x1a1c1568160811f 0x20cc16e82850de6 0x61c06281d10572) (w 0x23c3b487870e96 0x259c3ef896d009a 0xfbc22b404d90fe 0x1162047c5d90a1e)) (q (w 0x4ca048c3eb07de 0x2af201cc0530072 0xdfc4e140bf989e 0x10bc56341618bb2) (w 0x14cc3d286e0830f 0xafc30485eb0a86 0x824039420d972e 0x2c049809d054e))) (q (q (w 0x2f7c0e08233062e 0x179c0b382f90c1e 0x17d42fe85bd09c2 0xebc5cb8ad7087e) (w 0x2c941fa83d10792 0x8342ee845b0966 0x1dd2039c42b037a 0x184426b4093895a)) (q (w 0x138c610420d881e 0xa9e25b81808467 0xea2180c96d0e95 0x150451343178b56) (w 0xffe08c876e87eb 0x12661bc801d0fd9 0x123c24e83ff0e99 0x1ff43f083050d3a)))))) (q (q (q (q (q (w 0x67c5f082ad002a 0x742bb87e30fda 0x2c8c2718c9b0572 0x14843f887c10fe6) (w 0x146c39684010a46 0x2a1c1b9800887ff 0x11c0598a6c89ff 0x19ec048808f07ca)) (q (w 0x175459184e31356 0xf945e240b386f2 0x1556574867b075e 0x1a14266859b17d5) (w 0x123c0798abb012a 0x15542df8457126e 0x1cb43f0819f060a 0x2cc3e08943055a))) (q (q (w 0x146c2ca878f06f2 0x2a422aec7fd0baa 0x5622cdc69d0b36 0x4ec23f802f00ea) (w 0x25bc3a880ef019e 0x15ac1fb84ff149e 0x1bc61781db0752 0x2e8c08c83b106a2)) (q (w 0x6fc3c7845708b6 0x13fc560402f8fd6 0xcdc4df835103b6 0x25142df84310866) (w 0x123c24e876f005e 0x1f840cf83050b36 0x250c3f882ad0e5a 0x1fcc473851d0f82)))) (q (q (q (w 0x1ff43f787e30aba 0x17542f186090c16 0x146c2ca878f037e 0x15dc1828a90805f) (w 0x12f4132819b0ffa 0x1cb403882090e16 0x1f8415c87e3057a 0x60203ac379055a)) (q (w 0x2b45cd878d08d6 0x10fc21585d30152 0x10ac5f08015164a 0x1f02077cc9b09c6) (w 0x5664ae813b8a7a 0x157620e8411035d 0x1faa2cfc5470f81 0x151c2f145ab8b9a))) (q (q (w 0x17364a1872c8b7b 0x4cc00c8c3d0c69 0x1f8439680fb14a2 0x1f943e082ad057a) (w 0x1b443d0803b0c6b 0x1bec34789ff0c9a 0x1fcc6238b9d0e02 0x10dc0df83f50ff2)) (q (w 0xc2424e87fb0fd2 0xa943f0403b8ffa 0x15dc34284bd1576 0x3cc18487a90642) (w 0xe9c04a8bd08cdf 0x9943e0870b00e2 0x15542df845d0cde 0x139c01d853106f2))))) (q (q (q (q (w 0x6fc1fa87f90baa 0x12743fd87e9086e 0x290201dc7fd0612 0xab439687e103e2) (w 0x19343e089430c6a 0x311c380868f13fe 0x1fc429d80b30fe6 0x1fe43c783090076)) (q (w 0x1fa421b81bf07ea 0x64c3fe849d0ff6 0x2caa01dc6770fc6 0xf6c35c41f1860a) (w 0x2b24360463587a6 0x7c418286d90c6a 0x1fd43f287f311ce 0xfd43fc802f004a))) (q (q (w 0x1f043fe82ad0fc2 0x1fec21b81bf0fd2 0xec4035870a805f 0x12dc08c8c41035e) (w 0x11744b48ab5091e 0x2cc2aa85bf08ae 0x1f84182802f06f2 0x1e3c3e082ad0a8e)) (q (w 0xfd43fc85d50ffa 0x1fec3f48437037e 0x1732017c03b0ede 0xbe501802f033e) (w 0x1fbc304859f0bc5 0x10dc0df85d5005e 0x1172017c7e90ff6 0x25dc17384b709fe)))) (q (q (q (w 0x181c252403b8856 0x1fbc3378a7e80d7 0x151429884990fda 0x1fa43fe87fb003a) (w 0x1cb40c6802f0fd6 0x1c044ff8a6a8167 0xb9e2bc830514a6 0x25a408c8b410029)) (q (w 0x10ac2ea878f0076 0x15cc11d82128077 0x2a41dd8c5f03f6 0xf8c1a7895f097e) (w 0x1d41d3825d074a 0x12645398a7f0166 0x1e3c27382e70fe6 0xb4c1fa87f912ee))) (q (q (w 0x127455d8685063a 0xc1401d876f01f6 0x67c3fe82ad0fc2 0x31443f782bd0e5a) (w 0x1f042a387fb0baa 0x1f8c01787eb0fd2 0x13fc1d240758cee 0x1c43f8834d078a)) (q (w 0x1a1461e870b00ea 0xec3b780fb1576 0x1f8c3f7872d060a 0x19dc62882bd0ff2) (w 0x1e3c2ea83f512ee 0x151c3f587fd0ff6 0xbc3e082ad0fc2 0x26c3f0403b8fd2))))))) (q (q (q (q (q (q (w 0x1fb425387c1055a 0x1d63b787fd0076 0x2c9c4778b6b1095 0x178c2d985b71282) (w 0xbc3f587fb0c12 0x5c43f487c10a8e 0xee43f1402f80ea 0x1d615e82b90e5a)) (q (w 0x1fcc15687e10ffa 0x1fec01d87ed08ca 0xbe01787ef0f82 0x11943f080750fe5) (w 0x1ff43fd87c1055a 0x1d62a18a268077 0x1dbc08c8b410669 0x12745d1874d08ae))) (q (q (w 0x1e3c0cf869d091e 0x1fb421585d50ffa 0x26e01784010076 0x13e43fe88e7190a) (w 0xae43f180750ff2 0x2ce3fd803b0fda 0x2cc173c3051905 0x2ce3fe82b90fc6)) (q (w 0xd8a173c2e70ff9 0x1c0437d864d0fee 0x7c41b48be50c02 0x126c23a85210fc2) (w 0x15e434e847b1542 0xab43fa87e50802 0x1fac3fe802f05ce 0x1b021b4cc850166)))) (q (q (q (w 0x119620084cf15e2 0xb9c01787fd06d2 0x12660cf8c8486d3 0x16bc4c28413035d) (w 0x1fc20f826e8aab 0x9be0d2858b035e 0x164c25c808b0595 0x9d40d2855504de)) (q (w 0x181c3c785688597 0x71460e45738ff6 0x1b34347831d05a6 0x1fec3f5838f099e) (w 0x321a2cfc02f0806 0x3fc23a864d17ca 0xe6454b849b0d3e 0xe6620180591366))) (q (q (w 0x16be19d8aa513f1 0x2a942d883c9035d 0x147c3f88905029a 0x9ac2cf85af0732) (w 0x293c165870b0ae6 0x13e43fa87e50f1e 0xbc1c780b30fd6 0x150c17387fd0632)) (q (w 0xaf439682ad0fc2 0x12641b487f90c0e 0x53601d87ed0ff6 0x4cc097805307bd) (w 0x2cb432183f90032 0x25455d84cd0992 0x1c2a165c49d01f6 0xfdc201861d04de))))) (q (q (q (q (w 0xec3f68a4f005e 0x9bc2aa45738ff6 0x192434d839484df 0xe6446c813309fa) (w 0x15cc137870b00b2 0x1e3c2b485af04d6 0x5340798a4f0a86 0xaf439682cb0ede)) (q (w 0x1fe415687e10c0e 0x1fac36c87fb06d2 0xb9c01d87ed0932 0x1ff4017838f0166) (w 0x1fe21ccc7e50fea 0xb9c24c83690b3e 0x164a1ccc3990166 0x1e42aa826f150a))) (q (q (w 0xe643858275034a 0x53408c811f002a 0x1dbc2a184f9149e 0x181c15e872d0596) (w 0xda43fc82ad0fc2 0x12643f586d90ff6 0x2cc173803b0fda 0x1f943fa87fd005e)) (q (w 0x104c4238c1c802b 0x107c62c40798fd6 0x53403c81ae829b 0x2f7c2c9407984ea) (w 0x1e41db85fd0b5a 0x321a03cc4f904ea 0x1c2c0a2c403028a 0x33c23f8a2900f2)))) (q (q (q (w 0xaf439680150ea2 0xda43fc86070a86 0x1fac3fd83190932 0x1f8a00ac02f0166) (w 0x1fc200ac0150572 0x100459184bd1426 0xe4453240798fd6 0x4d45ae833b13f2)) (q (w 0x1b1c326891f0dc6 0x11fc4eb86cd0d86 0x1f8c24c838f019e 0x100400a87f30572) (w 0x2ce0948751005e 0x23ec3638a491375 0x1a7c34b869b0d1e 0xcec49f83610726))) (q (q (w 0xc1404d857d164a 0x10ac1ff82ad0fc2 0x1f9409480b30fd6 0x12643fe85d50fea) (w 0x1fb43fd82b90fc6 0x1d4401784010076 0x26e3fc82bd0e5a 0x133c1e98b7507bd)) (q (w 0x192c4988701169a 0x19fc4ff805300ae 0x1b64200829d11b2 0xf4c55040b3860a) (w 0x98410b40cf899a 0x2fac18e82c104c6 0xe5210bc68f13fe 0x291c197837100ae)))))) (q (q (q (q (q (w 0x1c040678b750d22 0x3dc10b869f0d9a 0x1fd43f280b301fe 0x2ce18286d90802) (w 0x6943f580ef02dd 0x1dbc05d80cb0746 0x64535813501e6 0xb4c32f801700ae)) (q (w 0x294401c870b04c2 0x85c61e8beb063a 0x1e3c34789ff0c9a 0xbc1c787f50fca) (w 0x1fe415e872d0932 0xec3f6809b02a2 0xab43f083050a66 0x543f982b90fc6))) (q (q (w 0xec201cc7fd0ff6 0x10ac5bf84e51682 0x47c08c8bfc8197 0x15dc03c40cf8746) (w 0x1fac059846d03d6 0x1c04266848f0196 0x1f8401c869f0d9a 0x14cc04d8151055a)) (q (w 0xae43f184990ffa 0x543f982bd0e5a 0x1fe4200803b0fda 0x1fcc2998a27005e) (w 0xec3f687fb002a 0xe600180ec802b 0x1aaa00ac0150f81 0x1cc5d586e101b2)))) (q (q (q (w 0x16ac01dc609172e 0x250c3fd838f00ea 0xbc27380150fde 0x2d7c41640738f82) (w 0x31442a187f905e6 0x1cc3f681bf0942 0xe3c3fe84e70f82 0x1fbc3fd8609005e)) (q (w 0x99434c4073802a 0x1574193870b0fc6 0x123c05884d709b6 0x18642d487f9105a) (w 0xbc3fe87ed037e 0x250c39687fb0c12 0x1cc3f880150fde 0x175409d85e2805f))) (q (q (w 0x182403987f1005e 0xbe3fd80150fde 0x27b2039c1b709c1 0x182401787f318e6) (w 0x563fd80150fde 0x2ea2017c7f10b8e 0x62c54b40758a86 0x6344d74079880a)) (q (w 0x2ce0ac80148137 0x52065c5c90029 0x11ac2e240ef80f6 0x4ee05480ad08b6) (w 0x138c2ec842b087e 0x5be2b18bc282b3 0x266c21f8b41180d 0x10ac0b08bf10126))))) (q (q (q (q (w 0x14c30f418b8bb2 0x4443ba41bf80ae 0x175450242178baa 0xedc25686d484df) (w 0xa5e14b87fc8583 0x1fc2165cb2712b9 0x148428e87e9164e 0xedc1658426864f)) (q (w 0xcbe2ca842d0766 0x23941c982970d2d 0xb2c3f482c10fda 0xf1419d84f907ee) (w 0x10b41978327085a 0x181214bc0150fd6 0x6ba160c49d0612 0x13320d7c4b70972))) (q (q (w 0x1452165c49d031e 0xde4271852904aa 0xc9e2c785910bb2 0x18d2031c06d00c5) (w 0x244507406d94aa 0xda61d7884c865f 0xdc624d83f9098d 0xe46271852b17c1)) (q (w 0x2e121c9c30d0d39 0x2cc2f54399870a 0x185c0c5895c8167 0x542f680b30cee) (w 0xc14421846c8317 0x3cc15687e10747 0x19dc3f1874d0f82 0x25720c5c18b11ce)))) (q (q (q (w 0x62c25684b117e2 0x17b433b842b0c2e 0x24520c5c0b3002a 0x2a419a43b181ce) (w 0xf4e13784e50e9a 0x1b0447d894703f1 0x19dc3f1819f0992 0x3d402b813c83f3)) (q (w 0x2b6c0978135045a 0x193432c8a7b0136 0xec438080310d1e 0x11dc18487510c06) (w 0x6bc0fc876f090a 0xf4c05d8353091e 0x1fa45a0895f087a 0x1fd43f2802f0e66))) (q (q (w 0x67c00a842b0f1e 0x2cc0c586110fde 0x19dc3f189430e5a 0xe60058038805f) (w 0xae21e802b08e5 0x25fa059caa102e9 0xf4c4af40f586ae 0x136209ec42b1682)) (q (w 0xc14190418b836e 0x7e62918b48835f 0x8b6271852b050d 0xf7e01383d106b1) (w 0xffe62389a70f41 0x107e3ee82bd0e91 0x82c28a839d0465 0x174c271853b0412))))))))) (q (q (q (q (q (q (q (q (w 0x11ae20c808c873b 0x170c1b088f11505 0x11ce090845b08b2 0x1ee223bc8371181) (w 0x173c3fd4499836e 0xeac24444e5942e 0xdf44db43ab891a 0x10d44ca44898bb6)) (q (w 0x13c411e8290891b 0x186c19941dd83ba 0x424374423d89e6 0x8f611e81df0523) (w 0x13f62ed8385136d 0x273a291c12b0f6d 0xd5427a45558862 0x2aba27ac1df0012))) (q (q (w 0x2a420a1c143095e 0x9439d44a7894e 0x60427745738e72 0x163e2e5888c8afb) (w 0x22322cfc5cb10d5 0x1f3a2d5c86f0b92 0x15bc11945af803a 0x149c27181810afa)) (q (w 0xb3411082808adf 0xa4429783a48bb7 0xa72297c3350666 0x291c30f80d30392) (w 0x40c4ee40d38c7a 0x4ae0958bdc8393 0x326a283c5070a45 0x12dc10b452b8a56)))) (q (q (q (w 0xec607483b0842f 0x16a230cc6090e85 0x174c57445a98c12 0x149629286ea8c37) (w 0x2eaa30ec4311335 0x4ac13946358c12 0x9ce2088ace8257 0x23a2afc54b0abd)) (q (w 0x1764067408f86fe 0x12862ef84a0819f 0x1ada281c4e30a05 0x6740a243c18782) (w 0x177e5cd8b02828b 0x1e20a0c3e70281 0x3fc316407980b2 0x5be1a4816e87cf))) (q (q (w 0xe4a316c0090521 0x944394393893a 0xff445d463d9106 0x19be2e588b08cbf) (w 0x19d6294835109e5 0x17642718529125d 0x3c1c185248a53 0x13ae2e984e309d6)) (q (w 0x315a235c07f08d5 0x17f2292c411083a 0x2a3423645d98c1a 0x2ea2345c195060a) (w 0x10745fc46918a6a 0x277c26f84e10d2f 0x1d5c3c9469f836e 0x1adc60686e08d6f))))) (q (q (q (q (w 0x297c15f85d70bc6 0x2dfc06f80e70932 0x1a7c442802510ea 0x9ca34fc1b70c12) (w 0x9ce0db84e113be 0x94442860913bd 0x104434b46b7836e 0x1a5c30484e08d2f)) (q (w 0x199235bc1b70d6e 0x12c426c46b9837e 0x7d410946c38822 0x1a7c2768c3f00be) (w 0x1d5c5c585f505da 0xf141dd85a91826 0x1a5c17980e70bca 0x145c6068b7f1756))) (q (q (w 0x21d430484e10932 0xbb63d881b70d6e 0x20a416989f30e81 0x17e445987811412) (w 0x179425784691716 0x182452f84db17f2 0xeee442802510ea 0xbcc31a81670b51)) (q (w 0x2c45fc8409081e 0x18245dd83bb09a6 0xeee442802510ea 0x16cc1ad85bd0fa9) (w 0x2dec12985a902da 0xeec27080e702ce 0x221401288750c12 0x20c61b85e28777)))) (q (q (q (w 0x18642db859500d6 0x18241dd843f0c6a 0xeee442802510ea 0x12c45fc8bbb0f45) (w 0x1ec4592813d12be 0x11a61dd860902ee 0x126640782ad0fa9 0x26c34288fb128e)) (q (w 0x22bc26b8265091e 0x26e30485670796 0x1b9c26b8af50395 0x312a0e5cbf90962) (w 0x11a6234887505ea 0x20a43c0809b0e81 0x27c40dc81a9036a 0x17f42dd88b30396))) (q (q (w 0x18240bb846916f6 0x26e1dd82ed0e36 0x2cfc22b84150711 0x16ec2d983af09ae) (w 0x72e18484a68373 0x1e12176c2b70029 0x2d145b8888d0966 0x19fc3148bbc8777)) (q (w 0xeee3a483bb0206 0xd4c234c5cf114d 0x21f2253c42b087a 0x1e1450084a711be) (w 0x129e25984ad0962 0x20fa269c5411751 0x1eec09e45bd860a 0x107c15a87fb094e)))))) (q (q (q (q (q (w 0xab440b82b91062 0xad43fd82510fba 0x9940d744a78fba 0x10b44c845f58336) (w 0x136420e84111402 0x24f440e887d036e 0x1fec15c883105de 0x223420f8103056a)) (q (w 0x1f741568817094e 0x22c40a480b68d2f 0x17a43658ba514ce 0xf144de8b410676) (w 0x10444358a01085a 0x17841fb841d0846 0x1a6c26d84d916fe 0x6144ff87010cfa))) (q (q (w 0x6543b3818d0f0a 0x1a142fa871f0d2e 0x2d1433f864b11ae 0x129c44682bd0776) (w 0x107c1568817060a 0x9443ee82b91062 0x23143ee82b50ff6 0x1d9c5d08784816f)) (q (w 0x27920a4cc31130e 0x139445384770416 0x19fc314814910d6 0x231445883bb168a) (w 0x21f42f189ed0b6a 0x1fec15c8831057a 0x129c4468103056a 0x2c741568817083e)))) (q (q (q (w 0x2dc4608543098a 0xad43fd85d10fba 0xac400a40b78fba 0x16dc2938abc8293) (w 0x1b3448143bb8b7e 0x308a23bc6430c9a 0x19ec55e83af0006 0xe1c55e44a789c6)) (q (w 0x22c42a8886a89cb 0x16ec2e18a448bd3 0x3a417a843f12a2 0x19f61bb83a685eb) (w 0x120234bc48f128d 0x125424883ad1496 0xb6417744819112 0x24c4313848085b3))) (q (q (w 0xa5434681ed0c4f 0x67c081826117d6 0x40c313868c83db 0x642e480d28c4f) (w 0x1b344ff864d020a 0x199433582e50902 0x67c16c88a3063a 0x1f8c3f081ed0206)) (q (w 0x1fd43f280150cee 0x1a24196862681a7 0x1fd40cf80d30d0a 0x19dc3f180150fca) (w 0x722069c7e10206 0x40c0998035006e 0x41201ac10311b6 0x16c0f9844d1392))))) (q (q (q (q (w 0x199431b865d0c3e 0x1a14190826504c2 0x4cc16c87e5152a 0x1fd401a88db0032) (w 0x1f8c17187e10206 0x157201bc0150cee 0x123c21f84d9085a 0x187c06088eb0fd6)) (q (w 0x19943348629036e 0x994130867f0e16 0xb8c01b8295053a 0x6416c87e5146e) (w 0xd446d812f0176 0x5406987ef0fea 0x19dc3f187e10206 0x40c33b87e305de))) (q (q (w 0x26ac1ad40198fc2 0xf1402480470fe6 0x10742ae8143052e 0xc21b84d90846) (w 0xd9c2ae4035810a 0xd601a84d90762 0x1ff401a848f1025 0x1dbc3a880cb0fd6)) (q (w 0x66c0c681950e16 0x34c3f78019030a 0x24ac33b87e30fc2 0x1f8a00cc9430e5a) (w 0x1f0400c867705ce 0xd620283968033 0x6a40c28a371771 0x1434247876f09b6)))) (q (q (q (w 0x1f843fe81031026 0x19dc3f18015055a 0x1fe430889430e5a 0x1ea00cc7c10032) (w 0x643f687fd005e 0xbc0774015802a 0x79c5df40198ffa 0x2f243fe402f887a)) (q (w 0x643f682ad0fc2 0x19dc3f180150fde 0x19a00ac5cd0f82 0x3fc612401981ba) (w 0x11e1f687d8806f 0x2a22024c3bd09fd 0x2a2202dc3cb07c2 0x2a02033c9db0afe))) (q (q (w 0x3dc0e1407b81b6 0x32e0c2817e8183 0x34e30e87af001d 0x229a06dc47f10f9) (w 0x12dc12440dd8b96 0x174400a40ef8972 0x50e2e58014820b 0x29820bfc1130731)) (q (w 0x3a44a8843f085a 0x942e482d08337 0x79e15c87da8393 0x520f6c2d110f9) (w 0x174443d41f38562 0x39c06c82908493 0xa762e581ec852f 0x2c2a16cc8c703d9))))))) (q (q (q (q (q (q (w 0xa440042e78572 0x15041a68b8f1326 0x16d42db8ae7065b 0xae41738613094a) (w 0x1f2c0f9828303ce 0x172c05b41e78572 0xec64708b7083e7 0xfb65b889b5119d)) (q (w 0xa421bbc3770741 0x13fa091c1230236 0x177408d89cb0126 0xef42568b6a8237) (w 0x1d6a1dec42b0b4e 0x1642211c47d090a 0xa1c31c444d8c26 0xad400a852709c6))) (q (q (w 0x13c41a98574850f 0x120629384e30466 0x205c252c2b50285 0x2dfc221857c8abb) (w 0x20245f0810902b2 0x14441f5855d003a 0x138c2e982051356 0x205415a82bd0a4e)) (q (w 0x2b42e244438a56 0x2f84215895f0212 0x12042f8801d1012 0x174c295844309e2) (w 0xaf459d852709c6 0x2b640a8287056a 0x2b4143c5d1100d 0x18e2056c2b5002a)))) (q (q (q (w 0xad400a80ad0c0e 0xa3c22240ad9676 0xe62221cc97069a 0x1f0a2aec385017e) (w 0x86459e40ad815a 0xaa40a145cd8b22 0x123624680128c4f 0x1a0231bc2af0e71)) (q (w 0x15d459e465d8c4e 0x845c888c68cd3 0x197429383510cea 0x2bbc463467589c6) (w 0x122432e86750522 0x122615684e30a4e 0x19d633d82a50121 0x138c3c485d30a2a))) (q (q (w 0xb043b646778a4e 0x133436088fb0fbe 0x123c4d287cb0802 0x1554150877518aa) (w 0x2cf42b583130012 0x19dc1bf82cd0432 0x138c3c485770ba6 0xaa4156865d0a4e)) (q (w 0x197424482ad118e 0xb0415687da8583 0xb0605682af015a 0xa42244c2ad0f9d) (w 0x2cf42f889131926 0x10ac04785910432 0xaa415685eb09fa 0x19de2e984e30a4e))))) (q (q (q (q (w 0xaa432e801d0911 0x1e2416082af0cee 0x2b432e852709c6 0x181c156828a8583) (w 0xb06056865d0582 0x29f413e84330f19 0x9f629384e309fa 0xaac16082ad0f89)) (q (w 0x7cc30b42c1815a 0xaa400a82ab1676 0x5de30481768913 0x7842b580090fa2) (w 0x8cc1548b1f0476 0x143a11dc48906fe 0x174c11d85150cea 0x19a211dc52709c6))) (q (q (w 0x242aa82cd0432 0xa8415289ab06fe 0xaa429384e30ba6 0x48c1aa8b430246) (w 0x8ec29384e30ba6 0x155404986168543 0xd561aa8008854b 0x87414086090fa1)) (q (w 0x10cc1e785c5167a 0x6041aa829106b2 0x13f459d829f054a 0xa8411d82a90556) (w 0x143c1bf851116fa 0xa7e27185270ba6 0x9f410c82cd1499 0x149c27184f1167a)))) (q (q (q (w 0x864166427d8552 0x1f4430486690cf6 0x2cec048827d079e 0x174c11d82a1053e) (w 0xb04154852709c6 0x1824440423b815a 0x874140427d803a 0x2dc44d429f8f1a)) (q (w 0xb04152c6270543 0xabc2d74489815a 0x2b4154823b0912 0x1226303828a8477) (w 0xb04056823b054a 0x7ca056c0ad055a 0x172c150423b8c12 0xb0632689fa854b))) (q (q (w 0xad427ec5cf0029 0xab4056880d0b5f 0x2dbc5bf81088cbb 0x19de20e84e08ceb) (w 0x58422c85bf017d 0xe620b0c37f0962 0x19743e14681823e 0x1ade2598ba08d3f)) (q (w 0x1b1e3ad80250eb9 0x2b9a36cc2a915c9 0xaa400a865d015a 0x2be43e640ad8d3e) (w 0x24da34fc8c70cbb 0x16455646dd8b7e 0x209c2e388308dc3 0x1ba615480148dcf)))))) (q (q (q (q (q (w 0x1bae1d385a515a5 0x26ac13682550082 0x10627180ad0526 0x22a212ac2b50209) (w 0x21fc0268c970b5e 0x50c46245af9432 0x3ac15f46f7803a 0x1f7a385cbe7088a)) (q (w 0x2fcc64045af8b5e 0x3dc31288fd1766 0x1934318812f0456 0x1b3402b80530d1e) (w 0x4f424784cd155a 0x28541218401111e 0x1d2c0cf84a5118a 0xad415e89ed002a))) (q (q (w 0x2d405d87df0a66 0x22f43df80ad0526 0x16bc4368a1910fe 0x1bda029c89d1066) (w 0x223c3ef82bd056a 0x286443f805312be 0x6402e833680a7 0x124422540198272)) (q (w 0x14cc628865280bb 0x5402985d30fbe 0x2bfa029c31100ee 0x40c64440778c26) (w 0xc4615a80148273 0x1a342f7822f0645 0xb8c322864b0de2 0x127c3608b1a85c7)))) (q (q (q (w 0x16be1328c76893f 0x17be25284dd083d 0x257c5bf80e70211 0x23ec34b874c8de3) (w 0xbbc342869781e6 0x1bc43918c8b07ba 0x10ac5c087250d02 0x1bde05683050e76)) (q (w 0xa642bb89b514a5 0x1a0407984bd0e4a 0x1bc41cc8b53070a 0xc1437b82dd0e46) (w 0x7439d842b00a6 0x2b400a87390ba6 0xa662e5841e803b 0xaf42f78747003a))) (q (q (w 0x24e415a80150a66 0x178c30482a4803b 0xad400a801d0e7a 0x7629985d3057a) (w 0x18122f7c30305dd 0x117424780f3044a 0x15dc112c30508ae 0x179c13f878c8def)) (q (w 0xde437b84bc8bcf 0x118237bc0ad0ba6 0x2cdc4c580f303d6 0x7612a801c88c3) (w 0x2cec3e9471f8fa2 0x1d0e00e872a8e5b 0x18d459d8711057d 0x2b414986090a8a))))) (q (q (q (q (w 0xb340204711982e 0x2b414985d316ce 0x1d2659d852709c6 0x1d4610c859116cd) (w 0xc6a3b7c2f309c1 0x2cec573431b808a 0xbb62f6860905da 0x1c7c1768b590541)) (q (w 0xcca176c01d0e86 0x2c945a080d702fe 0x1f120bfc42b12be 0x444538471f803a) (w 0x1c7e15d871e8f03 0x23c0c0813b0665 0x2c944af8c930aba 0x2b414985d30856))) (q (q (w 0x1e3e29384e3003a 0x1c7e00e871f0e55 0x1f4a3c9cb590e85 0x18fc11947a3803a) (w 0x1ec64f789fc8c7f 0x1b4a24fc401093d 0x1b7605682930dba 0x114548878111f1)) (q (w 0xc6462281850356 0xbb438f8053060a 0x138c05f85770e86 0xfac2e980ad0526) (w 0x6ae00e87d30a4e 0x6ac3b681930725 0x2b400e87cb0802 0x15dc176871f00a6)))) (q (q (q (w 0x6ae00e85870fb6 0x740d58b230fa5 0x1ca43c741ab85da 0x15ac26e85cc8f1f) (w 0xadc3c78a1d10fa 0x6ac3a18793003a 0x1e8c591852709c6 0x1e4c16c45cd85da)) (q (w 0xadc2b7478f803a 0x1394001800f0f1e 0x2b414985d30b9a 0x138c0d58743003a) (w 0x4120d5c7a30a4e 0x6ac3a18105856e 0x280456e8a788357 0x26fc0b786168adf))) (q (q (w 0x2cec02083eb0ade 0xa4c2718b230296 0xbb4262801d015a 0x14c43c9871f0632) (w 0x6ac3a182b70fa6 0xcb44dc4041803a 0xecc1a6842d15ba 0x138c29382b705b2)) (q (w 0x743a187930082 0x8e43c641ab8f46 0xc4c2c8842d0442 0x2b414984dd0bca) (w 0x149c27183b3076e 0x1d0c3c982b70fba 0xc00582ed1646 0x138c29381ab09ca)))))))) (q (q (q (q (q (q (w 0x7402083b70f46 0x6ae2e980ad0526 0x8840bf8c6f0471 0x174c26e85550b22) (w 0x1041d983b70e52 0x52c1768b2309c6 0xadc00e80ad0526 0x1e8c3a181ab0a4e)) (q (w 0x29f40ac835882ff 0x168c2788b1f005a 0x2cec2ae817f0c2e 0x2c8c0d5814b0862) (w 0xecc3d184e30a4e 0x2b414985d30082 0xc6417684c5003a 0x20c3e7401d8e3e))) (q (q (w 0x10615b84fc805b 0x2c3200ec01d0e86 0xad405682930296 0x1afa0bfc2b5118e) (w 0x2bea0d5cab308d6 0x5fc0f68015056a 0x40c568417f802a 0xc14040829485b3)) (q (w 0xa56172868a8103 0x110c05b82b5003d 0xbb600a817f0a8a 0x10542048b551441) (w 0xcb600487ac8627 0x1e74376866d0f7d 0xcd61b083350d7e 0x1c2a221cbf70fb9)))) (q (q (q (w 0x1034151434f869e 0x674074819b0e1e 0xac400e819f0ae2 0x10b4052850e8337) (w 0x29621f84450b7e 0x43c3218a1f00a5 0x54a272c01d015a 0x132c46487010cb2)) (q (w 0x15dc04a86850c0a 0x12f402988ff1576 0x2d4c079848f0eda 0x10ac36e8a7312d2) (w 0x3a43a784e50f9e 0xfdc2cc80a50176 0x66c15a80ad0526 0x14a052c5310ba6))) (q (q (w 0x13943e7415392f2 0x3a436e82b50e9e 0xe9c151803f0176 0x260429882b5014a) (w 0x29419c826c814b 0xad4158834f0982 0xcd2052c0ad0526 0xd3c052837906fa)) (q (w 0xac40bf82ed0982 0xad400e80ad0526 0x2d8437340a5802a 0x2eac02987cf0206) (w 0x1f443c4852d0bc2 0xe1c1ab82b107d6 0x3ac2df842b088a 0x2b41b08a9f14b6))))) (q (q (q (q (w 0x5fe26082b5003a 0x14b42f08bab15f9 0x3ac2df83bb157a 0x2b414985d314b6) (w 0x2af2075c17f056a 0x3ac19c82910a5a 0x2b414985d302fe 0x2bf2075c4c1056a)) (q (w 0xda41ad402d805a 0x10ac1378681164a 0xb20cdc00302ff 0x66c293802d856a) (w 0xb20cdc52701d6 0x5fe075800302fe 0x13c42f885a30c2d 0x10fc144828f0f1a))) (q (q (w 0x9b627182b113da 0xa8e2c3818109d5 0xbb62e1843b0d61 0xd3e222828f0465) (w 0x185c17582ed0bf5 0xd3c21d81dd0452 0x16ec2e1842d0546 0x2fa44d581ff04da)) (q (w 0x27b4158817f09c6 0x5fe075800d0336 0x10b40168181069d 0x5fc07583850706) (w 0x5fc1c2802c8337 0x9b4288402d81d6 0x66c01684e30a4e 0x174c075817f0096)))) (q (q (q (w 0x10fc1478480805b 0x604281842d0432 0x138c11e83830096 0xd3c60b85230982) (w 0x1202025c5271652 0x10fc1478289053e 0x1d7414a882281d7 0x40c04087c482ff)) (q (w 0x31a0bfc7c902fe 0xb6404088230a1a 0x5fc0a881a9036e 0x170c21d81dd04f2) (w 0x7ac26c818501d6 0xedc28c83e50aee 0x19ec5f489ab16b6 0xac415080530096))) (q (q (w 0xd4c5d689ef1652 0x138c293823d069e 0x130400e80ad0ba6 0x305c29182b5098a) (w 0xc6c3ed404b805a 0x11b418287010d1e 0x1c4400f82a08103 0x12c262801d0252)) (q (w 0x29401682b50562 0x110c3e2402d802a 0x31e007862c8097 0x3ae3e9802d161d) (w 0x5fe00a82b50a4e 0x3ae00a82b501d5 0x19da063c013018d 0x137c063419b836e)))))) (q (q (q (q (q (w 0x66e0db819b13be 0x1a7a0c5c41d0315 0x77600a82b5005a 0x8ca05fc0bf08b1) (w 0xe520ffc1df06aa 0x4cc324869b12c2 0x8f607287d1033e 0x1e344c485db16cd)) (q (w 0xa445ed827b0866 0x584291809303fe 0x174c15a80ad0526 0x2d9a136c4e3175a) (w 0x1e342ed82810442 0xa44611827b0766 0x2b414984a709c6 0x1d442ba42798ba6))) (q (q (w 0x77c0ff84f10766 0x2eb4136845504f2 0x138c30b84a702c2 0xad405682930ba6) (w 0x5fc0ee8b0d13da 0x5415a80a5005a 0x274079823c82c3 0xcec1ef80230eea)) (q (w 0x2aa427a824f04b2 0xd841bf82cd0466 0x33c05f81df1382 0x1a741c9848f0eda) (w 0x1004591819f0aee 0x174c18287db0fa2 0x2b4149801d0a46 0x3ac3e584e303ba)))) (q (q (q (w 0x27b40b0860900a6 0xad4052802d02fe 0x5415a87c5002a 0x1972011c0150562) (w 0x8c15a84dd005a 0x138c31f4023802a 0x94411402d8a4e 0xb9417740a59042)) (q (w 0x220a05fc103032a 0x1dfa075c88d0b8e 0x3c19641618b8e 0x124423c897282ff) (w 0xba424d899683bb 0x1a1436088d3099a 0x30a0efc293016a 0x2d41b18c9d01fe))) (q (q (w 0x2a3c26440c38526 0x7fe2e8802281ff 0x8a11ec5cf1105 0x3174101426d8b9e) (w 0xfac2c689ab040a 0x8c14180ad0526 0x10b42f28b348407 0x15f42b58a88840b)) (q (w 0x179a102c239040a 0x14cc15f4279885e 0x4a4056829313da 0x9ee0118283003a) (w 0x127418680950595 0x2dc204ac4010eda 0x602140c70113fe 0x2c943ce815982b2))))) (q (w 0x23c15f83910a56 0x224421584e30a4e 0xa4c13d860904fa 0xa0c00e8129015a) (w 0x27b8046 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,212945636025492529259076435972),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,1474612),(12,4279989567306056674019465418129553),(13,127006949040225),(14,1892376),(15,15302197373),(17,1892404),(18,16979255381),(21,5071152112486908197570549644435590),(22,127008962617508),(23,70126147105811485810917544),(26,2292169798806289013269453636509704),(27,10330505474288394600455),(28,810733705035423879),(29,5132043909859803321048669707731096),(32,1253477),(34,756683909819277361),(35,126457260597391),(36,8043748803320638677191),(37,1135012670489198653),(38,11073994836),(41,1892478),(45,8744738593318865789014),(46,1540284404982276118),(49,7785431311701242953865),(51,633893310087602339222012551254),(53,139104731668681),(54,267919558568477607174841064820129045995182326215622688),(57,1153045213624901777),(58,132506252402857),(59,16175128769),(60,279805883643336819066108297233),(61,9298118379386046562428),(64,594261999054640657235446300727),(65,9335079439123485098071),(70,62871558931741709610090631),(71,8560329705974398599375),(72,131406069620886),(73,1108009218089869462),(74,415995610455744505029838954521),(76,7637744768020833730696),(77,1139537164662710374),(82,1139528367697559616),(86,1892406),(88,1153060607929073883),(89,65803925514002631188444720421774032925),(90,1491011),(91,16913277052),(92,10330505479785952755729),(95,37782141889194051502317593),(96,421967749342159459622661945971799740309508),(97,38458884080889031420923865267594511380841123487762),(99,131956026753228),(101,8191210140077751713825),(103,8523395679379462021252),(104,125359358738485),(105,9076811512392852275335),(106,756691059329900678),(109,9298113844446847803421),(110,138553766740021),(112,70126147105808735958007961),(114,756683907134595081),(117,138553767673942),(119,8412719718539650654308),(120,123160269340830),(122,1031442526463230085),(127,38387453493361539474243616),(130,1253461),(132,80273342496881),(133,500916249433740747871160036878566971506754),(134,7859218287996483903641),(135,84628386433217747979804692),(139,824251101457080452),(141,68010010372119423368839315),(142,1108003720128938134),(145,1080982120351064196),(149,77380587638373577205080233),(150,14227767360),(156,84628017399257081986621460),(157,74357276821027540949966995),(158,122060220833954),(160,34730280319139297086324912641604313245),(161,1474685),(162,29319845655362828647956497),(163,38386604799000266578067481),(164,12953026612),(165,8523427204579471048872),(166,77380587593332631518183569),(167,67128589932964404224782479367636090912),(169,69819524803338047913910297),(170,626470203840213424454034014365),(171,125357210992693),(172,69823915659921625512976531),(175,76170813151423672354406563),(176,125354929791006),(178,62870636581021727692275848),(180,76470978287233507569860753),(182,1153060606586691772),(183,1085494519158907081),(186,65803925514002631188525785215066701853),(187,139103322202327),(188,999917328669024391),(191,981900731069595794),(192,1031444175731146949),(193,279805582297442755326731616278),(195,117111143178387),(197,1013431975707648145),(205,9445813953359347163281),(209,8276094662233603991441753449431069),(211,725166955476254736),(213,38551770269441239042385948893747748928),(215,11806488200064608370720),(220,77380513756812893629374669),(221,1013431975908941969),(222,76472970819349934425776308),(223,14647043593583743614985),(225,421967749342159459622661945971799740268548),(226,9335137994715539505340),(227,626470505997975948301331644585),(228,712789),(229,38387453448309597328900127),(230,1950128462002315286),(233,72845344589573134576918664),(234,31133049917325893372657684),(238,3579078225696647258134),(239,68457817928749320208434308713344663581),(240,810742502202318980),(241,819741999438700567),(242,1265559328744988697),(243,12952928328),(244,1026919682631049348),(246,16913170556),(248,1616862092596879415),(249,16913276981),(252,111225344864158031679070225),(254,131954348261430),(255,1892437),(256,8194407950801318875095517702299680),(257,8818584124655062581413),(258,189339549268170705035122865519784782170908782729773142),(262,132506252460239),(266,1000352270494138392211066626080),(267,120410952949913),(273,238048428613670),(274,609131486839735675079111483447),(275,15089914069593136472110),(276,102266259734690),(277,96725429056282854917668884),(278,1139537714687090857),(281,127008962543780),(283,9335165022911514181800),(284,837769598330101906),(285,17248821301),(286,125358687567925),(287,131957302001805),(289,76473081297118850762317849),(292,131955623329845),(293,210015244132399),(294,6715317457704702353462),(295,131957436039345),(296,138552693194805),(297,1153060607123554492),(298,1384533),(299,8412674679794598215812),(303,314470018906806646047871598609),(307,33853833920188962826453008),(310,1892453),(311,122060220833990),(313,9445746393863486054484),(316,9335092958719332802707),(317,9335092949921829781600),(320,1724948479962505241),(323,116560446799925),(325,1153060609002873000),(328,131951194325124),(331,1080981019094589574),(332,16911867928),(333,69219231402697325274505375),(334,16913170485),(336,16912449632),(338,16912220213),(339,69219231389185426411004063),(345,117661971955765),(352,1950141653927010324),(355,9445872513896787853474),(358,131957435981998),(359,999917328669073543),(360,16912449621),(364,963857185367072791),(369,10367633169960086642720),(371,14228660277),(375,2398355985748178763798),(377,77380587588826833404698824),(378,76473413554718502404137117),(384,1032216),(389,1720444884026351671),(392,1384500),(393,68010121084113462272213138),(394,1080994217999245484),(395,77682376308364121004867720),(399,7822320286348798533641),(403,8855513641600037798089),(405,1000352269977598010409617891360),(407,549710364843370507276530139281),(408,7379269648765816537155),(409,887298196832829572),(410,4543789649705932050873168756662297),(411,950348591616016516),(412,124804368744580),(415,1032256),(418,633893309866232403139719585846),(421,38387564200831634563792928),(428,954875284611965060),(429,1026932878649892996),(430,1026937276696404100),(431,1026937276964839556),(435,14698586260),(436,123160269267102),(439,886463599641382996313480216648),(440,12987079838376689000521),(443,8560226112736668975239),(448,572004986129932319),(451,963883583378350214),(452,1035941177416278150),(453,4827783005190447967763901656973446),(454,1035945575865442438),(456,1040457422433755271),(457,38387453493353840409575455),(459,257515709381291294091886379016),(460,1040449725516660871),(462,1040457421494231177),(465,572017630178107414),(469,12839492374438441811996),(470,15053020595190753755202),(472,572010482681241625),(474,932334193106534532),(476,38387195238940657437827097),(478,5192905997880238670631355337482403),(480,2515281262251981731508037960089628),(482,14698586308),(486,4868332964281059952614886513688712),(489,8191322759755786788996),(490,9335083938325132976273),(492,28412966733120985450618902),(493,108211847831768195266109472),(494,11806353092076257116189),(499,3800358072195683131399),(502,572008833413799961),(506,139104395911369),(511,314470925933374897526839713823),(527,16912449560),(529,954848891298914397),(530,14362550358),(548,4685936917165254303791),(550,1157556509699743918),(552,103367843486942513972305945),(553,29319919505384022590332953),(556,122060220711062),(559,1013428127551529110),(560,6288121451133903653367543031668791),(562,314470925933356882029019906080),(563,1010193228122421061514877747227),(564,138553766936629),(565,61964864567030738534408327),(566,1720444884026400823),(567,127008961847393),(568,11806208971389683367967),(569,59487942833847847839469779504709042279),(570,123314344747336099095494722),(571,1265581320789680160),(580,139104396026024),(582,74357276762474696936931475),(588,15435874358),(591,34155733464316877956636703),(592,1139546510713331912),(594,1384573),(605,554661822473859659052858130574),(606,1071984270166769830),(608,14295670931),(609,257515709381291294091886362632),(617,132506252402889),(618,9335178524913900683425),(622,16980517095),(628,680113369030049847),(638,1474661),(639,8043748802220925706402),(640,38387564200847577482453014),(642,31435871731111196889497625),(643,125908377215139),(645,123159530176565),(646,69824827285535),(649,1130528865091420360),(651,1153060607123431581),(657,1966243),(658,8302016732800453058632),(660,1040457422434017446),(661,1040457422299537541),(663,69822882403525879189782660),(678,77380587593330982787858601),(679,1387199398966370324),(680,4685981958111478079561),(681,38387564200849227957657625),(682,9335160511064878801074),(684,309519165997544756919495245870),(685,2292184663456931848695686485114912),(687,37480722248663321169739820),(690,1085493419445690537),(692,9445872508947844579485),(696,864776896871931929),(697,1139528367697231896),(701,14093884491596093440062),(703,1153045214363123871),(708,4990069519723467428909853051265186),(711,138552827101237),(712,131957436039342),(713,131407076245678),(715,11274715160),(717,2576145827361974932342054689685536),(719,138551887462453),(723,9076811512392852299977),(724,1139536614907355324),(725,138552828133462),(727,34155733495845923638968337),(734,38387195193896964582727702),(748,1139543212715417788),(751,4990042279903893536822650238845076),(756,623991300413729154540505931863),(757,17181769943),(759,2398346975798601441302),(761,125356539822133),(762,96718751551107551914565649),(763,34156213156237184156049425),(767,1720444884026613847),(775,7933059317382253838482),(780,1139536614907355284),(781,1071983720075436230),(782,1108009218089869447),(783,1787965337157812228),(784,116561117970485),(785,876598),(786,1823994134176776196),(787,1499261),(788,3514711),(789,8215069155850157857294708054753286),(791,14228111413),(792,3547445),(793,1013428127618293917),(794,1139542662221308052),(795,116560514154520),(796,138550679355445),(797,7859195769997474447492),(798,1139536064413335652),(800,4685909895569302077472),(803,1153045214564835529),(805,3514649),(806,3547417),(807,111225344864159682557190192),(809,16912465973),(811,3547421),(812,3547423),(813,7379517332449589927959),(814,16913170600),(815,12986944723789791436832),(816,1769972931565568044),(817,2515281262251981731506388558430236),(818,1783483730447679532),(819,14942340130748496445506),(820,5111761501465225093726588064071848),(821,1842030525603495980),(823,138553900974133),(824,138551350526005),(825,3449141),(826,959377232085696625),(828,34155954870289456265691158),(829,74357793388417197140459718),(830,8560226112736668483719),(832,1040449725516734599),(833,119860593524904),(837,38387453349227657217417241),(839,3547457),(840,132506520920279),(841,3318087),(842,3318109),(843,124829523934498701376413719),(844,314470925933311835585707712529),(846,38387453493361538668937248),(848,14610298737421724516418),(849,92368775725188),(850,1026900988382969956),(851,900800198816596040),(852,5111558447560605129192228503592985),(853,6641530511650326749316),(854,3449175),(855,1153045214564819145),(858,16912810037),(859,1153045214094680221),(860,2150116177182228783602249391816713),(863,864771401797632064),(865,1013428127551193233),(867,1139528367697264668),(868,127558718431395),(869,1134987379439861884),(871,3383655),(872,3449191),(873,8523413693780588937384),(874,8486502191235465855176),(876,14228578472),(877,4685896368825488080928),(880,240188780329932549276225929233),(881,3481969),(882,9445818456958974943392),(884,1499188),(885,77682302498852785398071432),(886,963850593599782998),(887,819735405523927094),(888,968391028410204273),(889,3416373),(890,14130714927699797540944),(891,574474001627545010516947624001),(898,1040457421494231173),(915,1616862092798517342),(916,1335320),(918,140752991879268),(921,125908511531209),(922,981897982155882520),(930,34154847921514998585786385),(932,8855477612802079047848),(934,122060220833942),(939,9445872504553489522901),(949,29319919527918515213860884),(951,633901773527669425848630968480),(954,1108007568822427798),(960,968387732626989209),(964,1071984270166999137),(968,968391031162069127),(970,15053034108739421585474),(972,1035908187637710950),(973,11342733366),(974,1008886589873487968),(976,13208440776058035019846),(978,1035946125218201747),(980,4685968444011913281567),(981,1134987379439861861),(983,9076811512392852299911),(984,74357498236005668173193351),(985,2576128492272046993798201755557932),(986,9445872508950864896200),(990,3468379716618840883220),(1011,140752588513313),(1024,72846230258488446756913284),(1025,70126147096801536703266948),(1033,4685896380920317272089),(1037,8892375602350102446216),(1038,1134992872366907445),(1046,4685981958111276752969),(1053,1080990367829262441),(1055,3800421132488084480022),(1056,1031441426146336915),(1057,210560637919254),(1058,7932955736241568268438),(1061,9445872513900076630220),(1064,9445872508401713062036),(1066,959359089875525766),(1068,8892344063958369771656),(1074,8486204919017993150497),(1075,1720444884026400827),(1084,1013431975439212689),(1099,15089828501747556081668),(1110,1860056472676524126),(1115,12987070831177568067609),(1123,139102583947432),(1125,14905541226988472623148),(1126,1589788262325731348),(1128,28412966809682178847457288),(1129,12987016787980898795549),(1130,3383639),(1131,3383607),(1134,2287643980713353723924),(1137,1720444884228038718),(1140,125908376854661),(1142,188574767759422),(1145,117658348167263),(1146,12986944719391476154397),(1147,38387564200843729393082399),(1148,117659019255903),(1149,3383679),(1151,100066832949311),(1152,959382182841196677),(1155,1153060608935755995),(1156,141304223498304),(1157,141295566454848),(1158,140754468921580),(1159,3416349),(1163,38387564200849228897583136),(1164,1855536379099480096),(1165,117111142981785),(1166,14295908421),(1167,3416405),(1168,1134987379439861813),(1169,128105990357056),(1170,9335137996365948010692),(1171,8707894651363880632489),(1174,227055460081734),(1176,3514721),(1177,1589806406750928928),(1178,14130642861308592652320),(1179,1040449725517078678),(1180,524312),(1181,864791189852258327),(1184,117112082899145),(1185,1253428),(1186,999917328266420359),(1188,1445725306757038142),(1189,2629943),(1190,4685765758937796493344),(1191,10470236188),(1193,1153054010859135136),(1194,756688860037677108),(1195,1445725306958438462),(1196,1153060609002873020),(1197,262470492037476332793191841836),(1199,14430150804),(1201,9445872479810987868322),(1202,1044947826982305928),(1204,9076766473647195152519),(1205,1724914395571945504),(1208,227055460081686),(1209,3579091739247999451158),(1210,981899631222128785),(1211,118211795853513),(1213,8560226109437798293637),(1215,118211795779732),(1217,1720444882482896927),(1219,103367843513964111937658905),(1221,1396185707835744294),(1222,4685765761687045324832),(1223,138548666081304),(1225,8560320698775009566884),(1227,435580207154399965940830382033066233430045),(1228,945856316234855744563084771390),(1230,10200989720),(1231,125354526547992),(1232,1720444884228038750),(1233,314470926191642825358326612016),(1234,711652310518341665),(1236,12987016787982039588881),(1237,127008962560166),(1238,29319919527907518889558048),(1240,3449161),(1242,3137847),(1247,9335097462319832735945),(1250,1139514621251829917),(1251,1108009218089869510),(1254,84628017354219986402648089),(1256,16913014908),(1257,116558433525784),(1258,14362878038),(1259,12987016787981905764384),(1261,1153045213423935648),(1264,15089733919008555704326),(1265,3468379737511575207961),(1267,1860056469454905382),(1268,8855473099851636269140),(1269,8855401035659521876039),(1274,9334863232799689334808),(1275,1013430327111630998),(1279,3547447),(1280,1135026966690889852),(1282,1108007568553976006),(1283,99136086640987943144570948),(1284,117112082505881),(1285,1044961022799651021),(1286,13023869734385554604100),(1288,69516998200529211267407897),(1290,141295700902000),(1293,15302197333),(1294,981901280825409620),(1297,38386530966984125564821529),(1298,15827774833589406449732),(1299,139104396050647),(1301,16912449600),(1302,2695449),(1303,59847953106111429574983815),(1304,4685864843627156733983),(1305,1481701871268823048),(1306,2941237),(1308,3449113),(1309,19647332235236435579535368),(1310,106389641527147772022104089),(1313,99136086640987943144554504),(1315,14647012062339038109700),(1316,1720444883154198590),(1319,1139531116677685405),(1320,1396149973036507155),(1321,14093884489946423025695),(1323,7674777890300112208007),(1324,117112082702493),(1326,76171182117838041390915780),(1327,140752589545632),(1332,2150098845719558013830939430526982),(1335,176480139853886),(1336,968387732626989206),(1338,1044949476249731207),(1339,1071983720276877513),(1342,108312969494662),(1343,1040449725718405270),(1348,981902380337037398),(1349,968389382095954055),(1352,38387453479834795660148768),(1353,9335115446478148223133),(1354,227053312335894),(1356,210022760964190),(1357,594280739471172763566899650624),(1358,9335052420825128099997),(1359,99515601305732),(1360,119688342092277903713206338),(1361,122060220211335),(1363,8228216242957416915008),(1364,8855446076609772716231),(1365,12987070831177568526368),(1366,29319919473846178935898120),(1368,968391031363379333),(1370,9076766473647598149791),(1371,8560221605838304977032),(1372,5132058759699407531524040141357188),(1374,609136625549358428175966994566),(1375,15436906723),(1376,70126147146351579172995236),(1377,70126110207823587592184006),(1378,6198614972155459985481),(1381,4685968444013859799072),(1382,53198639737299335484866695),(1386,1396151622303997977),(1388,1396172513696210991),(1389,11806488200064943775769),(1391,1265568126448885833),(1392,12618473758708697120855),(1393,9445746389468392456351),(1395,15302197301),(1397,16912810085),(1398,1035950524204638342),(1400,1860056472676524094),(1401,1139548160853377249),(1402,8486484173537817460935),(1403,1153060609606951141),(1404,16912810069),(1405,14228455549),(1406,16913301672),(1408,756688860038013012),(1410,38387564205356127059689510),(1411,1589827299619561545),(1412,896308694622478468),(1413,14228455477),(1417,609136020496080754009288392838),(1418,12618144956902162227225),(1419,115457101755155197662339103),(1423,129757876101316),(1424,959366237707739270),(1425,130857387728993),(1426,14430150852),(1427,125908377288905),(1428,139103792062689),(1430,1585320401457225760),(1431,1085491220154228896),(1432,1540278906014588953),(1433,118211795460249),(1435,1396185707835744278),(1436,8892375592454497796232),(1437,17181761765),(1438,71335183677961894102401192),(1440,14295908485),(1442,11437553330685716389913),(1443,7859069666459330330756),(1444,111225344864159680946511889),(1445,11806208975238779346969),(1446,10330613566177009647636),(1447,8302016732800855900305),(1448,1013423726350557329),(1449,1108003719927357575),(1450,1013429776953188487),(1451,1013428127148531847),(1452,1253501),(1457,12986944728737795022865),(1458,102266796662933),(1460,633901773527601863057657626768),(1461,1153054010859307209),(1462,12953501750),(1463,117111478526085),(1464,1396185707164459033),(1465,9076883578784056991945),(1466,14093884491595690663998),(1467,28412966809682178847457300),(1468,8560248627436069126277),(1471,14295474323),(1472,572010483352567839),(1473,8276094660117651752209828521984032),(1475,131956697071669),(1476,17181761737),(1479,1031441426750709908),(1480,8560329699926145007752),(1481,124809201172684),(1482,1945624865596563518),(1483,14430150789),(1484,1400689310684733502),(1485,1108003719927685270),(1487,314466089898014497342797111321),(1488,1153045214564442269),(1489,1108007568553951367),(1491,29319919505388970527072285),(1493,1153060608935633044),(1495,9335137996365948010660),(1496,9335137999112780685444),(1497,14905446628856040955950),(1498,3837386685925652897799),(1499,1544804497015447583),(1500,4685765761687045275670),(1501,1153060607123661005),(1504,4685909891719199383574),(1507,14093884489946423287870),(1508,4685909891719199383577),(1509,8744801638765309755528),(1513,3468379729263694389268),(1514,1008926177124515936),(1515,70126147164344535259332741),(1516,954848886466486293),(1519,864795044384989340),(1521,119687567288493311217205314),(1523,117111478493317),(1524,130857387729094),(1526,1661898089072222270),(1527,2576145827361938065877154839117872),(1528,1031444175731179726),(1529,14905446628856175190060),(1530,140753999012041),(1533,596747854320938922644857962632),(1535,8302034724656289218576),(1536,1335449),(1537,77380144857960215047700649),(1538,702630817612669013),(1540,15301853309),(1541,1927610467087081566),(1543,1139548160853319905),(1544,115461677083684204045934686),(1545,9445872502350774812829),(1546,3023169),(1548,574473397090807682966138028164),(1549,1139528367697477686),(1551,4685909879623765975069),(1555,1261083213888143380),(1556,70126184003803232857030790),(1557,125358553333813),(1558,108203546837467422882717769),(1560,255041944922882352690147565590),(1561,1153054010859167904),(1564,13245334264205454065726),(1565,111225344864159682556985361),(1566,11806425167262682431505),(1569,1000352270494138392211066683424),(1571,115457101755155197461012511),(1572,3468379716618840866835),(1574,8560320698774204096645),(1576,139104731594977),(1577,74357793388417197140197542),(1578,1108005919286091926),(1579,981897982156275784),(1581,8264843959344669401113),(1584,1860056471401144375),(1585,1108013067185733795),(1586,3210012722241076404244),(1588,1153060609606852813),(1589,11474446833129337110590),(1590,9445872513900076630225),(1592,1661864000788856880),(1594,15301853237),(1596,1049464617057697924),(1597,12148080694),(1598,8302016732800721682577),(1599,141295700803637),(1603,10330505479785952739345),(1604,10330469431197724491796),(1605,702645111263600673),(1606,6198542905763382616089),(1607,1026900988382969909),(1608,1031434828875104389),(1609,1044961022799683717),(1610,1013431975707672721),(1611,1040457422299799716),(1614,14905446628856040898589),(1615,1860056471602651158),(1616,7859218307239480049717),(1617,68010121088617062100770900),(1618,1026900988382969981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2512867 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cec5c481bd1121 0x8c141827b0c16 0xae4305872c837b 0x77c34b88dc84f7) (w 0xc140cf8023018a 0x77e200801d015a 0x2ec1cc80f311b9 0x77c3b0895f0de2)) (q (w 0x10ac26e88a51142 0x8c14182431106 0x740de819f0252 0x14c0568827060a) (w 0xb743b0427d84f6 0x3cc0fd82ef0de2 0x14c453f86f7057e 0x67c182827d10c2))) (q (q (w 0x220c45288270856 0x8c14182430526 0x6f426e801d0252 0x9f6056827b00a6) (w 0x80c1e28b911511 0x325c1a689bf073a 0x4a401182830486 0x8b429384e3003a)) (q (w 0x88400582048513 0x138c33d8591070e 0x7ec13c86ec840b 0x8142c68c530452) (w 0x90c05682930ba6 0x7409480230506 0x149c27184dd0a46 0x816144852b045a)))) (q (q (q (w 0xe4414881591649 0x14ac102842b011e 0x138c2938b23057e 0xa4c0de827b04fa) (w 0xa0c00e8129015a 0x1de20acc4dd0046 0x1a741c9848f019e 0x6c5eb885b0802)) (q (w 0x174c33d824f064e 0x21ec121886f0a46 0xa4c15f84e309ba 0x67c09480230506) (w 0x182c4108305003a 0x15dc02980ad1676 0x149c59488711646 0x6e136815910e6))) (q (q (w 0x192c04e831f0265 0x19fc1488027074e 0x3cc1198209040e 0x80c4d584610866) (w 0x2441f783e507e6 0xe4400d837f011e 0xafc591819f045a 0x182c43880531042)) (q (w 0x138c2938b3b1652 0x9b40ac886f10e6 0xa0c12180ad0526 0x137400e81290046) (w 0x7dc375401b83fe 0x52c53b8529073a 0x14c4056829306f2 0x25ec0f040279676))))) (q (q (q (q (w 0x2cf41a4802d0796 0xae43a482190cd2 0x6c01182830c2e 0xb659d84e30a62) (w 0x2cec2988317163d 0xa4c03b82bf073a 0x4a40118283015a 0x16945f4408f803a)) (q (w 0x9fc24640918736 0xcd40088589019f 0x23c04887b1074e 0xafc1ce87050aca) (w 0xb403b816f16e6 0x174c2718b3b004e 0x8c14181290526 0x9e298801d015a))) (q (q (w 0x15c4081849716ed 0x2ec06c82a501d6 0x8c1b08379087e 0x9c00d801d015a) (w 0xb60298077086a 0x145410485a5074d 0x1dc15f802d0c36 0x7409480ad0526)) (q (w 0x174c5c480230506 0x174c33d402d8a62 0x185a047c02d0a62 0x11443bd40918036) (w 0x1bec4ff86ad16e2 0x17144798c110e02 0x2a45b280ab02f6 0x14c00e82930ba6)))) (q (q (q (w 0xb3412c843f015a 0xc9419487d10f12 0xd841bc80910572 0x9c1af802d011e) (w 0x33c0028b890a62 0x1600984350ba6 0xa72016c4350879 0x1db2047c0230036)) (q (w 0x23a048c8f307da 0x160098005005a 0x242016c42d1681 0x1e2422682590976) (w 0x14c1be81270fa2 0xc94194867b0da6 0x2b414980770572 0x14c42e9801d0252))) (q (q (w 0x22048c0051712 0xde41be8335005a 0x740568091000a 0x2de4297402d811e) (w 0x318c28a81fb0412 0x24415f808f005a 0x4a40568293000a 0x174c0118283003a)) (q (w 0x1ec455e40058a62 0x185c30d82b907ca 0x2e240028b7306ea 0x6c05682930ba6) (w 0x6c2d540058a62 0x2461738022805b 0x17440298bc91041 0x2b401180910a16)))))) (q (q (q (q (q (w 0x1df2016c02d003a 0x2f5425b805307da 0x246247801d015a 0x12dc02983ed0ef1) (w 0x123c00e80ad143a 0x193461383a48157 0x131c3b586cd0676 0x12dc3548052819f)) (q (w 0x334067847d1402 0xfdc1f180910156 0x115c56180f3091e 0x174c0168379126e) (w 0x6c00e80ad0046 0x142df80270a62 0x2d4c3808998805b 0xc34054833313fe))) (q (q (w 0x257c5928b4116e2 0x2b425b80530f0a 0x115c247801b003a 0x8243ee40918ba6) (w 0xfbc1f184bd074e 0x14c400d80911402 0x174c1bc8457126e 0x14c1f681608123)) (q (w 0x123c00e80ad156a 0x2ae2e9837908ae 0x33e3b982b90ed9 0x2a41998b530dee) (w 0x257c5928b4107da 0x2ac5c984b700a6 0x24dc22b848f0122 0x7405685d306f2)))) (q (q (q (w 0x2462df81cf0a62 0x2742055c5cb0045 0x2f0402940eb8036 0x49e08180eb1062) (w 0x24405582a1111a 0x740568005005a 0x164a080270036 0x1e24446857702a5)) (q (w 0x2b400285bf0856 0x20c41508531003a 0x3ac00d81ed0036 0x6c0f980230b96) (w 0x105406340058046 0x8c00d82a4804f 0x6c055888c805b 0x14c0ef8a2a8123))) (q (q (w 0x2ac45c800510d6 0x11bc45340058036 0x20c440e85cf0d16 0x14460807700a6) (w 0x23c01680910156 0x74056802302a2 0x2dc402940058036 0x63c097864311ae)) (q (w 0x1a041cc878501e6 0x10fc05d80d90d96 0x10ac00e801b015a 0x6c1284053972e) (w 0x6c3b380530046 0xb401180050b96 0x1600d80230b1e 0x2b2011c2df1771))))) (q (q (q (q (w 0xa8400e8005024e 0x1ef2002c01b0156 0x2da00dc48f030a 0x12cc42e401d894a) (w 0x27fc5b88b450eee 0x207c18286050e02 0xaf415c88050e6e 0x21a44368579055a)) (q (w 0xb6247800510c6 0x1dec0d884b500cd 0x27fc2fa8b710e2e 0x15e430287010d1e) (w 0x1cec4428809060a 0x123c411888b111e 0x2c9c4a0884a80a7 0xc146358b4480cf))) (q (q (w 0x21d439c887f00ef 0x19c43d8821100e 0x16dc2ea8053004a 0xab415e85e30b66) (w 0x182401685470572 0x762478005003a 0x70460184b50b25 0x2bb442c8071041e)) (q (w 0x254c0b3803917be 0xd7a016c43f0bf2 0x2bcc57b881b0ace 0xfa41c6800300ca) (w 0x16d42db802d038e 0x1451385e30b66 0x184415a8543057a 0x79c15a801503e6)))) (q (q (q (w 0x2012016c01d0b2a 0x17ac156885d1026 0x21b43088543091e 0xb440f82bd0e6e) (w 0x7600e859503ce 0x178a016c25510b5 0x23e2ea80538476 0x235c43486850be9)) (q (w 0x315c3898b45081e 0x4f45dd852510ba 0xa8430480b109ae 0xae4402881f094a) (w 0x1e7c00e84c5055a 0x1cda016c02d10da 0x1cd2016c02d057a 0x2c415e86af0c8e))) (q (q (w 0x131425282a10c12 0x2c2048c02d003a 0x255c56d40ab8c12 0x46422d40ad8612) (w 0xc345cc40b18866 0x2dac06340eb96e2 0x182405586af0c8e 0x7426284a50542)) (q (w 0x2d5433e401d805a 0x47c35f402d818e 0x2dd41b741278232 0x52e2bc86d70e02) (w 0x54e27f84b9065d 0xadc61480031831 0x14ec002844100c6 0x271a0acc841069a))))))) (q (q (q (q (q (q (w 0x6343e241618baa 0x2edc4c3416f8eda 0x5ee3e580050faa 0x123c259882d0f9d) (w 0x1794015843e837b 0x1a7423380fe8383 0x2b6c0b982c30cd6 0x984131868f0cb2)) (q (w 0x127458b87a90e02 0x3fe0cf85790612 0x1db409083a30f85 0x3cc3eb87c701fe) (w 0x18243e8860b0f8a 0x1f5430387db0af2 0x5ce3ee87df000a 0x23fc3b6884314a5))) (q (q (w 0x1cac08a81110f86 0x1f6c3e8857902e6 0x181c30487c50fbe 0x143ea87dd0c16) (w 0xac40a1411581e6 0x5262e781488287 0x1f740a4828b0fa5 0x1a8a0a4c1430c26)) (q (w 0x6f43ef41739682 0x1f6c00287d509b6 0x6f60d986150292 0x2b8c2bf89db0d05) (w 0x18540d981bd0f96 0x1f7c07589388367 0x1f6c00287d50632 0x1f0c0d9876d0292)))) (q (q (q (w 0x20b43e540eb8556 0x6f62e585968367 0x71e3e982b109f9 0x2c920e7c28114a5) (w 0x233426741df8302 0x77c25c813c83c3 0x17542f1878b0eae 0x15e40e7876d1616)) (q (w 0xaac3e180050faa 0x1f440e387db0fbe 0xac400a814901d6 0x1f7415d872b0c16) (w 0x15443ef41c78286 0xf14483834d0f96 0x77e3ed80050faa 0x94c1788ba70e9d))) (q (q (w 0x23e42a887cb068e 0xc640ef86830fbe 0x5243ed80050faa 0xaac3e180eb0fa2) (w 0x1f3c30582b1002a 0x50c3ee81c7118e 0x1f2c5fa8ae683db 0x1f6c00287d50aa2)) (q (w 0x16dc593884a83e7 0x1f2c3ee81f30b66 0x1f6c00287d50aa2 0x5407587d10292) (w 0x1f3c463860b0562 0xebc0a187dd038e 0x1caa075c7df03da 0x50e05d8955021e))))) (q (q (q (q (w 0x1db20a4c3730f01 0x39c5a341c788e6 0xea46498b0883db 0x10f421785bf0742) (w 0xd9c63e41f3869a 0x37c1a984d903ef 0x1c243a7872b1236 0x6140c88189031a)) (q (w 0x38206fc7cd0fa2 0x1ccc3e940e1869a 0x10ac5a0812283f7 0x48e2ca85d5023a) (w 0x48c3e188ff0a01 0x47424780f30fbe 0x142ea826f0faa 0x48e07587c506c2))) (q (q (w 0x520ffc8fb08d9 0x17b402582df01d2 0x143ea42038f8a 0x1f7c3ed8579040b) (w 0x1b946198682840f 0x83e31387c28413 0x121432082a911fd 0x10fc24780e90e9e)) (q (w 0xebc57d842b0daa 0x1cac0cf87df000a 0x3ac3e28015056e 0x25a40c386a28453) (w 0x2bec21583471562 0x8a600a85d50452 0x24c4555813d0f99 0xc2424e86030dfe)))) (q (q (q (w 0x13143c5876d097e 0x67c3ef83b3075e 0x1ad400a82b70e56 0x8a407587c50fba) (w 0x31ea114c7dd0d6a 0x1f3c3448a39021e 0x1b3424a88b6821f 0x77432682e312b6)) (q (w 0x1f0c08182fd0286 0xc7419182470552 0x1d3c6458485021e 0x80c4aa80e90e56) (w 0x1f143eb87c70176 0x5421b87cf01d6 0x3ac64687c4821f 0x1f3c00a814398f6))) (q (q (w 0x8b60818c7a83bb 0x172c2cb822903b9 0x7243e741dd8fba 0x1f7457c8b008453) (w 0x85c0a486828467 0x2b6c1848a6e8293 0x123c34184b70eda 0x3ac3e2874d1736)) (q (w 0x29ba11dc42b0baa 0x90e56d8309093a 0x2c843e180230029 0x90c3b6811f0242) (w 0x1f140cf823b01e6 0x1f343ef80eb0406 0x1cac0ee87dd15f2 0xf0c08740238466)))))) (q (q (q (q (q (w 0x12142e5815d099e 0x1f3410187c5033e 0x243c07580bb0452 0x1d3c32686cd0c8a) (w 0x1f342e5801501d2 0x40c10740e98452 0x2ec3e780e9025e 0x8c07587c5033e)) (q (w 0x8e3ee82330e56 0x315434184ff14e1 0x642ef40e98f16 0x1cac08881490f4a) (w 0x67c3b6874f0e12 0x6140c981990342 0x3ac3e280050f16 0x100450640198baa))) (q (q (w 0x8c4af865c821f 0x44625c86828047 0x1caa0a4c8130f85 0x172c00a89430286) (w 0x50e01187cf0fba 0x5760ca80c50455 0x1ca0d0c41d1945 0x1ce25781a10c12)) (q (w 0x6c4039860909b5 0x686141823880e7 0x3b2071c0e30029 0xa3400a40ed8506) (w 0x8ce14182f883bb 0xafa0ecc1d90029 0xa0c0f442398506 0x8ee52c801483d3)))) (q (q (q (w 0x52121c4c10029 0x2c8400a424f9202 0x9b6141880284b3 0x52137cab10029) (w 0xa0c5ef42798a2e 0x8de141823684f7 0x27d213ecc4d0029 0xa0c400427f8506)) (q (w 0xa2614186aa8503 0x52146c2830c1d 0x61c00a428f953e 0xee141803a830f) (w 0xba01cc2830071 0xbd400a402f8506 0x1ee03d8014852b 0x52070c28301c1))) (q (q (w 0x1443a4015845a 0xa0e5198a42845b 0xa760f782611299 0x268a14fc4a10bc5) (w 0x15ea151c265080a 0x138424783f70dea 0x1d72154c57909b6 0x155c15481670d16)) (q (w 0x8e429e85e3121a 0xa4c30c85a905a6 0x223418281290af2 0x220c29088230b96) (w 0x182444085cf0566 0xaa62e5888d1102 0x32402b83410505 0x294418581c312b6))))) (q (q (q (q (w 0x126c29088d711f6 0x15e4200869d0926 0x167411387948387 0x1b0436f831d147a) (w 0x98c24d81c30d0a 0x67c14e855b0d3a 0x100418285790a42 0x8b401288848387)) (q (w 0x9e20480268507 0x46a05ec0bd1891 0xcca08dc01112ee 0x1b2c3068b25077a) (w 0x2e5c35282910b8e 0x10ac54585dd0e66 0xa2208dc9770236 0xac00942b19682))) (q (q (w 0x3b422f84590022 0x10ac2d98b410512 0x134c148402b92ee 0x24c024845c856b) (w 0x1262d380d3024a 0xdec22f89f7001d 0x10ac2ea80488127 0x1dd2092c9770236)) (q (w 0x117c00984ad0056 0x25dc00582430152 0x1a942e3807a8057 0x25dc399826f1572) (w 0x281421585a716ae 0x2d04076407b8966 0xac09285d500f6 0x44c049402b8856)))) (q (q (q (w 0x35c394843d0666 0x25dc215812917ce 0xa44210863280f7 0x3642ea80d30092) (w 0x10ac03d802b16de 0x10ac21f89770236 0x1260f3882e8057 0x2c9203dc30510fd)) (q (w 0xac2ec8b971762 0x2a601282d08127 0xd242b1853709dd 0x35e16e82ee81a7) (w 0xf842df89bf018d 0xea41d2843d0c0e 0x8f41a683c504a6 0xae441182df111a))) (q (q (w 0x208a08dc54710de 0x8f2092c2dd0572 0x4943ae80d9171e 0x46c03286ed085e) (w 0x221206cc86f002e 0x1a1447d800511c6 0x2fea08dc305063a 0x8641108af703d2)) (q (w 0x181c03585690b66 0x26340f5811b1116 0x1dec086873b033e 0x1bb444780651702) (w 0x22043d38b7f16de 0x202415c8823003a 0x496437838f055a 0x264c0f4c5bf0879)))))))) (q (q (q (q (q (q (q (w 0x90e437834d0a76 0xea41d2805b09dd 0xf1421e820b0b7e 0x21bc1a68243005e) (w 0x16c18887ce80b7 0x82e182846480b7 0x18c1a6853b0751 0x382121c5071082)) (q (w 0x5fa070c2bd0a76 0x249c1d283cb07c2 0x10b42df834d0a7e 0x90c420850700c6) (w 0x384071815880c7 0x2c9c283842b00c6 0x3862068a5680c7 0x16fc2178c9301d9))) (q (q (w 0x18c1a6843d088a 0x2ce400740e38a6e 0x9b419b80d300ca 0x23a45bf85bf085a) (w 0x14dc1a68507087a 0x102c1bb40d381c6 0x141c31d40e3801e 0x5661a680d3030e)) (q (w 0x38e071841714e9 0x61e13e85bf049d 0x61c1a680e302b1 0x2022069c53701a6) (w 0x34a071c1e305b2 0xe92069c34d078a 0x5fa0acc37b1546 0x3820bfc42f085a)))) (q (q (q (w 0xdac496406180c2 0x17fc33140e1892a 0x1b043148b2d0dfe 0x15e44b8844b12e6) (w 0x165a0c3c679092e 0x1f7c18e83b905ba 0x143ea87c311fe 0x90e07587c50332)) (q (w 0x93e2bc81991595 0x1c241fb81b109b1 0xade2018b6284df 0x115a088c4b70221) (w 0x25a408880c70382 0x1e2c0358941156a 0x5ca15dc5d50856 0x10ac22e811f0232))) (q (q (w 0x97404e41738baa 0x1b7c5a4864f0e12 0x1f142bc87a10d9e 0x143ea851f01d6) (w 0x17f42e781dc857f 0x1f4c15f87db0c0e 0xf440c083c9079e 0xe2421f843d0086)) (q (w 0x12e408887d10fbe 0x1f2c21584b3096e 0x140b9804706c2 0x4463c5813d0576) (w 0x7b412c8c1f0e9d 0x311a0b9c0eb0f8a 0xa243d242bb926a 0x7b412c88550d46))))) (q (q (q (q (w 0x10ac002843f172e 0xffc5c787d283db 0x48c3ef849d02e6 0x1ac01587db0fa2) (w 0x1f1400287d503da 0x1db42ea842b01d6 0xffc0fd41738222 0x1ac3ed87df0246)) (q (w 0x3ac3e280050faa 0x2e8c24781110eda 0x48e21585d502e6 0x64c0f6c4010d39) (w 0x15e409183090f96 0x123c00287d50fb6 0x10ac2ea81731746 0x4443b680eb0f8a))) (q (q (w 0x5dc3d78bf083f7 0x175421581fb0fa2 0x25439541fb82e6 0x11743c881130f86) (w 0xffc62883610fa2 0x1f6c0fd87d30a92 0x3ac3e280050faa 0x2e8c24781110eda)) (q (w 0x1f2c21585d502e6 0xda412b40958246 0x5cc5d18003098a 0x14d4088842b0baa) (w 0xe04a8123144e 0x77409b81670519 0xc3e880930412 0x25430387b5087e)))) (q (q (q (w 0x48c0b9800b0856 0x2fc400f40038fbe 0x1f7421584b1095a 0x4f400180230fa2) (w 0x1a2c10740038f16 0x15e407587c50e9e 0x5fa005c0050faa 0x20411d818b16a2)) (q (w 0x6a431387c30472 0x165407587c50016 0x1cac00287d50af2 0x28b4643400b96b2) (w 0x10fc19d80bb072a 0x3940bf8365087a 0x106c3e5872b0e12 0x2dac0d681b107ee))) (q (q (w 0x1f5410684db09ae 0x1f3c07587c5000a 0x1f6c00fc6110006 0x23fc41f400b8016) (w 0x1ba43e580150f86 0x250c26c83130e56 0xd9c5bf81a90476 0x2c101804b05be)) (q (w 0x1f1400287d50f16 0x17b400187cf01d6 0x1a643ef400b8fbe 0x11439587090f96) (w 0x1f6c0d681b1004e 0x2ac00f84db09ae 0x1f5400580b70c12 0x1f3c07587c5000a)))))) (q (q (q (q (q (w 0x3941cb400b8006 0x1f2c41d841106ca 0xfdc5dd80270d06 0x1f5430480ab09ae) (w 0xc3e780fd000a 0xd200ac00b0eda 0x2fa00fc70901ca 0x30c437487c30606)) (q (w 0xd9400f81b70e9e 0x143ea87cb1076 0x3f40c280eb0f8a 0x1f743ed80030f9e) (w 0x12c05687de803f 0x1f1400287d510f2 0x28c43ef403581d6 0x5400f8035008a))) (q (q (w 0x1f3c07587c50fb6 0x614005876d0006 0x2dac0bd87de802b 0x3ac3e280150c22) (w 0x2c3b680030f9e 0xc0c08380d6802b 0x7c15787c2803f 0x1cac4a181b50e9e)) (q (w 0x3ac3e28185002a 0x2c3b680030f9e 0x80c20e81f6802b 0xc240e5831d008a) (w 0x1f3c4c187010d1e 0x3ac3e287dd0006 0x1f4c6168bfe8103 0x1b4404080df0322)))) (q (q (q (w 0x1f7c3ed89830df6 0x136c3048611040e 0x1f5421b801509b2 0x1f3c07587c5000a) (w 0x2c3b684c50006 0x5624487da8017 0x1ac2f185350105 0x53a049c6070103)) (q (w 0xb8416b8c9d04c2 0x13341fd86671886 0x22b40cc86850d82 0x1f6c127848308f2) (w 0xee43e185d70126 0x143ea87c70fae 0x1f140a180030f9e 0xabc395409581d6))) (q (q (w 0x1f4400188f9012a 0x90a055c7df0016 0x1f542bd87010d1e 0x23e43ef87cf000a) (w 0x23fc00587d10006 0x2ae07587c50156 0x24c4a1823715cd 0x25439580ab0fb6)) (q (w 0xc3e787df11f2 0x25600587d10286 0x1ac2db8a090471 0x181c13c828b0106) (w 0x1f2c086876c8157 0x1e2c3ef855111ee 0x1f0c3e280050faa 0x2543a780ab0fb6))))) (q (q (q (q (w 0x1f3c00587d10286 0x1caa055c0eb0006 0x1f543e180ab0772 0x1f3c07587c5000a) (w 0x2c3e887df0006 0x2340b1817c8157 0x2360d28117010a 0x2343b680fd01fd)) (q (w 0x146c2fb870912ea 0x2dbc33a81df1756 0x15442bc87cb0bc6 0x1f543e387d70b2a) (w 0x1f7c07587c5000a 0x50c04a874f11f2 0x1f3c05582af0e56 0x23600587d10006))) (q (q (w 0x1f3c04680810fb5 0x2c3e881430006 0x1f4c2e782948103 0x181c3ed85510f96) (w 0x1f5405585d70102 0x1f7c00187cf000a 0x1f440a180950e9e 0x9b421e408d8016)) (q (w 0x23429d834d0dd2 0x1f6c2a887cb16de 0x2ac2eb80810c0e 0x50c04a874f0fbe) (w 0x143ea800b0fa2 0x1ba2005c0030f9e 0xbe29d834d005e 0x1f7c01780770f85)))) (q (q (q (w 0x143ea80630e56 0xc3e780eb0f8a 0x272017c00b091e 0x31441f88045073e) (w 0x8d434185791522 0x23fc2d98315047e 0x17f4129816d0fbe 0x4dc11c81dd09aa)) (q (w 0x241c01384e1030a 0x143ea86090c6a 0x2c24780eb0f8a 0x250a013c02f0b2a) (w 0x1a3c3a783dd05ba 0x15ec3958701021a 0x1e2c18283b901e2 0x3ac3e280050faa))) (q (q (w 0x2c24780030f9e 0x1f7c01387d10f86 0x1ba40178ae6804f 0x2b143ea4027804e) (w 0x1f2c005848f000a 0x9e00187cf004e 0xbe2fc81dd087d 0x24c11c85b30b6e)) (q (w 0x181c00187cf01d6 0x52040c0270fb6 0x1040404015804e 0x1f4c041806b0bae) (w 0x1f3c01387db002a 0x204c3ef40158006 0x2c24780eb0f8a 0x9e00187cf0f86))))))) (q (q (q (q (q (q (w 0x522020c01515f9 0x1f1429a85e30bae 0x123c00187cf01d6 0x2b82040c0410016) (w 0x1ab401385d717ea 0x2043ed89a10df6 0xc3e780050faa 0x1f7c020800b091e)) (q (w 0x9e00a87dd037a 0x9c268853b03e5 0x2c00a81430fa2 0x20600a8aea8083) (w 0x2043e980410365 0x9c30887df0fb6 0x123c00a81430fa2 0x1f5400187cf0016))) (q (q (w 0x2e57d8003800a 0x7b200ac0030db1 0x4143954027833e 0x20600187cd0083) (w 0x1f5c0cf802700d9 0x1f3405485790f8e 0x30c5a540278006 0x66c3e5874f032a)) (q (w 0x16543eb860917ea 0x294432686fb0baa 0x2042fa870913fe 0x1f3c47f8b0503de) (w 0x1c0434780150f86 0x1f7407587c51342 0x2c00187cd0152 0x1b401387d080db)))) (q (q (q (w 0x24c400a88ff0102 0x268437d86ff0da2 0x9e00580eb0f8a 0xd841428a350a11) (w 0x11740e882d303d6 0x16fc27b85fb108a 0x15ac1a485b90b82 0x33409080e9137e)) (q (w 0x23fc18486e90eda 0x15e40cf859b05f6 0x13e441d8c510fa2 0x3ac3e285d50b2a) (w 0x2c05487cf0fba 0x9c28d80030f9a 0x2e00187cd0082 0xc3e6848915f1))) (q (q (w 0x1f42005c00b0fb6 0x1f7a011c6910046 0x1a0a005c2050016 0x1d3c10b80d502f2) (w 0x640cf81990e56 0x157c23a83bf0416 0x1f343e387d70cd6 0x17b407587c50006)) (q (w 0x31c432740278286 0x148401382630462 0x9e07587c50af2 0x23fc0138bed0b39) (w 0x14843e180eb0f8a 0x9e20087d50af2 0x197c21c80bb0031 0x540134019867a))))) (q (q (q (q (w 0x123c24e849b0eda 0x58430e8388802b 0x11cc47f40278baa 0x15e43678af105f6) (w 0x1c240d88c948083 0x1a0c02086df1692 0xf5c254876d004e 0x15e4290838f091e)) (q (w 0x3ac3e285d50faa 0x13643618b4e8083 0x1db425581b108c6 0x1b63e88447091e) (w 0x18240bb8c7d09ad 0x15644ad87dd077e 0x198435e806d0946 0x16842ce8709045e))) (q (q (w 0x123c3e387d71692 0x1b607587c50fa2 0xbec18481c711fd 0x15e436f86cf17da) (w 0x20607587c50baa 0x1cac3b6804b0159 0x6ec0d881b70c12 0x1c241fb84d909ae)) (q (w 0x1040408b4900da 0x543e880eb0f8a 0x1484005848f09ce 0x5600287d50af2) (w 0x6dc304804b0639 0x1f1426c84d7030a 0x9c341404181d6 0x1c24020841d0822)))) (q (q (q (w 0x1b8c07587c51692 0x180438086fd0d1e 0x1f542bc8521071e 0xbfc07587c4804f) (w 0x11ec00c4027804e 0x1b8c498810b077e 0x1be437e86ff123e 0x50c3e285ed10ce)) (q (w 0x1004249849b01d6 0x1f343e380270fa2 0x15e4290848f0006 0x9845f740198faa) (w 0x148407587c5060e 0x1682013c7d50af2 0x2041308b4904de 0x123c3b680eb0f8a))) (q (q (w 0x1f443ea85790a42 0x139c00c8015004e 0xd2a020c00b000a 0x3ac3e2816f04c2) (w 0x6ec39580050faa 0x123c1fb84050e12 0xc3c0b880270fa2 0x1400c80150082)) (q (w 0x1682013c4e70016 0x3ac3e2808104c2 0x15e400c8015004e 0x2c24784e70a42) (w 0x8a00ac0050faa 0x6e457a40198912 0x8e2dd845709ae 0x5600a80190fb5)))))) (q (q (q (q (q (w 0x9e2ea811508b5 0xd601a80450695 0x1f342df85c9004d 0x2fd4005848f0006) (w 0x1062ea80150f96 0x4643b6816f0069 0x1ba4395828f11fe 0x172c30b894304fa)) (q (w 0x116c5d180270bda 0x143ea800b091e 0x1f6c07587c50a76 0x543e58bf50032) (w 0x1f42013c0410baa 0xd243b6802d093a 0x123c0ac89451546 0x32440108ac0805b))) (q (q (w 0x2f2a01ac3510a76 0xd427984ff0042 0xb419b835109de 0x10401384330862) (w 0x543e580190a76 0x1f7c005848f0f16 0x2e00187cd0452 0x286a00ac30507b9)) (q (w 0xe00187cd0016 0x1d4001400b8572 0x8618880028033 0x1d6c09c8a691695) (w 0x190c05c871500e6 0xa4c05a8a950d0a 0x1ec01288770206 0xd942828bb503de)))) (q (q (q (w 0x123c5bb4027804a 0x1dbc05d84d7030a 0x150c1b2885105e6 0xa7c41489391276) (w 0x29441180050c12 0x20b43a5402d871e 0x2dda01ac48f0e8e 0xd9401a80418206)) (q (w 0x2f4c13f4035891e 0x135c0c2848f006a 0x2144179876f0176 0x182415e829f0a86) (w 0xd6188823d071e 0x9c3bc838110fd 0x15cc159802506ca 0x14141851f057a))) (q (q (w 0xa4c01680350c7a 0x144a013c3110016 0xb612985f902da 0x16f2013c0270005) (w 0x15e415140358206 0x7e0c4801e808b 0x1e82025cc610d09 0xc3446e406d8e4e)) (q (w 0xa039c18f01f6 0x15443a3407583ae 0x108c06d876680f7 0x23612688068103) (w 0x24e43f8025111d 0xa04ac25510dd 0x296404809d855a 0x2ae2f185d70471))))) (q (q (q (q (w 0x23d402b8a470165 0x192c4988135025e 0x2ce11e8020815b 0x2cc57b812b0a99) (w 0xa059c0030c0e 0x208a04ac0b3012a 0xab440440b393aa 0x30e37a8600817f)) (q (w 0x1cec156868b1011 0x22144458579084a 0x217206ac2d3000a 0x221c0e185d1024a) (w 0x222c0028885107a 0x844478003012a 0x1d7405f84250e76 0x223c001809501aa))) (q (q (w 0x2fa059c0b305a6 0x2204005801d0552 0xc212873b0166 0x221404a888b111e) (w 0x1a12059c021000a 0x291a06ac57903fe 0x1a4c0a581cd01b2 0xb6c5d9851d0cca)) (q (w 0x16c08d888305aa 0x151c41e88870ba2 0x67c14e830510ba 0x109439d801d1102) (w 0x208c0598005110a 0xc447802113aa 0xc05f80951116 0x20f40e180be80b7)))) (q (q (q (w 0x208c02d8021110e 0x14442888f13aa 0x109439d80951116 0xaa405240b38006) (w 0x1cec010888f0166 0x221402d89d5084a 0x16e04a888b000a 0xa04ac53d0005)) (q (w 0x11fc3ac40a583b2 0xaf400140b390b6 0x36600e8002817f 0xa048c0910005) (w 0x70427f40db8a8e 0x37e1bd842b12ee 0x26943be818d0e79 0x322c62d873c81cb))) (q (q (w 0x3ae60488c481d3 0xd72078c5391249 0x3f6002869102be 0x3f207fc6910521) (w 0xa4415a83330bda 0x300414681dc81fb 0xb44af8c3302ce 0xd6c07e87bb0c1a)) (q (w 0xa4415a80ff06ba 0x9c3cd40fd8666 0xd1c35387ab0106 0x1a9419980fd0dda) (w 0x84c001408386a6 0x16dc055802e81ff 0x1ac2a0801d0b66 0xe3c65287bb0c1a))))))))) (q (q (q (q (q (q (q (q (w 0x4a4041829106b6 0xbe199800b0e52 0x2ebc36584a50005 0x29f419c82910a6a) (w 0xe3c06c402f805e 0xa4429a86c906b2 0xe9a035c333005e 0xe342708277012e)) (q (w 0xf3c0f3801d0b62 0xe3c2108541075e 0x1844035835d06be 0xa4407e802f000a) (w 0xccc10f821b0212 0xbe2a18002803b 0x32943dd806b944e 0x20e37683330522))) (q (q (w 0x1efa04bc7290665 0xab43cb86ef0772 0x20c00e879d0572 0x143cc8003012e) (w 0x2ebc490401d8666 0xce453e801d0a6a 0xa0200ec0210522 0x7419c829101e2)) (q (w 0x17aa041c6cb191e 0x11245d94097805e 0x20e04180208157 0x11aa06cc4b9059d) (w 0x63423840f1834a 0x2be057813a81fb 0xea082c4070b5d 0x6940d5402b8056)))) (q (q (q (w 0x8e2d980228077 0xa083c2710005 0x9ac001410984ea 0x43613480028217) (w 0xa088c2110005 0x1a4001407180e2 0x17e02f800280d3 0xa032c0650005)) (q (w 0x76c001411383ea 0xe0378002822b 0x13ca037c0a9030d 0x172c04140a5814a) (w 0x7419c80a5022f 0x760418ca518f2 0x2e7a041c24b04cd 0x181c4ac40a5893a))) (q (q (w 0x28c01e809e8237 0x27e07383d2807b 0x178a090cb130239 0x30540fc4123812a) (w 0x123c61c87a0824b 0x175408e874d06c2 0x4be4b586008257 0x257a09cc10903a5)) (q (w 0x39c00e413b82ca 0x4820a1c95f16fe 0x10c08e41218856 0x17c566403f807e) (w 0x3c009801c8087 0x15fc25a80098012 0x15b403a84f0801f 0x1d6312832a8027))))) (q (q (q (q (w 0x1d20a4c2270759 0x1d614980b514a2 0x31a060c22b0181 0xf4050807f010e) (w 0x6dc0d48706807b 0x22e0458008810f 0x44003800d0039 0x361328c3a800f)) (q (w 0x26412083cb084d 0x1cf2008c07d0146 0x41c0514099817e 0x2d320a5c1a500fa) (w 0x3060cf8ad90182 0x1a602f80690521 0x1d5438781a70271 0x53e602887e8273))) (q (q (w 0x2820acca4f018d 0x22e0d281d30116 0x74c04584130011 0x3054006408b8212) (w 0x2fc39b400d987a 0x57e05f872e8143 0x58634786310455 0x88a045c1a50115)) (q (w 0x18145488701048a 0x58e182849b0b0a 0x126c1fc85810d39 0x1b3436b83da82cb) (w 0x162c505800882db 0x5be2d885ad0b72 0x1aec26682271265 0x122c24d83f902c6)))) (q (q (q (w 0x99a0b1c3050cc6 0xc8415b82db05aa 0x1bfc3478931063a 0x5c62498a490e02) (w 0x1a7436084fb13cd 0x5ce182819f165a 0x5b434a868f0429 0x245a0b6c6630916)) (q (w 0x5b6200816d0926 0xc140bcc09d100d 0xf1c2ce86df15e2 0x100441c887702da) (w 0x5ee05f873882db 0x5b442d417d833e 0x21ec11681510bda 0x1ac002887f13d2))) (q (q (w 0x31a0b6c5d102fa 0x5fe00384ff156e 0xea408683cf1525 0x1fc20c814b0146) (w 0x1de452781a502fe 0x1ce438a81cf00e2 0x201c18280bf001a 0x27a40b6809d01b6)) (q (w 0x1ac002887b10fe 0x2e1a006c0070ba2 0x293c14d407186a6 0x27440a80730f06) (w 0x2ccc3a3807106b6 0x47418284e880e3 0x1c404e837b102a 0x10ac5a085d51186)))))) (q (q (q (q (q (w 0x2ec592813d091e 0x281a038c00712be 0x117436283611362 0xda4200811f099a) (w 0x123c2ea84c510da 0xbf4060407f8676 0x27fc32686310642 0x1b3402b88190d1e)) (q (w 0x1334556809d04ba 0x1d2c04a840101fe 0x215c45988bd009a 0x1403f835b10da) (w 0x4f42478b41164a 0x10ac5a9895f0176 0x1fe00385d5007e 0x3f2051c19f0e95))) (q (q (w 0x1e1c12e8ad51296 0xc0440c804d01fe 0x1fc04e80db12d2 0xfc2158b530146) (w 0xc144ce407f8baa 0xda439f811f0256 0x28e002874106a6 0x2aa4381825d0275)) (q (w 0x89402289a3008e 0x28c04e872f060a 0x1d0439b85790802 0x123c2158005098a) (w 0x1332022c5d5007e 0x2182023c401021e 0xd84023886300da 0xd4c1b4811f08ba)))) (q (q (q (w 0x10ac2ea8005098a 0x472036c33b091e 0x13341b086cd0582 0x562023c401008e) (w 0x894051c77707d2 0x218c4028579039e 0x14036809d008e 0xcec247842b0baa)) (q (w 0x1140cf8b33008a 0x8840aa40459666 0x31c2aa81a1043a 0xdec55f83a707c6) (w 0x1ccc04e80db00db 0x1c403f804512ee 0x50c5bf80bb007e 0x2ccc09e8b2512be))) (q (q (w 0x1ac2ea8005001a 0x1c52006c0070ba2 0x2a44063826507aa 0x293c43d848f0972) (w 0x116c08c8116808b 0x26fc27b85bf022a 0x25142ea83490ad6 0x45c0018c9080ff)) (q (w 0x1fc27f84570866 0x1de45278045128a 0x1ce418289e9039e 0x27405f880710fe) (w 0x148428e885b10e6 0x14116887b02fa 0xe003851b0baa 0x5c41e0817302c5))))) (q (q (q (q (w 0x1124182819f02ca 0x1fe3998b86808b 0x230c40a804510d2 0x17b445a88af0e8e) (w 0x123c599800502a2 0x1c04e80b5027a 0x21b439988a8808b 0x30645985210a3a)) (q (w 0x31e3a085210e6d 0xc1434789ff00e9 0x22ac40786cd00ae 0x100429084cd155a) (w 0xd4c0514075833e 0x15e443081cf044a 0x1d443188050a3a 0x123c599842b018e))) (q (q (w 0x25dc399806c80eb 0xfc02280c100ea 0x2dfc05d809d0062 0x4f4592895f0286) (w 0x1ac006851b0006 0x1c2e880050baa 0x54056868c8007 0x35400a400d8332)) (q (w 0x2f64006887e808b 0x1d6c43b873905ba 0x2fc05a808d0ba2 0x1b61fa80b3013a) (w 0x8b431b80450119 0x53c3ad82dd10f6 0x1d600185d100da 0x5e4046c2dd0d15)))) (q (q (q (w 0x17444f4875b00ea 0x14001806d029e 0x2455f80ae80db 0x4845cd89770e66) (w 0x10ac144803901da 0xb7402580148073 0x2d0405f80388097 0x1754036842b12be)) (q (w 0x17ba001c003000a 0x185c2f1406d81f6 0x11a03ac5d501b6 0x2304290841f033e) (w 0x1d42e5886b1162 0x257c247833b0176 0x14262813d164a 0x94400383190baa))) (q (q (w 0x17aa023c0030b96 0x1d60178595142a 0x12e425b83bf0011 0x5943c281710cc6) (w 0x12c18280730892 0x123c05d809d102e 0x214c21b813d12be 0x67c00288b11172)) (q (w 0x21ac2ca8251000e 0x11a2039c41f00ea 0x172c03982510e66 0xa9a001c003008e) (w 0x54c00440478972 0x1ce0038a4f07aa 0x10ac4af8b410071 0x224a01cc5d5000a))))))) (q (q (q (q (q (q (w 0xac44840758136 0x804036880a8137 0x225439e8899013a 0x3144072877d113a) (w 0x123c2ea8095008e 0x28e2e7809a80db 0x1c09e8b2500da 0x27a409285f480db)) (q (w 0x21cc42d887f10f6 0x1c5404a80db100e 0x18241398c51013a 0x1403688710e72) (w 0x1a5403580bf0baa 0x54400185ed0756 0x42036c003054a 0x4fc034801d0052))) (q (q (w 0x6940b4816b0086 0x1f408382f70432 0x17440364011800e 0x104420e8008803b) (w 0x27a404688068053 0x1d6c39c806b013a 0x14150803910fe 0x7400185d10b96)) (q (w 0xc2436d4003817e 0x10e158843e803b 0x4e4201819d0dc1 0x1dcc4b48aa7103e) (w 0x209439887ff0762 0x175401f842b091e 0xfc3098096807f 0x2dfc05d8117013a)))) (q (q (q (w 0x10ac4af8b410072 0x21c201fc003025a 0xfc0a880390102 0x11f4418403f80d6) (w 0x1ac01f800b104a 0x2c310403f8006 0x5ba03ec00300db 0x1f2040caf70ac2)) (q (w 0xfe003803f027a 0x207c3b984010aa5 0x20bc4148733008e 0xd845128c0a80fb) (w 0xd6c1b48127023a 0xcec247838f0802 0x236413851d104a 0x25a43ff81cf0ee5))) (q (q (w 0x1f4046881f1516 0x1cc441788290af2 0x4f42ea8005104a 0x1c2158b41164a) (w 0xc01c81430016 0x15e4061403f807e 0xc01f806c80fb 0x1b62e88c2a807f)) (q (w 0xfe01f8003067d 0x31b2040c5e50101 0x1dca011c4d70046 0x1ffc01184b31446) (w 0x314404e809501b6 0x121c150890b02ee 0x131401c87551042 0x1cc441985d5000a))))) (q (q (q (q (w 0x20841a180788047 0x1ffc015881f01f6 0x248c06d87730e1e 0x66c04e851b012a) (w 0xa844858c510d6e 0x20bc39885d5098a 0xc01f800b0046 0x2fc01f80190b96)) (q (w 0x18945f9832a8007 0x4d401b80f700ae 0x10040cf81e102c2 0x28f4366864d0d1e) (w 0xb1405386b88033 0xc8c0f08135048e 0x3141ee815d02b6 0x1eca011c19f05ba))) (q (q (w 0x5741ee84c911ea 0x1934379868d0d9a 0xb740cf86450c96 0xc8c17f8082806f) (w 0x19cc343815d07ba 0x194432a890f11f6 0x15c00080a702b6 0xdc64481350066)) (q (w 0x51416e819f183e 0xff40a44001818a 0x6bc2678371048a 0x1b344c58a49063a) (w 0x193446b88fb0d1a 0xc140cf86430c96 0x24c41fe84ce8067 0x26b4523868d1542)))) (q (q (q (w 0xc140cf82ef063a 0xe600389c4806f 0xed201fc00712c5 0x1c1634079800e) (w 0x25e0038c128107 0x5a2053c0070ad1 0x1c0a040ad800e 0x2ce003813c815f)) (q (w 0x27a060c00701bd 0x31545f84007800e 0x11204fc42b1736 0x127415d404585ba) (w 0x2c41240c38326 0x18c432b8022818f 0x208400c88068047 0x21dc41c800b013a))) (q (q (w 0x37e2e8885a81ab 0x10fc05d80190931 0x22ac45788490856 0x20a42e88875000a) (w 0x24745034019800a 0x3cc4d8811d06c2 0x10044eb81e10d8a 0x47c04f40e58856)) (q (w 0x15c43b980fb8286 0x354072818f033e 0x201a07ec5d50006 0x257c43f88210386) (w 0xc1403e4107816a 0x152c31188bd1056 0x39c046843c80fb 0x15c40838833000e)))))) (q (q (q (q (q (w 0x175404e80e5033e 0x1004290807d098a 0xc07e80d50856 0x27408340078a42) (w 0x148403e80070176 0x2c00180190802 0x1c40a140078ba2 0xb74006800080e3)) (q (w 0xc22380710eca 0x257a000c8b5109e 0x20bc12480010176 0x600580071186) (w 0x19c40e1809d0c71 0x1004290807d0662 0x185c0918b8701d6 0x175400180190002))) (q (q (w 0x3ea000c00b098a 0x1c8c4e980078baa 0x1c9404e872f008a 0x100400587310186) (w 0x143a087470e96 0x44cf80010006 0x2c406c80788003 0x11440f400d808e)) (q (w 0x218c003800b0eb2 0x4aa003c869000a 0x1c0a18861023e 0xc1402287770eb2) (w 0x144318579039e 0x2014005881f10d2 0x439b80df013a 0x660058616800f)))) (q (q (q (w 0x6000800710d9 0x2b54079809f0ef9 0xc145ca89ff166e 0x24244058893113a) (w 0x254091809d18a2 0x1e82003c5d5000a 0x1754112836103e2 0x28a022c5790856)) (q (w 0x2540154007800e 0x2262015c5d518a2 0x1e015873d000e 0x175404a8c510a15) (w 0x11e2e7889e8057 0x4003802b00d9 0x605f8001054a 0x372003c5d110e9))) (q (q (w 0xb7400a402b8b9e 0x250455380b2802b 0x73c3b986210856 0x20cc41488250af2) (w 0x1c6002800b0e62 0x6606d80190bd5 0x1c4005809d0ffd 0x1c406d808e80e3)) (q (w 0x14399800680e3 0x1e0008005008e 0x3040e780ef0efd 0x250439982250e7e) (w 0x15e42ea842b008a 0x1d6c079807280f3 0x27fc38a8015166e 0x4bc38082650d1e))))) (q (q (q (q (w 0x67c182857911c6 0x174400080790e72 0x1ce40e7877880e7 0x1b203ec5790ba2) (w 0x403c807d00e6 0x31d4399862e80db 0x4038800700da 0x114399809a800f)) (q (w 0x1c449889d0a16 0x640008071000a 0x1ccc2f940078002 0x404e8287013a) (w 0x11604e82868033 0x14a003c0070031 0x42ea800701b6 0x92403f8000800f))) (q (q (w 0x28aa000c0bf000e 0x1e00085cb00d6 0x66002800b1051 0xdc312848f0155) (w 0x3cc07b80570e9a 0xc1401988dd026a 0x67c1f388c51172 0x340c040338b96)) (q (w 0x231405283670f0a 0x2ec4bf85cb01ea 0x2d431c85d50066 0x167c15280050cde) (w 0x28ea006c06b013a 0x21fc182803700ae 0xa4c05a819f10ee 0xdc43f40338ba2)))) (q (q (q (w 0xcc06680c910ee 0x942019c293016a 0xcc16981c505be 0x3406f800d008a) (w 0x36348800d0a16 0x36006806b0531 0xc006806b0055 0x11a2001c0070002)) (q (w 0x1e2e580d307ea 0x1c2e583f504a1 0x68a000c0010006 0x6fc44b8be3160e) (w 0x120c07c84c300ae 0x10040cf80c51862 0x67c1ec400386ca 0x3841fd8918800f))) (q (q (w 0x6fc5838174801b 0x67c24b8adf026a 0xae61880f9018a 0x1994465858304bd) (w 0xce02a861f0c4a 0x1b344f0805d1705 0x193423b836d11aa 0xde09988d10c86)) (q (w 0x12a019c0510065 0xc1436d4045892e 0x1da42a8875880a3 0x1cda029c7650ec6) (w 0x1562a88c9f0cb6 0x1c8438c85510e25 0x15e38b871d0e36 0x2044402802b101d)))))))) (q (q (q (q (q (w 0x12e24b80b50096 0x2a6c02580450e5d 0x1760818c308097 0x22cc43688331032) (w 0x12e029804b0e96 0x224c035c0351015 0x26442f889d104a 0x14000805b0096)) (q (w 0x1a3c32680228097 0x17a446040238d9a 0x42c780050b96 0x273424c406d8ca6) (w 0x9fc26686cd0c9a 0x125c00285510802 0x7f2038c00100b6 0x314015882f0082))) (q (q (w 0x213c45a874713d6 0x125c0028071115e 0x2192020c00100b6 0x14c020819700f6) (w 0x106002800100b6 0x15440286431399 0x21a404e8737032e 0x16c029804110c6)) (q (w 0x12a020c0050002 0x8c51e404b8016 0x12c15588330006 0x230c43684010a42) (w 0x1d2c4598857117a 0x16c00280530082 0x7944e640038002 0x10604e880a8047)))) (q (q (q (w 0x217c04c83650046 0x402d80051126 0x12c0ca80c68097 0xe00180990ebe) (w 0xe00182a500da 0xa025ca9b1065 0x16c2c74003817e 0x265c19f40538002)) (q (w 0x193434686cd11a6 0x22f405a89cd0c96 0x18c63a40559032 0x230c43f80550e96) (w 0x2a42488495092e 0x1b65b687fe80ab 0x178c2d985b700cd 0x111421780ec80e3))) (q (q (w 0x187c1a68017087a 0x342e786a1101a 0x203c4088129016a 0x11e40548807000a) (w 0x2f40808acb0906 0x203c2bc806d000e 0x1e00284531032 0xa0c13f8063008d)) (q (w 0x52006c0050002 0xc042bc83051292 0x15420f800d1272 0x14c02a800702be) (w 0xb7402840078006 0x1c02488c3102a 0x14c001838f00aa 0x65c0cc89388007))))) (q (q (q (w 0xe2e5809d0006 0x1da2003c00b0ea9 0x143b187530772 0x1c8a003c09d000e) (w 0x43ae8007017e 0xc1444e40038006 0x31c020810311ba 0x404c8881018a)) (q (w 0x2fc3af80c701d2 0x32c3b940038006 0x1434164848f0046 0x20cc0418233105a) (w 0x16dc13d80130086 0x16a404a85b30b6a 0x20a401383650246 0x14005881f0ffe))) (q (q (w 0x4b4000890b0252 0x131415080530152 0x2c41740078006 0x2742e58007001b) (w 0x4e212873a800f 0xa92003c0071271 0x56262800100b6 0x40c06b83051165)) (q (w 0x5e0028195101e 0x136c2708bbb001d 0x38c3868c1b0362 0xb7461887450206) (w 0x3e3048001018a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,131956428996661),(2,231),(3,8855337961072261242909),(4,14631420108),(5,193),(6,16107044928),(7,344403143553049529230392952739083944435737),(8,626470203692621456915219849361),(9,14362001432),(10,15100198965),(11,55009888320105569463803929),(12,835648),(13,8227972984244900380692),(14,4685896368825353633823),(15,3210026233041367851037),(16,52),(18,16979255381),(19,9335079445721493610551),(20,123709689569425),(21,172881056756109265415283791985043514302489),(22,9445872501803636555964),(23,1974505),(25,11601851326021518975445353038336094262323702800393),(26,38387195193896964582727705),(27,11601851326022018003905713063947442415175295213576),(28,139100905914525),(29,4706026644218901245786553649864768),(30,4868318109604165922084120947654791),(31,1153060605445677230),(34,38386973832963681350492189),(37,72544035579977141976752192),(38,11073994836),(41,704565),(43,72544035688075634574229520),(45,16980295766),(46,255041944922882353791269838873),(47,9731907719),(48,932355636938809479),(50,13490004103),(51,77380587633869426748178633),(52,131951194415241),(53,4543710399779469287821305916694553),(54,12214337590),(55,172884047721946165269810483385545120776214),(56,9445872508401981497545),(58,1139537160098857056),(59,314470925933343368480821796889),(64,633901773933556346114761162927),(67,1013398437380734992),(69,8892312515668482334856),(72,15100084248),(73,139102583947390),(74,1908965),(75,1153060608197116061),(76,15033171992),(78,183),(80,13422362648),(83,1153060609002422429),(84,8322211925),(86,9334836215053907296401),(87,4239536171769933726358021428469917),(90,1491011),(91,16913277052),(92,10330505479785952755729),(95,153),(99,15033172032),(103,10603724830),(104,125359358738485),(105,132506520821961),(107,19647332212729982784610326),(109,1908937),(120,7564070381167729320071),(127,1044931881714614408),(130,4169401061503622676497),(132,16174686353),(133,16174686383),(134,11879702673),(136,1908913),(137,11745419399),(141,139104396026044),(145,17181884645),(150,14227767360),(163,38386604799000266578067481),(166,77380587593332631518183569),(171,125357210992693),(175,12214255640),(189,14227767320),(193,279805582297442755326731616278),(228,712789),(231,4685968444011242053657),(234,31133049917325893372657684),(241,819741999438700567),(242,1265559328744988697),(243,12952928328),(244,15235457220),(256,8194407950801318875095517702299680),(321,1139537163924963430),(331,1080981019094589574),(335,9445872504003666550984),(336,16912449632),(338,16912220213),(384,1032216),(415,1032256),(418,633893309866232403139719585846),(448,572004986129932319),(453,4827783005190447967763901656973446),(459,257515709381291294091886379016),(476,38387195238940657437827097),(482,14698586308),(486,4868332964281059952614886513688712),(527,16912449560),(552,103367843486942513972305945),(564,138553766936629),(591,34155733464316877956636703),(642,31435871731111196889497625),(646,69824827285535),(679,1387199398966370324),(680,4685981958111478079561),(697,1139528367697231896),(703,1153045214363123871),(724,1139536614907355324),(761,125356539822133),(762,96718751551107551914565649),(788,3514711),(789,8215069155850157857294708054753286),(792,3547445),(794,1139542662221308052),(805,3514649),(806,3547417),(826,959377232085696625),(839,3547457),(867,1139528367697264668),(872,3449191),(951,633901773527669425848630968480),(976,13208440776058035019846),(1011,140752588513313),(1131,3383607),(1134,2287643980713353723924),(1142,188574767759422),(1147,38387564200843729393082399),(1158,140754468921580),(1180,524312),(1191,10470236188),(1193,1153054010859135136),(1202,1044947826982305928),(1219,103367843513964111937658905),(1221,1396185707835744294),(1223,138548666081304),(1231,125354526547992),(1236,12987016787982039588881),(1242,3137847),(1265,3468379737511575207961),(1279,3547447),(1288,69516998200529211267407897),(1303,59847953106111429574983815),(1326,76171182117838041390915780),(1327,140752589545632),(1356,210022760964190),(1358,9335052420825128099997),(1400,1860056472676524094),(1403,1153060609606951141),(1418,12618144956902162227225),(1431,1085491220154228896),(1432,1540278906014588953),(1435,1396185707835744278),(1442,11437553330685716389913),(1460,633901773527601863057657626768),(1461,1153054010859307209),(1471,14295474323),(1488,1153045214564442269),(1493,1153060608935633044),(1495,9335137996365948010660),(1507,14093884489946423287870),(1508,4685909891719199383577),(1516,954848886466486293),(1543,1139548160853319905),(1549,1139528367697477686),(1560,255041944922882352690147565590),(1566,11806425167262682431505),(1576,139104731594977),(1586,3210012722241076404244),(1588,1153060609606852813),(1594,15301853237),(1599,141295700803637),(1615,1860056471602651158),(1616,7859218307239480049717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2512867 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x40c06b830510d9 0xa8400b800f100a 0x1c00a8195098a 0x2052007c5cb0006) (w 0x22bc445886900ba 0x1c0028001001e 0x2fc3a0400f813a 0x167200bc005002b)) (q (w 0x1a1436f831d0fce 0x155c2bc830515e2 0x9c091890d0e96 0x148430480bf0e5e) (w 0x2fc2b94017802e 0x131400b82a08047 0x138200bc00105ba 0xa60d6857f0052))) (q (q (w 0x1c00185cb002d 0x3c0018091001e 0xa45b44017813a 0x4dc3c184e114be) (w 0x21ec40a8635003e 0xa840548609055e 0x5c3a385cb098a 0x1c000800f0026)) (q (w 0x36c03840078006 0x16c012812d001f 0x131415086090002 0x6540a340178006) (w 0x19c60d85730126 0x2fc62885b30b6e 0x1824000805b01b6 0xc26282a105ba)))) (q (q (q (w 0x172c04e8007002e 0x1d7401a8768800f 0x2743a980050ec6 0x5c0078758802f) (w 0x1b1c304894f0e46 0x1d5400084c50542 0x172c00380030016 0x1e02d888c8007)) (q (w 0x14005804b1049 0x1c200bc001000e 0x1445888290c16 0xf140308008803f) (w 0x941a68156804b 0x1b044d4870f0076 0x40c0e78c9f0ee6 0x24e424b857916fe))) (q (q (w 0x20943ff86751066 0x36c04e801f0016 0x40038003002e 0x400380a9025a) (w 0x2844407400d801a 0x224c00a8005013a 0x2744024015800a 0x1aa00bc3b90aa2)) (q (w 0x5400b885f013a 0x25c08680fe802f 0x2bc1e6401f812a 0x237401e808505f6) (w 0x4445d580bb052e 0xfa008c011034a 0x3fa014c10d0072 0x752008c0290022))))) (q (q (q (q (w 0x67c08680ad0176 0x178407f40298206 0x2a7402b80110052 0x123c026804f00b2) (w 0x60c1cb878703d6 0x14081849f0a0a 0xd940cf80170152 0x1c00680150a42)) (q (w 0x206420080030002 0x340008007002e 0x4003801710da 0x5c44e809d001a) (w 0x460008007001a 0x5443585511189 0xa840008007001a 0x54403740118022))) (q (q (w 0x1934019862a802f 0x1b3416d82d50402 0xa60cf89a9020a 0x1c340788ca10049) (w 0x204400b80f90052 0xc405a83b9092e 0x7a42794029833e 0x2a40268c75069a)) (q (w 0x78c00b403181b6 0xc41dc80291022 0x19d404e80b5033e 0x25942068008802f) (w 0x17d41b08719074e 0x2a7431486851662 0x1df4247867f11ae 0x202c47b8077168a)))) (q (q (q (w 0x19d40328017113a 0x27406d8001000e 0x10f42df8a5c802f 0x194234834d0752) (w 0x4400b80db0cea 0x4003800d002a 0x5e05080118006 0x2f1a014c5510601)) (q (w 0x15e41828b37136a 0xd843d0873e8063 0x3c40128a2f069a 0x30f44c5870303d6) (w 0x1bec34789ff0da2 0x1c945e380f30e02 0x15e447b83050062 0x1940af80bf0e96))) (q (q (w 0xa400b809d0cea 0x2640018007002a 0x4600680010022 0x1414183b90125) (w 0x400380a910fa 0x5404e8c1a802b 0x400380a910fa 0x2a40088871001a)) (q (w 0x21f200ac001000e 0x400380a90046 0x230a008c011002a 0x5600288af0772) (w 0x226400a809d1029 0x440008007001a 0x3405f8746801b 0x17d4043400d8022)))))) (q (q (q (q (q (w 0x235c247868509b6 0x465a2807711ee 0x5601681670edd 0x10a42768069003d) (w 0x297c2708c69087a 0x44c2d985b7121a 0x16a404b812302ce 0x2dfc304800f002a)) (q (w 0xc007c635052e 0x24a00ac00d016e 0x216c04e8807006a 0x444034017825a) (w 0x36c2f180930bae 0x142628075002e 0x2dc09686090006 0x2a400a887b001a))) (q (q (w 0x2da003c001000e 0x2dc0038023001e 0x172c0018001001a 0xd940f281308007) (w 0x2c38740078206 0x18c42a780fe801b 0x11444f186b303d6 0x3408480c7092e)) (q (w 0xbc003804f00b2 0x14c00c83650006 0x67401b400780da 0x20ac387849700b2) (w 0x2d40058053104a 0x360298103013a 0x1bfc17d8a9904b5 0x18a4476808903d6)))) (q (q (q (w 0x125c22880ad13c6 0x2c41288310eaa 0xc084805306ca 0xd941c0800d019e) (w 0x1b406280bb00a6 0x1e00c809d000e 0x3630386131061 0x20c42e7811b104d)) (q (w 0xc00382d30016 0x34c0ab4007867e 0x1c0f3881f1042 0x55a003c0030b2a) (w 0x178c00585b315ee 0xbc0068007016e 0x1e2e885cb0006 0x17c2c584130715))) (q (q (w 0x29c04580090112 0xa84084814d153a 0x1d7c3be8719091e 0x261c05c844f0b96) (w 0x41c783651862 0x192c0818003005e 0x18a458a80051126 0x1c0298b450cfe)) (q (w 0x217c06980d08013 0x18a458a88710012 0x1c0018b450cfe 0x16e45d7400980a6) (w 0x23140268c7515ee 0x172c0048003005e 0x2e0408af68013 0x29c08585cf101a))))) (q (q (q (q (w 0xc017802b0ea6 0x2044002880f016a 0x16029880b000e 0x1440280d30be5) (w 0x201c40b88190006 0x178a002c5cb0012 0x9c2b08009921a 0xa94001802f0002)) (q (w 0x2daa006c005098a 0xa7c05d89530036 0x16cc2db8af7087e 0xc01780530bc6) (w 0x2f64632400f816e 0x123c5978ba1030a 0x19fc3bc86290896 0x21fc5a283050a1a))) (q (q (w 0x1c001800f10b6 0x340298103000a 0x743b8400d8b96 0x2dac1a28185091e) (w 0xa7c169842112a6 0x2457b85f90ace 0x20642f185b3000e 0x13141528003005e)) (q (w 0x274002800d100e 0x260e48052800b 0x2f241504005800a 0x1430385cb102e) (w 0x31fc02980070006 0x27400180050b2a 0x267a003c939000b 0x1c8c053810b0016)))) (q (q (w 0x14001802f017e 0x2743978045131e 0x4c00380bf0e96 0x107a003c001000a) (w 0x172c0018607000a 0x34c39f4007800e 0x142e780bf0e6e 0x303c013400b8006)) (q (w 0x175c39785cb0542 0x2fc01785e30b66 0x1404c80030c22 0x5ec00580070002) (w 0x108009000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h20 h44 h58 h64 h92 h108 h110 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2512867 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4051,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z982,Z2028,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z296 u69 69),Z4124,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1282,Z2343,Z3579⟩,⟨Z521,Z1558,(R (R Z2615 u49 49) u59 59),Z3886⟩,⟨Z774,Z1809,Z2823,Z3974⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4068,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1066 85),Z2054,Z3322⟩,⟨⟨Z404,Z4142,Z404,Z404⟩,(R u92 Z1370 92),Z2395,Z3665⟩,⟨Z557,(R (R Z1631 u28 28) u64 64),Z2653,(R Z3917 u127 127)⟩,⟨Z797,(R Z1865 u108 108),(R Z2884 u64 64),Z3995⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4085,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1128,(R (R Z2167 u108 108) u122 122),Z3427⟩,⟨⟨Z463,Z4163,Z463,Z463⟩,(R u21 Z1449 21),(R Z2433 u127 127),Z3758⟩,⟨Z647,Z1725,(R u124 Z2690 124),Z3933⟩,⟨Z824,(R u37 Z1907 37),(R u121 Z2943 121),(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z174,Z4106,Z174,Z174⟩,Z1191,Z2222,Z3517⟩,⟨Z500,Z1514,(R (R Z2487 u108 108) u110 110),Z3828⟩,⟨Z700,Z1765,Z2790,Z3953⟩,⟨Z930,(R u101 Z1985 101),(R u124 (R u92 Z3096 92) 124),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4055,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 Z1023 92),Z2042,(R u124 Z3302 124)⟩,⟨⟨Z334,Z4128,Z334,Z334⟩,(R u92 Z1317 92),Z2352,Z3616⟩,⟨Z532,Z1563,(R (R Z2620 u49 49) u59 59),(R Z3900 u20 20)⟩,⟨Z780,Z1814,Z2839,(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4072,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2060,Z3328⟩,⟨⟨(R u65 Z434 65),(R Z4147 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u124 (R u92 Z1424 92) 124),Z2402,Z3708⟩,⟨Z565,(R u92 Z1651 92),Z2676,Z3921⟩,⟨Z807,(R Z1870 u108 108),Z2898,Z3999⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4089,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1132 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3436⟩,⟨Z473,(R u85 Z1481 85),(R (R Z2458 u44 44) u64 64),Z3762⟩,⟨(R Z666 u69 69),Z1750,Z2696,Z3938⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1932 101),(R u58 (R u57 Z2952 57) 58),(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z179,Z4110,Z179,Z179⟩,Z1214,(R u101 Z2313 101),Z3524⟩,⟨Z504,Z1525,Z2579,Z3854⟩,⟨(R Z720 u110 110),Z1775,Z2794,(R Z3960 u127 127)⟩,⟨Z934,(R u101 Z1995 101),(R u121 Z3150 121),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1033 92),Z2046,(R u124 Z3307 124)⟩,⟨⟨(R Z349 u69 69),Z4133,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1339 u122 122),Z2383,Z3620⟩,⟨Z545,Z1587,Z2642,Z3904⟩,⟨Z785,Z1834,(R Z2856 u127 127),Z3985⟩⟩,⟨⟨⟨Z88,Z4077,Z88,Z88⟩,(R u21 Z1085 21),(R u121 Z2102 121),Z3339⟩,⟨⟨(R u65 Z443 65),Z4152,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u124 (R u92 Z1433 92) 124),Z2413,Z3722⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),(R u124 Z2681 124),Z3925⟩,⟨Z812,(R u101 Z1890 101),Z2911,Z4004⟩⟩,⟨⟨⟨Z146,Z4096,Z146,Z146⟩,(R u85 Z1166 85),(R (R Z2196 u41 41) u59 59),Z3451⟩,⟨Z481,Z1496,Z2469,Z3787⟩,⟨Z671,Z1754,(R u101 (R u85 Z2742 85) 101),Z3944⟩,⟨Z883,(R u101 Z1938 101),(R u58 (R u57 Z2956 57) 58),(R Z4025 u20 20)⟩⟩,⟨⟨⟨Z186,Z4115,Z186,Z186⟩,Z1220,(R u101 Z2322 101),Z3564⟩,⟨Z511,Z1542,(R Z2589 u122 122),Z3874⟩,⟨Z724,Z1791,Z2799,Z3965⟩,⟨Z956,(R u101 Z1999 101),Z3186,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4064 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1060 85),Z2050,Z3317⟩,⟨⟨Z400,Z4137,Z400,Z400⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2389,Z3654⟩,⟨Z551,Z1606,Z2646,Z3909⟩,⟨Z793,(R Z1844 u44 44),Z2869,Z3990⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4081,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1108 85),(R (R Z2139 u41 41) u44 44),Z3372⟩,⟨⟨Z455,Z4158,Z455,Z455⟩,(R u124 (R u92 Z1438 92) 124),Z2426,Z3747⟩,⟨(R Z613 u108 108),(R u101 (R u65 Z1704 65) 101),Z2686,Z3929⟩,⟨Z819,(R u101 Z1896 101),(R u121 Z2939 121),Z4013⟩⟩,⟨⟨⟨Z159,(R Z4102 u127 127),Z159,Z159⟩,(R u85 Z1171 85),(R Z2218 u108 108),Z3467⟩,⟨Z492,Z1504,(R (R Z2483 u108 108) u110 110),Z3816⟩,⟨Z693,Z1760,Z2767,Z3949⟩,⟨Z924,(R u37 Z1959 37),(R u121 Z3039 121),(R Z4029 u20 20)⟩⟩,⟨⟨⟨Z284,Z4119,Z284,Z284⟩,Z1230,Z2333,Z3572⟩,⟨Z516,Z1547,Z2594,Z3882⟩,⟨Z763,Z1799,Z2811,Z3970⟩,⟨Z971,Z2016,(R (R Z3207 u110 110) u122 122),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4052,(R u65 Z19 65),(R u65 Z19 65)⟩,Z983,Z2029,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4125,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1288,Z2344,Z3602⟩,⟨Z522,Z1559,(R (R Z2616 u49 49) u59 59),Z3895⟩,⟨Z775,Z1810,Z2824,Z3977⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4069,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1068 85),Z2055,Z3323⟩,⟨⟨Z405,Z4143,Z405,Z405⟩,(R u92 Z1372 92),Z2398,Z3666⟩,⟨Z558,(R (R Z1632 u28 28) u64 64),Z2659,Z3918⟩,⟨Z804,(R Z1866 u108 108),Z2887,Z3996⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4086,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,(R (R Z2168 u110 110) u122 122),Z3432⟩,⟨⟨Z470,(R Z4164 u127 127),Z470,Z470⟩,(R u21 Z1455 21),(R Z2434 u127 127),Z3759⟩,⟨Z648,Z1726,(R u124 Z2691 124),Z3934⟩,⟨Z830,(R u37 Z1909 37),(R u121 Z2944 121),(R Z4018 u20 20)⟩⟩,⟨⟨⟨Z176,Z4107,Z176,Z176⟩,Z1197,Z2276,Z3519⟩,⟨Z501,Z1515,(R u121 Z2516 121),Z3829⟩,⟨Z702,Z1771,Z2791,Z3954⟩,⟨Z931,(R u101 Z1986 101),(R u124 (R (R Z3099 u108 108) u122 122) 124),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1029 92),Z2043,(R u124 Z3303 124)⟩,⟨⟨Z335,Z4129,Z335,Z335⟩,(R u92 Z1325 92),Z2354,Z3617⟩,⟨Z538,Z1566,Z2630,Z3901⟩,⟨Z782,Z1815,Z2842,(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4073,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),(R u121 Z2093 121),Z3331⟩,⟨⟨(R u65 Z437 65),Z4148,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u124 (R u92 Z1427 92) 124),Z2404,Z3716⟩,⟨Z566,Z1656,Z2677,(R Z3922 u20 20)⟩,⟨Z808,(R u37 Z1875 37),Z2899,Z4000⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4090,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1133 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3437⟩,⟨Z474,(R u85 Z1487 85),(R Z2459 u64 64),Z3763⟩,⟨(R Z668 u69 69),Z1751,(R u37 (R u21 Z2710 21) 37),(R Z3939 u127 127)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1934 101),(R u58 (R u57 Z2953 57) 58),(R Z4022 u20 20)⟩⟩,⟨⟨⟨Z180,Z4112,Z180,Z180⟩,Z1215,(R u101 Z2316 101),Z3525⟩,⟨Z505,Z1533,Z2583,Z3861⟩,⟨(R Z721 u110 110),Z1782,Z2796,Z3962⟩,⟨Z936,(R u101 Z1996 101),(R Z3155 u127 127),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4060,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1038,Z2047,(R u124 Z3308 124)⟩,⟨⟨(R Z352 u69 69),Z4134,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1341,Z2385,Z3645⟩,⟨Z547,Z1596,Z2643,Z3906⟩,⟨Z787,(R Z1839 u44 44),(R Z2858 u127 127),Z3986⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4078 u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1104 85),(R u121 Z2106 121),Z3341⟩,⟨⟨(R u65 Z447 65),(R Z4153 u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u92 Z1434 92),Z2415,Z3724⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R u124 Z2682 124),Z3926⟩,⟨Z813,(R u101 Z1891 101),(R u121 Z2935 121),Z4007⟩⟩,⟨⟨⟨Z150,Z4099,Z150,Z150⟩,(R u85 Z1167 85),Z2207,Z3452⟩,⟨Z484,Z1500,Z2470,Z3789⟩,⟨Z681,Z1755,(R u101 (R u85 Z2745 85) 101),Z3945⟩,⟨(R Z906 u20 20),(R u101 Z1941 101),(R u124 (R u121 Z3027 121) 124),(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z191,Z4116,Z191,Z191⟩,Z1221,(R Z2325 u110 110),Z3566⟩,⟨Z512,Z1544,(R Z2591 u122 122),Z3875⟩,⟨Z747,Z1796,Z2802,Z3966⟩,⟨(R Z959 u20 20),(R u101 Z2000 101),Z3188,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4065,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1061 85),Z2051,Z3318⟩,⟨⟨Z401,Z4139,Z401,Z401⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2390,Z3656⟩,⟨Z554,(R (R Z1628 u28 28) u64 64),Z2647,Z3911⟩,⟨Z794,Z1845,Z2878,Z3991⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4082,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1109 85),Z2152,Z3412⟩,⟨⟨Z459,Z4159,Z459,Z459⟩,(R u124 (R u92 Z1439 92) 124),(R Z2429 u127 127),Z3749⟩,⟨Z618,Z1712,(R u124 Z2687 124),Z3930⟩,⟨Z821,(R u101 Z1898 101),(R u121 Z2940 121),Z4014⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4103,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1180,(R Z2219 u108 108),Z3488⟩,⟨Z495,Z1511,(R (R Z2484 u108 108) u110 110),Z3817⟩,⟨Z694,Z1761,Z2768,Z3950⟩,⟨Z925,(R u37 Z1961 37),(R u121 Z3040 121),(R Z4030 u20 20)⟩⟩,⟨⟨⟨Z286,Z4120,Z286,Z286⟩,(R u121 Z1271 121),Z2340,Z3575⟩,⟨Z518,Z1553,Z2601,Z3883⟩,⟨Z771,Z1800,Z2812,Z3971⟩,⟨Z972,Z2019,(R (R Z3209 u110 110) u122 122),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4053,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 Z1017 92),Z2030,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z331,Z4126,Z331,Z331⟩,(R (R Z1309 u25 25) u28 28),Z2345,Z3614⟩,⟨Z528,Z1560,(R (R Z2618 u49 49) u59 59),Z3896⟩,⟨Z777,Z1811,Z2826,Z3979⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4070,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1069 85),Z2057,Z3325⟩,⟨⟨(R u1 Z408 1),Z4144,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1375 92),Z2399,Z3668⟩,⟨Z559,(R u92 Z1639 92),Z2674,Z3919⟩,⟨Z805,(R Z1868 u108 108),Z2893,Z3997⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4087,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1130 21),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3433⟩,⟨⟨Z471,(R Z4167 u127 127),Z471,Z471⟩,(R u21 Z1461 21),Z2435,Z3760⟩,⟨Z651,Z1727,Z2692,Z3935⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1910 37),(R (R u121 Z2945 121) u122 122),(R Z4019 u20 20)⟩⟩,⟨⟨⟨Z177,Z4108,Z177,Z177⟩,Z1202,(R u37 Z2278 37),Z3521⟩,⟨Z502,Z1516,Z2537,Z3830⟩,⟨Z708,Z1773,Z2792,Z3957⟩,⟨Z932,(R u101 Z1987 101),(R u121 Z3137 121),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4057,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 Z1030 92),Z2044,Z3304⟩,⟨⟨Z343,Z4131,Z343,Z343⟩,(R u92 Z1326 92),Z2355,Z3618⟩,⟨Z539,Z1572,Z2636,Z3902⟩,⟨Z783,Z1817,Z2851,Z3983⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4074,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),(R u121 Z2096 121),Z3333⟩,⟨⟨(R u65 Z440 65),Z4149,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u124 (R u92 Z1429 92) 124),Z2409,Z3719⟩,⟨Z576,Z1659,(R u124 Z2678 124),Z3923⟩,⟨Z810,(R u37 (R Z1888 u5 5) 37),Z2907,Z4001⟩⟩,⟨⟨⟨Z139,Z4092,Z139,Z139⟩,(R u85 Z1156 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3439⟩,⟨Z475,(R u85 Z1490 85),(R (R Z2460 u44 44) u64 64),Z3764⟩,⟨(R Z669 u69 69),Z1752,(R u37 (R u21 Z2716 21) 37),Z3941⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1935 101),(R u58 (R u57 Z2954 57) 58),(R Z4023 u20 20)⟩⟩,⟨⟨⟨Z182,(R Z4113 u127 127),Z182,Z182⟩,Z1216,(R u101 Z2317 101),Z3545⟩,⟨Z506,Z1536,Z2586,Z3866⟩,⟨(R Z722 u110 110),Z1785,Z2797,(R Z3963 u20 20)⟩,⟨Z953,(R u101 Z1997 101),Z3158,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4061,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1044 21),Z2048,(R u124 Z3309 124)⟩,⟨⟨Z389,Z4135,Z389,Z389⟩,(R (R Z1362 u25 25) u28 28),Z2387,Z3649⟩,⟨Z548,(R Z1601 u127 127),Z2644,Z3907⟩,⟨Z789,(R Z1840 u44 44),Z2859,Z3987⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4079,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1106 85),(R u121 Z2109 121),Z3351⟩,⟨⟨(R u65 Z449 65),Z4154,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u124 (R u92 Z1435 92) 124),Z2417,Z3742⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),(R u124 Z2684 124),Z3927⟩,⟨Z816,(R u101 Z1894 101),(R u121 Z2936 121),Z4008⟩⟩,⟨⟨⟨Z152,Z4100,Z152,Z152⟩,(R u85 Z1168 85),Z2211,Z3454⟩,⟨Z486,Z1501,Z2471,Z3791⟩,⟨Z687,Z1757,(R u101 (R u85 Z2746 85) 101),Z3946⟩,⟨Z920,(R Z1957 u110 110),(R u124 (R u121 Z3028 121) 124),(R Z4027 u20 20)⟩⟩,⟨⟨⟨Z247,Z4117,Z247,Z247⟩,Z1227,Z2330,Z3569⟩,⟨Z513,Z1545,(R Z2592 u122 122),Z3880⟩,⟨Z748,Z1797,Z2803,Z3967⟩,⟨Z968,Z2009,(R (R Z3205 u110 110) u122 122),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4066,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1062 85),Z2052,Z3320⟩,⟨⟨Z402,(R Z4140 u127 127),Z402,Z402⟩,(R (R Z1366 u28 28) u59 59),Z2392,Z3658⟩,⟨Z555,(R (R Z1629 u28 28) u64 64),Z2648,Z3914⟩,⟨Z795,Z1848,(R Z2880 u64 64),Z3992⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4083,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1111 85),(R (R (R Z2164 u108 108) u110 110) u122 122),Z3415⟩,⟨⟨Z460,(R Z4160 u127 127),Z460,Z460⟩,(R u124 (R u92 Z1440 92) 124),(R Z2431 u127 127),Z3752⟩,⟨(R Z643 u5 5),Z1723,(R u124 Z2688 124),Z3931⟩,⟨Z822,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),(R Z4015 u127 127)⟩⟩,⟨⟨⟨Z172,Z4104,Z172,Z172⟩,Z1182,(R Z2220 u108 108),Z3501⟩,⟨Z496,Z1512,(R Z2485 u110 110),Z3823⟩,⟨Z697,Z1762,Z2769,Z3951⟩,⟨Z927,(R u37 Z1969 37),(R u121 Z3041 121),(R Z4032 u20 20)⟩⟩,⟨⟨⟨Z287,Z4122,Z287,Z287⟩,(R u121 Z1277 121),Z2341,Z3577⟩,⟨Z519,Z1554,Z2604,Z3884⟩,⟨Z772,Z1801,Z2814,Z3972⟩,⟨Z980,Z2022,(R (R Z3210 u110 110) u122 122),(R Z4049 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4054,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 Z1020 92),Z2031,(R u124 Z3301 124)⟩,⟨⟨Z333,Z4127,Z333,Z333⟩,(R u92 Z1316 92),Z2348,Z3615⟩,⟨Z531,Z1562,(R Z2619 u59 59),Z3897⟩,⟨Z778,Z1813,Z2838,(R Z3980 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4071,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1073 85),Z2058,Z3327⟩,⟨⟨(R u1 Z417 1),Z4146,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1393,Z2401,Z3670⟩,⟨Z562,(R u92 Z1644 92),(R u124 Z2675 124),Z3920⟩,⟨Z806,(R Z1869 u108 108),Z2897,Z3998⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1131 21),Z2170,Z3434⟩,⟨Z472,(R u85 Z1475 85),(R (R Z2456 u44 44) u64 64),Z3761⟩,⟨(R Z665 u69 69),Z1749,(R u124 Z2693 124),Z3936⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1913 37),(R u58 (R u57 Z2951 57) 58),(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z178,Z4109,Z178,Z178⟩,(R Z1205 u20 20),(R u37 Z2285 37),Z3522⟩,⟨Z503,Z1519,Z2541,Z3832⟩,⟨Z709,Z1774,Z2793,Z3959⟩,⟨Z933,(R u101 Z1988 101),(R u121 Z3138 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4058,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1032 92),Z2045,Z3306⟩,⟨⟨Z344,(R Z4132 u127 127),Z344,Z344⟩,(R u92 Z1328 92),Z2382,Z3619⟩,⟨Z543,Z1573,Z2641,Z3903⟩,⟨Z784,Z1818,(R Z2853 u127 127),Z3984⟩⟩,⟨⟨⟨Z87,Z4075,Z87,Z87⟩,(R u21 Z1080 21),(R u121 Z2100 121),Z3337⟩,⟨⟨(R u65 Z441 65),Z4150,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u124 (R u92 Z1430 92) 124),Z2412,Z3721⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),Z2679,Z3924⟩,⟨Z811,(R u101 Z1889 101),Z2910,Z4002⟩⟩,⟨⟨⟨Z141,Z4095,Z141,Z141⟩,(R u85 Z1159 85),(R (R Z2195 u44 44) u59 59),Z3445⟩,⟨Z478,(R u85 Z1493 85),(R (R Z2461 u44 44) u64 64),Z3784⟩,⟨(R Z670 u69 69),Z1753,(R u101 (R u85 Z2736 85) 101),(R Z3943 u20 20)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1937 101),(R u58 (R u57 Z2955 57) 58),(R Z4024 u20 20)⟩⟩,⟨⟨⟨Z183,Z4114,Z183,Z183⟩,Z1218,(R u101 Z2320 101),Z3563⟩,⟨Z508,Z1539,(R Z2588 u122 122),Z3868⟩,⟨(R Z723 u110 110),Z1787,Z2798,Z3964⟩,⟨Z954,(R u101 Z1998 101),(R (R Z3182 u61 61) u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨Z35,Z4063,Z35,Z35⟩,(R u21 (R Z1059 u5 5) 21),Z2049,(R Z3314 u127 127)⟩,⟨⟨Z396,Z4136,Z396,Z396⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2388,Z3652⟩,⟨Z550,(R Z1603 u127 127),Z2645,Z3908⟩,⟨Z790,(R Z1843 u44 44),Z2866,Z3988⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4080,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1107 85),Z2117,Z3353⟩,⟨⟨(R u65 Z450 65),Z4155,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u124 (R u92 Z1436 92) 124),Z2421,Z3746⟩,⟨(R u92 Z603 92),(R u101 (R u65 Z1703 65) 101),Z2685,Z3928⟩,⟨Z818,(R u101 Z1895 101),(R u121 Z2937 121),Z4010⟩⟩,⟨⟨⟨Z156,(R Z4101 u127 127),Z156,Z156⟩,(R u85 Z1170 85),(R Z2217 u108 108),Z3458⟩,⟨Z489,Z1503,(R (R Z2482 u108 108) u110 110),Z3792⟩,⟨Z692,Z1758,Z2753,Z3947⟩,⟨Z922,Z1958,(R u124 (R u121 Z3029 121) 124),(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4118,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1229,Z2332,Z3570⟩,⟨Z515,Z1546,(R Z2593 u122 122),Z3881⟩,⟨Z751,Z1798,Z2806,Z3969⟩,⟨Z969,Z2011,(R Z3206 u122 122),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4067,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1065 85),Z2053,Z3321⟩,⟨⟨Z403,Z4141,Z403,Z403⟩,(R u92 Z1369 92),Z2394,Z3660⟩,⟨Z556,(R Z1630 u64 64),Z2650,Z3916⟩,⟨Z796,Z1860,(R Z2883 u64 64),Z3994⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4084,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1112 85),(R (R (R Z2166 u108 108) u110 110) u122 122),Z3424⟩,⟨⟨Z462,(R Z4161 u127 127),Z462,Z462⟩,(R u92 Z1441 92),(R Z2432 u127 127),Z3756⟩,⟨Z645,Z1724,Z2689,Z3932⟩,⟨Z823,Z1905,(R u121 Z2942 121),(R Z4016 u127 127)⟩⟩,⟨⟨⟨Z173,Z4105,Z173,Z173⟩,Z1190,(R Z2221 u108 108),Z3505⟩,⟨Z498,Z1513,(R Z2486 u108 108),Z3826⟩,⟨Z698,Z1763,Z2778,Z3952⟩,⟨Z929,(R u37 Z1972 37),(R u124 (R u92 Z3085 92) 124),(R (R Z4033 u20 20) u127 127)⟩⟩,⟨⟨⟨Z288,(R Z4123 u127 127),Z288,Z288⟩,(R u121 Z1280 121),Z2342,Z3578⟩,⟨Z520,Z1557,Z2613,Z3885⟩,⟨Z773,Z1808,Z2815,Z3973⟩,⟨Z981,Z2025,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4050⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
