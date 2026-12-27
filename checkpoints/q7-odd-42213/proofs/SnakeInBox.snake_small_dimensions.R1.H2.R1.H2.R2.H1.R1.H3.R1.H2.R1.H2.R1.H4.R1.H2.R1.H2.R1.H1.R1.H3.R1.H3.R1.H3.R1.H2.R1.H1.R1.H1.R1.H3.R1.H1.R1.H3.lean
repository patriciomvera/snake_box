import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2714885 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 106114751766673) (lf 66526426882121) (lf 3211569)) (node (lf 82814444134824463330082835) (lf 12953493677) (lf 6913040483) (lf 3482023)) (node (lf 6715326495144419672198) (lf 56630151028807) (lf 15973843120) (lf 117661166649416)) (node (lf 1351717) (lf 7449747535) (lf 2040024) (lf 1351717))) (node (node (lf 13221798021) (lf 1482805) (lf 1117012018962530504) (lf 3227973)) (node (lf 46732801155093) (lf 69823350956087) (lf 1062975421309026468) (lf 3506559)) (node (lf 720660063086346376) (lf 963883583378350214) (lf 2023651) (lf 138553901154406)) (node (lf 15503581351) (lf 14027448465) (lf 8523833439) (lf 15503581351))) (node (node (lf 1122313) (lf 93694038668630720082395158) (lf 68725718556749) (lf 3375445)) (node (lf 117110136316053) (lf 7084410014100092207262) (lf 57731273498697) (lf 116558702215196)) (node (lf 981886983952629915) (lf 114912455598217) (lf 7852564565) (lf 981886983952629915)) (node (lf 12483674284) (lf 14698569875) (lf 8523817025) (lf 12483674284))) (node (node (lf 15944059559941) (lf 66524816023607) (lf 52232909938719) (lf 3318163)) (node (lf 47832446984199) (lf 55531042021381) (lf 1957999) (lf 1474612)) (node (lf 18144022470673) (lf 14631420108) (lf 16712130775) (lf 18144022470673)) (node (lf 12819226791) (lf 103367511432038939215151174) (lf 3490067) (lf 12819226791)))) (node (node (node (lf 9798992004) (lf 1466419) (lf 66526426865689) (lf 3506485)) (node (lf 7748434236364146507923) (lf 16980123821) (lf 57731139264549) (lf 3375481)) (node (lf 84628054144109948558278664) (lf 56630687883271) (lf 974965) (lf 136352864600136)) (node (lf 11611185285) (lf 14966989007) (lf 17114833147) (lf 11611185285))) (node (node (lf 4764803079) (lf 11363716797751741530132) (lf 6376104027) (lf 3342663)) (node (lf 83417800140907063963435012) (lf 140200686117051) (lf 61029808365607) (lf 86871619387416)) (node (lf 972865490711134344) (lf 1646665) (lf 2056403) (lf 972865490711134344)) (node (lf 1035927981531652230) (lf 14027399313) (lf 69827243532351) (lf 1035927981531652230))) (node (node (lf 84122371432583) (lf 93696104730989123407757334) (lf 139103053766869) (lf 3490133)) (node (lf 1237015) (lf 12953575601) (lf 68726792429645) (lf 139648446742556)) (node (lf 8117288054694580748428) (lf 7969930299079227113608) (lf 8523817079) (lf 8117288054694580748428)) (node (lf 1450157) (lf 102762089264516544363790356) (lf 3195139) (lf 1450157))) (node (node (lf 918828892453732493) (lf 66524279119897) (lf 12913288357382577569822) (lf 3391845)) (node (lf 100615985504407) (lf 112713432342661) (lf 16040911023) (lf 139650057355316)) (node (lf 18143888220177) (lf 7315497029) (lf 17114783927) (lf 18143888220177)) (node (lf 16040583343) (lf 103367511432038939215052822) (lf 3408153) (lf 16040583343)))) (node (node (node (lf 2483200005) (lf 3959873587) (lf 119311441764505) (lf 3473719)) (node (lf 46730922074131) (lf 16979959965) (lf 107598678076773038304280644) (lf 3539321)) (node (lf 84628054252200188107194376) (lf 113812943986823) (lf 974931) (lf 126458199326806)) (node (lf 15369281669) (lf 16040714439) (lf 2072701) (lf 15369281669))) (node (node (lf 11208302727) (lf 12148170917) (lf 16846135515) (lf 3490121)) (node (lf 99516339626131) (lf 106115691307167) (lf 108203214782563847118569510) (lf 1245208)) (node (lf 50029859676187) (lf 99135754527523827993837576) (lf 1728691) (lf 50029859676187)) (node (lf 11812520100) (lf 6107603027) (lf 1148555360443678942) (lf 11812520100))) (node (node (lf 13490004103) (lf 1107989974220161174) (lf 121510330736797) (lf 3473751)) (node (lf 30238650343447) (lf 106115624206496) (lf 16980484325) (lf 117658348077086)) (node (lf 52228882915351) (lf 972891882211803272) (lf 8523800679) (lf 52228882915351)) (node (lf 1941677) (lf 102762974726248130400518164) (lf 3326211) (lf 1941677))) (node (node (lf 87420906365063) (lf 1532083) (lf 140202699579599) (lf 3359079)) (node (lf 118209782161559) (lf 125908377247941) (lf 140203773452495) (lf 1490998)) (node (lf 88521357631633) (lf 15906513101) (lf 2039929) (lf 88521357631633)) (node (lf 1369121227842879504) (lf 8191327264458147414166) (lf 3440925) (lf 1369121227842879504)))) (node (node (node (lf 11074084997) (lf 12148170899) (lf 136903762026697) (lf 3375425)) (node (lf 29139004497941) (lf 1564735) (lf 130307497435301) (lf 3416479)) (node (lf 88520954912905) (lf 127008023109831) (lf 811059) (lf 2064508)) (node (lf 56628540203047) (lf 8781650092566125265038) (lf 14020088513050675347548) (lf 56628540203047))) (node (node (lf 11208417415) (lf 31339772796967) (lf 9224371956933029675162) (lf 3260747)) (node (lf 99516339658901) (lf 140200551866527) (lf 1108012517094375590) (lf 139648178307096)) (node (lf 102814874558611) (lf 119310502125765) (lf 8121131093) (lf 102814874558611)) (node (lf 11812503688) (lf 14698586323) (lf 1148553160883421374) (lf 11812503688))) (node (node (lf 13490004101) (lf 35737953558581) (lf 1135028616763637916) (lf 3244381)) (node (lf 47832447000599) (lf 46734143692805) (lf 16980484269) (lf 139648580960286)) (node (lf 8191210140627843104918) (lf 181425459019852) (lf 7986798647) (lf 8191210140627843104918)) (node (lf 7449600047) (lf 990909030104334484) (lf 3547567) (lf 7449600047))) (node (node (lf 927837191354310790) (lf 16980123835) (lf 1004422578034032798) (lf 3539303)) (node (lf 100615985488007) (lf 1026932878649892996) (lf 16040960209) (lf 139650191573046)) (node (lf 106113677893785) (lf 15906611405) (lf 16712122584) (lf 106113677893785)) (node (lf 106114751783057) (lf 1777753) (lf 3522847) (lf 106114751783057))))) (node (node (node (node (lf 1106053) (lf 12953460909) (lf 48934106505241) (lf 3375413)) (node (lf 10134659219) (lf 12953493661) (lf 15504023779) (lf 3359091)) (node (lf 7896026205551422750854) (lf 56630687899719) (lf 130857723101360) (lf 1638472)) (node (lf 55528894341157) (lf 6375989319) (lf 2056315) (lf 55528894341157))) (node (node (lf 7231862348606289805445) (lf 29140480991253) (lf 977398781112287384) (lf 3260741)) (node (lf 46731190509573) (lf 69823216672799) (lf 129757741613220) (lf 3539327)) (node (lf 7969714099905612644488) (lf 1035941177416278150) (lf 2023635) (lf 139653412798566)) (node (lf 12282290311) (lf 14027432137) (lf 8523735135) (lf 12282290311))) (node (node (lf 40133852209159) (lf 93696104730989123407855654) (lf 51132995575837) (lf 3391829)) (node (lf 117108525670533) (lf 1581121) (lf 66527500755017) (lf 117658213859356)) (node (lf 10478164982626875818004) (lf 119310502109321) (lf 7852564533) (lf 10478164982626875818004)) (node (lf 1417261) (lf 1744981) (lf 8389599297) (lf 1417261))) (node (node (lf 24740957921293) (lf 66524279136281) (lf 69825364418639) (lf 3342687)) (node (lf 87421443301523) (lf 11953940561512800755716) (lf 69826438291535) (lf 125356405981236)) (node (lf 35736342749213) (lf 1679437) (lf 16712130743) (lf 35736342749213)) (node (lf 11745419407) (lf 103366625961301253300994070) (lf 3522835) (lf 11745419407)))) (node (node (node (lf 1089541) (lf 3691421747) (lf 66526426767385) (lf 3522869)) (node (lf 1220629) (lf 16980123805) (lf 59930162520101) (lf 3408249)) (node (lf 84628054252200188107210772) (lf 12027736546106405347334) (lf 958563) (lf 117661971955796)) (node (lf 15369347237) (lf 16040730831) (lf 16980599003) (lf 15369347237))) (node (node (lf 2617434119) (lf 93091568007182266614972436) (lf 6376087635) (lf 3375433)) (node (lf 86321931657363) (lf 106115691372719) (lf 108203214782563847118798918) (lf 98966247473176)) (node (lf 972865490711117960) (lf 48933166964805) (lf 2056371) (lf 972865490711117960)) (node (lf 11879637157) (lf 941365585509941392) (lf 115457101795695841518534718) (lf 11879637157))) (node (node (lf 9731907719) (lf 93696104730988573316399126) (lf 121510733455517) (lf 3539285)) (node (lf 17044108140563) (lf 12953575585) (lf 68726792429613) (lf 98966650126366)) (node (lf 1302559) (lf 936859236700815496) (lf 8121147495) (lf 1302559)) (node (lf 1417381) (lf 102762974726248130400632852) (lf 3227907) (lf 1417381))) (node (node (lf 1171471) (lf 66524816023577) (lf 140202699612375) (lf 3457381)) (node (lf 118208171548823) (lf 125908377215173) (lf 17114718415) (lf 105565330604086)) (node (lf 35736342732825) (lf 7315628109) (lf 16577781975) (lf 35736342732825)) (node (lf 16040452239) (lf 122610110881991) (lf 3490073) (lf 16040452239)))) (node (node (node (lf 4630683653) (lf 3691405331) (lf 136903762043081) (lf 3506487)) (node (lf 46731190509587) (lf 864793395117523100) (lf 107598678076773038304280612) (lf 3187075)) (node (lf 88520954929301) (lf 127008023060679) (lf 974899) (lf 1867876)) (node (lf 125906229436549) (lf 13893165199) (lf 8389615725) (lf 125906229436549))) (node (node (lf 13355786375) (lf 12148056213) (lf 14832853147) (lf 3162443)) (node (lf 117108525670547) (lf 140200686117039) (lf 1108016365720846534) (lf 125354526933016)) (node (lf 10404369013426501156891) (lf 99135754527527676485877768) (lf 1126035161941164210) (lf 10404369013426501156891)) (node (lf 96768164659336) (lf 6107619411) (lf 1148555360443678910) (lf 96768164659336))) (node (node (lf 9731907717) (lf 1107986125593821334) (lf 139103053717661) (lf 3490135)) (node (lf 47830836387863) (lf 1613893) (lf 15906676941) (lf 1294366)) (node (lf 86441664369572614550798358) (lf 647245) (lf 8523800663) (lf 86441664369572614550798358)) (node (lf 1433647) (lf 990910679573217476) (lf 3350935) (lf 1433647))) (node (node (lf 96217938927759) (lf 1532059) (lf 122609976598687) (lf 3408231)) (node (lf 100615985488019) (lf 117111747289221) (lf 140203773452463) (lf 125356540198966)) (node (lf 106113677910173) (lf 14832738501) (lf 8121147497) (lf 106113677910173)) (node (lf 12953460911) (lf 9076798002144061571222) (lf 3490077) (lf 12953460911)))) (node (node (node (lf 13221568645) (lf 12550856883) (lf 119311307448473) (lf 3522881)) (node (lf 46731190542357) (lf 35738356244535) (lf 129757741859012) (lf 3441021)) (node (lf 119307817394325) (lf 118211393151111) (lf 679987) (lf 2080894)) (node (lf 56628540137479) (lf 1712209) (lf 16980484317) (lf 56628540137479))) (node (node (lf 13355901063) (lf 34638441930791) (lf 1810525) (lf 3293515)) (node (lf 117108525703317) (lf 140200551833775) (lf 1108016365720617126) (lf 98966515908636)) (node (lf 120407060603027) (lf 110514274869385) (lf 8121131061) (lf 120407060603027)) (node (lf 163831125229612) (lf 14295916691) (lf 9408965512754617893054) (lf 163831125229612))) (node (node (lf 10268844169) (lf 31339772813337) (lf 1135028616360984732) (lf 3277149)) (node (lf 30238650327059) (lf 55530236715013) (lf 15906480301) (lf 100067638165556)) (node (lf 8191210140077751713934) (lf 1695949) (lf 7986667575) (lf 8191210140077751713934)) (node (lf 11879702695) (lf 990910679573102740) (lf 3383707) (lf 11879702695))) (node (node (lf 7674638247921714299016) (lf 12550840477) (lf 1144036915530088606) (lf 3244397)) (node (lf 118208171532423) (lf 1026937276964839556) (lf 16040730801) (lf 1572928)) (node (lf 106113677861009) (lf 1695823) (lf 2040054) (lf 106113677861009)) (node (lf 12953460911) (lf 48934106603593) (lf 3178789) (lf 12953460911))))) (node (node (node (node (lf 1204357) (lf 1581233) (lf 66526426882073) (lf 3391797)) (node (lf 10403094675) (lf 16980123829) (lf 15436906723) (lf 3391859)) (node (lf 1253401) (lf 47833655336967) (lf 15973613744) (lf 125357748158536)) (node (lf 1315106069726666756) (lf 7449862223) (lf 8523849851) (lf 1315106069726666756))) (node (node (lf 1105927) (lf 11363446580124630417428) (lf 1117012018962530456) (lf 3211591)) (node (lf 46732801187861) (lf 106115691405495) (lf 1892455) (lf 1179664)) (node (lf 972865490711134356) (lf 1035945575462789254) (lf 2023603) (lf 972865490711134356)) (node (lf 15503646887) (lf 114912724066449) (lf 8523735103) (lf 15503646887))) (node (node (lf 40133852274697) (lf 93696104730989123407855638) (lf 68725718556701) (lf 3424597)) (node (lf 117110136283269) (lf 4362592289) (lf 66527500738633) (lf 1277980)) (node (lf 10478164982626875768844) (lf 119311039013001) (lf 7852433461) (lf 10478164982626875768844)) (node (lf 3288703013) (lf 51132995510293) (lf 3162371) (lf 3288703013))) (node (node (lf 42333143965709) (lf 35737953542169) (lf 52232641437727) (lf 3514795)) (node (lf 100615582834835) (lf 117111747322053) (lf 17114718439) (lf 126455917625396)) (node (lf 18144022437905) (lf 6241787981) (lf 17114783975) (lf 18144022437905)) (node (lf 16040452263) (lf 103367511432038939215151126) (lf 3178773) (lf 16040452263)))) (node (node (node (lf 1409359877) (lf 3959857203) (lf 119311441764553) (lf 3359031)) (node (lf 15944596496403) (lf 16980025517) (lf 55531981545509) (lf 3449251)) (node (lf 84628054252196339615170568) (lf 118211393167559) (lf 958547) (lf 1736788)) (node (lf 12148056197) (lf 14027448463) (lf 17114816731) (lf 12148056197))) (node (node (lf 4764917767) (lf 11363716796102272647188) (lf 8255168603) (lf 3408201)) (node (lf 99516071190675) (lf 106115691372703) (lf 108203214782563847118798886) (lf 100065759117336)) (node (lf 17044376608787) (lf 40136939708425) (lf 1859795) (lf 17044376608787)) (node (lf 11879620745) (lf 1728595) (lf 140204578824415) (lf 11879620745))) (node (node (lf 10268778631) (lf 855784546461073558) (lf 139103053766813) (lf 3359063)) (node (lf 30238247673875) (lf 106115691323553) (lf 1639370194458083372) (lf 100066161770526)) (node (lf 52231030448159) (lf 972888033719779464) (lf 8121147479) (lf 52231030448159)) (node (lf 15906218149) (lf 102762974708232082422267924) (lf 3252619) (lf 15906218149))) (node (node (lf 17043571204103) (lf 4228341787) (lf 122610245099679) (lf 3506533)) (node (lf 100615582834823) (lf 117111478853765) (lf 17114718383) (lf 116560447045686)) (node (lf 35736342700049) (lf 14027432133) (lf 16577781943) (lf 35736342700049)) (node (lf 8781505959783715618958) (lf 122610110881943) (lf 3522841) (lf 8781505959783715618958)))) (node (node (node (lf 4630814725) (lf 12282405043) (lf 119311441666201) (lf 3522871)) (node (lf 46732801122323) (lf 1135012671697289372) (lf 107598678058756990325784612) (lf 3219847)) (node (lf 88520954929289) (lf 118210990497927) (lf 1007715) (lf 1884262)) (node (lf 1026919682631049348) (lf 16040845519) (lf 68727732019293) (lf 1026919682631049348))) (node (node (lf 11208351879) (lf 99517749035156) (lf 14967070931) (lf 3195211)) (node (lf 117110136283283) (lf 140200686117023) (lf 1108016365720846502) (lf 126454038577176)) (node (lf 87421711769747) (lf 99135754527527676485861384) (lf 8389599349) (lf 87421711769747)) (node (lf 11141415048) (lf 12470404365078758055954) (lf 1148555360443547838) (lf 11141415048))) (node (node (lf 10268778629) (lf 1107989974220062870) (lf 995415378645057692) (lf 3539287)) (node (lf 30238247673863) (lf 46734412161093) (lf 15906676909) (lf 126454441230366)) (node (lf 86441664369572614550765582) (lf 745549) (lf 8523800631) (lf 86441664369572614550765582)) (node (lf 3288719399) (lf 990910679573217428) (lf 3416479) (lf 3288719399))) (node (node (lf 113810124972175) (lf 12953542837) (lf 140202699579551) (lf 3457383)) (node (lf 118208171532435) (lf 125908377182341) (lf 140203773255855) (lf 126456051843126)) (node (lf 106113677910169) (lf 15906480325) (lf 8121032761) (lf 106113677910169)) (node (lf 11879702673) (lf 9076770979996205891734) (lf 3522845) (lf 11879702673)))) (node (node (node (lf 11074183301) (lf 12282388627) (lf 136903762026649) (lf 3547567)) (node (lf 29138736029701) (lf 35738356211759) (lf 129757741858980) (lf 3506557)) (node (lf 119307280490633) (lf 127008023044231) (lf 111830139851395718072385586) (lf 126459138850916)) (node (lf 12282355879) (lf 44535388905489) (lf 139105000063196) (lf 12282355879))) (node (node (lf 13356032135) (lf 34638307680295) (lf 68725718605909) (lf 3342667)) (node (lf 99516071190661) (lf 140200551833759) (lf 9076870067985174806694) (lf 100066027552796)) (node (lf 120409073868947) (lf 114912455614601) (lf 8389566549) (lf 120409073868947)) (node (lf 1433773) (lf 14698602707) (lf 8523849849) (lf 1433773))) (node (node (lf 13490069641) (lf 66524279136309) (lf 1826911) (lf 3342685)) (node (lf 47832446984211) (lf 55531042086981) (lf 139104127590605) (lf 105565196386356)) (node (lf 1318945) (lf 1794253) (lf 17114800375) (lf 1318945)) (node (lf 12819243183) (lf 1761367) (lf 3227913) (lf 12819243183))) (node (node (lf 7674638256168252850312) (lf 16980074677) (lf 1144036915530023070) (lf 3309933)) (node (lf 118209782210711) (lf 1630279) (lf 15906513073) (lf 138551351017536)) (node (lf 725166411895472272) (lf 5436465223) (lf 16712122584) (lf 725166411895472272)) (node (lf 12953460909) (lf 66526426882133) (lf 3244331) (lf 12953460909))))) (node (node (node (node (lf 1204359) (lf 1450129) (lf 66526426865737) (lf 3473717)) (node (lf 12013707411) (lf 12953428125) (lf 1876069) (lf 3252619)) (node (lf 84626873552489231146975240) (lf 56630687948871) (lf 15839396016) (lf 126457259802696)) (node (lf 12148121765) (lf 14027448519) (lf 8523833435) (lf 12148121765))) (node (node (lf 2617319431) (lf 11363716797751741530148) (lf 1117012018962432152) (lf 3227975)) (node (lf 46732801122309) (lf 106115691405471) (lf 57731273482279) (lf 85772107743256)) (node (lf 972861642219094152) (lf 1035945575865442438) (lf 2056419) (lf 972861642219094152)) (node (lf 127005338427527) (lf 14027432081) (lf 8523604031) (lf 127005338427527))) (node (node (lf 9740205138888510980100) (lf 93696104703966975552176150) (lf 12839492372788972978204) (lf 3473749)) (node (lf 6641530511650192507012) (lf 11806208975238511067168) (lf 1941613) (lf 125354795368476)) (node (lf 14832345237) (lf 972891882211819716) (lf 2023543) (lf 14832345237)) (node (lf 7315267629) (lf 102762974726248130400632900) (lf 3187075) (lf 7315267629))) (node (node (lf 112710479126669) (lf 66524816023605) (lf 69825364418591) (lf 3375461)) (node (lf 118207768879251) (lf 125907840344261) (lf 16040911055) (lf 138550545711156)) (node (lf 35736342749209) (lf 6241755205) (lf 17114783959) (lf 35736342749209)) (node (lf 12819226767) (lf 103367511405016791359471638) (lf 3375385) (lf 12819226767)))) (node (node (node (lf 4630585349) (lf 3557187603) (lf 136903762043093) (lf 3408183)) (node (lf 29138736029715) (lf 16980025501) (lf 57731139018789) (lf 3506553)) (node (lf 84628054252200188107210760) (lf 127007486189767) (lf 958515) (lf 1753174)) (node (lf 15369412773) (lf 14966972615) (lf 17114816699) (lf 15369412773))) (node (node (lf 4765048839) (lf 11363716797751741415444) (lf 14967087323) (lf 3457353)) (node (lf 117108257235091) (lf 140200686117047) (lf 108203214755541699262988326) (lf 105563317338136)) (node (lf 32437673631771) (lf 99135754527527676485877828) (lf 1859763) (lf 32437673631771)) (node (lf 96768164659336) (lf 5839167571) (lf 140204310388959) (lf 96768164659336))) (node (node (lf 110511187370119) (lf 1107989974220161190) (lf 139103053717709) (lf 3408215)) (node (lf 47830433718291) (lf 12953460897) (lf 1639378441399271468) (lf 105563719991326)) (node (lf 34636696870935) (lf 972891882211819656) (lf 8121147447) (lf 34636696870935)) (node (lf 1417357) (lf 102762974726246480931749908) (lf 3293443) (lf 1417357))) (node (node (lf 25840603766799) (lf 1564859) (lf 140202699612319) (lf 3539301)) (node (lf 118207768879239) (lf 125907571875973) (lf 16040714415) (lf 117659958689846)) (node (lf 88521357631641) (lf 14832771277) (lf 16577650871) (lf 88521357631641)) (node (lf 1450033) (lf 9076798002144061571270) (lf 3326235) (lf 1450033)))) (node (node (node (lf 10000343173) (lf 12550840499) (lf 136903762043033) (lf 3350935)) (node (lf 15944596496389) (lf 1135009372759752860) (lf 130307497681093) (lf 3391869)) (node (lf 119307817394327) (lf 127007083520135) (lf 811091) (lf 2031736)) (node (lf 1368103) (lf 14966972559) (lf 8389501021) (lf 1368103))) (node (node (lf 13355835527) (lf 1499191) (lf 14967070875) (lf 3244363)) (node (lf 86321931657349) (lf 140200551866551) (lf 1071983720075411622) (lf 138548666662936)) (node (lf 120407194837147) (lf 114912455614661) (lf 8121131109) (lf 120407194837147)) (node (lf 11812520072) (lf 14430150867) (lf 1148555359906676926) (lf 11812520072))) (node (node (lf 110511187370117) (lf 9076653868811560468630) (lf 1135028616763703452) (lf 3178845)) (node (lf 47830433718279) (lf 55531042054213) (lf 16980484301) (lf 138549069316126)) (node (lf 8191075032088930599054) (lf 745551) (lf 7986798679) (lf 8191075032088930599054)) (node (lf 7449485359) (lf 972894631594852500) (lf 3514795) (lf 7449485359))) (node (node (lf 113811198828687) (lf 12953542813) (lf 140202699514015) (lf 3506535)) (node (lf 118209782145171) (lf 954875284611965060) (lf 1144045712428351662) (lf 138550679928886)) (node (lf 106113677910161) (lf 13758931085) (lf 113643491687329514818043960) (lf 106113677910161)) (node (lf 1450159) (lf 9076798002144061472918) (lf 3490079) (lf 1450159)))) (node (node (node (lf 13221666949) (lf 12550824083) (lf 136903761928345) (lf 3178821)) (node (lf 46730922074117) (lf 35738356211743) (lf 125909249589412) (lf 3383707)) (node (lf 119307817394313) (lf 1035945575865450695) (lf 2056439) (lf 139653278580836)) (node (lf 11745419399) (lf 14027448521) (lf 2089087) (lf 11745419399))) (node (node (lf 7305658333200028598407) (lf 34638307581975) (lf 51133398294557) (lf 3342675)) (node (lf 117108257235077) (lf 140200551768223) (lf 66527500755045) (lf 105563585773596)) (node (lf 837756402579759250) (lf 119311039013061) (lf 8389566517) (lf 837756402579759250)) (node (lf 1532079) (lf 14430134419) (lf 8523849793) (lf 1532079))) (node (node (lf 13490135177) (lf 35737953558553) (lf 69825364451415) (lf 3211615)) (node (lf 47832447049751) (lf 46734412128261) (lf 1135037413527748780) (lf 109963242962996)) (node (lf 18144022470681) (lf 1794255) (lf 16712130791) (lf 18144022470681)) (node (lf 16040468655) (lf 52232641372183) (lf 3326217) (lf 16040468655))) (node (node (lf 7674638256168252833928) (lf 16980074653) (lf 1144036915261587614) (lf 3285391)) (node (lf 118209782145159) (lf 47834058006599) (lf 15973843152) (lf 139650862661696)) (node (lf 864779649745649808) (lf 6376005711) (lf 16712122584) (lf 864779649745649808)) (node (lf 1450157) (lf 48934106603545) (lf 3309867) (lf 1450157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9638683fd0e1d 0x936126852504a9 0xf9212ac21504a1 0xacc0e04727875e) (w 0x1a6433442a98552 0xfa428883e28e53 0x179c2ed864d07c7 0x28411443e9821e)) (q (w 0xfba288c20b0a8a 0x1932395c56708e2 0x1a7c306472d8d3e 0x914398c5e70e5f) (w 0x284399c20b0216 0x1a5e34c86968e6b 0x17142e385fb0309 0xffc08541858002))) (q (q (w 0x14a42d845fb81b2 0x7c17c47378a46 0x16741e983d509a2 0x4fa39cc3b90b16) (w 0x1cb42f3413f810a 0x144c28d83e48e77 0x167429483d48e7b 0x1d0610582448e7f)) (q (w 0x16242ce474381be 0xebc1fd83ca8e8b 0x1d262b383f28e8f 0x37c1f3474b81d6) (w 0x1d361d7855b07f6 0xfc61f8852307ed 0xfde06282ed07ad 0x9943a7c0990451)))) (q (q (q (w 0x16723a8c51b0a1a 0xac40e047538a3e 0x5d409442a7854e 0x1d5e24084aa8eab) (w 0x1c5c3acc41f0e05 0x3041ea475b8d62 0x193434f86408ebb 0x1d8626887448ebf)) (q (w 0x4a43b1c1750da5 0xf843af83cc8ecb 0x1d9e1d7853907fa 0x1a0e2ed86830a39) (w 0x1c323b4c2bf0381 0x1c3a3b5c7030836 0x1bea3b6c703082a 0x160438b47658eca))) (q (q (w 0x19d434086508edf 0x1dce39786028ee3 0x145c24a47758486 0x15a415e82508eef) (w 0x1dee34c86428ef3 0x1baa3bec25d0455 0xfd237fc6ff0ef2 0x1a34322477f8626)) (q (w 0x5141e785f10c8b 0x1a3617283d28be3 0x1c4a3b3c54d0ecd 0x1cbc30c4781897e) (w 0x1e1617283da8f07 0x1df20abc16f02ad 0x143c112477d8416 0x158c2bf4225845e))))) (q (q (q (q (w 0x143e2eb85f2845f 0xd642ff86610c75 0x13b40e045d78376 0x1c042b0857c8be7) (w 0xc54004457d8e12 0xf2428683d08f0f 0x5d415a82d08793 0x9743ba877c87a3)) (q (w 0x181434c868a8eeb 0x82c2a787748f13 0x1e2e2b482508eeb 0x1d2a3c6c1a30499) (w 0x114c1ea474b88ea 0xd341b6834e8f1f 0x1e4e34c86048f23 0x19243cac6650c11))) (q (q (w 0x1e661e6822b0f2f 0x1e6e33586810c8d 0x9323cec495079a 0xadc0e0479f833a) (w 0x1e862ae8578856f 0x1e62324c6650c91 0x15742bd47998a8a 0x1e9610281b88f47)) (q (w 0x1b4a3d3c1790df5 0x1dec345416f82de 0x19c634f86708f53 0x94a3d5c4d109fd) (w 0x10e23d6c5230a62 0x17fc0dd47af8b16 0x1ec61c884f68bff 0x4ee1e0813b0871)))) (q (q (q (w 0x6e23d9c1ff0371 0xb423dac1fd030e 0x175430747b7840a 0x9741058605048a) (w 0x1df62a7853b0efa 0x14ca3dcc205036d 0x11443c247bb8862 0x1efe1fc85808f7b)) (q (w 0x8a23e0c2eb093d 0x10642bc47c38a36 0x1f1e2c485b08f8b 0x42fe86870b95) (w 0x9f414681c08bfb 0x1f2e10582268f93 0x15ea3e6c6870c6d 0x1a6431647cf8abe))) (q (q (w 0x82c12147d18c86 0x1f562aa82590fa7 0x1f5e13f82910381 0x2222e8c5d30ba1) (w 0x145c24845d38432 0x17543218669078e 0x190e33286528bab 0x86c0e046698c26)) (q (w 0x1f5615087d48fb3 0xf823edc58b0a65 0x15e23eec3af0ab6 0x19a41f1440f881e) (w 0x1d0e2ad87428fbf 0x91a3f0c58f0381 0x199431847e38cd2 0x17b62ec85ec8c63)))))) (q (q (q (q (q (w 0x5cc1688287054d 0x1f9e16b83c68fcb 0x1a6a35dc09b0d75 0x172c00046458c8a) (w 0xe6c27f45cb8b9a 0x14141b884de8b9b 0x176430a469b8a02 0x1fa60d081c08c2b)) (q (w 0x28412d820b0455 0x17662ec860a8fd7 0x4420ddc5fd0375 0x18dc1ac45fd82ba) (w 0x18de13a81c08c17 0x11bc09bc1370871 0x1a642f447ed8b1a 0x1ca431646058c0a))) (q (q (w 0x34415187348fdf 0x1a0431747358aaa 0x1aee05086ba8c5f 0x23f8c77b0bd1) (w 0x180a2e2c5c70b8a 0x1cec1f345c78e5a 0xebc2ad80d90bf6 0x1f8e3f183e68fe7)) (q (w 0x1fd61e587f10215 0x9223fbc7f10795 0x16ca3fcc55b053e 0x144c12047fb8b12) (w 0xbd424f42418492 0x1ff628d83e68493 0x176e2ed860d048d 0x14242f587950451)))) (q (q (q (w 0x183617a83da8a13 0x15e23cac2b90b75 0x156c3f14579883a 0x1ffe20f85808fc7) (w 0xfca400c4170b01 0x163c3ca4803876e 0x19a633483e68f2b 0x18da125c55b0496)) (q (w 0x1dcc11446378502 0x1a7e34f8666900b 0x201e15180df0495 0x202628283710a01) (w 0x1fca03cc1e300f1 0x14542d541e387fe 0x119c1f147f38956 0x12aa405c4030606))) (q (q (w 0x18da406c3e70a2e 0x1af2407c2d103f2 0x11143a348118136 0x205639d81089027) (w 0xf2a40bc07300f9 0x4c42eb4819888a 0x1f4419a481b825e 0x3dc1df83f4866b)) (q (w 0x1d7c1e547d18ade 0xa1c0e0481d8e4e 0x1fdc084481f84ee 0x1b3e37f86ce8fef) (w 0x1bfe258877107cd 0x1b3e06480d30d9d 0xf9a3f7c7ef0661 0xc0c1fd87470ebe))))) (q (q (q (q (w 0xb423a3c3af0aae 0x19dc257482183f6 0x194e32985190cca 0x208e16882ab103d) (w 0x155c1f386530495 0x191632285988497 0x19943364653879e 0x1e6e3cd8490904b)) (q (w 0x8b233ac6810ce9 0x1bc0dd45c78b8e 0x554097812d00da 0x19aa036c16102a6) (w 0x76c168406f8d02 0x54e1408637054e 0xa9c0fc807303d9 0x54e140863702a6))) (q (q (w 0x93a335c72d0d11 0xf2a340c569055e 0x1a7c32647a98f52 0xc0c16b83e7092a) (w 0x149c2d9464d8902 0x8d225ec565097a 0x1744000469f8a5e 0x514031881a8ba3)) (q (w 0x12c240dc1610286 0xaec15b48278606 0x20a60f2824e856f 0x15a42c482bb0b66) (w 0x12b624084ac9057 0x40a416c1cb0469 0x186a081c0050006 0xadc12a461b8c3a)))) (q (q (q (w 0x20c624084ae905f 0x15a441748338606 0x20ce2ab8832905f 0x20d6157856904a9) (w 0x20ae10a882b0f91 0x17aa41bc7e10b65 0xa9c1684825904a 0x20ee1fd87269073)) (q (w 0xa2441ec2790381 0x15140528818907f 0x6f40df82969083 0x20fc0ef87fa9087) (w 0x20761d7881c908b 0x17e2423c30307c1 0x13b43f045f98c3a 0x1882424c5b90b6a))) (q (q (w 0x188617183590f9a 0x13943ca87691091 0x149c25047698aca 0xae42da44a18b3a) (w 0x16e23cac7e10382 0x1e22dbc5b70a3e 0x15842074035806a 0x103e2b1857a80f3)) (q (w 0x1faa288c25b0a21 0x130441945b98a8a 0x1dd629d87748f9b 0x1fe23f5c0d31015) (w 0x14f440c47f981be 0x1cd612d87349017 0x1bfa367c0d90d9d 0x15443f946ff8aae))))))) (q (q (q (q (q (q (w 0x54e0bb81528aa3 0x2326c5570c99 0x172400045cf8b9e 0x17262f080808003) (w 0xd62040c5e30101 0x18d41ac45e18c66 0x18ce31c83588bc7 0xd6231ac63b06b1)) (q (w 0x18fc1da43598c7a 0x1a64342851c876b 0x17ae33285ea8a3b 0x17222fbc6650bed) (w 0x18742fa45c98cca 0x20630e80808beb 0x22f0c6930bc1 0x1a542f140018d2a))) (q (q (w 0x177634385dc8bc7 0x188a30ec6870c4d 0x19fc31946238cfe 0x173e33085ce8c4f) (w 0x17ba319c6610c69 0x185c2ef45ef8c2e 0x185e1ae87388bbf 0x1932164c2c91089)) (q (w 0x39400446358982 0x1e0c163463981da 0xd4231dc29f0e86 0x37c122463d85d6) (w 0x15b425c463f853e 0x185412244b9834a 0xa8c12e87428c9b 0x19963c482288cc3)))) (q (q (q (w 0x175a33fc2b70f15 0x124c24a81c706d2 0x98413386da838f 0x1a16272850086d3) (w 0x1f1c2da81e90581 0x3b400442c18b12 0x1a4e0c682348d0f 0xff43934695842a)) (q (w 0x1842f846998a9a 0x12422f8c54105c2 0x96431d473985a6 0x82c40287428c77) (w 0x1f823c1c29f04b2 0x16cc25a84d50342 0x120c2b284e50d0a 0x13940d284b48f13))) (q (q (w 0xb2415982d08fe7 0xaac16842c9907e 0x20ce2c485b49033 0x7e610081f90381) (w 0x6ea100c52907e9 0x84c12248458422 0x942066c0cd1097 0x159c419484d855a)) (q (w 0x1be415a86cc909f 0xab415786d890a3 0x32c08546d990a2 0x11ac1b040cb8122) (w 0x214e28d824490a3 0x215623a82b5109d 0x1a3242bc30d0e55 0x2342e7468d889e))))) (q (q (q (q (w 0x216620683d4811b 0x16ea42dc47307e1 0xc4c1f7485d8ace 0xaf4419485f8ad6) (w 0x218e140884890c3 0x14642574865855e 0x132416e85d490cf 0xb601684ae8993)) (q (w 0x7560eb81d50959 0x1a42015c02b0059 0x15dc087802d8bda 0x1756272850483af) (w 0x2162434c4810921 0xdac2484859876e 0x20c62a5883086d7 0x1dfa435c0210011))) (q (q (w 0x12b2436c3b7081a 0x15bc12a486f8a96 0xf5c1b9845884ab 0x18cc33e84cc90e3) (w 0x18ce39c83d8899b 0x16d233ec56910c9 0x16241468739856e 0xec61d883c690cb)) (q (w 0x20da439c2a91091 0x20de10181fb0552 0x139441b84e51011 0x10341db885e90eb) (w 0xe7c1d1836090ef 0xf5c1b982f890f3 0x21ee00280b507aa 0x213c3e381e90f29)))) (q (q (q (w 0x13a425d4795851a 0x16c429384b290fb 0x220630a867890ff 0x1cc608787310481) (w 0x54c40781e90c6d 0x7ec0e0415382ee 0x14ac11a480f8406 0x221639484909107)) (q (w 0x22443c30d06c1 0xedc1fb4889816a 0x1e4417d834c9117 0xd3c00d8346911b) (w 0x223e05a83d68037 0x16ca448c3bf0011 0x113c3a2489389da 0xafc2d9489589ae))) (q (q (w 0x148c1ea489789da 0x34414f82449133 0x22761ba82f89137 0x12aa44fc19b048d) (w 0x93a1bec38106fa 0x11ac1f74381833a 0xb8404f83c89143 0x228e29c881c8793)) (q (w 0x115e22d835d08ad 0x16ca22dc4190b01 0x2f409548a583ca 0x15a43fd48a780ae) (w 0x22ae268859c9153 0x2062164c5690591 0x206613c883f101e 0x145628a85170ca5)))))) (q (q (q (q (q (w 0x194e2b284e5106d 0x20fa456c4d30a0d 0xfd2457c7fb09da 0x223d6c0f10f5a) (w 0xe3c19148b1809e 0x127a45ac3f31167 0x187c17148b78d3e 0x11742da461f8b8a)) (q (w 0x20ee06f883a9173 0x12723f3c5410fcd 0x1cb41f248bb8906 0x20a60f48828917b) (w 0x12aa45fc3b707e9 0x15ea460c3e30ee2 0x230e26887538ea6 0x2072462c771095d))) (q (q (w 0x104c2bf48c78aa6 0x16dc0ef881e8827 0x20ca464c7e5056a 0x15842bd48cb8aba) (w 0x16d441487e0919b 0x1e72467c2b70b6e 0x19c4406479d85ae 0x1e6c1e6480d8e5a)) (q (w 0x3340cc884491a3 0xf2a422c241048a 0xf9a215c4290856 0x1cbc34448d381b2) (w 0x235e241853291ab 0x23661e9801f07a9 0x8a246dc0990215 0x13b42db48dd8f2e)))) (q (q (q (w 0x30c17683da91bf 0x238e18784b291c3 0x23962b284e50b61 0x239e1db84110e95) (w 0xfd2474c0a50451 0x8141e848eb8ad6 0x23be0ba812491db 0xf5a3bfc56b0efd)) (q (w 0x11dc2db48f185d6 0x193432a48f389d6 0x8e03480228c9b 0xfd2034c589112d) (w 0x78a47ac3f3071e 0x180c11441e38136 0x96c12248f78d06 0xf5a068c20b01a2))) (q (q (w 0x6da47cc3d506e6 0x21c41ea48fb840e 0x23f61d1835090e3 0xa8c06848ff85d2) (w 0xfbc01d83f29203 0x241618d83f09207 0xfd2483c4d10939 0x11408749098072)) (q (w 0x15fe20f857e9217 0x82c29f82590451 0x243e02681b6921b 0x1a361db840d0d19) (w 0xedc20880bb0f1d 0x244e1cf83509223 0x240a3cac5670f29 0x147248ac51f0a52))))) (q (q (q (q (w 0x82c11449178416 0x246e10285069233 0x2b410c83bf0111 0xeec1ea491d81ce) (w 0x6c40f082d0923f 0x774281492183ee 0x241607789049247 0x249629c83fd0aed)) (q (w 0xf32493c3bb11e1 0xe2c2db48dd91ba 0xc4c25d438b8712 0xa8412249298ad6) (w 0x24b62c286829257 0x1dfa209c5610825 0x108c2c0492f877e 0xe9c033807e9263))) (q (q (w 0x24ce1cf850480ff 0xc341cf82eb068d 0x24d60c084a2861b 0xfba49bc4ef0a01) (w 0x11641af842f0646 0xe2c281493991f2 0x24f62b388929277 0x126a49fc3bd07e5)) (q (w 0x2bc49349418a5a 0x88e111851c924f 0x94a4a1c2af0499 0xcc3d64253834a) (w 0x11f23d6c56f0062 0x15bc401494586ba 0x63c05682349007 0x15a415e8256928f)))) (q (q (q (w 0xfcc18e88909293 0x6da1f9c56b07e2 0x15fa448c1a103ee 0xcc193494b8abe) (w 0x25361a383510722 0x21b2259c5650965 0xa3c36e486d8ad6 0x253e04d80a10d7e)) (q (w 0x6d24a8c28f0d7d 0x12e24a9c1b903b6 0x29c2e849558906 0x2d42e94957812a) (w 0xadc45445d38776 0x9a429d85769153 0x256e39e824492b3 0x7444aec26f0381))) (q (q (w 0x57c46d495f8b3a 0x159c1de88a092c3 0x91c01783e69143 0x1a4434486150e5a) (w 0xb42bb496381c2 0xebc31a402d8216 0x1f343b883e28c6b 0xaac1c047718606)) (q (w 0x1a4e06286928703 0x1a52445c40d1115 0xaac3cf4965817a 0x25a620d83f692cf) (w 0x8d24b5c45d07c9 0x63c483496d8a62 0xedc20688f092df 0x13942b287fa92e3)))))))) (q (q (q (q (q (q (q (w 0x138422e85b692e7 0x25de1ba82f692eb 0x1a6a43ec1a110f9 0x5a4088497989ca) (w 0x18dc15488208223 0xbac1ec48218502 0x24ce275893292f7 0x15da4bec41d0b01)) (q (w 0x26061fe897f84ba 0x260e34885d9044d 0x494090805f0841 0x7d60fa88168843) (w 0x24ba40bc7970795 0x8417b492f81ce 0x17f602085fc85ef 0x249a3bfc4150efd))) (q (q (w 0x15942bd49278836 0x24be20a892e930b 0x21ba418c4bf1061 0x15943f9486f897e) (w 0x24962a689248fe7 0x185a186c40d0619 0x156c31f46178892 0x18ee0b1863a8c7f)) (q (w 0x234a44dc25f1135 0xfec31a48d38ab6 0x21962b488648c6b 0x132243ac56510e9) (w 0x142c28a44c98a7a 0x14562a688a28a17 0x258a406c5571019 0x28c2f848a38ab6)))) (q (q (q (w 0x233e2b488ce8be3 0x11ee23d835f08fd 0x11fe25b85210975 0x21ea25bc219128d) (w 0x150431a44bb8776 0x132622084c88c6b 0x223228ac3fd0a29 0x2243dc34d003e)) (q (w 0x25c046494780a2 0x25e11183cc811b 0x14ec4ac82690cc9 0xcd619a83c68447) (w 0x10ec1e587970449 0x1cec46946658b3a 0x12741b982f692c7 0xbde26888c30936))) (q (q (w 0x1c9a430c56910c1 0x2239dc10b0e76 0xc0c2554987809a 0x36408649898902) (w 0x15a4299498b84c6 0x39c004498d8b12 0x197c234498f81de 0xc0c1f3465f8bc6)) (q (w 0x31444449918aae 0xf6419c83d49113 0x179405443399112 0x19ac49240a98b8a) (w 0x24e22f2c6990b8b 0x40c0d786370342 0x23640938175059e 0x149402a80030256))))) (q (q (q (q (w 0x6341418285042a 0x1a4c29889690182 0x15416781b88cd7 0xa9c3db4939831a) (w 0xa0434982150206 0x19ac20889390242 0xf62081c0c100aa 0xbe41ec466b88b2)) (q (w 0x6bc0cf86369273 0x240268121059e 0x40c06082350432 0x13bc18f803e92d3) (w 0x10bc49c431f83d6 0x24e24c9c47906ba 0x174c0a0835d0866 0xbe433545d38776))) (q (q (w 0x1c52335c35b06be 0x13d423c49398902 0x14cc2d985b50772 0x19ae335899289eb) (w 0x19ac294852d09e9 0x18dc141828510c6 0x19ac18f85b689eb 0x1c6c27a85230aca)) (q (w 0x8c4004819f0b7a 0x40c06089690ba6 0x107438b84110836 0xa1438c86370506) (w 0x47c08b82cb04ea 0xc7e0cf81ae8463 0x8c425b818f0012 0x203c31b8103023e)))) (q (q (q (w 0x16f438d423184ea 0x8c416882a909eb 0x1c64140841d0e2e 0x8c613a880f050a) (w 0xaac0ce81170499 0x203c14088388ba7 0x8c6118817504ea 0x22335c5bd0e31)) (q (w 0x4aa41cc103121e 0x12ea431c2cf035a 0x63c0db883900be 0x8c6060823110c6) (w 0x70425dc1e50d35 0x203c18f81c09073 0x9d410c8009009a 0x40c06082350502))) (q (q (w 0xa1413a88388207 0x40c0d58187031e 0x2572081c1030462 0x55c0a481e7039e) (w 0xf41f8415782b2 0x11841f240398072 0x18a4185415981a6 0x42c014809f0ba2)) (q (w 0xf320e7c0cb021e 0x178c000809f05be 0x334017830b0c4a 0x234c0e7814d0482) (w 0x18542f6877b0e5a 0x1a44345868908c2 0x14e41d789250bca 0x43a0e7c26301a6)))))) (q (q (q (q (q (w 0x11f20f3c0d302ce 0x17c0dc4231885e 0xc7e240879c85bf 0x178e2ad80d90e75) (w 0x189626b83a309fd 0x142a3cec5d106b1 0x1764341822d0916 0x14fc1e7864b0c82)) (q (w 0x122e2a7897e879f 0x660db80190361 0x88c2a4854b0e45 0x11fe3f4847e8a17) (w 0x200a3f7c7ef0921 0xffc393480381e2 0xfcc19183f09073 0x8a4008818490c7))) (q (q (w 0x34c39d4011844e 0x6fc149418582ce 0x6743ec495d837a 0x16ea33fc24d0cfe) (w 0x151447445bb856e 0x25a616a879c8fb3 0xf6a129c56d04a5 0x15b617680bf0836)) (q (w 0x156c12d80d90489 0xcc190497f8416 0x182c30e830a9327 0x265e050810c932b) (w 0x234a4ccc5eb12c1 0x49a4cdc2470a36 0x224cec0e7015e 0x182a042c01f010a)))) (q (q (q (w 0x172c054843f0886 0x36442988d28153 0x1a2439686910c2a 0xee01d832690a7) (w 0xfc24cfc0f10499 0xf448449a181d6 0x268e0c082269213 0x4924d2c1810449)) (q (w 0x12409441258176 0xb5c21e83b08093 0x269e23183588763 0x33e06780d70ba1) (w 0x36401480271335 0x35e01785d0804f 0x1832099c26d0265 0x5e4092426d8186))) (q (q (w 0x183616b8776824b 0x172a3bbc1950365 0x34c01640a7814e 0xf9a4cdc54d02ce) (w 0x26a606785d10612 0xdae16e836b078d 0x111a4d5c16d008d 0xc9a313c6270cb6)) (q (w 0xd2c03e839300e2 0x10ac32e844680e3 0x1cb41f383e1019e 0xf2c1e683670d12) (w 0xe4e345877b075e 0x1f1a4d6c4250699 0x111a4d7c4e50aca 0xec4185435786ae))))) (q (q (q (q (w 0x18a62e8862906b2 0x17824a8c28512a1 0x111c1c986570706 0xf2c1e683670856) (w 0xe4e345877b075e 0x5a40b281330b91 0x174402380cd0426 0x9c1ac85ef0bbe)) (q (w 0x10ac1b382d705c2 0xf2c1e685fb1316 0xebc46983830a72 0x153406c883907fa) (w 0x26c60b986d29317 0x18824d9c2850ded 0x4341c1800f065a 0xd9c41c842b07ce))) (q (q (w 0x3e1d783cb079a 0x26aa196c1830449 0x24b41c946218052 0xc2c0b4820f0902) (w 0xb401480470ba2 0x33c30e83e7021a 0x118c1ac860b0bbe 0x1cb434885ed0a9a)) (q (w 0x10ac1e583670d12 0x2841e682d705c2 0x2494345877b075e 0x12b2185c53907fa) (w 0xbfc3ce41d983b2 0xa3c363439385b2 0xa1435b442b8ec2 0xabc128461d8d56)))) (q (q (q (w 0xb8a3cec5690d6f 0x196c2f0862305fe 0xb8e1b384470cae 0xbfe220843d0c15) (w 0xd5a21ec4d10945 0xa1438c435786a6 0x12822f0c6e1088f 0xe4a250c4d1134a)) (q (w 0x17ca16ac2d5060a 0x148442487c704de 0x134421e849b0396 0x1bc443086d28727) (w 0x188e3b087128be7 0x20ca2f9c5f30e35 0x172232bc569055e 0x139425a45c981ba))) (q (q (w 0x16d232dc5650906 0x1bec496c569055e 0x17cc38c49a58de2 0x26ae22e846308ca) (w 0x1ba436d86570db9 0x26de293849a936b 0x1a0a4dcc5210935 0x37442545a98b52)) (q (w 0x84e10985a91097 0x1ac22d4c4830935 0x19f437849bb8ec6 0x26fe0bc86c4937b) (w 0x1c6a14ec29d0bfd 0x1b844dec6fb137a 0x270e41485ba9383 0x1b1410a80b90469))))))) (q (q (q (q (q (q (w 0x271635886e10de2 0x1ae435487690d69 0x17862f086fa8ed3 0x1f224dac9b50dcd) (w 0x162441685bb1052 0x1c6c2ddc2150ad2 0x15a439c48298de2 0x271e27286e48e73)) (q (w 0x24416e89a906b1 0xebc1e483cb078e 0x27261fe854d0a72 0x21fe2b284e510fd) (w 0x26f24e5c4ed0c6d 0x9d440749cd88ba 0x26ec15a89cf85a2 0x274635786b90d52))) (q (q (w 0x21142ff823d03b1 0x173c10885990996 0x36424083090a3a 0xa644e741d98d2e) (w 0xbc087824102ba 0x1c640ec8629004e 0x17b430a80d90a9a 0x234c1e486710d22)) (q (w 0xf2c04886890e5a 0x1a2c3bd83c705ba 0x14e41d78263124a 0x197c21686fb07fa) (w 0xf1c46982dd0706 0x1a2c344877b0e5a 0x27344e88263124a 0x8f61fe8539075e)))) (q (q (q (w 0x73a040c12d0101 0x1dec39687e71392 0x98c492868b0d12 0x73e1fe854d075e) (w 0x119422e86b1137a 0x203a11ec23d08c2 0x26ec49682d10b1e 0x232436544cb8d5a)) (q (w 0x1b82314c0a10d76 0xf2c3bd868b12b2 0xebc36c84cb0c52 0x132e1fe854d0a72) (w 0x10b42db81d9138d 0x1b9c365865f056a 0x28404882dd0706 0xf241e583c711a6))) (q (q (w 0x18543bd872d0ce2 0x2494348868b0d12 0xebc26586b104c6 0x11741fe854d0a72) (w 0x1ea44ac41d9847a 0x1b7435783c98142 0xf2435c44cb8a72 0x207a314c5390dd2)) (q (w 0x284370469783e6 0x1b940cb84ac8d97 0x14ac27284e10d02 0x1b6c157892d0b6e) (w 0x1dec338868b12b2 0x73c36583cb0c82 0x76423284610d62 0xebc11e84cb0c52))))) (q (q (q (q (w 0x11741fe854d0a72 0x4144dd8820839f 0x82c12e88a283b3 0x8141e886d2847b) (w 0xcba36ec1cf0997 0x1bea1bfc38306fe 0x8f44ab46dd8dba 0x1b7636e871a8dcf)) (q (w 0x1a6c4bc84ed0351 0x17c01287b50f72 0x1f9c1ac87030ba2 0x814243877b0992) (w 0x1ed44e5869a8993 0x1c523d4c20500be 0x1ea4381899110fe 0x193c3dac3e705fa))) (q (q (w 0x24c33e80df0992 0xebc4df89c10146 0x15341fe8221090e 0x1ed2264c7191042) (w 0x153411089c101be 0x14e41e586410e5a 0x121c26483af07fa 0x1fcc18487148993)) (q (w 0xf9c1ac85270ba2 0x4b403286f1134a 0x50c0a2898102a2 0x17c42fa872d0d16) (w 0x1a9432586410ef6 0x26fc0bd80a51082 0x14e41d7815d0dc2 0x119422e83fd0a9a)))) (q (q (q (w 0xa1c154415188c2 0x19f610285f185a2 0x1fce05287b58d8a 0x1bc4422c2af05a1) (w 0x1dec3458981040a 0xebc37087f30796 0x1fce1fe854d0a72 0x1fca3afc75f1321)) (q (w 0x1174264871902a2 0x73c36e846508c2 0x22da0a8c6fb0e36 0x26c436241cf831e) (w 0x26c14186c48993 0x149443946dd8d62 0x1fce0c782350502 0x88435882631381))) (q (q (w 0x228e0ce863690ff 0x1dec345887f1249 0x14e41d786dd0796 0xaa236ec45d07fa) (w 0x1b2c358487f89aa 0x1272464c6dd116f 0x149c4bcc1cb09aa 0x26c62b4892d10e6)) (q (w 0x1acc35589810d5a 0x1b6a4dec54d0a72 0x256413186e31362 0x1dec3458925137a) (w 0x1b7431488c90796 0xff42a68539075e 0x1c4a36ec15108ba 0x22c22e87f38fe6)))))) (q (q (q (q (q (w 0x26c605289be9193 0x1340d449bd8dc2 0x6e40d88685138f 0xaa44e4c18b09aa) (w 0xacc15782050dc6 0xaa44e486c69397 0xacc1578205103e 0x26f416889cb014a)) (q (w 0x54436e88c9040a 0x62c26a84a28d8f 0x1a4430a87429193 0x1b1e363871a9397) (w 0x1fcc0c781190371 0x1b844108713040a 0x18c26685988fe7 0x1184352858300ca))) (q (q (w 0x5ec4d2814508ca 0x11740ae89bf0ec6 0xaa44e486f2899b 0x81416882af0566) (w 0x160c26687188b07 0x192434e864b0bea 0x1a2c22e87f31302 0xebc1fe83cb0ef6)) (q (w 0x1b1c38d85390a9a 0x54637d81510dba 0x133607482bd0cfd 0xd4e1a9835508d1) (w 0xd5613182851369 0x1ac22c1c9810d59 0xa1431445998142 0x1ac414286ca8c53)))) (q (q (q (w 0x14e42c1861c8d3b 0x25641aa45838a9a 0x1dec34589250b06 0x1624496869d0796) (w 0xff42a68539075e 0x18a40a8859108ba 0x5441fe854d075e 0x160e40782d086ab)) (q (w 0x18a614482790552 0x1bc234ec285137a 0x1a2c14286e11302 0x24b434e83cb0ef6) (w 0x153429c83af0b12 0xd540a8845d07fa 0xafc46f41518e36 0xb0234ec7c906ab))) (q (q (w 0x1bea10bc525042e 0xebc373415182a2 0xa41f346c787fa 0x24406981e70ba2) (w 0xff42a683af04d6 0x212c06b83e68123 0xd6414f80df0ff2 0x170c38c40d78cbe)) (q (w 0x702365c15103cf 0x1da236ec2bf0572 0xe0c1c284650eae 0x1a7435446e788ba) (w 0x1b9c06b84610d53 0xf1c00982dd051a 0x1dec39686710796 0x1a4434586890c2a))))) (q (q (q (q (w 0x1ab435c8261124a 0xff42a68539075e 0x4e365815108ba 0x26c373c28f0d89) (w 0x1a2c3bd83cb0ed3 0x14e41d7826b124a 0x1b2c0a8801307fa 0xf1c169843c8027)) (q (w 0x63c492868b0ef6 0xebc35686b304c2 0x1b2c0a883fd0a72 0xe4c38947f38026) (w 0xf1c16986cb08ba 0x9ac492868b0ef6 0xff429c83af02a2 0x260414786c89303))) (q (q (w 0x1a2c3bd83cb0136 0x4c3f9826b124a 0x5441fe8539075e 0x219435c40138d96) (w 0x20b446786c88d73 0xf2c045809b051e 0x9ac492868b0ef6 0xebc00982150d72)) (q (w 0x54422e83fd0a72 0xc141f340138d96 0x119423080d6860b 0x1b2634e86d28d73) (w 0x117423287f38e36 0x35c23087f2919f 0x1a2430a872d119e 0x20a413089250d22)))) (q (q (q (w 0xff42a683af0116 0xb84365815108ba 0x98437840d785ba 0x1fce3bd868b124a) (w 0x14e41d780d70796 0x125206bc15107fa 0x1fcc1e348298902 0xff429c83af01ae)) (q (w 0xafc41940d782a2 0x1f2429282170fe7 0x6d210bc18f046a 0x2402687c9033e) (w 0x63c25b8217017a 0x233e16186f90de6 0x1c7a10bc2170e25 0x22c1698217039e))) (q (q (w 0x1a2c3bd83cb078e 0x35c4678261124a 0x11741fe8539075e 0x4c36581510586) (w 0x16242b489c28027 0x4c432871a81af 0x1aaa009c6cb08ba 0x85e35d86a7014a)) (q (w 0x1d5c353c9af0e29 0x1aae22e8383070a 0x10b428e84810d4d 0x18fc22e86ab0cbe) (w 0x1a2433886cb0a9a 0xf2c363866306a6 0xff429c868b0ef6 0x1bc4105863f075e))))))))) (q (q (q (q (q (q (q (q (w 0xda449286910c2a 0x1b8438981510026 0x13842db43538026 0xc160708304885b) (w 0x1b12353c0130dc1 0x268c21e416f82de 0x1bc41a986a70416 0xb4c34885d90d96)) (q (w 0x2494345877b078e 0x14e40a8801306d2 0xd4e38d83af07fa 0x29415d87d70d89) (w 0x2494345877b0796 0xebc41986e104ce 0xd4c2b483fd0a72 0x11740a886cb0026))) (q (q (w 0x98435640138e36 0x35c3e4415184d6 0x234c13185c481af 0x1bc415dc3fd075e) (w 0x197c1c185c313a2 0xd4e00984410852 0x32c04f80270ba1 0xff42a685fb021e)) (q (w 0x3a065c26301be 0xbc2e5809f1316 0x32c0a6884b0482 0x18542f6877b0e5a) (w 0x1a4434586890d1e 0x14e415d8263124a 0x32e06f83fd0a9a 0xd6430586f10d62)))) (q (q (q (w 0x4c214844108ca 0x1b320a6c71906a6 0xd4e0a6845d0d3a 0x197c1c182bb0d51) (w 0xd4c14786c50886 0x534009842908ba 0x14641b5842a86a7 0x1ca41e6894f0c7e)) (q (w 0x1a4434586150ef6 0x189c1318367124a 0xff429c83af0d62 0x10ec14285910852) (w 0xf321b4c4650026 0x1d8405186b305c2 0x18543bd872d0d72 0x2494348868b0d12))) (q (q (w 0xd6406586af02a2 0x1bc41b484430c16 0x534142835308ca 0xff42a68539075e) (w 0x53600984290876 0x1c621a9c9510e31 0x10a432f84410dce 0xa0c37d43698026)) (q (w 0x10ac41086be8857 0x108221ec5c302de 0x15c41ee83c30172 0xe0c1fe83e70192) (w 0x1cb436283af0a9a 0xd4c13089250d12 0x5340b78369087a 0x1b2438c43538de2))))) (q (q (q (q (w 0x4c1a9844508ba 0x170c147871886a7 0x170c37d43698f4e 0xa3c38c87b5087b) (w 0x6d21b4c6c506d2 0x1c0c389805f031e 0x28c1e682d505c2 0x1ae442583e7032e)) (q (w 0x18543bd872d0ff2 0x2494348868b0d12 0x110c2f08261053e 0x1bc406f8369088a) (w 0xff42a68539075e 0xd4c0a680130852 0x69437f8714829b 0xe1412780c9032e))) (q (q (w 0x197c15e87790706 0x2702127c5690da6 0x1cb404842bd846e 0x27c34886890bda) (w 0xaf4135899b124a 0x1104127846506b2 0x11741fe8539075e 0x53410a80130852)) (q (w 0x110c12740918d62 0x9ac04586c51336 0x1c642f085bb051e 0x14e41d786b10122) (w 0x4c214845d07fa 0x20ba048c14d042a 0x27e0c3818d0c72 0x111438c828d01ad)))) (q (q (q (w 0x244082809f138a 0x85411b801308ba 0x32c32f4091829a 0x10a422082ff06b2) (w 0x32e15d83830026 0x11a048c0910dc1 0x59416b82e10052 0x42c00783e7021a)) (q (w 0xbfc32f85dd01a6 0xebc1e684410852 0x12ac0d28714808f 0x8a410485191292) (w 0x11941f386d30192 0x19c40238383070a 0x17b42ec877b0e5a 0x1a4434586890de2))) (q (q (w 0x22dc4ac80cb04d2 0x153429c83af0d62 0x4c048822107fa 0x35e2e187a68197) (w 0x19f20a6c0ed0f19 0x111436280cb01ae 0x702065c43d0026 0x6cc06bc1f703fe)) (q (w 0x212c09985c8834b 0x8ac1e680150b96 0x97411e820b0d8e 0xff42a68539075e) (w 0x1a442ec86150d1e 0x4ce2f7868b0ef6 0x14e44c580d9001d 0x189a0d9c3fd0a9a)))))) (q (q (q (q (q (w 0xf341b384291356 0x1cb40d98539075e 0x17b4345877b0d12 0x256434786910c2a) (w 0x93e13483fd0a9a 0xaee38c845d0be5 0xaec15ec0d312c1 0x1dec39681b3049e)) (q (w 0x1a2434786150bda 0x256413486910d16 0xff42a686b1116e 0x32c04882210026) (w 0x1bec3d382c8849f 0xdac47289388577 0x1ca43bd85890c46 0xaec13389250d16))) (q (q (w 0x14e41d786c50c4e 0x4c214843b07fa 0x17cc23286f10122 0x117412780cb0e32) (w 0x8340ea85d685ab 0x1f641968715058e 0x19c438984e50532 0x1f1c419861b0bb2)) (q (w 0x249434886890ec2 0x195c37d826702c6 0x119416a80a50886 0x153437885690be6) (w 0x4c214843b08ba 0x75606587190122 0xd9c33189570799 0x836214865f08d2)))) (q (q (q (w 0xd5c32e81330cb1 0x8f42148539041a 0x1a2c3bd83af07fa 0x1bec3d386288267) (w 0x1c6436281330c7e 0x1a4430a820b04ba 0x82c34885d911d2 0x93c0ea848b04ba)) (q (w 0x4c1fe85390196 0x57c01640138122 0x2462a6826901a6 0x1aba009c0130e35) (w 0xabc45740cb8c3a 0x20d436741338ad2 0x83629c83c883ab 0x93e06c82630bc9))) (q (q (w 0x20cc3fd839508f1 0xbfe15b867e85ab 0x1f5a196c4d90e89 0x11dc1b0435389da) (w 0x13b4281435788de 0xdbc13e87c901ae 0xda62c484d70b3a 0xdae0ff81cb0371)) (q (w 0x1a021c2c8110d59 0x85435f83c99146 0x10ae21586e08853 0x10a404d83c90d5d) (w 0x10ac10b8385042a 0x75210bc0130a2a 0x1ac437080c9042a 0x26ca0eac2170de2))))) (q (q (q (q (w 0x1bac35e86db088a 0xe1610a83c8842f 0x1afc222882b0df9 0x10ac10b86e1070a) (w 0x93c35841d583aa 0x1bea0eac01303aa 0x85e37086f1070a 0x1ea438982d70e05)) (q (w 0x1bec14282d3039e 0x193c045877b078e 0x14e41d787270a2a 0x1bea0e7c3fd0a9a) (w 0x73e0e780df03b2 0x1c644108445137d 0x4d40ab41d9850a 0x73c0ec86fa82af))) (q (q (w 0x1b8400981d5042e 0x98441586f0839f 0xa3441741d58bca 0x1b241b4835683b3) (w 0x1bc406f82178da6 0x1c640ea80c903b2 0x1b8400981cf0b86 0x8d40418686839f)) (q (w 0x85404f81d912ca 0x75602f836a813f 0x15343bc82090445 0x1c4a0ecc6d307fa) (w 0xb5c1b5c71512aa 0x7621c2c7030606 0x179437880c901a6 0x1ac445b8269049e)))) (q (q (q (w 0x7660e782210026 0xf2642089bf0f69 0xc9a040c20f0101 0x8a107c34d12e6) (w 0xb5c38982890322 0xf34169820f0e06 0x45c089835f06ba 0xaec16a89bd02f6)) (q (w 0x1541e487190592 0xabc0a680e50012 0x1bc43bd856901d2 0x1794393825d0c9e) (w 0x14e41d783dd0192 0x1bec11083fd0a9a 0x6f441f87188047 0x1bc43bd82ff0792))) (q (q (w 0x1794393825d0c9e 0x1bec1fe854d075e 0x6240dc420f8046 0x62610e800900aa) (w 0xbfc0a686b703fa 0x8c37d8569055e 0xaee0458228829b 0x1d8c34884210bb2)) (q (w 0x97410580df0916 0x8c107814d0de2 0x15c41ee83c30df6 0x1c0a011c3fd0a72) (w 0xa44362414d9266 0x1bc406482ff014a 0x3240ea82fe841f 0x8c13385e50de2))))))) (q (q (q (q (q (q (w 0xe1400981cf03b2 0x14e4378820f079a 0x1c6417e868b0ef6 0x1a2439683e10b86) (w 0xebc2a683fd124a 0x4c01182670bca 0x10820eac1cf03b2 0x15c41ee83c30576)) (q (w 0x60c113420f8a72 0x1f640b7820e8577 0x17640ea820b01be 0x24942f286910192) (w 0x4c0ec802304ce 0x1b643c54013839e 0x8e06980c90d9e 0x73e27281ff0a01))) (q (q (w 0x1c6a0eac2a50381 0x14bc25c40138026 0x98c0d941d984a6 0x7fe2de80128367) (w 0x83e37086fb088e 0x63c13a880f0371 0x38e071815684a7 0x6ba0abc2ab03a9)) (q (w 0xcc20eac19f009a 0xa9616c83cd001a 0x22164c2d912d1 0xa9207cc0f301f2) (w 0x1a3c318868b0ef6 0x4c2e0820e854b 0x1c643b18818841f 0x119c2e085bd0df6)))) (q (q (q (w 0x256435842d98026 0xf343bd868b06bb 0x14e41d78599070b 0xf2610783fd0a9a) (w 0xf2416cc2d90de1 0x2940b781208793 0x22dc1c241218116 0x1f921c2c2210a72)) (q (w 0x541124429840a 0x9a4185800f019e 0x83c1fe854d0a72 0x117c1b38359078a) (w 0x17642f6801308c6 0x1cb4345877b0d22 0xff42a689590d12 0xb641e486b1041e))) (q (q (w 0x33c10686b0819f 0xebc2a683fd041e 0x67441f40cf85b2 0x1c0c02f87b905b3) (w 0x76438a83030617 0xbf439686990192 0x26f41e687670c82 0x170437d87191032)) (q (w 0x4c1fe8539075e 0x7fc067820f0442 0x15341d783850de2 0x26da1c2c20f07fa) (w 0x6c21e4c8ab09a2 0xc2a215c019032a 0x1bec1e4871305ae 0x7fc00985c10e32))))) (q (q (q (q (w 0xc2e1c282d30876 0xf8417e830306d5 0xb5c1fe854d075e 0x26b42fe881886d7) (w 0x1c6437d870304d2 0xbf41b585c10d62 0x1a242f6872d07c2 0xf0c185835d0d22)) (q (w 0x15342b883af07ba 0x33c107801307fa 0xe141e282d303fe 0x1bac14586f68617) (w 0xc2e18586f086d7 0x6da1c2c39f09ed 0xc0c381805f05b2 0xf8417e81d90e2a))) (q (q (w 0x145432080c90e5a 0x81440c89bd0796 0xebc2e086fb0e32 0x4c1fe854d0a72) (w 0x7fc067820f0442 0xc2c10686b10616 0xebc2a683fd041e 0x5bc21040cf8de2)) (q (w 0x76604583c30d62 0xcbc2e8836506b1 0x1a3c31882c9054a 0x54246861e83ff) (w 0x8361e6822b06ce 0x8340ecc0a503b1 0x8f42b883dd03fe 0x117c330877b0bb2)))) (q (q (q (w 0xebc2d0851d08c6 0x3244bf884b0d16 0x4c2d3824507be 0x18542a6820b04ba) (w 0xff4067848b0d22 0xf2a0ffc20f0a72 0x25fc06481ff03b2 0x15c41ee85a7048a)) (q (w 0xebc105825d0a9a 0x1854330868b0ef6 0x14e41fe848b0d22 0x7fe00980cf041e) (w 0x82c1ee81d90451 0x185433085d90ae2 0x122c12780130d22 0x179406483fd0a72))) (q (q (w 0x33c107825d03fe 0x33e34b88228027 0x76642084450c89 0x7fe362809b0d61) (w 0xf32106c3810c6d 0x854106420f8592 0x83e3bd820e841b 0x17ea11ec05d11f5)) (q (w 0x93e1d783cd0fe2 0x189a152c8c511a5 0x13bc28142d985ba 0xebc3af87e68617) (w 0x6e40ed87c886cb 0x63c02f8367836a 0x1f2429287f28703 0x1544c343df846a)))))) (q (q (q (q (q (w 0x110617d83508843 0x76c43d803d0351 0x17c16f81b5046a 0x15fc2af8525083e) (w 0xd6c1c3844085bf 0xf7c1604441911a 0x8d4292827d050a 0xdfc00680a887bf)) (q (w 0x19243ee83310fce 0x199c336872d0c62 0x18d424a80dd01c2 0xebc2408303063e) (w 0xd9a006c2d70a82 0x150446840a9831e 0xcbc27085cc863f 0x9121b3c3031312))) (q (q (w 0x1884469437f8c1e 0x17ac321810b021a 0x93a223c25f01b2 0x93e04d825f02d6) (w 0x127c24e801f12ed 0x7e2908525046a 0x92e184819b0495 0x174422386130199)) (q (w 0x14942bd40cd84be 0x1fda184c18f046a 0x2c4362844502d2 0x16402e80090d4a) (w 0x364129804100a2 0x1c6437886fb0a7a 0xf1a058c08b075e 0x184c12044658f36)))) (q (q (q (w 0x78c22380cd005e 0xd6431385df02d6 0xebc16e82e1078a 0xcca017c0d907fe) (w 0x1a842a840cd8c5e 0xf8432886430cea 0xb76183846309c6 0x1c5c183c40f0de1)) (q (w 0x4c38b43c58026 0x63c00f857a87c3 0x111e2cb8884803f 0x12041b384c708c9) (w 0x18bc320867105ae 0xd9e1d787e70c8e 0x2a625b84210151 0x119626982e70945))) (q (q (w 0x1152234c2b901ad 0x16fc38c448d885e 0x15ec2ae871a892b 0x193a25bc4950957) (w 0x4744a94447888e 0x340c087c9046a 0x1d6429287150e26 0x16042bd80a907f2)) (q (w 0x4141f087cf078a 0x108a006c3e1096e 0x2a62c083dd0786 0x1fd4017c45f005d) (w 0x7fc0b5824f0bc6 0xb742a0828f0d8a 0x1c5438980d904be 0xebc05483290eb6))))) (q (q (q (q (w 0x16443e7855b0026 0x25bc2c083f90542 0x12dc006857b0a42 0xf82006c3c507c2) (w 0x1b12006c00d0956 0xa0c3898367088a 0x1c6437d801f0a7a 0xf0c3ac841f0e2a)) (q (w 0x2a62c083f90f9e 0x8e435281690fe9 0x1a0c36984ad02a6 0x190423385a30ce2) (w 0x7fc222880b118e 0xebc24082830d8a 0x1f3c38a83f90ab6 0x1c642c2853d0b02))) (q (q (w 0x47635880d90956 0x47438980b10611 0x2a435886fb0846 0xf741e1858107f2) (w 0xf841e2855b046e 0xa1437d40a9801a 0x2a600680a90163 0xa1c08ec4ed0d35)) (q (w 0x2a43704239903e 0xd9422389908153 0xcfc24d43098902 0x1dec04b43c58a0e) (w 0xebc4c886350c9e 0x120416b83fb0a8a 0x118c0148994812f 0x193c086883907ce)))) (q (q (q (w 0x432014c3af0bd2 0x26a44d344478082 0xa61d780291072 0xd341a88387064d) (w 0x17ac324800e895b 0x3e30186090e5a 0x1c6a25bc0d90a22 0xe0c02344b98b7e)) (q (w 0xd942ca8490808f 0x151424082d7012e 0xebc4c8864f0e52 0x138e2a288dc812f) (w 0x3a27bc3a30a0d 0x3e28884e305ae 0x234c41c80470795 0x182439685eb0c92))) (q (q (w 0xebc00740478c06 0x82c2ad80a10a8a 0x3643fa400f81b2 0x155c2ad86f48a2b) (w 0x1fbc02081208aff 0x151425b431f863e 0xebc02344b78142 0x12e2023c0d90ab6)) (q (w 0xf842ddc57b0aba 0xd9a2e2c7190df6 0x33c36245c9888a 0x151435885c9137e) (w 0x17263ad8580819f 0x33c2e6c7cf0e29 0x1732067c0130b92 0xf3a067c0cf0aae)))))))) (q (q (q (q (q (q (q (w 0x7a434d43cf888a 0x175e1688287103e 0x88405289bd0d8a 0xb0c3d385d68bbb) (w 0x175c1e786c48baf 0xf3e24382050bba 0x82c16b83af0b0a 0x175c4c2871a8baf)) (q (w 0x175e06786b10de2 0x1c542eb855b0de1 0x175e00985c9019e 0xc7e16b8545063d) (w 0xc7c1b38595079d 0x1ac4378820b01be 0xb5c18180970192 0x155c0678545075e))) (q (q (w 0xf8204bc5d70902 0x25c3ad80cf8b02 0xf842e280a90026 0xc7e2ec8510812f) (w 0xebc47b43678c96 0x96c10580a10a8a 0x16140238510879f 0x103c378825b079e)) (q (w 0x1f3c38a85570902 0x25c05083e10a8a 0xe6c06640478152 0x6dc28286510082) (w 0x60411640978e9a 0x192c26385d9093a 0x1b4a066c84103b2 0x1f940f481e1012e)))) (q (q (q (w 0x26f436282d1103e 0x25e1028221014a 0x1b4c0c085c70e99 0x1e9c40f87e51242) (w 0x76610582c30a8a 0x25c0ec80cd0d89 0x1bc438a820b0606 0x8142a283af0d62)) (q (w 0x103c2c080130eb6 0x25e2bd85210f9e 0x1e8c04b85850e35 0xf842e280a90e26) (w 0x96c25b4097808e 0x154c20786f1019b 0x2a404b804707c2 0x11e38c83e10956))) (q (q (w 0x11e02383f9019d 0x25e12c820b09c5 0x1f641e682d90795 0x33e2a287930ef6) (w 0xf2c1f3801505c5 0x190c3ec822b079a 0x183c30987930ef6 0x82c2a283af048a)) (q (w 0x7663268726802b 0x117c15080cf06fd 0x96410583af08c6 0x82c12c892a819f) (w 0xa6e14d829c8457 0x159427982bf0ff5 0xb661538582853b 0x5d4171c28904f2))))) (q (q (q (q (w 0x117c150801486ff 0x1f6200ac2590ab6 0x241a1e7c0a5102e 0x13343bc818b0a5e) (w 0x35c49b40e981d2 0x9fe268827f0fae 0x137417389b70b39 0x20e418f865487cf)) (q (w 0xcd218fc0d90ab6 0x33c00a43358876 0x1c2067c0d9002b 0x26442e6407180ba) (w 0xebc11586130c86 0x127620786f10aa6 0x1b4c1ce833501c5 0x16c00486a50d8a))) (q (q (w 0x4840208055009a 0x294045854502de 0x3844ab8359116e 0x8841d7849d0192) (w 0x117c231846708ba 0xf84054840f0de2 0x195430a822a80b7 0x16c164830501c2)) (q (w 0x118c04a8553075e 0x2a420786f108be 0xf8400985c907c2 0x22202dc0a90142) (w 0x4d42bd85230a4a 0x13400486c50da6 0x294045812100aa 0x76406480df116e)))) (q (q (q (w 0x1bc410582590542 0x154c1f08221081e 0x25a02dc05b0152 0x38406e80978592) (w 0xebc231845f002a 0x154c02385910152 0x12a43ea40e380b6 0x1854350851d0b56)) (q (w 0x195432786430b0e 0xc0c16e87dd012e 0x76407080dd0b9a 0x96415085c901c6) (w 0xebc08283070416 0xf8405485450026 0x128204bc05b0aa6 0x25c35840dd8876))) (q (q (w 0xc1c067831e812f 0x154c2c880a9012e 0x12ac02383e100b6 0x225c3eb404787c2) (w 0xdac35e405b8b12 0x33e2b885c8812f 0x193c21f8081041d 0x1d1c12582dd0caa)) (q (w 0x1b4c06f82a30e9a 0xebc362837f014a 0xc0c2ad80a90a8a 0xc1c06786b10df6) (w 0x20414586fa8103 0x20625587cf0e2a 0x65c02081810369 0x1764123810d0b72)))))) (q (q (q (q (q (w 0xf9432a86150bda 0x36410580a1075e 0xd9c1e540cf84b6 0xa2070c0a10a8a) (w 0xb84397872d0426 0x138c30187930902 0x3842218511096e 0x2842a283af0d8a)) (q (w 0x96c06c820b0ab6 0x3c014c28b08be 0x33c37d80a904b6 0x12ac05480810ab6) (w 0x3e18387cf0e2a 0x5dc168827903f1 0xa8c0ec4081855a 0x176411240a988ce))) (q (q (w 0x3862a28916819f 0xf32071c4d90551 0x17643bd85b9091e 0x36439386550c9e) (w 0x4860508545075e 0x6520b7c05d03e9 0x7d60d880190512 0x13042e441f9832e)) (q (w 0x157c00785710e2a 0x8141e2420f8af6 0xca417b421389a2 0x83c38985810eb6) (w 0x15ec29085710786 0x92e14286e4841f 0x130409080290e35 0xa405886e08053)))) (q (q (q (w 0x151c00785cd0de2 0x83c2bd85630aba 0x160410982f6801f 0xf0c06686f30053) (w 0x3c2b185470a42 0x1b8a066c57b041e 0x14841e180290162 0x1bec2bd800f019a)) (q (w 0xa62738504801f 0x2a610580df0151 0x1c5a058c00f07c1 0x38c280400f801e) (w 0x33632984e512e6 0x38e1778193093d 0x2a62a6825d0151 0x6428084d10329))) (q (q (w 0x20fc3f484e90362 0x884102828904f2 0x84e40781b6841f 0x12d2107c20f0e29) (w 0x17c0db42ad89e6 0xa1440787e90dbe 0x32c125828904f2 0xc82065c591041e)) (q (w 0x13441c386b3121e 0x13a4282850108fe 0xa243f48205107e 0x1bd2107c3dd04f2) (w 0xb440548115049a 0x7940f487230426 0x134436a850109da 0x1b94102837f107e))))) (q (q (q (q (w 0xa1410786b50e3a 0x32c19484c504f2 0x1c4a054c00f0162 0x84c0f2850109a2) (w 0x20fc407870300be 0x4c25f86b104f2 0x206a058c0a9001e 0x4a032c14500ca)) (q (w 0x2c400780cb8986 0x36437840a98152 0x1b9406686e88163 0x1be406686f4822b) (w 0x183c244851c841f 0x169c2d0897f0efa 0xebc10580d90a9a 0x92e37085390026))) (q (q (w 0x4c2a681210dc1 0xb260ce842a8243 0x121c16481210de1 0x48412586f08243) (w 0x1aec243880f0592 0x176428886e08243 0x92e06c86990caa 0x1a6216ec2c90de5)) (q (w 0x5740648041102a 0x1bc440c879f036e 0x134428081e903ca 0x92e35d824b05ba) (w 0x1b84131854d096d 0x6407c86d285c3 0x1bc40ab819d0f3e 0x203c125846705c2)))) (q (q (q (w 0x9e4144883f0242 0x45207cc2850516 0x19240d94115897e 0x1824397872d0bd6) (w 0x83c090c5110c06 0x12fc40782c9022a 0x1b8208ac013090e 0xa1414586bb0242)) (q (w 0x6ce27688a88243 0x134428084ed0e35 0x48440782dd041f 0x9e4144883f022a) (w 0x3e4142828b0d76 0x20fa007c0a9001e 0x134428080a989d2 0x3e00786fa81f3))) (q (q (w 0x246208ac0c902b5 0x13640e7412184ba 0x7043f482ac82b7 0xe7c01441cf8aca) (w 0x92e26b85068053 0x1402156c4e711c5 0xa440d941db83b6 0x7940ed41b38fae)) (q (w 0xa460b586c483b7 0x13741b989350cc9 0x218216ec54507ce 0x155c42342e186ae) (w 0xc8610587d8860b 0x122a19ac4111005 0x10444ce43598a76 0x8ae2aa822a86cf))))))) (q (q (q (q (q (q (w 0x1e52090c53b0241 0xecc0ac436b88ea 0xdce2ab898882b3 0xaea1cec5410761) (w 0xfec1b242bb8a86 0xec61ff85e286cb 0x23021d9c55b10a5 0xffc39d43c58aae)) (q (w 0x6161ff818487c3 0x242013c55b004d 0x8dc01140918132 0x7662ad81d88047) (w 0xdca1f3c5450cc9 0x101404843738982 0x8e2cf80228123 0x8e21aec54906b9))) (q (q (w 0x148417b42398516 0x13bc28242f78af6 0x5418f442b873e 0x164437080d90aa6) (w 0x12ac18385c9001e 0x1fd41c1802e802b 0x5ac12781e30762 0x1c4c2a0828f0d8a)) (q (w 0xa842ad83af0b22 0x25bc06c800f04be 0x12ac2e4857b0a42 0x11a00ac015060e) (w 0xbdc389402f8982 0x93e19483c303c7 0x11c17bc4c10b99 0x1efc00a824f001e)))) (q (q (q (w 0x14ac12b40158e2e 0x11a42db40478a3e 0x762127c4eb1266 0x82c14f80df04b2) (w 0xc7e44084ae83b3 0x42a14ec29d0f91 0x176c2f3438382d6 0xa9428c87e28763)) (q (w 0x1ac2152c0d90ab6 0xfec381443f87fe 0x5be1d4816e8887 0x117e3ff88b70029) (w 0xf0c0f1802f001d 0x117c3e787030e2a 0xa3c0ff402f8f7e 0x22320f1c02f002a))) (q (q (w 0xb7c0c684410076 0x17c1c0822f024e 0xf74381841f1296 0xbc00a808b0786) (w 0x1304006401583c6 0x7c11085cd0e26 0x3c01783c30652 0x3638b87bf002a)) (q (w 0x564b9815b056d 0x18940ec83570da5 0x54381845d0de2 0x13142c484e511ca) (w 0x4c37087130e36 0xbe00683fd001e 0xee38f84bf0e45 0x4c0adc7810e29))))) (q (q (q (q (w 0x3c2e0802f001a 0x1a12017c00d07fa 0x134445d865b0356 0x3c2e0802f0e36) (w 0xb720d5c00d07fa 0x6cc38180e903fe 0x1c6c261858905c2 0xbc00983af0e2a)) (q (w 0xff400782670356 0x1e5c1e340e9801a 0x126c0c082d3044e 0x1b120f1c4d1120e) (w 0x78c290805b079e 0x1bc43b0820b0876 0x14e41d780e90e36 0xff40078267005e))) (q (q (w 0x17c3d9405b801a 0xaf441986b1056e 0x60422a85ed085e 0xf2c1f382dd0c96) (w 0x1c0c21d86c5014a 0x16243b085690366 0x1c5438d86d30986 0x4c29c83af0786)) (q (w 0x99c0d5802f09a2 0x16c00683fd001e 0xb04137883281d3 0x10ec0f1845d0a42) (w 0x1b4c3b0820b03b2 0x16c074871b0de2 0xb0c29c83af04ce 0xbc00683fd001e)))) (q (q (q (w 0xff400785c10dc2 0x5438d402f801a 0xe5421a8360802b 0xa3443283691152) (w 0x54242803b131a 0xa743694015842a 0x3c2a681850077 0x1174017800d07fa)) (q (w 0x544358858911ca 0x16e00683fd001e 0x17c21d889112bd 0x131406f8703103a) (w 0xa7438986f10da6 0xff429c80130a9a 0x239422e8973001a 0x1c6c017805b0b12))) (q (q (w 0x34009802f002a 0x1ac43b4802e802b 0x17c1c7899280b7 0x16c3e4889110fa) (w 0x1624472802f07ba 0x56c00a871b0aca 0x3c2e0800d0026 0x1f2200ac00d07fa)) (q (w 0xbc13e80d7041e 0xff400785c1002a 0x12fc383400d801a 0x130c38e400f898a) (w 0x1e3a007c00f0e0a 0xf6a00ac0b30776 0xbe17a8249003a 0x1f0202dc20904ad)))))) (q (q (q (q (w 0x7340ca40e98906 0x7020a8c1b10032 0xdd41e941858396 0x76628682288357) (w 0x1c6c465845d07ca 0x1cb44bf822b0532 0x17a42f387930e5e 0x78e10580d90ab6)) (q (w 0x4da107c2f106c1 0x4de229858b0772 0x22117c16d1215 0x482057c0af017e) (w 0xb3c185429d8116 0x23c215ec83f0b36 0xb7626882eb1282 0xb7e22483b907a5))) (q (q (w 0x42c2f487930241 0xda613480d905e3 0x35c0e084d90a01 0x97417842b98572) (w 0x166c49d847885e3 0x254a1c0c5b70892 0x23641ea81950232 0x13b429183810ec2)) (q (w 0xb2c144883f115e 0x1ee21c0c2050c52 0x4fc1ea43cf80be 0x4fe2c583b90872) (w 0x1cb41f2873d03b1 0x42c2f485e70f26 0x9a4069809903b3 0x9744e5835887cf)))) (q (q (w 0x1404268815087fb 0x2664309441f8fd2 0x110606f897f04b6 0xa8c06f87df0e85) (w 0x117e2e9881888ab 0x1ac2bb823b02a9 0x1cb40f685f90d12 0x1dc41f181970caa)) (w 0x1ae06f854d0606 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242866692),(6,16979255381),(7,1035953272043544681),(8,6247269390239040463219785824616454),(9,66527433515093),(10,1139529467276009619),(12,11812520069),(13,972891882211819653),(15,1121522215525351605),(17,77075773310452154306338839),(19,6937351633872806237982882082660359),(20,127007486189744),(21,108203214755541699262603271),(22,20106967047813607907177487843408920596),(23,8449626720235536687237),(26,113260906135695),(28,999917878961823879),(29,1148557008704020510),(35,1130507972356915350),(36,7969714099905612619911),(45,9076653868810755031091),(50,5760432131980053637443883442012177),(52,1148557009710604447),(53,11952766532502120316549318732773630535167335363557414970589215),(54,5801001898111737049873366395265028),(55,3481957),(56,4665484110048257434146167672004753),(60,16711868629),(63,7563957791726800871560),(64,1139516820879040657),(66,108312298430598),(70,1823973793681547270),(72,299616552193145460409961259033),(75,819723306197762076),(79,1148557005482795161),(83,14647097629632178044934),(84,139104261824705),(87,117108257235078),(88,100061396803607),(101,544992185599828041),(102,140204712976577),(103,1950089428534067220),(104,93696104730988573517668377),(107,1523889),(110,762647537207376417050149167124),(112,1032478869355378396349382189109),(113,1031448572972146821),(116,1040457422299799716),(124,1139537714687254704),(129,117110941851801),(136,693273020434010430175254290440),(138,8191210140077751648279),(142,9408974510054106849452),(144,1387175209375014932),(146,7969952812676565639318),(153,140204712665271),(155,9335052420825128099997),(157,9224371956933029240979),(159,5131999341600316051704229162893468),(166,140201625518152),(168,1067478468093411494),(169,106115020087441),(171,106115691372716),(172,103367511418528140332621849),(173,126459139006569),(183,905319743107621009),(194,12483674277),(196,6752314572079629541510),(210,102265722798216),(213,8744747601617900683469),(217,140204712583325),(221,2140029502323630850052),(227,484581366410975945541715262895598315356196),(231,1148544913740611756),(234,792729752691744903),(235,20106967047813607907177487843408920584),(236,19608019702233995499428596377136054292),(237,15839125671),(241,382519422305039425950028709722422702710804),(243,16912425025),(250,9335079428127026708646),(252,9335079428127026708519),(255,85772108210197),(256,9261373529272213880982),(262,135252883726517),(263,1031444175731146949),(265,106115355689096),(267,140204712566814),(273,299617156656059771325451018260),(274,1387139475112755220),(277,11437553318590417379350),(279,693273021061361875310730199057),(280,1144036915731349662),(284,1148543262258495645),(286,13490241681),(288,11437260579666835849238),(292,1031448573777313925),(293,139102181236912),(294,104465886920854),(295,1148539964663341215),(297,125907034873992),(298,968378385771700374),(310,8449599696438547423365),(319,139103590539421),(328,85766269313049),(333,1819489987813892140),(334,1387190606967005237),(338,17282053251296826546188015769621938201),(339,106115691282591),(340,140200686117036),(342,1108012517094449353),(347,140200551833772),(348,9408979019152298983583),(349,11363649243757330972717),(350,9335047911177784402081),(352,631425893670432554441829171358),(356,8412539555311223431340),(362,77078356160939276384059550),(364,869296994207924383),(366,9335083944373252595860),(367,1139531116745236676),(368,1148557006892097695),(369,139101174235295),(376,299608087904474104849596858388),(379,136896244916297),(383,140200014872726),(386,103366958029716727928602697),(387,2039862),(388,1393954483208468545276599381456186535232176150),(389,1062963875161702575),(390,1031442526463713481),(399,93998336375069806460190758),(400,11363577186163427287069),(406,140204712886445),(410,999917329071923353),(412,66498779337646440900370566),(425,140204713042077),(426,140202632143007),(427,140202699489439),(428,13872496536165005320245),(430,113644635425997230235648053),(434,31133566511758590756855830),(435,968391028141875336),(436,299608089085074744311604781076),(437,1148557007630278815),(441,13208364209366677250121),(446,108203214755541699263078479),(447,139101174227097),(448,5172640911880944785552006739902617),(449,693273020766173422891324063764),(450,9372022476213258363054),(453,140201759989950),(457,1148557008570138820),(462,102763306808175503287689289),(472,84931392511760914035556374),(473,933433389199257004003780124697),(474,15052948535398095282194),(482,2231322579063310946033274303594518),(484,139103590645956),(487,110513871962265),(488,1148524019664019609),(495,77078356052833091903062164),(496,2393557092255555536847344857432084),(497,12617996333166656798742),(499,20106966993339410438435298285250125849),(500,1906764406486890619787100750528520),(504,999917878962077846),(505,8523395679932774531204),(507,7969952822025367494789),(510,299612924825390811113144623135),(519,2039991),(521,16711868617),(527,76473339781238161631740076),(528,10268852361),(532,12953313437),(533,113812943798447),(534,140202632265839),(542,12885926009),(543,83568857112661),(544,217903743338447538825424248857),(545,109957136179285),(547,84629862177247793858658324),(554,2576098778990725875606413187129375),(555,138553297895580),(557,16711852233),(559,9335029888531326951577),(562,125907840344228),(573,139652943757470),(575,1071983718196265132),(582,1004424227167240348),(586,16912474177),(597,2039934),(598,69521204585161854402232454),(601,1148548762367180998),(604,17046675521),(605,9298185930633423192231),(606,9408911461310067622054),(612,106113676853276),(613,140200685805598),(634,17046675577),(635,129756131041456),(644,10367606128570307854356),(645,5152301528319438925064827167776788),(647,3514653),(650,157906306158334445960426050175500414033940),(680,7748766872050519959116362566647870),(694,990909029500002437),(700,136905708183705),(702,972887478728573000),(703,126456051982423),(716,83568588398613),(724,129757876101316),(731,140203706269886),(733,16711131201),(741,218254266122244),(742,2039910),(743,222652312633348),(744,224851335888900),(746,140203236393136),(748,3547445),(757,3514649),(758,3547417),(760,1148524019664027805),(762,3547421),(763,3514655),(767,222105241501740),(770,2531609),(773,217709342736460),(774,881448370657337257603008897060),(778,3547447),(779,1139531116745236680),(781,3547457),(788,140204712665248),(793,59155108469967490513573170471867555938),(795,12953493678),(796,100615582834820),(797,26296534901074886576562205),(798,8449581680390435315848),(799,93694961046367352297766943),(801,3514711),(804,3514709),(809,140203236270257),(816,93696437038111870624899103),(820,93998336303003415255498774),(821,16912474233),(824,3383655),(826,3481959),(833,124826092412252981700476978),(834,140203572125872),(838,1139528917520589001),(841,117110136520837),(842,100617461858437),(845,1135037963283333292),(847,124806717800596),(878,140200551743647),(914,117661972242521),(916,3416421),(917,9408812373322977894598),(918,3383639),(919,3383607),(920,1785005566613209172068741805162504),(921,19607897943394122334570776875350802452),(922,314463369482712331315556114457),(923,140203706269907),(924,1148555358832615596),(926,12617996333166656643094),(927,9335115471769868869780),(928,93696104730989123407880214),(930,140204713017564),(932,9408839395470833500310),(933,9408812373322977501337),(935,93091568007182266614915097),(936,11363568183911840456729),(937,139104932954332),(938,7969862721992052097160),(939,108203214782563847118823494),(940,136903761535048),(942,8117540287063797440665),(944,140204712960220),(945,106113677860894),(946,7969682573058013397022),(949,119307279958088),(950,119307279974472),(951,1769592),(952,255046176938117856474140295190),(953,2548021),(954,36572293687334791633207316),(955,68915413338628501955215492),(957,3416405),(958,36572293687334791498874900),(959,8523364151435908554902),(961,35062058795057287434330132),(962,8117540287063462060180),(963,968384434159108228),(964,1148544913941971120),(965,1148522370866495638),(967,9335025395928627650708),(968,972890232944377992),(969,3416373),(972,1785062519713513823478733091405844),(974,1148524020133937302),(975,104465886994582),(976,17114800344),(977,2089209),(978,12953354376),(979,88521223381056),(981,139104194699472),(982,7969961814377993674887),(983,9335052421375286984858),(984,1144045712428294318),(986,140200685862940),(987,12953567392),(988,12953370760),(989,9076816019291618558130),(990,7969952819276588228756),(991,2039897),(992,1031448573777617060),(993,11363716812595349856276),(994,136905708183753),(995,1148557009711120606),(996,16980025518),(997,11363716797751875772452),(998,13208332683068834390054),(999,2040039),(1000,972895730301067411),(1001,93696104730989123407880230),(1003,16979968157),(1004,11363577186163293044765),(1005,9335160511064878760114),(1008,140204578291884),(1009,1785067471473744751977227037753366),(1013,103367843513964111937658905),(1014,9408830389920510238877),(1018,19275672138467955724196192034754838548),(1019,19275672138467955724088101795205906440),(1021,1148557009711120574),(1022,103367511405016790554009622),(1023,16711753881),(1024,16711868569),(1026,11474397262193998839828),(1027,2576083923407838528698169916964895),(1028,15973589168),(1030,1022571721747150195846537592854),(1031,12953534641),(1033,841837009925958029095454613524),(1036,139101174423712),(1039,12953436317),(1040,140200686035104),(1042,2924825),(1043,886400735498763035596462563366),(1044,107598678058758090038738980),(1046,99517749108884),(1048,13208413748962578186278),(1051,1148553160883183793),(1053,846786653651258485350775316511),(1054,139101174349996),(1055,16980123822),(1056,102763306749625409194074141),(1057,138550546129052),(1058,1148524020133920928),(1060,1148553159809417388),(1062,9076667379610442522774),(1063,1148557008100319422),(1064,1148540514956067020),(1066,1148557007630377119),(1067,9408812373322977894601),(1068,990910129817329812),(1069,7969961827575153287318),(1070,9408965508355497582782),(1071,8523395679932775022793),(1073,549710667369995835210221011076),(1074,1148557008100057269),(1075,108203214755541697383784486),(1076,107598678076773038438522948),(1077,108312969494662),(1078,1040449725718405270),(1079,13208413752811003355174),(1080,76170370389032406965518484),(1081,1148553159809441964),(1082,140203236368577),(1083,1040453574143418569),(1084,14631444681),(1087,1148548212476879039),(1088,2941239),(1089,138000857333908),(1091,981902929958609095),(1092,117110136283270),(1093,968391031363379333),(1094,68916741666347340694356100),(1095,7969952822025031950483),(1096,15503581320),(1097,1148555360443285679),(1098,140204712829133),(1100,1112510068736827540),(1101,93696104744499372198453273),(1102,1067478469435760772),(1103,767558491468895913001336619015),(1104,1148538315999994054),(1105,106115154485415),(1106,9408965512751396282535),(1107,7969898762884168753285),(1108,1148557009173799084),(1109,139105000005852),(1110,125908041703600),(1111,1148557009710751934),(1112,905307647540011140),(1113,1035950523265114246),(1114,4990042280206309504225034221305990),(1116,1148555360443285599),(1118,124825944730198607066185750),(1119,9076770979996407218326),(1121,139104932896988),(1124,15369535661),(1125,1148557009912316094),(1126,2040023),(1130,3088695),(1131,9224480049372071608498),(1132,990910679573217413),(1133,693273020434118520415205924886),(1135,140202632265903),(1136,8117540287063193264261),(1138,140204511650014),(1139,1148536116774953113),(1141,8523368657784919343254),(1142,140200685854873),(1143,7969862721992052097172),(1144,8449581680390569533588),(1145,140201625632927),(1146,9076770979996205965462),(1148,972894631594926228),(1150,972890232944361608),(1151,972890232943870085),(1152,93696437024583479422345241),(1153,9076798002144061571207),(1154,8191327264457945718919),(1156,9076770979996205637767),(1158,11363757335096324431892),(1159,96768164569223),(1160,1139528917520195737),(1161,972891332455989384),(1162,1130525566757953671),(1165,15839396033),(1166,968373436022988947),(1167,990910679572709523),(1169,1071986467646464175),(1171,1031441426146336915),(1172,1071983719337238694),(1174,1148555358832697527),(1175,1040449724912705683),(1176,1121513969188143256),(1177,140201625723056),(1179,129756265054383),(1182,1148555358362910895),(1183,9076798003793396162710),(1185,1148524020133838998),(1186,1144036914724708510),(1187,110510717608068),(1190,72241804197143180798927044),(1196,113643491687322916674248729),(1197,56830784658964547859598668365763633174),(1198,105565197295772),(1199,1139548159443722414),(1200,693273020434118519865450110998),(1201,84930285846742924660236313),(1203,106115154436246),(1205,103371385356380809277882390),(1206,116010624778388),(1207,139103590695093),(1208,1031442526463664276),(1209,140204712976574),(1210,140200484135007),(1212,15369781421),(1213,8449599694789079015572),(1214,16711852185),(1215,11437373172956055117849),(1217,13909367479923659653156),(1223,118207768879236),(1224,103366958002694580072947734),(1227,693273021504043199033845661704),(1231,968378385771577497),(1232,8191327264457341788313),(1234,1148555358831640630),(1240,7121168376110237786133),(1244,135805525598404),(1245,106113676853272),(1247,106113677860892),(1251,8486322024707295223945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714885,get4 s2714885 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714885 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x256a0aac33f0a09 0x1a4434486150e5a 0x109a11dc54d0aee 0x5561ec83d502aa) (w 0x22ba231c2330361 0x1574144c2890552 0x11e62ae857888d3 0xa4c241c2710a65)) (q (w 0xee43b0832d090a 0x16244b982d50892 0x13640e485028527 0x13b43eb82928393) (w 0xe240e442d58ff6 0x42c28985088393 0xafc4af41d983b2 0x22741e942bf8b12))) (q (q (w 0x1102244c59d11b2 0x14344b144418546 0xf242c5820e8917 0x145c18f43c99156) (w 0x146c18fc7e3048e 0x100438142a5854a 0x119c0af83e6891f 0x20fc407830a87cf)) (q (w 0xadc16a430b84f2 0xb5644a856905c2 0x15a445481c90f8d 0xec38a41c989d6) (w 0x124428c84810c7e 0x1a4434586150e52 0xf641fc82d30aee 0x14dc2a680c10eba)))) (q (q (q (w 0xb8623b83548077 0x37c23382a30475 0x1dac22e806a86ab 0x1bc40ae85b707f2) (w 0xaa41c0871502b6 0x33409984ed0c52 0x1c4c29b800d07ba 0x6f41bf86d3040a)) (q (w 0x1bc415183fc80d7 0x343b5845f098a 0x95a099c37f0da6 0x1bc4064819d02ae) (w 0x1854396866107ca 0x1204248866f0cce 0x13bc20f871502b6 0x131c26b82d306c2))) (q (q (w 0x4fc2918531075a 0x4cc1ea873f07b6 0x81438985370a9a 0x6fc0de828b0dc2) (w 0x1c6c23383dd08f6 0x4ce1bf86d300d6 0x1c0c26b842b06c1 0xfe4200873f027e)) (q (w 0x6fc035847b0266 0xa2c1bf820507ba 0x2fc0ca81d48267 0x6f41028133015e) (w 0x148c0aa4133907e 0x20fc10284ed0512 0x7941768776827f 0xf640aa84270686))))) (q (q (q (q (w 0xf9a12bc1bd07aa 0x1bc21a1c4050a9a 0x56c28583818416 0x1dc0f681a1033a) (w 0x13bc1a186d3054e 0x1b1426b809906c2 0x14a41dc828b0b3a 0xf7409f871b04ae)) (q (w 0x1b8441f81bd040a 0x1c5c09986b1080a 0x22a41c08222827f 0x6f406684ed02b6) (w 0x5bc35240cd907e 0x13140ae81690e06 0x5be105822305e2 0x1b4a153c42b0e05))) (q (q (w 0x153406c844102de 0x1bc20b7c405107e 0x814389816f0592 0x33438d883f037a) (w 0x3362a686e1080a 0x22c066828b0d89 0x1c5c09986b1027e 0x9741aa40cd850a)) (q (w 0x7b41c682bc8267 0x81440c819d02ae 0xa9a09fc4ef037a 0x4fc37881330802) (w 0x1ac20f871b02b6 0x14dc0de81bf09de 0x11241b082050e26 0xdfc36986e1089e)))) (q (q (q (w 0x56c014870280d7 0x20fa014c713098a 0xad4479406b80d6 0x21bc2d2897e8267) (w 0x6840ce87150de2 0xac403b81ed032e 0x4cc38d820509de 0x1b4c30a8671107e)) (q (w 0x256404886910d12 0x1b8403586b1080a 0x1b1438985370a9a 0x11241b0802908a6) (w 0x3341428205089e 0xee4319406b8e2e 0x23cc38a83610902 0xa7436982bf12e6))) (q (q (w 0x18542ec87290c7e 0x15342bb86910d16 0x1d1426388950a6e 0x69203bc20b04ce) (w 0x257c137819503c2 0x1c0c4b9805f0ada 0xcb438984c502b6 0x67c00440918b12)) (q (w 0x6fc4ae81a5002a 0x22c44c40cd80be 0xf740a587830526 0xee423787ae8267) (w 0x4cc36988f306c2 0x1f5c4af81c104e6 0x1c0c2b68195019a 0x24403b83f90802)))))) (q (q (q (q (q (w 0xf7437082d50de2 0x225437d87130a6e 0x1cda03bc589065a 0x14dc01d823b08ba) (w 0x1f242768745098e 0x17c448409184c2 0x1c4c262815b0e06 0x10041538360819b)) (q (w 0x33401d80910772 0x7dc06f829f04c2 0x27c3e482170de2 0x1c4c3a284c700ee) (w 0x23ca01dc8950df6 0x18fc36982e10572 0x99c38d84eb0416 0xd3a03bc6910c2a))) (q (q (w 0xc3c02f8091873e 0x13140ad87030ed6 0x93c36940cd8e26 0xd3c0f7838f0c76) (w 0x1c0c02f839f1266 0x1dc2bb83f90802 0x1b8413381c90de2 0x1c6c37d85370a9a)) (q (w 0x8440e382c680ef 0xf7c31f81810a32 0x118430d86150e52 0x8ec348868b08ba) (w 0x74c29b854d0aee 0x98414f80df0f92 0x4cc200814c8267 0x85c37881f702c6)))) (q (q (q (w 0x1dc060809f0f92 0x1b141b0837b019a 0x3401d84530892 0x1c6c44a86fb0e26) (w 0x1a429182568077 0x226c3eb86d303ee 0x22c04c86150d8a 0x14dc2bb82230d22)) (q (w 0x1c5c358826b0e26 0x542034c6e10416 0x25cc4af81dd03c2 0xb54378806902b6) (w 0xcb42c486fb0e2e 0x25ac39b40698e8a 0x22c3968155075a 0xf742bb802d0d12))) (q (q (w 0xce203bc4050a9a 0x1c0c0e783170a5a 0x1dc262815b08fe 0x5ac45486f101b2) (w 0x9f436281f709da 0xcb4034828f0f92 0x1c4c29b854d07ba 0x1bec358826b080a)) (q (w 0xda437840698e2e 0x101437081c90132 0x17fa03bc6fb02d6 0x146410881c7038a) (w 0xa7c44d8159058e 0x5ac0e982e10da6 0x9c04687c906f6 0x17b4394872d021e))))) (q (q (q (q (w 0x1a2c344861b0c2a 0x15342bb802d0d22 0x5ac13584050a6e 0xa3445486f101b2) (w 0x7dc3e4402789d6 0xd8403b80270052 0x1a422984490d8a 0x1c6c44a803b0d62)) (q (w 0x1c4c03586fb0b82 0x113c1b040278e2e 0xee1e480298892 0x1a61028937107d) (w 0xe2c035c26f01ad 0x1c6c27584ff0a02 0xec03486fb0b82 0x9e38b802709a2))) (q (q (w 0x115203bc0990241 0x34c0ec408d88ce 0x3361928398813f 0x10b2099c0d90549) (w 0x1a241d9880d0532 0x118c1ec413f81b2 0x55604180c6829b 0x4ca0acc80512fd)) (q (w 0x1b8412d830303f2 0x1bc4358871507f2 0x25f43e78581050a 0x9c41f81fb081e) (w 0x9c234871b0aa6 0x148c24441638e06 0x5be20e85790a3e 0xf8a0d2c4ab004d)))) (q (q (q (w 0x19d418183730b46 0x173430986430c22 0x100c01386e112fe 0x71e15086b101b2) (w 0x4cc17c81970299 0x7dc38a86930606 0x1f243e785230a4a 0x1c4c0d281c70af6)) (q (w 0x100c37d825f0ab6 0x9c0b1816f0d62 0x4ce01383070e06 0x4cc01384d70ea5) (w 0x2640f1810a8267 0x53606c825f02d6 0x82c12d8197063d 0xc0c14286e103ea))) (q (q (w 0x3643e782050e2a 0x156c4be86b10806 0x58e01383070df6 0x1b820b7c97d004d) (w 0x1ac42018027029a 0x7dc49b416f82de 0xa40b787c90b36 0x58c18384530d8a)) (q (w 0x4ce3818133004e 0x1bec46180690051 0x14842bd406989a2 0x5360a686e112de) (w 0x9fc35886c50806 0x103c01d897d0de2 0x4cc381802700d2 0x9a099c02708b6))))))) (q (q (q (q (q (q (w 0x1c4a099c13305ee 0x9fc01d406980d2 0xec0a686c48077 0x25f4358840300d2) (w 0x4cc389840f0de2 0x116c381403b804e 0x2642013c0270076 0x11741f1403b8a36)) (q (w 0x364344813f0e5a 0x34013870c80d3 0x4ce1728360804f 0x4fe175841b07a5) (w 0x236a0a6c15d05a1 0xbac1a5416381b2 0x6960ed87b882df 0x1fb20e3c0d90455))) (q (q (w 0xcc1a341c98772 0x26401641cf86a2 0x18e409341db84d2 0x203411f84b083bb) (w 0xd8c30541e38ce2 0x6c00441ef8b96 0x7de3e183ca83eb 0x20ea0fcc5551201)) (q (w 0x20fa108c55508ce 0x21a210bc2cb0f3e 0xe44281422b85ae 0x8fe46a87d28477) (w 0xb2127c5670f8d 0x147c100402d8812 0x95e20485768403 0x11f213ec0030201)))) (q (q (q (w 0x9fe1f883f5086a 0x12ca0e4c44b0391 0x922146c4f10632 0x1bb20c9c1930d3e) (w 0x562124c6ef001a 0x1d444c841598416 0x17a42f387930e5a 0x99420180990706)) (q (w 0x11141d787f4851f 0xfd2149c105087e 0x15bc07883351166 0xcba14ec411076e) (w 0x29a152c37d0602 0x9743a04095812a 0x6f41598294814f 0x2fc1eb42a784de))) (q (q (w 0x604780008563 0x1dec394860d078d 0x11b449f42b98a82 0x66c1d8810e857b) (w 0xe541f840438086 0x112c1b0419b8722 0x102c4ac42bf88a2 0x8840e581948593)) (q (w 0xb861dd888e85ab 0xf341e582d301b9 0x8140d840dd8a8a 0xac617682b085ef) (w 0x22180c44b07a9 0x13da043c01d010e 0x39c1fa430f89b6 0xd6c1af845881cf))))) (q (q (q (q (w 0xc7e0f481c0862f 0x31a125c3a70495 0x74418f43258006 0xc7e13785070a0a) (w 0x17c2196c2b31125 0xe8c456417982f2 0x87e10f8088865f 0xfba1a1c4d30b51)) (q (w 0x1f021aac3b70822 0x159c14443698322 0xdee2b4887286e7 0x227a1bec7370e55) (w 0x15c458402b8056 0xe061ad894486ff 0x93e2758471049d 0x23aa1c1c56710e5))) (q (q (w 0xc440b7438d863a 0x1c192416f80a2 0xf4c0428438800f 0x257c0f487c6810b) (w 0x2188c5890b6a 0x3ac3aa4001813a 0xe3e1e087ba864b 0x1f6a1cac5bf0df5)) (q (w 0x112c0034399877a 0xe9e1dc83d707a6 0x4421d6c2e511f9 0x9a44cb41118132) (w 0xffc33482408763 0x1c5a120c3af01b2 0x3140c943b3891e 0x64e2b1884c818b)))) (q (q (q (w 0x8aa073c3bf01cd 0x14e412b422b8a82 0xc7e035831e84af 0xec21bec47106f9) (w 0x96c0b143b18812 0x56612d815882c7 0x76a15cc2d70571 0x15640f141db8a76)) (q (w 0xb629c802c83c7 0xa4a015c5590055 0x35402142938136 0x1960b080648087) (w 0xd0a06ac0b30f09 0x63c17b416185ce 0x96c29f822885ef 0x14fc3a743438416))) (q (q (w 0x2ce059891e8783 0x7021e3c0270e21 0xf26297821b12f2 0x814342887f0f11) (w 0x28406983e08797 0xf7e28688bc879b 0xf9612e853b0f95 0x1cbc39687fd0489)) (q (w 0xbcc1ed43e78ab6 0xff610285d485e7 0x1b82200c8210dc1 0x8fc1ac441f8c6e) (w 0x22c1fc83d4847f 0x176434581210aee 0x109e12e866f0e52 0x1b8213ac2750dc1)))))) (q (q (q (q (q (w 0xf7c2f34285850a 0x43e202810f03ae 0xe320ebc47110a1 0x1d642c0438d81de) (w 0x108e466842287bf 0x1ee43d281e10309 0xb44137831f068a 0x4420c2c2050b02)) (q (w 0x1c0a1e0c3c10c0a 0x7840d44185830a 0x1c3412d829283c3 0x574378870f0162) (w 0x5cc36842938a7e 0x1bbc38586c30e6a 0x1cd4264417382ba 0xa4c378870d02ba))) (q (q (w 0x141c1c285008527 0x116c2078292870b 0xa4e2c083f90826 0xc02881950f49) (w 0x17ac0b1870e8857 0x96c04c82250c12 0x5cc00686c082c7 0xd143d2818102c6)) (q (w 0x6a40f2828b0a0a 0x5740a884d90856 0x16041fc82050442 0x116c20982490f9e) (w 0xd140d24151881e 0x58e1028507070a 0x1f3c0b184d102a1 0x6142cf82930e32)))) (q (q (q (w 0x1ac425587030b02 0x94c25d415187be 0x11143fb80410f72 0xa0431b81ff0d8a) (w 0x14f405882cf0506 0xfe40ae86b1075e 0x1c3438c840f0b02 0x1c0c370802708b6)) (q (w 0x2c61ef818502a2 0x1c042be80790845 0x104c38741518ae2 0x2c61ef80b102a2) (w 0x1634235813b0f0d 0x5460cd837c8277 0x58e2b3846b127d 0xbda0b9c05f04a5))) (q (q (w 0xde426f41859146 0x7fe189801a834b 0x1b82101c203061d 0x9c38742258f92) (w 0x5f407980088493 0xf3c11e801900a2 0x206410b819d0426 0xa2c41f827903f6)) (q (w 0x74426f40198e06 0xd8415f82f281e7 0x84e075885a83a3 0xc0210bc3a10a09) (w 0x11c43e3423d8772 0x96c399429389e2 0x42c302834285e7 0x204c38c410b84b6))))) (q (q (q (q (w 0xbb425642f7801a 0x112404283d485db 0xa0c37043018b16 0x1cac1c887c68507) (w 0x23ba187c56708e2 0x103406a434381d6 0x1dcc03b40d588a2 0x248c2d940d181a2)) (q (w 0x2e4370437d89da 0x86610c86e08173 0x1b820c3c1870dc1 0xa043704235846a) (w 0x30606086e08503 0x1b82063c221018d 0x2d437040ad815a 0x2f605e86e0816b))) (q (q (w 0x1b820c6c18d0dc1 0x88414b4215842a 0x9ee13d86e0852f 0x6520c7c18f0dc1) (w 0x8cc37041958442 0x104e41686e08467 0x210a211c69f0dc1 0x954370442b8442)) (q (w 0x10b643286e084ab 0x1b821b5c36b0dc1 0x54c37043f787ee 0x10fe45386e082a7) (w 0x1b82220c91d0dc1 0xce4370444f9116 0x40e08186e08673 0x1b82229c8890dc1)))) (q (q (q (w 0x94c370420d841a 0x7e00f86e084a7 0x1b82071c0e30dc1 0x8840aa40c5818a) (w 0xb8617086e082ab 0x1a1d3c221074d 0x220c37040078442 0x11564b686e08443)) (q (w 0x1b8222dc6950dc1 0x5cc3704185830a 0x446022811082e7 0x127a22fc4330281) (w 0xb3c0f644238846 0x6fe0df8295054e 0x215a0f6c4751341 0x100214ac3b7081a))) (q (q (w 0x11ac2d842a782f6 0x1c62230c5670b1a 0x3438c4463804e 0x1e4c3bd81f6801b) (w 0x53c3e941f78a8a 0x6c20a7c20b048e 0x126a234c1b9138e 0x22237c2e709a6)) (q (w 0x128a055c0b70156 0x21e41a840b7831e 0x1fec035850088eb 0xdfc20d863c80d7) (w 0xdbc22c4477924e 0xdc41c3836088f7 0x106c175849b069a 0x249c1bf83b90a5a)))))))) (q (q (q (q (q (q (q (w 0x22c41a8447788ee 0x122602f834c88ff 0x1c62248c7ff0e2d 0xd8422483cf087a) (w 0xac423f839f06de 0xf423b813f124e 0xbac20d804f069a 0x11dc15880090922)) (q (w 0x1bea09fc9270836 0x1c6405887a10972 0x1c6a158c3290e2e 0x16f42e1820b134a) (w 0x1ac420282690782 0x1c3c38c86c50d4a 0x5c0aa83f10562 0x10bc224843111e2))) (q (q (w 0xea41cf83610772 0xd341a3804106de 0xd8200bc13f05d6 0xc34175868d05be) (w 0x235c2b2871a8563 0x10c447880870b7a 0x3a40b084590772 0x5c38c8317064e)) (q (w 0x1d2427a40878492 0x6b419740e9876e 0x3a4217845908ca 0x1c644b8805902aa) (w 0x586043813f0562 0x3a64b8808301d1 0x128c27c846109e9 0x10bc0748009003a)))) (q (q (q (w 0x1c640b0835108f6 0xbac04389710562 0x21e03c8716803b 0x7438b40e9803a) (w 0xe443d58316803b 0x1f3c2568327067a 0xbac00b80e9003a 0x14b42378458802f)) (q (w 0x1c1d388f105ba 0x5e09f82eb002e 0x14b41dd802f018d 0xbac00b83d307b6) (w 0x244c1b04017827e 0xee4004846f00a2 0xf4c13680b30a5a 0x5ba00ec01705d6))) (q (q (w 0xeec1b08009073e 0xbc0a388f0805f 0x5c00e84510896 0x2cc02c84748167) (w 0xbac00b801d0896 0x761708008802f 0x2ce071852d07ed 0x6da063c4f50e31)) (q (w 0xcc01e80b709fa 0xb840598009039e 0xd32019c2eb002e 0xb840598033128e) (w 0x26e200bc2eb002e 0xce2db887309f2 0x1b12059c3b906c1 0x22c04c897b0896))))) (q (q (q (q (w 0x1bea05bc13f0d62 0x38e134826b04a6 0xd5c3698165013d 0xaa405b803308ba) (w 0x31c2e186fb04a6 0xfe417588c901c6 0xd8409f86b1068a 0x1c6438783a90d4a)) (q (w 0xe7c059840d0492 0x42a019c0170746 0x8c0ec409f81b2 0x1bc439c83c908ba) (w 0x1bec0e08275013e 0x1a9403886d28047 0x8c0ae816902be 0x1c3c09f86b107f2))) (q (q (w 0x141427683fd081a 0x1bec17588c9040a 0x207c3624023802e 0x9d413480b70046) (w 0x81428284ed0382 0x31c2e1858d0df6 0x1c6409f86b10066 0x232400b840d0492)) (q (w 0x24cc063402385d6 0x1c642e186fb040a 0x1c600b840d0492 0x170c49988370df5) (w 0x246c37d40b389d6 0x1c41b084d30b86 0x92438c80330046 0xba011c017081a)))) (q (q (q (w 0x14b41dc846f06d2 0x2d411a40238046 0xce15b85b2805f 0x5c20c80230e2d) (w 0x1f6428d80dc802f 0x16fc0064071814a 0x26c0b58514816b 0x3422283af07fe)) (q (w 0x2de002827c8137 0x1c5a06ec4c10455 0xa1438c88010b7a 0x107c165893c81c7) (w 0x38c38d818d0442 0x1421080bd0256 0x6bc11088a481d3 0xaa40c6805503e6))) (q (q (w 0x159c05e8281083e 0x51e14280c68217 0x3a420b87170216 0x100438d40e98e1e) (w 0x42e14287190b7a 0x50421b8383018d 0x1e9c0ba828104ea 0xa1422082c30216)) (q (w 0x3a6074870f0012 0x1c3c07488010e2d 0x7940f5803e81d3 0x46420f82cb0b66) (w 0x134093411988aa 0x8041fa81190466 0x3bc071871b0ace 0x107c27681be8233)))))) (q (q (q (q (q (w 0xb0c3d382850502 0x1c6c08c803d006e 0xde38780e901c6 0xe74051809303dd) (w 0x17d4324806506c2 0x19b4152846b08e2 0x18b433988df0cde 0xb5c24082b91052)) (q (w 0x7540c781810e26 0x74c22285bd0e36 0xa1420f82cf0e32 0x14e401287150986) (w 0x5ec35289bf0ec6 0x3bc12a86f10a9e 0x1c6a01ec8010e2e 0xfc2de81eb097a))) (q (q (w 0xa1420f8719034e 0x47c165803d063a 0x3bc01b83f90eda 0x40c38688010e2e) (w 0x1c5a01bc70f01d2 0x1c3c01b88010216 0xf61408382806f 0x224c2d6880f1011)) (q (w 0x107c154803d03ae 0xf62b3828104ea 0x752024c17b0091 0x5cc1d5406583e6) (w 0x1a6c40485050716 0x107c15482a709da 0x9d440782850502 0x9d414082d88127)))) (q (q (q (w 0x1c0a071c1750147 0x51a011c70d0046 0x1c4a049c7170126 0x111406f8365003e) (w 0x1b1438686d30e2a 0x2c43ff897d0de2 0xdc07180930f9e 0x7e14287190506)) (q (w 0x38e009818502b5 0x107c4b3845b0c71 0x8cc3d2401f803e 0x1c32074c05f003e) (w 0x1002060c01f0182 0x28a081c7a10236 0xc1423386d30ec6 0x1b1417b86410e5a))) (q (q (w 0xebc00f80b90116 0x304221800d0a7a 0x28e01b83df01d2 0x28c00f81030e35) (w 0x3c02682528147 0xdc38480090026 0x129400f80ad017a 0x7e05180c101d2)) (q (w 0x28c00f80cb0e2d 0x1f3c38a80370182 0x604234401f8126 0x12a42538550806f) (w 0x190c07086750d42 0xa8c403864f0ca2 0x82c1d7821108ce 0xda049c3030ab6))))) (q (q (q (q (w 0x1764102822d0856 0x1b1405282f70c96 0x1c5404986d30852 0x8dc2c885450f9e) (w 0x161400f83070416 0xde3df83df0956 0xdc049c8010e1d 0xdc0068092806f)) (q (w 0x1bc201bc97d0e1a 0x3bc2b389091286 0x135428140938012 0x55c15582cd0f62) (w 0xbe409486f1049a 0x1e1c11883ab07a6 0x242445f88f50702 0x3bc02480931206))) (q (q (w 0x24e19283670012 0x7c0de819500c9 0x24c2b786f080cb 0x24e1b38009071a) (w 0x1a0c2e881310769 0x165c2c980db0286 0x20a4249877d05b6 0x6bc2d981810532)) (q (w 0x143c3ab820509c2 0x181c304867100de 0x484240871b0c06 0x26ec4df87130b7a) (w 0x3c38c87150e06 0x7c10581050a9e 0x12640da400f82ba 0x1c5a037c59d113a)))) (q (q (q (w 0x1bc06340a3806e 0x3bc3a489150072 0x140a01cc3d30146 0x3c2c785ad101e) (w 0xf0c107836d06ea 0x7c1b080c70a76 0x18c0cc81ba801f 0x4bc096814f00c2)) (q (w 0xf4c21d8143028a 0x1cbc28782fd001e 0x180c3048909117e 0x4842b3816308e2) (w 0x57401283dd018e 0x9742a781270116 0x26fc08289bb003e 0x4a438a80490d4a))) (q (q (w 0x1d12007c38d01de 0x11c41b080290356 0xcac434402582c6 0x12043948675095e) (w 0x8fc389860f0c22 0x65c26384d10fa6 0xe5c1c4803f0616 0xa8c30b847d0636)) (q (w 0x130c00780250e36 0x41438a87031376 0x3bc094838d064a 0x7c12e853b0a9e) (w 0x31a007c0930146 0x241401c80258052 0x3bc051800f0e92 0x31c032883e801f))))))) (q (q (q (q (q (q (w 0x1e1c45f8567027e 0x3c05180ef06ce 0x10541b38009001f 0xa3429388e48073) (w 0xff41b8836108e2 0x139423086530d0a 0x944078817c807f 0x924079404985a2)) (q (w 0xfc2728501090e 0x1c4a01fc8750ca6 0x1c4a01fc03f0796 0x102433880230eae) (w 0x48411186030816 0x82c38d85490132 0xf3c38140618de2 0x19603086b100c7))) (q (q (w 0x194194890f0645 0x203c14280610d62 0x138414586c504f2 0x13a438a84ef03ca) (w 0x1ee2030c2fd107e 0x1c0c268891b067a 0x79403084c302b6 0x18641f84e90e2a)) (q (w 0xca419180ff12cd 0x13bc12480610032 0x212030c83f09d2 0x21642c5846d000e) (w 0x1a341db802906c2 0xb241fc870d0e06 0x264124822304ae 0xbc2003c6b10d8a)))) (q (q (q (w 0x16740b48433022a 0xea42c5846d0d4a 0xcbc48d840906c2 0x56c38184d10046) (w 0x13bc38a80070986 0x98c2a7824909d2 0x82c0ef81e903d6 0x7e436987930d16)) (q (w 0x26409086030e5e 0xa1438d828b0d8a 0xd82003c6b10de2 0xdfc15680658f22) (w 0xd82037c52d086a 0x221a042c47308da 0xc541db868d0602 0x28e26b83608127))) (q (q (w 0x2b636981670d61 0x1ac205cc2910d61 0x170438d40bd82da 0x2f605e86a48183) (w 0x29a065c9b1003d 0x30c0e840a78a9e 0x36e2b282928187 0xca070c2590641)) (q (w 0x97c04d40338ad2 0x3a62ad82408137 0x10a068c54f01a1 0x153408740438ab2) (w 0x40e2a7842681e7 0x13041d783fb0611 0x42e16b800d0a7a 0xca087c4150911))))) (q (q (q (q (w 0x29a019c4e10fc2 0x7340d841158546 0x13840cb85010d36 0x8140cb81ae8233) (w 0xc20d82ec8237 0x4b602f834e823f 0x15409380bf0e19 0x13400740bf81e2)) (q (w 0xedc14e80bf025f 0x3c408a86f0817f 0x68441f41158192 0x1bec27081319252) (w 0x167c2e085ab018e 0x2a409841418a92 0x4c62e086fb0153 0x1a8c0a085850e32))) (q (q (w 0x1bc430a845d0546 0xef4078811507de 0x7fc1cf887904fe 0x15ac20a814b0b3e) (w 0x1bc1f941438626 0x24bc0a1898f0efe 0x1be20a856b0626 0x39c13f837f0121)) (q (w 0x1bea048c98f082a 0x122417d85c1001e 0xe040488523082a 0x246027859f0296) (w 0x80411888ab018d 0xe7c177898f07e2 0x52c2cf812d0912 0x3fc0fa4143882a)))) (q (q (q (w 0x5406341458fa2 0x59408380990d8a 0xec408086a50e1a 0xd3c020805100ba) (w 0x1b4c0fc86130bd6 0x32435882690b3e 0x3ec0fa41018de2 0x3d60a2810101ea)) (q (w 0x24217808307b5 0xe7c028805906c2 0x1661a3834d0746 0xa54041c8a106c1) (w 0xc4c17285bd0e36 0x21b442f831300b2 0x81442240fb876e 0xf4a080c5c30df6))) (q (q (w 0x101438783b707f2 0x720a2c4090e1a 0xafc470401d889e 0x1444508064829f) (w 0xa540a780090f0e 0x102c38184050e1e 0x3541fc84090e1a 0x102c38184050e1e)) (q (w 0x4ea032c4090e1a 0xa540a788a10896 0x354032836081ab 0x1c343878703052a) (w 0xfe420484050816 0x35414a836080cb 0x170c01f86fa81ab 0x170c3d3812a8277)))))) (q (q (q (q (q (w 0x1c6405d805f029f 0x2ec3de80d50492 0x35603286b107f2 0x141a09cc139043d) (w 0x241df813901ae 0x2ac1748375131e 0x1e441d1831506a2 0x221c07340ab80be)) (q (w 0x159c4c7800902c6 0x221c43c812c81cf 0x8601081b48273 0xd440db84fb08c1) (w 0x17c07381390042 0x1ac406a87250156 0xd82010c3f900ca 0xc540b1812d073e))) (q (q (w 0x2ac01080e781de 0x1c9403286b107f2 0x13b442e402181aa 0xc4c07881a903c2) (w 0x58c235858d1212 0x2ac09c83bd1142 0x35439285670042 0x8603286b107f2)) (q (w 0x23d44c78055029d 0x1c6405d8567076e 0x1c34358870f1222 0x2ac11e83608157) (w 0x23e438686b10176 0x1ac438780bb076e 0xfe438184070e1a 0x1dbc0328021091e)))) (q (q (q (w 0x1efc38b402187f2 0x221c0a8836080cb 0x22541b040ab82c6 0x170c38c830f0177) (w 0xecc38740d5876e 0x21c2096c55d0ace 0x14ac2c6879d0226 0x23fc3c341138a52)) (q (w 0x1c0c1df837f0156 0x101c3a580eb03da 0xfe42c087170e4a 0x1e8438b41398786) (w 0x9c38c85c3029f 0x4e438688e70e1e 0x1c6209cc6d307f2 0x79a0a8c2490276))) (q (q (w 0x24c38c41578492 0x3542e188a108d6 0x11e438b409382ae 0x15e438b40938126) (w 0x35430b871882af 0x123c38783f90b86 0xfe4049812d02ae 0x1c5c2ac85cc8127)) (q (w 0x180c39780a7048a 0x38414f82590416 0x29e06480f10de2 0xd4401a837700f5) (w 0xe941ad8207036e 0x17c055812902fe 0x1c5c2038703006b 0x52c16183f90f7e))))) (q (q (q (q (w 0x1b1409c870d014e 0x6e203dc0930042 0x10fc0c6817f040e 0x1c0c02f8035131e) (w 0xfe43d08717080e 0x4e40a582c30042 0xd603d80930e1a 0x1c3c39284910885)) (q (w 0xd6049870d006a 0x1ee07681a31285 0x81408f82d50371 0xecc09f805f007e) (w 0x1c5c00f870f0e4a 0x24e01a86fb006e 0xacc0d4820301cd 0x29e01f82af0552))) (q (q (w 0x1243c883150351 0xa5c235827106c2 0x72c0bd842b0706 0x6e405382d10512) (w 0x7c02f8933036e 0x8141e8803f0ace 0x6dc48481a88093 0x8142b382890856)) (q (w 0x101c38680bf076e 0x24c01080490e06 0x1c5c00f803f07f2 0x29e01a86fb006e) (w 0x1344c788b5117d 0x1c341db80a700aa 0xfc0248703080e 0xdc38b802107f2)))) (q (q (q (w 0x24c2b380350df6 0xf4c23d8348806b 0x22841b0868d05ca 0xe3a024c295076e) (w 0x8644388313090a 0x1e1c22980170052 0xfdc02483150672 0x12614a83b70ace)) (q (w 0xa6415a80d10da5 0x163449685b50de2 0x1241d6836108d6 0x1c5c2b386b10d8a) (w 0x1c0c14a86fb00f2 0x5141bc80aa8127 0x19e42f681070192 0x141c28284e10eae))) (q (q (w 0x10417e833b067a 0x1c4c02e86a502d2 0x152c2058703002e 0xfe401086c50132) (w 0x29e01a86b104d2 0x22fc1f7813300b1 0xa541db85671142 0xcec053801c80b3)) (q (w 0x5c38a815b00b2 0x1441fc803f040a 0x1e438b840b0e06 0x20a02cc0350d62) (w 0x20e14a82e50676 0x1c5c20580590125 0x1ac401083f900f2 0x21a02cc6fb006a))))))))) (q (q (q (q (q (q (q (q (w 0xd435887030816 0x1c5c2e180588127 0x23640aa405980f2 0x1a3401480ab10b2) (w 0x841fc80590e32 0x24c14a83b7006a 0x144041801c80b3 0x841fc80590092)) (q (w 0x10140a7401d8126 0x1ac41fc801d0e1e 0x10243b7401d806a 0xd4358801d0e1a) (w 0x1024032401d87f2 0x1e4201870e8043 0x1c3437d80b1006b 0x740a340498042))) (q (q (w 0x12602487170df6 0x1c64145815510b1 0x185435181410b0a 0x1bc405b82a303f2) (w 0xca40588717020a 0x21dc22e886d0df6 0x3ec38c40598da6 0x21411880590032)) (q (w 0x21dc07a83a3073e 0x1c6c1fc886d0626 0x843868105003a 0x1bec19480b10e2e) (w 0x6406340598092 0x2c438b801d00f3 0x1a3406340838652 0x7427a4093803a)))) (q (q (q (w 0x21a44128106814f 0x131c04c81690192 0x141428386c50336 0x1a940538719002a) (w 0x104028805d0012 0xd1c1a7801b05a6 0xfe41b08887073e 0x81413487130a86)) (q (w 0x1c5400b815b0126 0xca4058871700b2 0x8438680490df6 0x131c0818868802b) (w 0xa42c582d30b3a 0x31c1af854305be 0x56c04186f1002a 0x1c4c38b80590e2a))) (q (q (w 0x741fc80170162 0xedc19480490df6 0x19200ac0210e1a 0x5600a870f080a) (w 0x1c0c20580350e2d 0x56010870d002a 0x3ac010c05f0ec9 0xca403c40358da6)) (q (w 0x1bec00e80370e2e 0x3a024c0150d62 0x3e1db80030f5a 0xd0c02cc23107a9) (w 0xcd447a800f015e 0x1c0c203870d076e 0xfe42b780f10092 0x1ac401b8717003a))))) (q (q (q (q (w 0x218a007c6fb002a 0x741fc898f00b2 0x1c3402a80af076e 0xdc38b8703080e) (w 0x12637d80150d62 0x16600a80550d61 0xf54044827308bd 0x2409288f50a4a)) (q (w 0xedc0248059131e 0x101c38680af0686 0x1ac401b87170e06 0x1261fc86fb002a) (w 0x65c03685a310dd 0x20a410281af0306 0x166389853b0e2a 0x1174036818307c9))) (q (q (w 0x1642b5831906aa 0xbd44358713098a 0xdc38b801f05a6 0xd9c004800b0546) (w 0xedc00786f107ae 0x5ec35289bf0192 0x183c39487930256 0x184c2fb86110cea)) (q (w 0x1b4c00f8127022a 0x101c38680af0686 0x5435880370e2e 0x7438d83f90df6) (w 0x2c01283d48017 0xedc00e83f90092 0x1c0c203870d015e 0x1ac437d80370e2e)))) (q (q (q (w 0xedc097400b802a 0x101c386800b0006 0xdc38b83f90e06 0x2e37d80150d62) (w 0x7438d80910041 0xc37d80370e2e 0x3bc005831507e2 0xe1fc80150d62)) (q (w 0x50c36987910109 0xdc38b801d0e36 0xc541f8804f0df6 0x5435880ef0016) (w 0x21e2001c00307f2 0x2400d80eb057a 0x24bc189856b0da6 0x7438d83f900de))) (q (q (w 0x1ac401b8717003e 0xc00586fb002a 0xd3443587a48037 0x1ac41fc800500ae) (w 0xc00586fb002a 0x17c01c888c800b 0x1c5c00e871b0286 0xefc00586fb006e)) (q (w 0x1ac400180050012 0x263c01083f9002a 0x5435883f9000a 0x220441840038016) (w 0x8140db81970486 0x1600f820b04ba 0x263c04580cb0245 0x65c0c081910eea)))))) (q (q (q (q (q (w 0x7c10281b70372 0x1c4c01180370e2e 0x1c6c2a483f9000a 0x1c5c00786f1003a) (w 0x1bec00a86b1006e 0x6c38a800b0652 0x1ac402f800305fa 0xd2001c00b002a)) (q (w 0x1bc400580030546 0x7438d83f9001e 0x1c62001c0150d62 0x1c5c0018249014e) (w 0x5435886fb006e 0x6d40fe81948007 0x4fc00f811f036e 0xc00e80c0800b))) (q (q (w 0x2d437d400380ca 0x160420e870d006e 0x7c37d400b8956 0x19aa007c26104ba) (w 0x1c5c00ac3dd0492 0xf740a8401b8016 0x2c38b801b0e36 0xf8c08988b8803b)) (q (w 0x862b480c9022e 0x8e0dc80550011 0x8417f81890f39 0x772010c07b0606) (w 0x1dac02f8025823e 0x2bc3d380210e06 0x1bc403d8101040a 0x1c34321868906b2)))) (q (q (q (w 0x21bc00986770ce2 0x1c64001871302b6 0x2c38b83dd0492 0x7c161801b0e36) (w 0x81401040358e2a 0xd643db86f10f4e 0x19dc33886430d12 0x4fc38184c3104e)) (q (w 0xf74124854d0006 0x6c38d800b0e2e 0xd438a801f0586 0x192c2ba80ce8043) (w 0x17c20d8024806b 0x1e72012c07b015e 0x1543dc4037843a 0x1ec4a180e50012))) (q (q (w 0x1201cc01b0e36 0x25d41f1400580be 0x1534122829903c6 0x82c007801b0e36) (w 0x1a2439686910c2a 0xc005871706b2 0x7438a8303003e 0x12406f84ca8093)) (q (w 0xe437880050e06 0x1c5c1ee80130e1a 0x7400d871b0016 0x130c0314005832e) (w 0x2c38b8197000a 0xd2002c01d0e2a 0x1b140c08841014a 0x1c340bc81b9075e))))) (q (q (q (q (w 0xc0ad813f040a 0x2c38b82490e32 0x7c00d871b07ba 0x260a01ac05f003a) (w 0x3c10583590302 0x9410286f10372 0x17c01a80130e1a 0x1c6429a80030e06)) (q (w 0x2c38b83dd0492 0x7400f801b0e36 0x19c44338226804b 0x15dc34886890bb2) (w 0x840e58032806b 0x97437882af033a 0x6dc0dc8181006a 0x1429a854d0006))) (q (q (w 0x130c009870d0606 0x1c6c00e8715004a 0x92438c801f0036 0x161ee800b0e2e) (w 0x122010c0e5006d 0x2401086f101be 0x1b4c002804d00aa 0x130c00d871b11da)) (q (w 0x1c5c00e8715004a 0x1c6421e82050016 0xf7400587170492 0x9ac2dd8716800b) (w 0x2e23180050d62 0x56c26180170e05 0x11ac05d401b8e2a 0x36c00ec0290622)))) (q (q (q (w 0x159c00d813b0e32 0xd8426b806a804b 0x159447284e508d6 0x924019c0db0b12) (w 0xfba01ac13b0e32 0xc7c01bc337067e 0x12341de884f0726 0x13b43eb824f06c2)) (q (w 0xe62b384d100d6 0x6b41a883eb0695 0xb9c19784650726 0xe63b080390746) (w 0x135425180370a0d 0xef423583830316 0x1bec102832f06c2 0xe438c85c30166))) (q (q (w 0x130c381815b0ace 0x1e6201bc0350e2a 0x6040c7820b0b32 0xc16983410372) (w 0x126a01cc005075e 0xaa429085b709f2 0x1bc401c88c910e6 0xcbc1b0858d125a)) (q (w 0x115a024c2051266 0x2409e843904ee 0x21cc0dc852300a2 0x135424c81c105de) (w 0x141428384ed129a 0x1094124870d0092 0x16342b8870f000a 0x814499832f06c2))))))) (q (q (q (q (q (q (w 0x10d42d78482809b 0x125c026858d0382 0x56c00d836109aa 0x31c09d893309da) (w 0x15d41ee80270e32 0xdc063402786ea 0x31a027c01709a2 0x56c01a84e9107e)) (q (w 0x1bec013870f009e 0xda013c5070a0a 0x1c6c1248025804a 0xde2e185c10e32) (w 0xdc37d8205004e 0x56c274883c804f 0x141406384d109b2 0xdc37d82050a0e))) (q (q (w 0x25340028424809f 0xd4012801b0e1e 0x8140138505009e 0x9e01b86fb0ae2) (w 0xf34045818f0845 0x1b4c069816507c2 0x1422e83570d62 0x6c387870d009a)) (q (w 0x15d401a802502b6 0xe8c01b86fb0ae6 0x13601383a90d4a 0xe14030810f000d) (w 0x8140ad84d10a02 0x2a419480190492 0x1bec02680c70492 0x4c438d404d806e)))) (q (q (q (w 0xfc2027c0c70492 0xe142178007131e 0xbbc26888ab0a02 0x642c5804f02b6) (w 0xd8419480c70492 0xcfc19b839f0746 0x1bec1028027009a 0x5941e64007806e)) (q (w 0xd5c37886d301c6 0x12401c86b108ba 0x6c387870d000a 0x1c01a802502b6) (w 0xea4352804d040a 0x15cc2ba80270746 0x31a003c0370df6 0x1c54389803501f2))) (q (q (w 0x1c0c26184c5040a 0x1e01b86fb000e 0x258411180c900b5 0x9a414586c50132) (w 0xc4ac86910bda 0x961b982488037 0x1b12013c3870475 0x1a442ec828b00ee)) (q (w 0x9438d828506ba 0x9608280070006 0x17b408880810d49 0x64362835d0d22) (w 0xc42a828b0e36 0x6613481050492 0xaac2a4819d0035 0x15bc144883f0e36))))) (q (q (q (q (w 0x1bc400c86d30492 0x661428025000e 0x9c185838906a9 0x10441ea859b0052) (w 0xc84045870d076e 0xd6434885d90242 0x7c1248003001e 0x20fc0fd828b0d8a)) (q (w 0xaac0ce899e8037 0x92441f801b0de2 0x1b4c08a83f08037 0x9c18582130712) (w 0x10441ea859b0052 0x484190808b0e1a 0xd6434886150bb2 0x148c2b786f1001e))) (q (q (w 0x7ec1b9871b0036 0x7c145883f0d8a 0xc12480190d62 0x15408d4019800e) (w 0x82c064898f048e 0x23e41b0401b803e 0xedc208816311ea 0x32c3da40258ace)) (q (w 0x6c012870d014a 0x484113808b0302 0xd6434886150bb2 0x14d4001800f0416) (w 0x7c01f87150a96 0x72c03d8022801f 0x86c196880f0382 0x84078879d0a56)))) (q (q (q (w 0x3e2b3800f0de2 0xabc11482090f15 0xcb40ce80468037 0x6c04c86c5103e) (w 0x1a9200fc2af0ace 0x5740b2804100fe 0x1c34050802d0762 0x11c41f683610186)) (q (w 0x7ec19688df0b1a 0x1b4c4b086c5103e 0x3dc07f80fd0012 0x17b42ec801f0192) (w 0xc13489590d22 0xfc38a854b0a6a 0xabc00786b10ace 0xd8200fc567041a))) (q (q (w 0x237c2c684711012 0x7ec159832d09da 0xf403b86c5103e 0x98c2bb86910bb2) (w 0x3c358801f0de2 0x152c38c85350006 0x3e2b3803f0e2a 0x1dc140811d083d)) (q (w 0x5c10282390d8a 0x1a42ec83030e06 0xc13185770d22 0xfc38a854b0a6a) (w 0x1435880130e1a 0x6040dc40138e32 0x3cc39e8041044e 0xdec17f845d0192)))))) (q (q (q (q (q (w 0x1a442ec8269040a 0x152c4ac86890e5a 0x1ac4001803f0e2a 0x32400d401f800a) (w 0xa1c362809903b6 0x256434885d9003e 0x4040ae820d04d2 0x1c542a585350006)) (q (w 0x15a400286b1007e 0x3c38780130de2 0x6406380070e32 0x8941b7837c801f) (w 0x4e2c484d70b3a 0xc4200cc1b30d89 0x6e2b3846b089a 0xe8c26780dd0e05))) (q (q (w 0x4841be80950cf6 0x225426b870d0fae 0xaec00d836106c6 0x64378820b0056) (w 0x159c12785890d8a 0x1ca434885d90c2a 0x15dc34486710d16 0x99c001853b0a96)) (q (w 0xcc38a84810df6 0x7200cc7190492 0x167200dc567049e 0x7dc21d83990146) (w 0x643ec80a50412 0x93c2c48713090a 0x176400d870d0ace 0x152c2bb868b0d22)))) (q (q (q (w 0x1c6412480330e2a 0x1bec13380030a76 0x1ac1a986c48033 0x1dec00c84d100e2) (w 0x15dc348868b0bb2 0x1bec001853b04ce 0xcc38a854b0ace 0x1c64124801b0e1a)) (q (w 0x10b413782c08033 0x4c1b0846b109e 0x93c2b3801906d6 0x170438c871b0492) (w 0x1c00786fb0b86 0x7040c381b8800f 0x3e0d8819f0062 0xd82002c0050e1d))) (q (q (w 0x14358401380ea 0x52409a8008800b 0x1144033804b00a6 0x1f200cc20700fe) (w 0x4e0b8807f0026 0x1fc00983a106c1 0x1c5a009c171040e 0xec114401b919a)) (q (w 0x17a42f387930e5a 0x232c38d401d821a 0x1c6414c82a108ba 0x36404f82f303b2) (w 0x1f3c38a85570006 0x92438c401f8016 0x8e12486fc8043 0x1c82012c01b0e1d))))) (q (q (q (q (w 0x1c5c3e7801b078e 0x74245810c804f 0x7606c83030806 0x1bec369817705c5) (w 0x7402286a50e32 0x9c1818403011a 0x92437b401d804a 0x7600e801b0053)) (q (w 0x1b5a015c01b0045 0x1b1401584290516 0xc0c201808d0132 0x7404c8097004a) (w 0x760138717081e 0x103c00e825b0051 0x1c5a00ec7170036 0x7600e80278956))) (q (q (w 0x6c00e80b10045 0x173438b401d8e2e 0x27c14c814c8047 0x1b12014c53f02b2) (w 0xa404c86d30852 0x100c0118303011a 0x103c3788205004a 0x1bc2011c3950e2e)) (q (w 0x1c5c207802304b6 0xa605883948047 0x9c00e87170046 0x13bc1d080cc803b) (w 0x4c1b080730096 0x81c12581370fae 0x1b4c352845d0e32 0x8bc1f185bf0d8a)))) (q (q (q (w 0xca4181828f0fd6 0x17ac06c82650036 0x190c00187cf0e2a 0x7401281c70c26) (w 0x99411440238e2e 0x2643c786c4804f 0x150c24a80270116 0x5c3e287130a46)) (q (w 0x1c3401187030832 0x1c5c0e3860f0f26 0x5e012820b003a 0x4a010c01b0041) (w 0x2f42f581c9088e 0x27c30480b9015a 0x3641328105121a 0x1f340cc81f08047))) (q (q (w 0x19d4163822f0022 0x184430c85e70c06 0x36414d897f07ce 0x99410580430606) (w 0x11400986a48023 0x212422e83e90082 0xb1a009c1c90dba 0x1e4c30c8227038a)) (q (w 0x226c14f860f0e5e 0x440e180130da6 0x10c00085cf0c02 0x27406c820b04ca) (w 0xc0c04c86c5011e 0xd8427582168003 0x2f40e482070032 0x1b14000815d015a)))))))) (q (q (q (q (q (w 0x8c04580990e2a 0x15fc082871b0aba 0x14fc38b87cf004a 0x1f143814001803a) (w 0x1c5c000871b0aba 0x1bc400b80210e1a 0x638b840f0006 0x1bc40ac82c5003d)) (q (w 0x9400e80a10a8a 0x1c5c20780010e2e 0x6003801b000a 0x1c641248007010d) (w 0x4e10c802e8023 0x1c5a00bc0010505 0x40094019800e 0x107c0f9800e8027))) (q (q (w 0x12ac00c400f84ea 0x1bea008c0110b7e 0x4c0628009001e 0x260088001031e) (w 0x24c2007c00104f5 0x1c3a008c57b0ac2 0x410a4013801a 0x7e0008412803b)) (q (w 0x63a010c00102a5 0x200400c40018002 0x6a011c6b1000a 0x174381401b800e) (w 0x1cc407480bd0606 0x6e40d88041032e 0x3c38d80d70542 0x1c3408280010f46)))) (q (q (q (w 0x1f3c38a80030012 0x26c362800b01b2 0x6004870d0a7a 0x1bec05883290021) (w 0x6c009870f0002 0x2438680070e2e 0x63788023020a 0x6000840f0031)) (q (w 0xf12004c01b0e1d 0x120426087710232 0x22005c0010606 0x461ca800f88c6) (w 0x19c440681190f99 0x4e00084c10606 0x7c28381a507b1 0xcc4045839b05a6))) (q (q (w 0x179c31581090666 0x1a940b480450026 0x119c36286d30042 0x148c292800b002e) (w 0x1406c857b040a 0x3c2c8800307ba 0x1c5426080090606 0x6405887130f9e)) (q (w 0x1b4a001c0010022 0x1406480d30326 0xc1a005c01d07ba 0x22001c0190006) (w 0x42c014400f802a 0x3c38b87cf0e2a 0x1c4c1ee800501b2 0x24001870d001a))))) (q (w 0x2c08540058002 0x1f3c38a80110162 0x1437880070e2e 0xc38687130012) (w 0x643d1871b0002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h20 h48 h64 h81 h92 h94 h112 h116 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u84 := (R (R (R Z4025 u20 20) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have good : Claims4 f s2714885 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1222,Z2231,Z3546⟩,⟨Z429,(R u94 Z1537 94),(R u57 Z2490 57),Z3830⟩,⟨Z559,Z1771,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4104⟩,⟨Z883,(R u37 Z1961 37),(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128),Z883⟩⟩,⟨⟨(R u65 Z71 65),Z1288,(R Z2270 u112 112),Z3635⟩,⟨Z475,Z1560,(R Z2592 u122 122),Z3885⟩,⟨(R Z612 u92 92),(R Z1813 u97 97),(R u121 Z2936 121),Z4152⟩,⟨(R u84 Z969 84),(R u120 Z2047 120),(R u64 Z3214 64),(R u84 Z969 84)⟩⟩,⟨⟨Z141,Z1362,Z2346,Z3707⟩,⟨Z501,Z1600,Z2650,Z3950⟩,⟨(R Z668 u69 69),Z1857,(R u57 Z2954 57),(R Z668 u69 69)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2109 121),(R u64 Z3271 64),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z258,Z1401,Z2395,Z3756⟩,⟨Z532,Z1732,Z2806,(R (R Z4041 u48 48) u112 112)⟩,⟨Z779,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3028 121),Z779⟩,⟨(R u85 Z1166 85),Z2191,Z3408,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1235,Z2239,Z3569⟩,⟨Z455,(R u94 Z1541 94),Z2545,Z3858⟩,⟨Z587,Z1785,(R u57 Z2914 57),Z4111⟩,⟨(R u84 Z921 84),(R u101 Z1986 101),(R u121 Z3132 121),(R u84 Z921 84)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1311 u30 30),(R u37 Z2278 37),Z3651⟩,⟨Z480,Z1583,Z2607,Z3919⟩,⟨(R Z616 u92 92),Z1818,(R u121 Z2940 121),(R Z616 u92 92)⟩,⟨(R Z988 u81 81),(R u120 Z2056 120),Z3227,(R Z988 u81 81)⟩⟩,⟨⟨Z172,Z1366,Z2361,Z3713⟩,⟨Z512,(R u94 Z1634 94),Z2770,Z3960⟩,⟨Z719,Z1866,(R u57 Z3000 57),Z719⟩,⟨(R u94 (R u85 Z1104 85) 94),Z2139,Z3319,(R u94 (R u85 Z1104 85) 94)⟩⟩,⟨⟨(R Z297 u69 69),Z1410,(R Z2406 u48 48),Z3776⟩,⟨Z544,Z1751,(R u120 Z2839 120),Z4049⟩,⟨Z788,(R u37 Z1911 37),(R u121 Z3038 121),Z788⟩,⟨(R u85 Z1170 85),Z2195,Z3433,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1248 57),Z2253,Z3577⟩,⟨Z463,(R u94 Z1546 94),Z2562,Z3864⟩,⟨Z591,Z1798,(R u57 Z2921 57),Z4126⟩,⟨(R u84 Z925 84),(R u101 Z1996 101),Z3158,(R u84 Z925 84)⟩⟩,⟨⟨(R u65 Z117 65),(R u94 Z1319 94),(R u101 Z2310 101),Z3658⟩,⟨Z491,Z1587,Z2619,(R (R Z3931 u48 48) u112 112)⟩,⟨Z622,Z1842,(R u121 Z2944 121),Z622⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R u57 Z2070 57),(R Z3258 u128 128),(R (R (R u84 Z1037 84) u92 92) u116 116)⟩⟩,⟨⟨(R u84 Z177 84),(R Z1390 u92 92),Z2373,Z3721⟩,⟨Z518,(R (R Z1657 u92 92) u128 128),(R u120 Z2790 120),Z3971⟩,⟨Z737,(R Z1870 u116 116),(R u57 Z3010 57),Z737⟩,⟨(R u94 (R u85 Z1111 85) 94),Z2143,Z3327,(R u94 (R u85 Z1111 85) 94)⟩⟩,⟨⟨Z331,(R u94 (R u85 Z1478 85) 94),Z2425,Z3784⟩,⟨Z548,Z1755,Z2849,(R (R Z4056 u48 48) u112 112)⟩,⟨Z805,(R u101 Z1934 101),Z3052,Z805⟩,⟨(R (R Z1205 u20 20) u56 56),Z2218,Z3454,(R (R Z1205 u20 20) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1271 121),Z2263,Z3614⟩,⟨Z471,Z1553,Z2586,Z3875⟩,⟨Z602,Z1808,(R u57 Z2927 57),(R (R Z4139 u48 48) u112 112)⟩,⟨Z954,Z2009,(R Z3183 u30 30),Z954⟩⟩,⟨⟨(R u65 Z128 65),Z1343,Z2325,Z3666⟩,⟨Z497,Z1595,(R Z2644 u116 116),Z3939⟩,⟨Z650,Z1846,(R u57 Z2949 57),Z650⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R u121 Z2096 121),(R Z3262 u128 128),(R (R (R u84 Z1041 84) u92 92) u116 116)⟩⟩,⟨⟨(R u84 Z183 84),Z1395,(R Z2379 u112 112),Z3745⟩,⟨Z522,Z1727,(R u120 Z2794 120),Z3980⟩,⟨Z773,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3014 57),Z773⟩,⟨(R u21 Z1144 21),(R Z2168 u122 122),Z3339,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z352 u69 69),(R u94 Z1530 94),(R Z2430 u112 112),Z3792⟩,⟨Z555,(R Z1761 u97 97),(R u120 Z2888 120),Z4064⟩,⟨Z815,(R u101 Z1939 101),(R (R (R Z3099 u116 116) u122 122) u128 128),Z815⟩,⟨Z1216,Z2223,Z3467,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z1223 120),Z2232,Z3563⟩,⟨(R u65 Z434 65),(R u94 Z1538 94),(R u121 Z2516 121),Z3833⟩,⟨Z564,Z1773,(R (R u120 Z2909 120) u128 128),(R (R Z4105 u48 48) u112 112)⟩,⟨Z901,(R u37 Z1969 37),Z3105,Z901⟩⟩,⟨⟨Z87,Z1296,(R Z2271 u112 112),Z3637⟩,⟨Z477,Z1572,(R (R Z2593 u116 116) u122 122),Z3886⟩,⟨Z613,(R Z1814 u97 97),(R u121 Z2937 121),Z4153⟩,⟨(R u84 Z970 84),(R u120 Z2049 120),(R u64 Z3219 64),(R u84 Z970 84)⟩⟩,⟨⟨Z150,Z1363,Z2347,Z3708⟩,⟨Z503,Z1606,Z2655,Z3951⟩,⟨(R Z694 u30 30),Z1859,(R u57 Z2955 57),(R Z694 u30 30)⟩,⟨Z1076,Z2117,(R u64 Z3277 64),Z1076⟩⟩,⟨⟨Z261,Z1404,Z2399,Z3757⟩,⟨Z539,(R Z1735 u33 33),Z2823,Z4042⟩,⟨Z780,Z1905,(R u121 Z3029 121),Z780⟩,⟨(R u85 Z1167 85),Z2192,Z3410,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1239 57),Z2243,Z3570⟩,⟨Z459,(R u94 Z1542 94),Z2548,Z3859⟩,⟨Z588,(R Z1788 u33 33),(R u57 Z2916 57),Z4114⟩,⟨(R u84 Z922 84),(R u101 Z1987 101),(R u121 Z3137 121),(R u84 Z922 84)⟩⟩,⟨⟨(R u1 Z102 1),Z1312,(R u37 Z2287 37),Z3652⟩,⟨Z486,Z1584,Z2615,Z3923⟩,⟨(R Z617 u92 92),Z1820,(R u121 Z2941 121),(R Z617 u92 92)⟩,⟨(R u84 Z1016 84),(R Z2059 u112 112),Z3237,(R u84 Z1016 84)⟩⟩,⟨⟨(R u84 Z173 84),Z1367,Z2362,Z3715⟩,⟨Z513,(R u94 Z1635 94),Z2771,Z3964⟩,⟨Z724,(R Z1867 u116 116),(R u57 Z3001 57),Z724⟩,⟨(R u94 (R u85 Z1107 85) 94),Z2140,Z3321,(R u94 (R u85 Z1107 85) 94)⟩⟩,⟨⟨Z300,Z1413,Z2420,Z3780⟩,⟨Z545,Z1752,(R u120 Z2840 120),Z4050⟩,⟨Z789,(R u37 Z1913 37),(R u121 Z3039 121),Z789⟩,⟨(R u85 Z1171 85),Z2201,Z3437,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1251 57),Z2257,Z3578⟩,⟨Z466,(R u94 Z1547 94),Z2563,Z3866⟩,⟨Z592,Z1799,(R u57 Z2922 57),(R (R Z4133 u48 48) u112 112)⟩,⟨Z929,(R u101 Z1997 101),(R u64 Z3160 64),Z929⟩⟩,⟨⟨(R u65 Z118 65),(R u94 Z1331 94),(R u101 Z2311 101),Z3661⟩,⟨Z492,Z1588,(R Z2641 u116 116),Z3932⟩,⟨(R Z642 u5 5),Z1843,(R (R u121 Z2945 121) u122 122),(R Z642 u5 5)⟩,⟨(R (R u84 Z1038 84) u116 116),(R u57 Z2076 57),(R Z3259 u128 128),(R (R u84 Z1038 84) u116 116)⟩⟩,⟨⟨(R u84 Z179 84),(R Z1391 u92 92),Z2374,Z3722⟩,⟨Z519,Z1712,(R u120 Z2791 120),(R (R Z3972 u48 48) u112 112)⟩,⟨Z747,(R u37 Z1873 37),(R u57 Z3011 57),Z747⟩,⟨Z1129,(R Z2164 u122 122),Z3328,Z1129⟩⟩,⟨⟨Z334,(R u94 (R u85 Z1481 85) 94),Z2426,Z3786⟩,⟨Z550,Z1756,Z2850,Z4057⟩,⟨Z806,(R u101 Z1936 101),(R u64 Z3057 64),Z806⟩,⟨(R u84 Z1213 84),Z2219,Z3456,(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1274 121),Z2264,Z3619⟩,⟨Z472,Z1554,(R (R Z2588 u116 116) u122 122),Z3876⟩,⟨Z604,Z1809,(R u57 Z2928 57),(R (R Z4140 u48 48) u112 112)⟩,⟨Z956,Z2011,(R u94 Z3204 94),Z956⟩⟩,⟨⟨(R u65 Z129 65),Z1346,Z2329,Z3668⟩,⟨Z498,Z1597,(R Z2645 u116 116),Z3944⟩,⟨Z651,Z1848,(R u57 Z2950 57),Z651⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2100 121),Z3263,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u84 Z184 84),Z1397,(R Z2381 u112 112),Z3746⟩,⟨Z524,Z1728,(R u120 Z2795 120),Z4034⟩,⟨Z776,(R u101 Z1889 101),(R u57 Z3015 57),Z776⟩,⟨(R u85 Z1156 85),(R Z2169 u122 122),Z3341,(R u85 Z1156 85)⟩⟩,⟨⟨Z402,(R u94 Z1532 94),(R Z2431 u112 112),Z3813⟩,⟨Z556,(R Z1763 u97 97),(R u120 Z2895 120),(R (R Z4070 u48 48) u112 112)⟩,⟨Z820,Z1958,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128),Z820⟩,⟨(R u120 Z1217 120),Z2225,Z3488,(R u120 Z1217 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 (R u84 Z1226 84) 120),Z2233,Z3564⟩,⟨(R u65 Z437 65),(R u94 Z1539 94),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3835⟩,⟨Z565,Z1774,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4106⟩,⟨(R (R Z906 u17 17) u20 20),(R u37 Z1972 37),(R u57 Z3106 57),(R (R Z906 u17 17) u20 20)⟩⟩,⟨⟨Z88,(R Z1309 u30 30),(R Z2272 u112 112),Z3644⟩,⟨Z478,Z1580,Z2594,(R (R Z3909 u48 48) u112 112)⟩,⟨(R Z614 u92 92),(R Z1815 u97 97),(R u121 Z2938 121),(R Z614 u92 92)⟩,⟨(R u84 Z971 84),Z2050,(R u64 Z3220 64),(R u84 Z971 84)⟩⟩,⟨⟨Z159,Z1364,Z2348,Z3710⟩,⟨Z505,(R u64 Z1616 64),Z2661,(R (R Z3952 u48 48) u112 112)⟩,⟨(R Z697 u30 30),Z1862,(R u57 Z2956 57),(R Z697 u30 30)⟩,⟨(R u21 Z1077 21),Z2135,Z3317,(R u21 Z1077 21)⟩⟩,⟨⟨Z262,Z1406,Z2400,Z3763⟩,⟨Z541,Z1749,(R u120 Z2837 120),Z4043⟩,⟨Z782,(R u37 Z1907 37),(R u121 Z3036 121),Z782⟩,⟨(R u85 Z1168 85),Z2193,Z3412,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1242 57),Z2251,Z3572⟩,⟨Z460,(R u94 Z1544 94),Z2551,Z3861⟩,⟨Z589,Z1796,(R u57 Z2917 57),(R (R Z4115 u48 48) u112 112)⟩,⟨(R u84 Z923 84),(R u101 Z1988 101),(R u121 Z3143 121),(R u84 Z923 84)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1313 u30 30),(R u37 Z2290 37),Z3653⟩,⟨Z488,Z1585,Z2616,Z3924⟩,⟨Z619,Z1822,(R u121 Z2942 121),Z619⟩,⟨(R u84 Z1027 84),Z2064,Z3251,(R u84 Z1027 84)⟩⟩,⟨⟨(R u84 Z175 84),(R Z1388 u92 92),Z2365,Z3716⟩,⟨Z515,Z1640,(R (R Z2776 u53 53) u56 56),Z3965⟩,⟨Z734,(R Z1868 u116 116),(R u57 Z3002 57),Z734⟩,⟨(R u85 Z1109 85),Z2141,Z3322,(R u85 Z1109 85)⟩⟩,⟨⟨Z305,(R u21 Z1461 21),Z2421,Z3782⟩,⟨Z546,Z1753,(R u120 Z2841 120),Z4054⟩,⟨Z794,(R u101 Z1932 101),(R u121 Z3040 121),Z794⟩,⟨Z1180,Z2203,Z3439,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1265 121),Z2258,Z3579⟩,⟨Z469,(R u94 Z1550 94),Z2565,Z3868⟩,⟨Z596,Z1800,(R u57 Z2923 57),(R (R Z4134 u48 48) u112 112)⟩,⟨(R Z934 u81 81),(R u101 Z1998 101),Z3166,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1338 u92 92) u122 122),(R u101 Z2313 101),Z3663⟩,⟨Z495,Z1589,(R Z2642 u116 116),Z3933⟩,⟨Z645,Z1844,(R u57 Z2947 57),Z645⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R Z2086 u33 33),(R Z3260 u128 128),(R (R (R u84 Z1039 84) u92 92) u116 116)⟩⟩,⟨⟨(R u84 Z181 84),(R Z1392 u92 92),(R Z2377 u112 112),Z3724⟩,⟨Z520,Z1723,(R u120 Z2792 120),Z3974⟩,⟨Z749,(R u37 Z1875 37),(R u57 Z3012 57),Z749⟩,⟨(R u21 Z1130 21),(R Z2166 u122 122),Z3331,(R u21 Z1130 21)⟩⟩,⟨⟨Z335,(R u94 Z1527 94),Z2427,Z3789⟩,⟨Z551,Z1758,Z2852,Z4058⟩,⟨Z809,(R u101 Z1937 101),(R u64 Z3070 64),Z809⟩,⟨(R u84 Z1214 84),Z2220,Z3458,(R u84 Z1214 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z1277 121),Z2265,Z3620⟩,⟨Z473,Z1558,(R (R Z2589 u116 116) u122 122),Z3878⟩,⟨Z606,Z1811,(R u57 Z2929 57),Z4141⟩,⟨(R u84 Z967 84),Z2024,(R (R Z3205 u122 122) u128 128),(R u84 Z967 84)⟩⟩,⟨⟨(R u65 Z130 65),Z1352,Z2335,Z3670⟩,⟨Z499,Z1598,Z2646,Z3945⟩,⟨Z663,Z1851,(R u57 Z2952 57),Z663⟩,⟨(R u85 Z1060 85),(R u121 Z2102 121),(R u64 Z3265 64),(R u85 Z1060 85)⟩⟩,⟨⟨(R u84 Z186 84),Z1398,Z2382,Z3749⟩,⟨Z528,Z1729,Z2796,Z4035⟩,⟨Z777,(R u101 Z1891 101),(R u121 Z3026 121),Z777⟩,⟨(R u85 Z1157 85),Z2170,Z3353,(R u85 Z1157 85)⟩⟩,⟨⟨Z404,(R u94 Z1533 94),(R Z2432 u112 112),Z3816⟩,⟨Z557,Z1765,(R u120 Z2901 120),Z4077⟩,⟨(R Z825 u112 112),(R u37 Z1959 37),(R (R (R Z3101 u92 92) u122 122) u128 128),(R Z825 u112 112)⟩,⟨(R u84 Z1219 84),Z2226,Z3521,(R u84 Z1219 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 (R u84 Z1227 84) 120),Z2237,Z3568⟩,⟨(R u65 Z440 65),(R u94 Z1540 94),Z2541,Z3854⟩,⟨Z586,Z1782,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4107⟩,⟨(R u84 Z920 84),(R u101 Z1985 101),(R u57 Z3117 57),(R u84 Z920 84)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1310 u30 30),(R Z2274 u112 112),Z3645⟩,⟨Z479,Z1582,Z2598,Z3918⟩,⟨(R Z615 u92 92),(R Z1817 u97 97),(R u121 Z2939 121),(R Z615 u92 92)⟩,⟨Z981,(R u120 Z2053 120),(R u64 Z3221 64),Z981⟩⟩,⟨⟨(R Z164 u20 20),Z1365,(R Z2353 u48 48),Z3712⟩,⟨Z506,(R Z1627 u30 30),Z2753,Z3953⟩,⟨(R u94 Z716 94),(R Z1865 u116 116),Z2999,(R u94 Z716 94)⟩,⟨(R u21 Z1080 21),Z2138,Z3318,(R u21 Z1080 21)⟩⟩,⟨⟨Z288,Z1407,Z2401,Z3775⟩,⟨Z542,Z1750,(R u120 Z2838 120),Z4048⟩,⟨Z783,(R u37 Z1910 37),(R u121 Z3037 121),Z783⟩,⟨(R u85 Z1169 85),Z2194,Z3432,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1245 57),Z2252,Z3574⟩,⟨Z462,(R u94 Z1545 94),Z2557,Z3863⟩,⟨Z590,Z1797,(R u57 Z2918 57),(R (R Z4124 u48 48) u112 112)⟩,⟨(R u84 Z924 84),(R u101 Z1995 101),(R u121 Z3144 121),(R u84 Z924 84)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1314 u30 30),(R u101 Z2304 101),Z3656⟩,⟨Z489,Z1586,Z2618,Z3925⟩,⟨Z621,Z1839,(R u121 Z2943 121),Z621⟩,⟨(R (R u84 Z1036 84) u92 92),(R u57 Z2067 57),Z3254,(R (R u84 Z1036 84) u92 92)⟩⟩,⟨⟨Z176,(R Z1389 u92 92),Z2372,Z3718⟩,⟨Z516,(R u94 Z1646 94),(R (R Z2777 u53 53) u56 56),Z3966⟩,⟨Z736,(R Z1869 u116 116),(R u57 Z3003 57),Z736⟩,⟨(R u94 (R u85 Z1110 85) 94),Z2142,Z3325,(R u94 (R u85 Z1110 85) 94)⟩⟩,⟨⟨Z308,(R u94 (R u85 Z1475 85) 94),Z2424,Z3783⟩,⟨Z547,Z1754,(R u120 Z2842 120),Z4055⟩,⟨Z804,(R u101 Z1933 101),(R u121 Z3041 121),Z804⟩,⟨Z1182,Z2217,Z3449,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1268 121),Z2259,Z3613⟩,⟨Z470,(R u94 Z1551 94),Z2573,Z3874⟩,⟨Z598,Z1801,(R u57 Z2926 57),(R (R Z4138 u48 48) u112 112)⟩,⟨Z936,(R u101 Z1999 101),(R u64 Z3172 64),Z936⟩⟩,⟨⟨(R u65 Z127 65),Z1341,(R u101 Z2317 101),Z3665⟩,⟨Z496,Z1592,(R Z2643 u116 116),Z3938⟩,⟨Z648,Z1845,(R u57 Z2948 57),Z648⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R u121 Z2093 121),(R Z3261 u128 128),(R (R (R u84 Z1040 84) u92 92) u116 116)⟩⟩,⟨⟨Z182,Z1393,(R Z2378 u112 112),Z3742⟩,⟨Z521,Z1726,(R u120 Z2793 120),Z3979⟩,⟨Z772,(R u37 Z1879 37),(R u57 Z3013 57),Z772⟩,⟨(R u21 Z1133 21),(R Z2167 u122 122),Z3337,(R u21 Z1133 21)⟩⟩,⟨⟨Z346,(R u94 Z1529 94),Z2428,Z3791⟩,⟨Z554,(R Z1760 u97 97),(R Z2858 u117 117),Z4063⟩,⟨Z811,(R u101 Z1938 101),Z3076,Z811⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2221,Z3465,(R u120 (R u84 Z1215 84) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u121 Z1280 121),Z2269,Z3632⟩,⟨Z474,Z1559,(R (R Z2591 u116 116) u122 122),Z3881⟩,⟨Z609,(R Z1812 u97 97),(R u121 Z2935 121),Z4147⟩,⟨(R u84 Z968 84),(R u120 Z2043 120),Z3211,(R u84 Z968 84)⟩⟩,⟨⟨Z139,Z1358,Z2336,Z3706⟩,⟨Z500,Z1599,Z2649,Z3946⟩,⟨(R Z665 u69 69),Z1855,(R u57 Z2953 57),(R Z665 u69 69)⟩,⟨(R u85 Z1066 85),(R u121 Z2106 121),(R u64 Z3268 64),(R u85 Z1066 85)⟩⟩,⟨⟨(R u84 Z187 84),Z1400,Z2394,Z3752⟩,⟨Z531,Z1730,(R Z2804 u117 117),Z4038⟩,⟨Z778,(R u101 Z1895 101),(R u121 Z3027 121),Z778⟩,⟨(R u85 Z1159 85),Z2188,Z3359,(R u85 Z1159 85)⟩⟩,⟨⟨Z405,(R u94 Z1536 94),(R Z2433 u112 112),Z3823⟩,⟨Z558,Z1770,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4078⟩,⟨(R Z827 u112 112),(R u37 Z1960 37),(R (R (R Z3102 u92 92) u116 116) u122 122),(R Z827 u112 112)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z2227,Z3524,(R u120 (R u84 Z1221 84) 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
