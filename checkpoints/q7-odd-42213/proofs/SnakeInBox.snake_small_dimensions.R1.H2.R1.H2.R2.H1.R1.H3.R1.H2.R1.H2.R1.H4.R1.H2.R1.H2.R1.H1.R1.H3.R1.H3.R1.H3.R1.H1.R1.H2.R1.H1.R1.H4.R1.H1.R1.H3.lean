import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2720664 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3342661) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88521357631633) (lf 11806208975238779568176) (lf 15906676901)) (node (node (lf 10268844169) (lf 3219847) (lf 10268844169) (lf 10268844169)) (lf 1053944579064430754) (lf 5436448837) (lf 8855513644349823500462)) (node (node (lf 10537345173) (lf 2031779) (lf 10537345173) (lf 10537345173)) (lf 12550856883) (lf 14161584277) (lf 17114833147)) (node (lf 102815008776339) (lf 33538661785629) (lf 9298167940976811278492) (lf 3449251))) (node (node (node (lf 4630814725) (lf 3473751) (lf 4630814725) (lf 4630814725)) (lf 123705863905425) (lf 581699) (lf 16711999657)) (node (node (lf 17043571204103) (lf 85771570872336) (lf 17043571204103) (lf 17043571204103)) (lf 15906349229) (lf 15906480269) (lf 1007733)) (node (node (lf 47830836371475) (lf 16912810108) (lf 47830836371475) (lf 47830836371475)) (lf 103366241173652) (lf 1108007568553951430) (lf 1153060609606779068)) (node (lf 88521223397525) (lf 103915996946589) (lf 69825364353055) (lf 3162395))) (node (node (node (lf 4764852231) (lf 3440993) (lf 4764852231) (lf 4764852231)) (lf 10773132750418740527108) (lf 1630279) (lf 1925347)) (node (node (lf 82209907429036952849055752) (lf 123155503644696) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040452263) (lf 16040714383) (lf 2056403)) (node (node (lf 118208171532435) (lf 17047249022) (lf 118208171532435) (lf 118208171532435)) (lf 1107989974220161190) (lf 14832853147) (lf 141304359002361)) (node (lf 86441664369572614550798358) (lf 69823350956063) (lf 140202699514015) (lf 3244331))) (node (node (node (lf 13745036271621) (lf 3309933) (lf 13745036271621) (lf 13745036271621)) (lf 100616656707719) (lf 1712325) (lf 8855504637150434525356)) (node (node (lf 7748434236364146507923) (lf 105563719991326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318390276241) (lf 132506252353741) (lf 16712130791)) (node (lf 88520954912905) (lf 12819325083) (lf 12839492374438441746460) (lf 141303956250817)) (node (lf 35736342749209) (lf 140200551866527) (lf 141302345474209) (lf 3506487)))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1597573) (lf 1597573)) (lf 106113677910169) (lf 11806208974138999439392) (lf 56631493189671)) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (lf 7315267629) (lf 7315497029) (lf 62129722499121)) (node (node (lf 99516339626117) (lf 12215189558) (lf 99516339626117) (lf 99516339626117)) (lf 33538930286643) (lf 14094467220) (lf 17114816699)) (node (lf 981886983818403986) (lf 95509714830349899919622172) (lf 53332690034719) (lf 3383707))) (node (node (node (lf 11074084997) (lf 3227993) (lf 11074084997) (lf 11074084997)) (lf 8264866511433774596240) (lf 1630403) (lf 16711983273)) (node (node (lf 113809185431687) (lf 13087408144) (lf 113809185431687) (lf 113809185431687)) (lf 4228259887) (lf 7449731143) (lf 974899)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 1108007568553853078) (lf 14093884496544902529118)) (node (lf 121508719763613) (lf 9298023808194401697964) (lf 123710025162959) (lf 3359007))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (lf 125906229469349) (lf 14430101703) (lf 62129722662989)) (node (node (lf 7674638256168252850316) (lf 86871887822876) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8781505959783715618958) (lf 62128917192781) (lf 1126035161941164210)) (node (node (lf 118209782210711) (lf 131956697071716) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558581) (lf 1810525) (lf 141304358969585)) (node (lf 122608365609119) (lf 69823216672815) (lf 9371954918370892693662) (lf 3522861))) (node (node (node (lf 92918464454791) (lf 3375473) (lf 92918464454791) (lf 92918464454791)) (lf 127005338427527) (lf 745549) (lf 62129856897071)) (node (node (lf 29139004497941) (lf 126454441230366) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607913) (lf 132506252353681) (lf 17114783959)) (node (lf 84122707067016) (lf 35738222026805) (lf 16980353243) (lf 9482770506746634698944)) (node (lf 53330676293663) (lf 140200551768223) (lf 1153045214564843680) (lf 3277117)))) (node (node (node (node (lf 1335443) (lf 3260747) (lf 1335443) (lf 1335443)) (lf 123708011454623) (lf 106115557105825) (lf 13208400242012120989734)) (node (node (lf 24740957888517) (lf 3359103) (lf 24740957888517) (lf 24740957888517)) (lf 11879686309) (lf 14027432133) (lf 1657386792661942320)) (node (node (lf 6641530511650192507012) (lf 14362673238) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 93089501971846011145191444) (lf 5839151175) (lf 14020088513050675216444)) (node (lf 51129237069845) (lf 103916399665309) (lf 69825498701903) (lf 3211535))) (node (node (node (lf 13221601413) (lf 3490139) (lf 13221601413) (lf 13221601413)) (lf 1351843) (lf 55530505150469) (lf 1974441)) (node (node (lf 113810124955783) (lf 131951059927056) (lf 113810124955783) (lf 113810124955783)) (lf 7449468967) (lf 14966989007) (lf 811091)) (node (node (lf 118207768879251) (lf 138550679928886) (lf 118207768879251) (lf 118207768879251)) (lf 93696104730989123407855654) (lf 23086153752) (lf 14093884494345342271550)) (node (lf 8117288054694580748428) (lf 35738356244535) (lf 123710025097375) (lf 3178789))) (node (node (node (lf 10134610055) (lf 3457381) (lf 10134610055) (lf 10134610055)) (lf 8412490009117514285188) (lf 15503777927) (lf 68726792429645)) (node (node (lf 1812111379) (lf 100066027552796) (lf 1812111379) (lf 1812111379)) (lf 62125695672337) (lf 12396644407632502292496) (lf 2023543)) (node (node (lf 7896026205551489900690) (lf 2031723) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1405158271937314840) (lf 68725987057741) (lf 141304358772929)) (node (lf 8191210140627843104918) (lf 140200686117051) (lf 53332690051153) (lf 3424565))) (node (node (node (lf 11342520455) (lf 3482023) (lf 11342520455) (lf 11342520455)) (lf 11879653541) (lf 1679555) (lf 69826438291503)) (node (node (lf 86321931657363) (lf 12215148598) (lf 86321931657363) (lf 86321931657363)) (lf 3691421747) (lf 1761491) (lf 16577650871)) (node (lf 17044376608787) (lf 68723570860085) (lf 16980386013) (lf 3187075)) (node (lf 35736342732817) (lf 9371810785588483047582) (lf 59930162274341) (lf 3408193)))) (node (node (node (node (lf 872488965) (lf 3211601) (lf 872488965) (lf 872488965)) (lf 106113677893777) (lf 1153027620231151776) (lf 16711999717)) (node (node (lf 95118293082253) (lf 3473791) (lf 95118293082253) (lf 95118293082253)) (lf 12684992677) (lf 15906480325) (lf 17248952557)) (node (node (lf 47830836387863) (lf 1376363) (lf 47830836387863) (lf 47830836387863)) (lf 93091568025196665124454420) (lf 5839052823) (lf 141304224768221)) (node (lf 51129237020685) (lf 139101174472885) (lf 52232909938719) (lf 3490067))) (node (node (node (lf 1105927) (lf 3293533) (lf 1105927) (lf 1105927)) (lf 1351717) (lf 1613957) (lf 909419)) (node (node (lf 927837191354310790) (lf 86871619387416) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819243183) (lf 16040714439) (lf 2056439)) (node (node (lf 100615582834823) (lf 139650862661696) (lf 100615582834823) (lf 100615582834823)) (lf 93696104730988573316399126) (lf 6241869907) (lf 9445881521099733975230)) (node (lf 8117414157133615890572) (lf 35738356211743) (lf 140202699612319) (lf 3227943))) (node (node (node (lf 13355901063) (lf 3424615) (lf 13355901063) (lf 13355901063)) (lf 56628540137479) (lf 127008023044231) (lf 139104396091597)) (node (node (lf 12013707411) (lf 16644276252) (lf 12013707411) (lf 12013707411)) (lf 97318524493969) (lf 123709085573265) (lf 7986798679)) (node (node (lf 1677910037) (lf 16913465468) (lf 1677910037) (lf 1677910037)) (lf 94905178124558541550665754) (lf 12839492374438441861196) (lf 141304224686305)) (node (lf 1318945) (lf 140200686117039) (lf 6510223393) (lf 3359031))) (node (node (node (lf 92919001325701) (lf 3424627) (lf 92919001325701) (lf 92919001325701)) (lf 1433773) (lf 1794243) (lf 131407143362735)) (node (node (lf 10537312403) (lf 15033720928) (lf 10537312403) (lf 10537312403)) (lf 3691405331) (lf 14430134419) (lf 8389615707)) (node (lf 87421711769747) (lf 68723839311925) (lf 16980353229) (lf 3293443)) (node (lf 53328528744465) (lf 35738356260913) (lf 13134604253569890156580) (lf 3522881))))) (node (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (lf 106113677910173) (lf 11806208975238779568160) (lf 15369543845)) (node (node (lf 11342585993) (lf 3375485) (lf 11342585993) (lf 11342585993)) (lf 1417261) (lf 6241787981) (lf 1974385)) (node (node (lf 99516071190661) (lf 16912769148) (lf 99516071190661) (lf 99516071190661)) (lf 12282388627) (lf 14832672917) (lf 16980599003)) (node (lf 120407194820755) (lf 68723570810925) (lf 1826911) (lf 3514795))) (node (node (node (lf 78582687194285503361908741) (lf 3490135) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 123708011454617) (lf 680003) (lf 1892521)) (node (node (lf 25840603766799) (lf 86871082516496) (lf 25840603766799) (lf 25840603766799)) (lf 15906218125) (lf 1695823) (lf 958515)) (node (node (lf 47832446984211) (lf 17047027838) (lf 47832446984211) (lf 47832446984211)) (lf 99517749035156) (lf 999917328870719638) (lf 1139548160517701820)) (node (lf 86322065875085) (lf 139100905971885) (lf 123710025195735) (lf 3375389))) (node (node (node (lf 2617434119) (lf 3473761) (lf 2617434119) (lf 2617434119)) (lf 10773348923200854310916) (lf 56630687948871) (lf 2056427)) (node (node (lf 6493974569610265067656) (lf 126454038577176) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226767) (lf 8781650092566125265038) (lf 2056371)) (node (node (lf 118209782145171) (lf 16644751446) (lf 118209782145171) (lf 118209782145171)) (lf 1107989974220161174) (lf 16846151899) (lf 141304359002353)) (node (lf 86441664369572614550798350) (lf 34638576148511) (lf 8265145767599913156766) (lf 3260715))) (node (node (node (lf 1188959098322862084) (lf 3162479) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 127005875314855) (lf 1613961) (lf 1957999)) (node (node (lf 1220629) (lf 13087522846) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 123709085556881) (lf 16712130775)) (node (lf 720660063086346376) (lf 16845889723) (lf 15101305051) (lf 141303956119745)) (node (lf 53328528793625) (lf 105015642808479) (lf 1153045214564942032) (lf 3522871)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (lf 123705863954585) (lf 106115691421857) (lf 13208400242012121219142)) (node (node (lf 15944059559941) (lf 3473789) (lf 15944059559941) (lf 15944059559941)) (lf 4094009381) (lf 5167947789) (lf 1657386792662171728)) (node (node (lf 10537312389) (lf 12886278208) (lf 10537312389) (lf 10537312389)) (lf 31339638579237) (lf 120960373522580) (lf 2072701)) (node (lf 981886983952621714) (lf 106115557187765) (lf 53332690001999) (lf 3178761))) (node (node (node (lf 13221568645) (lf 3293529) (lf 13221568645) (lf 13221568645)) (lf 8265006124671624773776) (lf 1728707) (lf 1876137)) (node (node (lf 96217938927759) (lf 123154966773776) (lf 96217938927759) (lf 96217938927759)) (lf 7449485359) (lf 5302181903) (lf 1007715)) (node (node (lf 47832446984199) (lf 126456051843126) (lf 47832446984199) (lf 47832446984199)) (lf 34638441930791) (lf 9076798001593970114710) (lf 14093884496544902529086)) (node (lf 121506572181645) (lf 9298023808194401632412) (lf 140202833862871) (lf 3408159))) (node (node (node (lf 10134560903) (lf 3375461) (lf 10134560903) (lf 10134560903)) (lf 99517413499013) (lf 13893165191) (lf 62129722662957)) (node (node (lf 7674638256168252850312) (lf 10940022812) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 53331750395921) (lf 8389566565)) (node (node (lf 118209782145159) (lf 16644866148) (lf 118209782145159) (lf 118209782145159)) (lf 31339772813337) (lf 68725987057755) (lf 141304358969569)) (node (lf 122606218043535) (lf 69823216672799) (lf 9371950412022486253726) (lf 3211569))) (node (node (node (lf 9731907719) (lf 3408241) (lf 9731907719) (lf 9731907719)) (lf 127005875298439) (lf 745551) (lf 69826572574799)) (node (node (lf 29138736029701) (lf 16644292638) (lf 29138736029701) (lf 29138736029701)) (lf 132503030800529) (lf 1728595) (lf 17114783927)) (node (lf 87971199107208) (lf 35738222026781) (lf 14832853149) (lf 9482770504547611443392)) (node (lf 18143888220177) (lf 7084410014100092207262) (lf 1153045214430625952) (lf 3277119)))) (node (node (node (node (lf 1597587) (lf 3293515) (lf 1597587) (lf 1597587)) (lf 88521223381137) (lf 141300197728417) (lf 15504007335)) (node (node (lf 9887797121270329483268) (lf 3383707) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12685025453) (lf 14832771277) (lf 1657386792527724592)) (node (node (lf 1237015) (lf 15033761888) (lf 1237015) (lf 1237015)) (lf 93091568025198314593337380) (lf 5839151127) (lf 14020088513050138345532)) (node (lf 51131384569883) (lf 139100906021045) (lf 53332689936415) (lf 3244303))) (node (node (node (lf 11074183301) (lf 3178845) (lf 11074183301) (lf 11074183301)) (lf 1368227) (lf 1459208065340948484) (lf 2039977)) (node (node (lf 927828394321764486) (lf 16644177936) (lf 927828394321764486) (lf 927828394321764486)) (lf 7449600047) (lf 16040730831) (lf 811059)) (node (node (lf 87421443301511) (lf 123158187999296) (lf 87421443301511) (lf 87421443301511)) (lf 93696104730989123407855638) (lf 23086235672) (lf 141304358985951)) (node (lf 8117414157133615939732) (lf 35738356244511) (lf 140202833862815) (lf 3195173))) (node (node (node (lf 11208351879) (lf 3539301) (lf 11208351879) (lf 11208351879)) (lf 8412526040113556504708) (lf 127008023109831) (lf 68726792429613)) (node (node (lf 82814444134824463330082835) (lf 13087506460) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62126769446929) (lf 15101206735) (lf 8523800679)) (node (node (lf 7896026205551489900678) (lf 2031851) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4228358203) (lf 53332555702301) (lf 141304224751857)) (node (lf 8191210140627843104910) (lf 106115691372719) (lf 6510338129) (lf 3473717))) (node (node (node (lf 84122371432581) (lf 3539313) (lf 84122371432581) (lf 84122371432581)) (lf 792726454291169416) (lf 1794253) (lf 110620845065368920025317422)) (node (node (lf 99516071190675) (lf 12886237248) (lf 99516071190675) (lf 99516071190675)) (lf 3959857203) (lf 1794259) (lf 17181909238)) (node (lf 32437673631771) (lf 68723570860061) (lf 15101304989) (lf 3195139)) (node (lf 53328528777233) (lf 9371806279240076607646) (lf 13134604257418382426180) (lf 3440961)))) (node (node (node (node (lf 2483134469) (lf 3359063) (lf 2483134469) (lf 2483134469)) (lf 123705863938193) (lf 1153027620231053472) (lf 15504023721)) (node (node (lf 112710479126669) (lf 3506559) (lf 112710479126669) (lf 112710479126669)) (lf 11611185293) (lf 13758931085) (lf 16175177937)) (node (node (lf 30238247673863) (lf 1925288) (lf 30238247673863) (lf 30238247673863)) (lf 93091568025198314593222676) (lf 52232641470535) (lf 141304224522429)) (node (lf 85835946946058649289785356) (lf 106115557073053) (lf 69825364418639) (lf 3178773))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (lf 55528894341157) (lf 15369609413) (lf 1007723)) (node (node (lf 1187857) (lf 10939990040) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 13893165199) (lf 2023635)) (node (node (lf 118207768879239) (lf 15033983072) (lf 118207768879239) (lf 118207768879239)) (lf 105015642742935) (lf 104576584825608357357961242) (lf 9445881521099197104318)) (node (lf 1302559) (lf 69823350956087) (lf 140202699579599) (lf 3309863))) (node (node (node (lf 13356032135) (lf 3457383) (lf 13356032135) (lf 13356032135)) (lf 10846928735012479320070) (lf 8486466157489704943750) (lf 139104396091565)) (node (node (lf 14161191059) (lf 10940039198) (lf 14161191059) (lf 14161191059)) (lf 106114751783057) (lf 15101206733) (lf 7986798647)) (node (node (lf 84626873552489231146975240) (lf 17047683198) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12819341499) (lf 12839366271999406604316) (lf 141304224686273)) (node (lf 18144022470673) (lf 140200686117023) (lf 12986944728738600452128) (lf 3408183))) (node (node (node (lf 10268778629) (lf 3252619) (lf 10268778629) (lf 10268778629)) (lf 1532077) (lf 1925339) (lf 140203773255855)) (node (node (lf 12147925139) (lf 15436374118) (lf 12147925139) (lf 12147925139)) (lf 12282405043) (lf 14698569875) (lf 8389615675)) (node (lf 102815008792731) (lf 35738221912093) (lf 14832738461) (lf 3326211)) (node (lf 53330676293657) (lf 35738356228145) (lf 13134604257418382180388) (lf 3547567))))) (node (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (lf 123705863954589) (lf 11806208975238779502624) (lf 130307497435301)) (node (node (lf 11342651529) (lf 3391869) (lf 11342651529) (lf 11342651529)) (lf 3288703013) (lf 7315529805) (lf 62129856946225)) (node (node (lf 10268876933) (lf 17046986878) (lf 10268876933) (lf 10268876933)) (lf 6863008549520194945170) (lf 14765670596) (lf 16980598971)) (node (lf 837756402579759250) (lf 68723570810909) (lf 53332690034775) (lf 3522821))) (node (node (node (lf 9463472261) (lf 3178841) (lf 9463472261) (lf 9463472261)) (lf 123708011454609) (lf 811075) (lf 16712081637)) (node (node (lf 9961593105863934074886) (lf 10939924496) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1433647) (lf 5436465223) (lf 1007735)) (node (node (lf 30238650327047) (lf 16644472884) (lf 30238650327047) (lf 30238650327047)) (lf 846776247694688404) (lf 1108007568553951382) (lf 1153060608667254972)) (node (lf 121508719730843) (lf 139100905971869) (lf 140202833862875) (lf 3490077))) (node (node (node (lf 4764917767) (lf 3490145) (lf 4764917767) (lf 4764917767)) (lf 99517413531813) (lf 56630687883271) (lf 1941613)) (node (node (lf 7674566190327676371080) (lf 16644243480) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040583343) (lf 1712209) (lf 1859763)) (node (node (lf 100615985488007) (lf 16644833376) (lf 100615985488007) (lf 100615985488007)) (lf 1107986125593821334) (lf 14967070875) (lf 141304359002337)) (node (lf 86441664369572614550765582) (lf 69823216705591) (lf 9371954918371161194654) (lf 3309867))) (node (node (node (lf 1188963496369373188) (lf 3244399) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 100617059360903) (lf 1712265) (lf 69826572574823)) (node (node (lf 29138736029715) (lf 117658348077086) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607917) (lf 16175079633) (lf 16712130743)) (node (lf 720660063086346376) (lf 9224227824150620029082) (lf 139103322218715) (lf 141303419248833)) (node (lf 35736342749201) (lf 140200551833775) (lf 1013431976714698912) (lf 3326265)))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (lf 106113677910161) (lf 141300197744817) (lf 13208400242012121219110)) (node (node (lf 24740957921293) (lf 3506557) (lf 24740957921293) (lf 24740957921293)) (lf 7315365933) (lf 7315628109) (lf 1657386792662171696)) (node (node (lf 12147990677) (lf 1376323) (lf 12147990677) (lf 12147990677)) (lf 33538661834789) (lf 14765555860) (lf 14020088513050675347548)) (node (lf 1286173) (lf 106115557187741) (lf 69825498701911) (lf 3227913))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (lf 303139) (lf 1859779) (lf 2040049)) (node (node (lf 113810124972175) (lf 125353990062096) (lf 113810124972175) (lf 113810124972175)) (lf 4228243495) (lf 7449862223) (lf 1007699)) (node (node (lf 87421443301523) (lf 12214689846) (lf 87421443301523) (lf 87421443301523)) (lf 34638307680295) (lf 6510272537) (lf 14093884496544902398014)) (node (lf 121508719730837) (lf 9298010295745849426076) (lf 123710025162911) (lf 3490079))) (node (node (node (lf 11208302727) (lf 3391845) (lf 11208302727) (lf 11208302727)) (lf 125906229502117) (lf 15503909063) (lf 68727060930637)) (node (node (lf 7674638256168252833928) (lf 11275567132) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 62127843418129) (lf 8389566517)) (node (node (lf 6715326495144419672198) (lf 16644882534) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558553) (lf 53332555816989) (lf 141304358969537)) (node (lf 7010483411371519295630) (lf 96114251522628260181950494) (lf 1843297) (lf 3375413))) (node (node (node (lf 92919001325703) (lf 3441009) (lf 92919001325703) (lf 92919001325703)) (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 69826572574767)) (node (node (lf 29139004465157) (lf 1376291) (lf 29139004465157) (lf 29139004465157)) (lf 8855234388183685070992) (lf 6107619411) (lf 16577781975)) (node (lf 87971199090824) (lf 68723839311931) (lf 139103053766813) (lf 9482761497348356702400)) (node (lf 35736342732825) (lf 9371810785588751548574) (lf 6913040483) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3342667) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677893785) (lf 869299194305052832) (lf 16040911015)) (node (node (lf 86321394720901) (lf 3408255) (lf 86321394720901) (lf 86321394720901)) (lf 11879686285) (lf 15906513101) (lf 16175194349)) (node (node (lf 30238247673875) (lf 15302197348) (lf 30238247673875) (lf 30238247673875)) (lf 93091568025198314593337364) (lf 6376054855) (lf 114852565098911132447113276)) (node (lf 51129505521685) (lf 106115557138605) (lf 69825498701855) (lf 3293455))) (node (node (node (lf 13221666949) (lf 3195229) (lf 13221666949) (lf 13221666949)) (lf 1466531) (lf 1679557) (lf 1117024664420122792)) (node (node (lf 927837190414786694) (lf 139647641436176) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449468943) (lf 14027448463) (lf 679987)) (node (node (lf 100615985504407) (lf 16644571200) (lf 100615985504407) (lf 100615985504407)) (lf 93696104703966975552176150) (lf 1794139) (lf 9445881521099734106334)) (node (lf 8117414157133615939724) (lf 69823350956091) (lf 140202699612375) (lf 3227941))) (node (node (node (lf 13355835527) (lf 3359079) (lf 13355835527) (lf 13355835527)) (lf 1368103) (lf 118211393151111) (lf 110016382146554406048989228)) (node (node (lf 10134659219) (lf 123155772080156) (lf 10134659219) (lf 10134659219)) (lf 11215908654132681342992) (lf 14027448465) (lf 8523800663)) (node (node (lf 7896026205551422750854) (lf 17047576702) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4094124083) (lf 68725987057693) (lf 141304224751841)) (node (lf 8191210140627843072142) (lf 106115691372703) (lf 6510321745) (lf 3506485))) (node (node (node (lf 92918464454789) (lf 3359091) (lf 92918464454789) (lf 92918464454789)) (lf 385069) (lf 1695939) (lf 140203773452495)) (node (node (lf 10268876947) (lf 1597603) (lf 10268876947) (lf 10268876947)) (lf 3557187603) (lf 1728659) (lf 2056315)) (node (lf 50029859676187) (lf 35738221977645) (lf 139103322218701) (lf 3227907)) (node (lf 53330676293661) (lf 1581121) (lf 13134604257418382426148) (lf 3473729)))) (node (node (node (node (lf 4630618117) (lf 3408215) (lf 4630618117) (lf 4630618117)) (lf 123708011454621) (lf 1153027620096835744) (lf 16712081639)) (node (node (lf 918828892453707908) (lf 3539327) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218149) (lf 15906611405) (lf 17248952497)) (node (node (lf 47832447000599) (lf 16107503728) (lf 47832447000599) (lf 47832447000599)) (lf 103915996881045) (lf 103367511432038389123694614) (lf 1153060609606910172)) (node (lf 85837127663781805736280084) (lf 139101174472877) (lf 52232641437727) (lf 3408153))) (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (lf 55528357404677) (lf 13758931077) (lf 1941739)) (node (node (lf 82209907429036952849072140) (lf 11275534360) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12819226791) (lf 16040845519) (lf 2023603)) (node (node (lf 118209782161559) (lf 2031683) (lf 118209782161559) (lf 118209782161559)) (lf 135802505322663) (lf 14967087323) (lf 9445881518900173848766)) (node (lf 52231030431771) (lf 35738356146207) (lf 122609976598687) (lf 3162411))) (node (node (node (lf 7305658333200028598407) (lf 3506535) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100617059377319) (lf 1630405) (lf 139104127590605)) (node (node (lf 10403111059) (lf 11275583518) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 16174948557) (lf 7986667575)) (node (node (lf 88520954929301) (lf 139654889193596) (lf 88520954929301) (lf 88520954929301)) (lf 12685107355) (lf 12839492374438441861148) (lf 141304224555201)) (node (lf 35736342749213) (lf 105015911309471) (lf 141302345490653) (lf 3424567))) (node (node (node (lf 11342520453) (lf 3449251) (lf 11342520453) (lf 11342520453)) (lf 1532079) (lf 1053962173398220994) (lf 9372026984762366017742)) (node (node (lf 86321931657349) (lf 1925283) (lf 86321931657349) (lf 86321931657349)) (lf 12550840499) (lf 14832787653) (lf 8523833435)) (node (lf 120407194837147) (lf 68723839311917) (lf 16980353181) (lf 3350935)) (node (lf 53330676293649) (lf 35738222010417) (lf 15369789605) (lf 3178821))))) (node (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (lf 88521357598865) (lf 11806208975238511067168) (lf 1892455)) (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4094042157) (lf 6241755205) (lf 62129856716849)) (node (node (lf 12147957909) (lf 12080971828) (lf 12147957909) (lf 12147957909)) (lf 1482805) (lf 14765670548) (lf 17114816731)) (node (lf 981871590655615122) (lf 68723570745373) (lf 69825498701915) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3211609) (lf 10000343173) (lf 10000343173)) (lf 7084274890716363292816) (lf 1614019) (lf 2040037)) (node (node (lf 87420906365063) (lf 11275468816) (lf 87420906365063) (lf 87420906365063)) (lf 3288719399) (lf 7449747535) (lf 974931)) (node (node (lf 47830836371463) (lf 13087719478) (lf 47830836371463) (lf 47830836371463)) (lf 103366241058964) (lf 1108003719927611542) (lf 2089087)) (node (lf 103914654638229) (lf 7084401006900703232156) (lf 123710025195679) (lf 3522845))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (lf 99517145063557) (lf 12027664488512300269574) (lf 68727060930661)) (node (node (lf 7674638247921714299016) (lf 139648178307096) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452239) (lf 62128917192783) (lf 1728691)) (node (node (lf 118208171532423) (lf 126459138850916) (lf 118208171532423) (lf 118208171532423)) (lf 1107989974220062870) (lf 9224371956933029675162) (lf 141304359002305)) (node (lf 105014166282395) (lf 34638307647519) (lf 9371954918371161129118) (lf 3326251))) (node (node (node (lf 84122371432583) (lf 3285391) (lf 84122371432583) (lf 84122371432583)) (lf 127005875364007) (lf 114362498449544) (lf 62129856897103)) (node (node (lf 29139004465171) (lf 123155906297886) (lf 29139004465171) (lf 29139004465171)) (lf 106114751733905) (lf 15101206673) (lf 17114783975)) (node (lf 87971199107220) (lf 1548349) (lf 123709890977949) (lf 9482770506747171700928)) (node (lf 53328528793617) (lf 140200551833759) (lf 1153045214564941984) (lf 3522875)))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 1597575) (lf 1597575)) (lf 123705863954577) (lf 141300197744801) (lf 13208400238163494748198)) (node (node (lf 42333143965709) (lf 3539325) (lf 42333143965709) (lf 42333143965709)) (lf 90673421238059478307602444) (lf 100344827939109294114897932) (lf 13577312605488510795824)) (node (node (lf 12147925125) (lf 1597608) (lf 12147925125) (lf 12147925125)) (lf 31339638464533) (lf 1761367) (lf 14020088513050675347516)) (node (lf 15944730714125) (lf 139101174472891) (lf 53332690001951) (lf 3293453))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (lf 319523) (lf 1613893) (lf 16712081577)) (node (node (lf 113811198713999) (lf 126453501706256) (lf 113811198713999) (lf 113811198713999)) (lf 3154436111) (lf 7449731087) (lf 1007667)) (node (node (lf 100615582834835) (lf 16644489270) (lf 100615582834835) (lf 100615582834835)) (lf 93694038668630720082395158) (lf 23086235734) (lf 14093884496544365527102)) (node (lf 6936696433977169445004) (lf 1564735) (lf 140202833862863) (lf 3522847))) (node (node (node (lf 13355786375) (lf 3424613) (lf 13355786375) (lf 13355786375)) (lf 125906229436549) (lf 14430036103) (lf 68727060930605)) (node (node (lf 1543675923) (lf 98966515908636) (lf 1543675923) (lf 1543675923)) (lf 62126769446957) (lf 62128917192721) (lf 7852564533)) (node (node (lf 7895918115861830975622) (lf 138553901154406) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953542169) (lf 68725718605853) (lf 141304358904033)) (node (lf 8191075032088930599054) (lf 106115691405495) (lf 6510338141) (lf 3391797))) (node (node (node (lf 10268778631) (lf 3457393) (lf 10268778631) (lf 10268778631)) (lf 11342766245) (lf 1695949) (lf 69826438291535)) (node (node (lf 10182728842672787832836) (lf 1376419) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1466419) (lf 5839151123) (lf 16577781943)) (node (lf 1269787) (lf 33539064504349) (lf 15101305037) (lf 3162371)) (node (lf 53328528777241) (lf 9371810785588751483038) (lf 8634112179769926238370) (lf 3375425)))) (node (node (node (node (lf 1089541) (lf 3440973) (lf 1089541) (lf 1089541)) (lf 123705863938201) (lf 1153027620231151792) (lf 9076870067985174806694)) (node (node (lf 95117487743109) (lf 3441023) (lf 95117487743109) (lf 95117487743109)) (lf 15906250925) (lf 14832738501) (lf 17248952559)) (node (node (lf 30238650343447) (lf 15436415078) (lf 30238650343447) (lf 30238650343447)) (lf 93091568007182266614972436) (lf 6376054807) (lf 14020088509751603462204)) (node (lf 51131384602653) (lf 106115557138589) (lf 69825364451415) (lf 3457297))) (node (node (node (lf 13221798021) (lf 3277149) (lf 13221798021) (lf 13221798021)) (lf 1859747) (lf 1876165) (lf 893035)) (node (node (lf 927837191354318991) (lf 85772107743256) (lf 927837191354318991) (lf 927837191354318991)) (lf 11879702695) (lf 14966972615) (lf 111830139851395718072385586)) (node (node (lf 118208171548823) (lf 138551351017536) (lf 118208171548823) (lf 118208171548823)) (lf 93696104730989123407757334) (lf 6376104027) (lf 9445881521099734106302)) (node (lf 8117414155484147122316) (lf 35738356211759) (lf 122610245099679) (lf 3211559))) (node (node (node (lf 11208417415) (lf 3408231) (lf 11208417415) (lf 11208417415)) (lf 56628540203047) (lf 127007486173319) (lf 139104396091621)) (node (node (lf 10403094675) (lf 126454307012636) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 132506252353743) (lf 8523800631)) (node (node (lf 1253401) (lf 16644964464) (lf 1253401) (lf 1253401)) (lf 4228341787) (lf 68725718491165) (lf 141304224751809)) (node (lf 8191210140077751713934) (lf 140200686117047) (lf 6510321697) (lf 3522869))) (node (node (node (lf 9731907717) (lf 3391859) (lf 9731907717) (lf 9731907717)) (lf 10994736881380318609442) (lf 1794255) (lf 140203773452463)) (node (node (lf 99516339626131) (lf 14362632278) (lf 99516339626131) (lf 99516339626131)) (lf 3959873587) (lf 14698602707) (lf 8523849851)) (node (lf 10404369013426366930962) (lf 35738221977629) (lf 139103322218653) (lf 3252619)) (node (lf 35736342700049) (lf 35738356260921) (lf 13134568224772871192612) (lf 3506497)))) (node (node (node (node (lf 2483200005) (lf 3424599) (lf 2483200005) (lf 2483200005)) (lf 106113677861009) (lf 565315) (lf 2040039)) (node (node (lf 1171471) (lf 83572547584016) (lf 1171471) (lf 1171471)) (lf 12684992653) (lf 14832738445) (lf 974965)) (node (node (lf 30238650327059) (lf 2031784) (lf 30238650327059) (lf 30238650327059)) (lf 103366241173668) (lf 135804653068439) (lf 1153060609606910140)) (node (lf 85837127663781805736230924) (lf 139101174472861) (lf 69825364418591) (lf 3490073))) (node (node (node (lf 1543626759) (lf 3408225) (lf 1543626759) (lf 1543626759)) (lf 55528894275589) (lf 15369543813) (lf 1958123)) (node (node (lf 82209907429036952849072136) (lf 13087473688) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11745419407) (lf 14966972559) (lf 2056419)) (node (node (lf 100615985488019) (lf 2031811) (lf 100615985488019) (lf 100615985488019)) (lf 855784546461073558) (lf 16846135515) (lf 9408965512754617893054)) (node (lf 52228882882575) (lf 69823350956079) (lf 140202699579551) (lf 3195179))) (node (node (node (lf 1122313) (lf 3539303) (lf 1122313) (lf 1122313)) (lf 96218610196615) (lf 1630345) (lf 139104127590573)) (node (node (lf 12013723795) (lf 100066161770526) (lf 12013723795) (lf 12013723795)) (lf 106114751766697) (lf 14027432081) (lf 17114800375)) (node (lf 88520954929289) (lf 16845873339) (lf 12839492372788972978204) (lf 141303956250849)) (node (lf 53328528793629) (lf 140200551866551) (lf 123709890896033) (lf 3473719))) (node (node (node (lf 92919001391241) (lf 3187075) (lf 92919001391241) (lf 92919001391241)) (lf 1532067) (lf 1679437) (lf 9372026984762366017710)) (node (node (lf 99516339658901) (lf 2031651) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 14832787605) (lf 8523833403)) (node (lf 120407060603027) (lf 68723839311901) (lf 139103053652125) (lf 3416479)) (node (lf 88521357631641) (lf 35738222010401) (lf 15906676933) (lf 3293509))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x257e0ee83b90805 0xddc391857d11b1 0x1af41a3496186ce 0xe84193433f867e) (w 0xd0a125c1090496 0x91c193434785f6 0x1bdc39649638212 0x259e36b83cb12cb)) (q (w 0x25a61e883d90501 0x25ae35386ad0e59 0x21ac426c8871099 0x25be1cb832092db) (w 0x25c637485bb0a41 0x1f6240dc8931035 0x16544b347d99126 0x25d6443888492e7))) (q (q (w 0x1ec41214977907e 0x25e6000876f0ee2 0x1caa05ac2c70169 0x2a4063497b8cca) (w 0x1cd24bec47d013a 0xcca4bfc6bb0d82 0x260e39689818d5e 0x1e043c188970fc2)) (q (w 0x141a3c0c81f1046 0x261e38e89858d82 0x262609482f10665 0x14924c5c7010e39) (w 0x263e09b898d8dd2 0x220c4c8c8931121 0x148c35d85289327 0x26562d484490a47)))) (q (q (q (w 0x43c4cbc4390a11 0x266e4ba886a9333 0xc524cec68b0e1a 0x1d54499499f81d2) (w 0x1ae438e49a18eae 0x5aa4d0c9a10de6 0x17b430549a38412 0x1c043a38720934b)) (q (w 0x26a60838506934f 0x251447582111269 0x26b644387f09357 0x24de3a68741126d) (w 0x24dc4ae87571271 0x1e44440880c926f 0x824473479188da 0x178a49cc16b0446))) (q (q (w 0x1c04390495d89ca 0x26c61cc89a6935f 0x1e263c488750d6d 0x1c8243ac7510bcd) (w 0x26ce3a287010746 0x24ca3e8c87d0fa1 0x82c47049339272 0x23860b589330446)) (q (w 0x24d2499c44f00b9 0x24dc4ac895b0e8e 0x24e63ec87cc926f 0x24ba4dac3e7067d) (w 0xd0a4dbc9090c66 0x21124dcc6eb07ce 0x26b43e74845908e 0x226c42285da9377))))) (q (q (q (q (w 0x26fe2268526937b 0x14124e0c6f70e51 0x1c0438f49c3886a 0x16fc2278528938b) (w 0x113c29145298dd2 0x27261dd872c938f 0x26ba4e5c8930fdd 0x224c44149af8e8a)) (q (w 0x273e3ec87ee939b 0xc82467c107119d 0xb7c14049d18d7a 0x275621a850c93a7) (w 0x17aa4ebc1ff039d 0x1ca41e649d989ca 0xc421e6c6af05e6 0x241a188c31b0d46))) (q (q (w 0x224c434431b820e 0x24924eec85513b7 0x1e0c3d249df820e 0x1e96443886a8f07) (w 0x11b43e2883b1025 0x1b8c37949e184ee 0x279637286f293c7 0x3ec4f3c2ff0641)) (q (w 0x27ae174841693d3 0xc9a4f6c44f0029 0xe6439049ef848a 0x8241ed841a93e3) (w 0x9dc3be87c693e7 0x27d627885068f8f 0xd0a4fbc6eb0685 0xe9439049f98606)))) (q (q (q (w 0x27f636a895a93f7 0x263a4ffc7050501 0x7fc0b2498f8b7e 0x233e08088ce9403) (w 0x2372501c57d0a0d 0xa441404a0583fe 0x282644387ce940f 0x24fe480893f0029)) (q (w 0x1432505c44f0a4d 0x283621a857b01f2 0xcfa507c3a50641 0xf7c1404a1184ba) (w 0x272e4e5889087bf 0x26ec2044a13880e 0x191c332899c942b 0x10a44f64a178dee))) (q (q (w 0x286610b816493db 0x1cb250dc89310a9 0x1b1c1a24a1d8dfa 0x1c0c2a34a1f8d76) (w 0x288e37583449443 0x1bca3e2c7c504ed 0x15c44d74a258dbe 0x82c2d985e8935f)) (q (w 0x276e4ed8890944f 0x1caa514c5410bcd 0x15dc4fd4a2b93b6 0x13ec0bf854693f7) (w 0x85407f816c82ff 0x236c4718014945b 0x28be2aa819e91c7 0x8d447886f10689)))))) (q (q (q (q (q (w 0xbec5074a318466 0x8541cf841c941f 0x28d64e784029467 0xc5451bc7d11111) (w 0x3a42aa83850e22 0x21f44444a398d9a 0x28f632387169477 0x1b2251fc5550e21)) (q (w 0x15ec4ea453f8a7e 0x290e4dd83149483 0x176a522c08102c9 0x2040b541f383e6) (w 0x29264c9870e948f 0x1b5c1dd8a350661 0x26b64d688849497 0x3f40b64a4d8806))) (q (q (w 0x29460f488b8949f 0x102240fc87d103d 0x1c0439a4a5386ee 0x225c43e87dc94ab) (w 0x1f0443d87748fbb 0xe8c1404a578002 0x221438843938726 0xbc41894a598efe)) (q (w 0x2976442870e94b7 0x151a52fc6ab0be9 0xcc2530c17d0ada 0x1b5c531c34905e2) (w 0x1dee3be877a94cb 0xa023bec2ff01c1 0xc8c19083dd0532 0x208a533c2fb068e)))) (q (q (q (w 0x3dc4f34823908e 0x29a60848a0e93cf 0x1c42532c3bb14c9 0x29343884a6b8dee) (w 0x29be4dd840294db 0x1b744c44a71862a 0x29ce38482809313 0x102453ac9ad0e1d)) (q (w 0x1c3a53bc3790d9a 0x1dfc52e4a798c9e 0x1a16342870e94bb 0x1dd63bb87750001) (w 0x1dde15e82b7082d 0xc7a53dc17b03a1 0x1e1c3f14a7d85f6 0x24743b0890a8fc7))) (q (q (w 0x6d253fc9150c8e 0x1e1c3eb41b582f6 0x295e52b82768faf 0x9da540c24d14f9) (w 0x1acc19847c18f82 0x2a1635585f29507 0xa02407c80f08d9 0xe441404a878716)) (q (w 0x26b438b43918742 0x21be438886e9513 0x5f42a34a8b9086 0x2a3e38385b9151b) (w 0x1fe4349878710e5 0x2a4601983208f0f 0x6e2549c2990641 0x1abc3964a95812a))))) (q (q (q (q (w 0x1dc43b78000952f 0x1dc60bc81d08edf 0x242a321c64314e5 0xcda539c909069a) (w 0x1cda54cc6dd0772 0x1aa41974a9b8e02 0x46446f432f866e 0x237e1f3873e866f)) (q (w 0x1c4254ec1790365 0x221454fc3150d5e 0x1e823bfc77f0f9e 0x10fc28647a190fe) (w 0x24442c689228f9f 0x13d418186c89543 0x2a960bc80e09547 0xf8439f4aa781f2))) (q (q (w 0x22343ea8a9e9553 0x1cc0624a9f8d9a 0x298e1dc8a629557 0xc4a556c5251221) (w 0x191c3864a6f94de 0x2ac62788524955f 0x2ace32783830e1d 0x2aaa55ac2bf0185)) (q (w 0xd741d44aab812a 0x2ade0d882930753 0x5b2554c7091551 0xb4c2024ab9810a) (w 0x2a1e1ca8a869577 0x1a3255ec2990755 0xc5255fc72913b6 0x10bc28649399272)))) (q (q (q (w 0x2b0e27885089583 0x2b161bf81ed0811 0x1cb2563c8931095 0xd0a564c59f0782) (w 0x1acc2fa4acb826a 0x28ae515868c959b 0x106c20c82db150d 0x1c7c300831e959f)) (q (w 0x2b4637986b90d7a 0x106420e82e312d1 0x2b56332872895a7 0x2b5e0b9817513c1) (w 0x1a42448cac71121 0x21f444b4ac793b6 0x9e413d83ee95b3 0x14001814e95b7))) (q (q (w 0x28ee51d884e95bb 0x29f256fc5a90a41 0x1482548c2fb1522 0x149a570c4f70b46) (w 0x1bc40a18ae389f2 0x2b9e0a1893e95cb 0xe361c6839b0501 0x21521cdc5b30e71)) (q (w 0x191c306870f139a 0xc7a42ac6cb0bda 0x273613d82fd04a2 0x2ba602c805b0689) (w 0x21b2575c03704a1 0x21b642c868d10fa 0x1832576c2bd04d9 0x2ba4576486d90da))))))) (q (q (q (q (q (q (w 0x4f429383450686 0x1bdc332885495db 0x1994323886c90ab 0xa41914aef8bda) (w 0x259a578c10302da 0x25b43464af38b3e 0x10741e9838c95eb 0x1aac3054af78836)) (q (w 0x2bee26d85ea95f3 0x21f44274afd8aea 0x2bfe51d85f4909f 0x216a56ccad910b1) (w 0x135c2f4485b90e2 0x2bb409e8a309603 0x293e03d8a4e9463 0x5c405080a314ad))) (q (q (w 0x76c0e081c502e6 0x28e323870e8143 0x59a428c87110a1 0x2af2576c16b004e) (w 0x2af6191832106b6 0x2c0e3ae85710e41 0xd92582c3cf0501 0xf5c1a04b0782f6)) (q (w 0xa41934b098dd6 0xae45034b0b804e 0x2c360838508940f 0x2c32587c3671491) (w 0x12542f54b1189e2 0x2c56250809c9627 0x2b5a3bdc77b0001 0x76c0ce819f011a)))) (q (q (q (w 0x2c662d18522962f 0x32a58dc26b0689 0xd6c1f74b1d814e 0xf7e1f283de87df) (w 0xc8a58fc27d0755 0xb041a0424f849e 0x1c041f287371643 0xaf41a24b238dd6)) (q (w 0x1cc215ec2fb068e 0x2c9633284051396 0xd1a593c5ed0c19 0xaf41f74b298dde) (w 0x2a4c19143ef868e 0x26362d5898c9527 0x2cae002800302a9 0x2b4414e85750cc1))) (q (q (w 0xc7c35c871f0e42 0x2c92596c6f30d7a 0xcfa597c59f0782 0x1cc4598c255075e) (w 0x22143d2868c9667 0x1fe63fd87f88f4b 0x2cd644e8885880a 0xfba59bc3df068d)) (q (w 0xbec19082bd14ce 0x2cde3758b3694cf 0x2ce61eb86eb068d 0x2c8e17d8b230725) (w 0xc8c284843704a1 0x2cf63b189e49677 0x2cfe02680530185 0x5460a9800b02a1))))) (q (q (q (q (w 0x21620a9c0570681 0x15c4283485990fa 0xe741c782809683 0x9e413e83ac9687) (w 0x2d1e0158508968b 0x2d263238a890809 0x25923d7c7fb0f5d 0x1bdc5644b4b9492)) (q (w 0x24c41bf88d09593 0x253c1bf88d691a3 0x253e1d787389263 0x196c32b8aeb0645) (w 0x26a428689870d8e 0x1982575c1070ae2 0x12641918a930c0a 0x26a428689870d8e))) (q (q (w 0x284a5a6c1070ae2 0x261a509cac90782 0x41c2b88b4d0c7a 0x4d44dc4aeb95d6) (w 0xf8439c4b4d85f6 0x1cf25a7c6430502 0x259239dc73b0d72 0xa6c128473d8b3e)) (q (w 0x130405a4b51805e 0x2d461188b50816b 0x19f2182c2350609 0x10a422d467d8c7e) (w 0x1a0631f868088b7 0x17ba31fc63f0cfd 0x8cc13645ef885a 0x18f631e866084db)))) (q (q (q (w 0x94a128c23104a1 0x1b941a342538462 0x19fe1188a068cc3 0x19524b7c0ff12dd) (w 0x8bc12d46558c6e 0x96e2108446845f 0x10ca120c22d0481 0x18e43394421883e)) (q (w 0x90e11682428867 0x2b2a223c1470a51 0x84c55545298dca 0x281e369897a8ce7) (w 0x2a624e4c6d71391 0x1b545644a998252 0x1cf636a873c9557 0x27323c0c6d70f01))) (q (q (w 0x1b2c5a449cd84fe 0x2b2e36c8b2e9593 0x284a592c6d31649 0xca45184a138daa) (w 0x25f6007897c9463 0x25e21e6c2f10799 0x1de4000422d845a 0x63b980008ef3)) (q (w 0x34a011c7850045 0x1ef413b40d38f32 0x1e163df82768ee7 0xa3a13bc7c304ed) (w 0x1f9c1ac428f8f92 0x1e66405846c86b3 0x11b23dec80d08d9 0x204c23647bf9022)))))) (q (q (q (q (q (w 0x11b640a846c8f87 0x14ea247c817091d 0x20bc29d47c9905a 0x14ee418853a8fcf) (w 0x1ada405c8770d6d 0x224c3d446b790f2 0x1f2644987c88f53 0x202a3f3c8870fcd)) (q (w 0x21c43cb480b910e 0x1ade43e86b68f2f 0x1eb23cfc8470f3d 0x211c06947ad908e) (w 0x14ee423853a81a7 0x8a3d3c7fb0f4d 0x1fec14740238ff6 0xd663fd8358851f))) (q (q (w 0x218a3fdc87f1005 0x21fc3b9480390fe 0x1e6643f87988ee7 0x20d23d9c8810f65) (w 0x2204000480d9102 0x1e1644087848003 0x1e323dec8810f79 0x21ec3da478d90f6)) (q (w 0x1ee643d87b88f6b 0x20a2403c87b100d 0x219c13b481190f6 0x1efe43387be84ef) (w 0x1e523c7c83b0f1d 0x20ec3ff47959076 0x202641d88088fff 0x20e2409c83b1055)))) (q (q (q (w 0x20ec3bc48159076 0x1f0e41d87c28ef3 0x523f2c7ed0fc9 0x10ac00a447588ea) (w 0x109e21380148857 0x52214c4290029 0x11c400a442d885a 0x11e623c801488e3)) (q (w 0x523f6c90f0029 0x249c00a48179282 0x20ae45f80149053 0x52416c93b0029) (w 0x234c00a482f9152 0x4e009847c802b 0x11f2418c8f508f9 0x3c23e40098012))) (q (q (w 0x11f647e8830801f 0x10b22f7c2370bdd 0x23bc3f64237846e 0x1fb64828816885b) (w 0x20aa40bc8f11051 0x23e441648299176 0x20b6452882e9057 0x2bba00ac8cb0029)) (q (w 0x1b4c42a482f8da6 0x20d63788a309063 0xf3241cc00312f9 0x10e421543cd8d52) (w 0x15c4283850d09ea 0xbd41798a569077 0x2a4c014825085eb 0x4c49f48478646))))) (q (q (q (q (w 0x21564a98009001e 0x218e09c812f084d 0x219e09c812f127d 0x21c61dc81290665) (w 0xcca051c6cb0145 0x16bc00748778fc6 0x2ccc59348798b4a 0xa84390487b8cca)) (q (w 0x1b0443fc63d10fb 0x261c283850d0932 0x64c38648818ae2 0x1ebc4ba81c10146) (w 0xf2c579889d112a 0x221e32386f70b3e 0x1c2454983ab0641 0xf7c4fb48938d86))) (q (q (w 0x3d4082842c914b 0x1ce416283ea9153 0xc8a45dc70114aa 0x232e17d88bf848e) (w 0x109a43fc87f0e39 0x14344d488d389ea 0x141424c887e91eb 0x15c44c5870111fb)) (q (w 0x221e3658886920b 0x243e09c812f0859 0xc4a493c3d90835 0xb8c582493b942a) (w 0x250620e841905b6 0xb6c4bcc3d30835 0xc7a4a0c9411686 0x273417e897d8066)))) (q (q (q (w 0x28563fe8420939b 0x25d42fa86ab0e19 0x18f2518c6cb109a 0xc7c24e8a57853a) (w 0x1ae435e871f0e42 0x1c8414b89fe95df 0x1c0439c49ff8e4a 0xcc14e8250960b)) (q (w 0x1c84361831f0642 0xb6c1404b2f8e4a 0x4543ba42e385c6 0x28762c38a1c822b) (w 0x2cce26384c908d9 0x149a5a4c6490d15 0xbf45834b538d82 0x16dc27b8a6096ab))) (q (q (w 0x5040704a618e06 0x5e417f80e189f2 0xbe41994b5781ee 0x2d663748b0485f3) (w 0x21525adc49d0c79 0x1c143904b5d8b6a 0x2d86148825096bf 0x2c9a24dc49b0139)) (q (w 0x160c3964b638cca 0x16543984b658dea 0x112c2334b678796 0x2dae086850696d3) (w 0x12743904b6d8afa 0x2dbe2248970893b 0x27b25b8c5791385 0x141c29080d7021e)))))))) (q (q (q (q (q (q (q (w 0x21542b485b50a8e 0x13c44808b6f16e2 0x141a5b9c6e90e02 0x16dc42a4b75821e) (w 0x5242928b778b7a 0x2de62788b710de2 0x2554004800f0fd9 0x25403b80cc8fdb)) (q (w 0x2df63a38b0496f7 0x182a58ec06b1639 0x30a5bfc5ed0cca 0x4525c0c0a70132) (w 0x51c4e341158236 0x22743d781c08237 0x1f8c4c88982938f 0x17ca4c1c849107a))) (q (q (w 0x1bdc0514b838c8e 0x282e0a38a0a970b 0x1c425c3c5bd0a45 0x2e2e1b98b898df6) (w 0x2e360a08147127d 0x1caa573c14b15cd 0x27125c7c2a90556 0xbec1904b918e8e)) (q (w 0x2e261b68b889727 0x2c9a022c0450c1d 0x1125cac2ab054e 0x120421040458086) (w 0x2e662f685f2972f 0x29f25cdc0a50389 0x13c42854b9d8732 0x2e862788b6a973f)))) (q (q (q (w 0x109a5d1ca850e1d 0xecc2014ba5806e 0x196c12843b386da 0x2ea627889be974f) (w 0x2e925d5c3af0e59 0x160c2914ba58462 0x2ebe3638524975b 0x1caa5d6c4411759)) (q (w 0x45c19a4bb18dfe 0x142424b85809767 0x2ede0098428976b 0x19563e188610ca9) (w 0x1bc4227814b0a4d 0x137421a846690c3 0x149c2da804b10aa 0x13c43748b6f0a42))) (q (q (w 0x13c429544dd889e 0x1cc4352872e9773 0x1cc620389cb0e5f 0x15b62bf856d10a9) (w 0x148a5ddcad90e5d 0x27225decb8d16ee 0x1f644c883330d5e 0x2f064c8872c977f)) (q (w 0x1c345e1ca3b0be5 0x194636586510902 0xeec526ca4d14d5 0x2f1e382871e978b) (w 0x2f2653e8a9104a1 0x149429080590299 0x2f363a486f29797 0x19841f78adb1791))))) (q (q (q (q (w 0x2f3e3f1885e87df 0xdfc5364bd18662 0x29d42014a6d8aaa 0x16442c3880e94eb) (w 0x255400987ec97a7 0x255636b872a8fdb 0x25925eac89d0e5d 0x1e7c0ad4bd79322)) (q (w 0x2f660a489b88f3f 0xa025edc7411389 0xc7a16ec2e505ba 0x2eda172c2350462) (w 0xcca5dbc449089e 0x2efa5eec7ef0fb2 0x3ec2144bbf8dae 0x1a4c54585da97bf))) (q (q (w 0x260e36b89829517 0x1c325f0c4f11331 0x2a242044be38df2 0x1482544c37d0c9e) (w 0x2efa5f2c4490b7a 0x19042f74bbf8776 0x8dc39986c88c83 0x142211bcae50a42)) (q (w 0x133c545473381f6 0x25f64be832097cf 0x10a25f4c9910e55 0x13c4227845d0e66) (w 0xb14340445d97c2 0x2d665ac8a5517d7 0x176a24ec49d17b5 0x2fb62338549098a)))) (q (q (q (w 0x262a5ecc2fb17b1 0x2f2232cc6590af2 0xe441904bef9646 0xa7453e4bf1821a) (w 0x1c045918bef0e3e 0xf043984bef8e82 0x45c4724bf38b2a 0x25f45d3831e91cb)) (q (w 0x2e9e35c86bd0e3e 0x2fd6278845d0a41 0x96a5cacb95080d 0xee40e24bf7808e) (w 0x95c1984bf9822e 0xcd2198c6db076e 0x1de408a8bfb84b2 0x182a5fec7c50f82))) (q (q (w 0x3225ffc4a7094a 0xd02012c0cb004a 0x16d42904c0184ba 0x2ff636d8bfc9807) (w 0x2372602c3790e1d 0x1ba44914c078b1e 0x30262c785951222 0x2baa605c1070641)) (q (w 0x2bae48f875511de 0x59c0b5806f1151 0x303e082816c981b 0x4cc2168c1180f6) (w 0x17a2606cc0d025a 0x30562d88c1389a6 0x305e33286f71339 0x268260cc80b1129)))))) (q (q (q (q (q (w 0x268657e863d0ae2 0xc1c31685cd168a 0x1bdc55f4c1b8c4e 0x248a55fc6d30cca) (w 0x24843238abf144a 0x24741768c1b073e 0xa4c16583f50c5a 0x187c48b84190836)) (q (w 0x160c3b18627122a 0x1b7c3408736983b 0x191c55f89230b5e 0xb8c5a1835f1242) (w 0x246c2c18c1d05b6 0x1064316891d11de 0x187c48b841b0596 0xd7e3b18627122a))) (q (q (w 0x5b40d685711689 0x179c273846505da 0x106c149835f0bd2 0xc1c31687630832) (w 0xd7e3aa86f2835b 0x245444a89750145 0x187c48b8627140e 0x1d2c49186f70782)) (q (w 0x1b941af892106f2 0x1b94379862d123a 0x6b448583491212 0x242a0d6cc0d11ba) (w 0x25d420d80a307fa 0x1cf455f88950596 0x11962cf86470dee 0xf2c2328aeb1241)))) (q (q (q (w 0x244448a89231212 0x278c31386df0dca 0x2374316891d0de6 0x241c30f8917181a) (w 0xff434641ad835a 0x189c48a86470146 0x225444c897510de 0x1bdc33283c1140e)) (q (w 0x1d8c49089231216 0x245c0d687550e96 0x2374316891d0c3e 0x9f41f841ad981a) (w 0x1d2c51243ed87da 0xfd419483ed07e3 0x1196313891487db 0x5b40b58105121d))) (q (q (w 0x30340d683ed1212 0x2afe07a81668e7b 0x1ec037890f085a 0x6b41f689090e7a) (w 0x28941f943ed981a 0xd6c3858b450e7b 0x2d0c1ce8c1a95d7 0x23bc48d8aeb1242)) (q (w 0x1d8c1658b3d083a 0x1caa575c9071216 0x248c33286f71492 0xe3449083d90c8e) (w 0x241c3678aeb1466 0x24541d788ef1236 0x1b6c20e83670c4e 0x24741658b3d1212))))) (q (q (q (q (w 0x1d8c30f89170c5a 0x4a44434a339216 0x244449181db110f 0x278c49083d9119a) (w 0x28cc1cc8a87072e 0x189c48a88ef1236 0xb2c59e8909083a 0x247446e890b0ec6)) (q (w 0x14405c4a338c5a 0x5ac05cc4bf0586 0x139c04080cb0bd2 0x1d8c1658a33114e) (w 0x6ac04e4a339216 0x32c14a802d093e 0x5ac05c81ab818a 0x2042f485eb02da))) (q (q (w 0x12dc22d40b989ce 0x2bae28184669493 0x9ec1ad82ed0839 0x2d1459e873c968b) (w 0x2e631687630172 0x1cf632386f71455 0x199439e89a11241 0x9e41ec89230da6)) (q (w 0x245c48a8a330172 0x242c3b1861f0c4e 0x30340d683af07da 0x2e62e6862d123a) (w 0x5b20d6c5710e49 0x247a1f6c07b0206 0x1bac54d40b98172 0x4b4099842c9343)))) (q (q (q (w 0x1d5437b89209457 0x24444c889e3140e 0x28ce2028acb0fde 0xdfc49087551659) (w 0xfc44918a3306ce 0x247430f82d3122e 0xee448f89070c5a 0x2cb648d89090692)) (q (w 0x245c49183c11465 0x18b448e861f07e2 0xd7c169892106fe 0x247c31686e5123a) (w 0x2334453890b165a 0x85c110822311ba 0x2e605c81d90416 0xd7a519c04d0859))) (q (q (w 0x17fc43f4b2d8dca 0xc6c423816c968b 0x1bbc58d4c0d920e 0xac3638b0c9637) (w 0xc0c5194c1b95e2 0x307e037816a983b 0x25cc46e8c218266 0x1bdc38888831322)) (q (w 0x1d345124c238aaa 0x1b341c28c22944b 0x77c26289bc9847 0x140c46e846716ce) (w 0x4cc02c86650a92 0x189c0b5891d10fe 0x22a45b8806f0c5a 0x1ae436b8101119a))))))) (q (q (q (q (q (q (w 0x2a8437986e1122e 0x308c490875713c6 0x242c48f8a251246 0x22a405c89130692) (w 0x307a612c101119a 0x309e4548105121e 0x248c3ab8c231241 0x247c35d8a250de6)) (q (w 0x244c1a48c251216 0x40446688a90172 0x308c61389089847 0x309603d816c9847) (w 0x13d4613c4630a11 0x59c0258c25085a 0x1cba611cc2302da 0x247433284cf137a))) (q (q (w 0xf2c30f862d122e 0x82449188a711ba 0xd244858a25043e 0x309c0b4890f1212) (w 0x2e448985070a92 0x176a613cc2303b2 0x133c388897792ee 0x247436686f7070a)) (q (w 0x248c46688a71242 0x85410f87570ec2 0x5a2614c1d9144a 0x243c615c345009a) (w 0x23342aa8920985b 0x30be10a87571852 0x30b448483491216 0x1b1c27a86f3085a)))) (q (q (q (w 0x2e44898c270d76 0x30744da4c279846 0x242448789b902d2 0x2374512890b0692) (w 0x2e4489858f1542 0x4c42164c1d8a1e 0x13c437185250276 0x309c2c18c1d1222)) (q (w 0x248c512890a983b 0x237448485950692 0x1b8c2928137027a 0x160c05c891309e2) (w 0x5a43638b46984f 0xd2448481351372 0x163c51288dd1216 0x244c61389111542))) (q (q (w 0x3072616cc1d0172 0x2f0c38b4c31932e 0x1b3c1bc8c338c8e 0x30de03d8168986b) (w 0x15f454586471241 0x1354453822b05a6 0x246c26284930012 0x152448581d91226)) (q (w 0x229c10985809873 0x176c49184cf0e82 0x206c42d883d16fe 0x116c28e846f1042) (w 0x1b6461c84670882 0x187c3168917123a 0x30dc089815f026a 0x1524279850f0006))))) (q (q (q (q (w 0x1aec37984390a1a 0x119448981d909d6 0x2e448583491212 0x30c46168c1d1846) (w 0x30c435d86f3185e 0x30b461180b91226 0xd2409e89089043 0x30a4015890b02d2)) (q (w 0x27d427885490a12 0x30b4410891113c6 0x308c05c8913183a 0x1d0451e89209043) (w 0x264443dc87b1246 0x20fc41e89751436 0xb344428852947b 0x6c56b85f9077a))) (q (q (w 0x11b43bd8091003a 0x21ea00dc17502e2 0x1e0c50d8991111a 0x6c0ce401d8f46) (w 0x81c46e801d033e 0x133c26484c7114e 0x1b3c2f68a3d0bb6 0x245c48e89150db2)) (q (w 0x244430f862d0c4e 0xd241bb890910c2 0x24344768c291216 0x76405c89131232) (w 0xe4611815d01c6 0x208408088cd1152 0x133c4de8b668037 0x18b448e401d8cca)))) (q (q (q (w 0x229c46e801d0123 0xd24485821f0412 0x1b7c48489171246 0x1bcc36886e50dc2) (w 0x308c0ec80b91226 0x176c3678a3c803b 0x131448e89150db2 0x119c3168627122e)) (q (w 0x242450f8ae904d6 0x14041a483771222 0x242c35d86c709e2 0x244c00e8c290036) (w 0x5740b081d90172 0x40446688a91846 0x11dc0c4401b9042 0x9ac39f81d70d02))) (q (q (w 0x1b0c180805304ca 0x24244dc83e7136a 0x1bcc48587490692 0x163c36f8a2511ba) (w 0x160c61389111542 0x308c0ae80b91226 0x208408080f51152 0x286c2218610803b)) (q (w 0xefc1da886913c2 0xb4c2678b250d22 0x2452029c6650da6 0x225c3138859164e) (w 0x58633286d30e5e 0xa04453828300a5 0xd0c46e8301040e 0x9940b083af0782)))))) (q (q (q (q (q (w 0x2434476891b04aa 0x1b940ec88ef1232 0x1bfc0b9835880a7 0x81c3db88dd0f0a) (w 0xb3c44e88a7045e 0x1cbc0b082d3059a 0xd141d782ef164a 0x24644768053067e)) (q (w 0x1b94194803903b2 0x13c443040538cca 0x75e30f891682c3 0xddc0b0891100a6) (w 0x1d4c491890b123a 0x1b9437987410eae 0x18f2029c8cd1226 0x17fc24c82658c5a))) (q (q (w 0x1c8438e8505073a 0x1d5c37986b90d76 0x14c48483491216 0x154c2aa854d1242) (w 0x2e4489801b0a92 0x23344548c2302ba 0x6e00e88210202 0x259437b8a591129)) (q (w 0x247a00ec555070a 0x301c488401b8036 0xa0e3a38a9a80a7 0x1bca1acc07302d9) (w 0x1cc487454d8eae 0x1e8e3a986f28c23 0x1ede09e8a1f0a4d 0x20865768a3302d5)))) (q (q (q (w 0x10aa43dc4cf0d25 0xbfc4b7488580de 0x59c0258b0b085a 0x3fc10a8a2d072e) (w 0x160c2c78aac92df 0x26f427c8910937b 0x10b2519c58f1812 0x28f6096813300e6)) (q (w 0x19c103813302d5 0x2ab6332872e94b3 0x148a585c3c10b2a 0x24442158c0795d2) (w 0x160c2c789bd1466 0x2e9c57749bd91de 0x28ce2a6839915a2 0xc8c54980371675))) (q (q (w 0x23bc35d86bd161a 0x6c483810715a3 0x2bbc379891e95df 0x2e9e2a6891e9677) (w 0x8ac604c4d5018d 0x5b40998051174e 0x944148806f02d2 0x3c21b803716a2)) (q (w 0x2db45d285690af2 0x1b1c17f8b0d1352 0x2e448d8321064e 0x2bbc00d8907020e) (w 0xdc301825095df 0x14343638323174f 0x2bbc38d83a31352 0x6c48381071676))))) (q (q (q (q (w 0x119c30f845a95df 0xc2c0846f0926 0x303442382510352 0x2e9c28684f109e6) (w 0x41c36383231526 0x2c32606c627120e 0x307600d8907086e 0x30ca611ca3b0e2d)) (q (w 0x18b448b891d0bda 0x2454613c6cb0c3e 0x26a42178549183a 0x2e41b38c0d161a) (w 0x2bbc490801b120e 0x2f9c4534c0d923e 0x237448880c70b1e 0x4cc09d80510c8e))) (q (q (w 0x5a448e83ff07fa 0xa443168461184e 0x152448a8b5100de 0x30742178ba5174e) (w 0x1b1c17f8b0d1352 0x247c6068321064e 0x241c08380b91226 0x242c57789210036)) (q (w 0x5b4025842c87ff 0xc84209816715e2 0x118608386c709ea 0x2bc60b3804b02d9) (w 0x1b2c30f8c17122d 0x247448a8a7f1666 0x1d8460e87e51246 0x14d448f8351144a)))) (q (q (q (w 0x2c344d484970b02 0x25bc466855508c2 0x246448683ff07ea 0x241c05c891302ae) (w 0x2cec57789210036 0x2e654982508037 0x1a8439643518646 0x2ac15b80c287ff)) (q (w 0x1d8636a896488c3 0x11745f08861046d 0x1b9447789e309e2 0x241c1fa8a7305f6) (w 0x6c45e891f069e 0x1bcc488862d0ed2 0x29cc37285cd0a5a 0x6c45e891f07ea))) (q (q (w 0xb1459042378e16 0x4fc0a2842c88bb 0x1f9629689108ed3 0x14b445e496f8296) (w 0x2c86278852695df 0x2cee46680f70859 0x1f944f1871b13e9 0xbec19082371242)) (q (w 0xd3c48383f514e6 0x2d4600d88bd123e 0x2f9e08780fb0859 0x22f41a7890716a2) (w 0x54c3304c0d8036 0x18320a9c2fb0dca 0x1b4c3328a0715b2 0x95413589170bda))))))))) (q (q (q (q (q (q (q (q (w 0x1bd456d8145068a 0x248c3a98723123a 0x2f245f78b2f053a 0xfd4477891b122a) (w 0x54c1d782fb0dca 0x29cc4b78c0c982f 0x25be00d88bd07ea 0xa041b186010e45)) (q (w 0xe4c53e8c17049a 0x23bc48d896f057a 0x54c11b89210dca 0xd3c483891f181a) (w 0x6c45e83f514e6 0x17f430985ee86c7 0x29f44b786c9068a 0x13fc379871b0e32))) (q (q (w 0x8dc4908b5106c6 0x29cc17d86e51236 0x247c1a7890707ea 0x9b211bc01b117a) (w 0x16fc46e436380ae 0x1ba43a686f289ff 0x14b4488891f0bdf 0x269a2fec01b117a)) (q (w 0x242a309c39f0afa 0x10b22fec2370bfa 0xd0c1a080d500ae 0x199430c89168e33) (w 0x25be3ab89e28c33 0x2b525a8c297082d 0x1b2c5c14ad58da6 0x17543454b838bda)))) (q (q (q (w 0x22644ba886f0e1a 0x1b4c3328729112a 0x247448b86f70d96 0x187c490891514fe) (w 0x278c2a686270c5a 0x22f429689110dc6 0x248c11b890b0036 0x1a2a11bc91f0bfa)) (q (w 0x199456a85fd93b6 0x278e217850493b7 0x2c1253fc4f10a09 0x1b945e64c0d8dbe) (w 0x6c45e8a73123e 0x247c4f28a72979b 0x307600d88bd182f 0x1f9230ac61504d9))) (q (q (w 0x29cc1a7890717b2 0x2f6600d88bd1216 0x191c2f68aff0145 0xc8c48a82390d96) (w 0xd9c1d58109049e 0x1cfc21686f51522 0xf9415e845d0286 0x1b9417d827904fa)) (q (w 0x2f9c5494aff9242 0x2bfc136834107be 0x160c477891b122e 0x1b941a7890705f6) (w 0x1d045e6891d14e6 0x22f4485891f183a 0x23742c789110036 0x247a57fc23717b2))))) (q (q (q (q (w 0x2bfe57f8bcd8c3e 0x2bfc001814b1379 0x2f6446e858f1222 0xd3c48382fb046e) (w 0x29cc485891f0dca 0x301a4dec01b117a 0x299c5f382fb0dca 0x2a842ca88dd0292)) (q (w 0x247c37289bd1246 0x242c539834f120e 0x6c45e88ef1236 0x2fd24dec2370b06) (w 0x1b8c11b858311de 0x26f257fc2371542 0x1ce257fcaff144a 0x16c2958aa10e9a))) (q (q (w 0xd0c19f86c30d8e 0x23725ecc6e50b06 0xf5c1ea89230b2a 0x52c0a2805297eb) (w 0x1854584405397b2 0x1ce439d86c308ba 0xd0a30ac6e50e9a 0x23743728149175e)) (q (w 0x18544918aa10b2a 0xd2c4848bf500a6 0x6c45e8aff120e 0x14e4de82370b06) (w 0x247a11bc7191725 0x10dc282405380a6 0xcac5f488828c2b 0x245433288310146)))) (q (q (q (w 0x1bdc3168627123a 0xe644908a251246 0x245c59e890906ce 0x1d8c37986d10dc2) (w 0xcae0298913123e 0x244c370c3f1123d 0xadc136474d80a6 0xa443138250937b)) (q (w 0x1bcc35e897d063e 0x247c195841d0523 0x94413c83f295ff 0xc8418f8627139a) (w 0x247c37986bd12fa 0x94459e891e84a3 0x2bfc108874d0656 0x105a128c0531226))) (q (q (w 0x247c19582510522 0xa460c981c084a3 0x244c1288763123d 0x2b64395425180a6) (w 0xd2c4f289088657 0x247c02989130ec6 0x944483801b117a 0x1d36112894084a3)) (q (w 0x8da4a0c3a11501 0xd3c48382fb1522 0x29cc485891f0dca 0x8de00d88bd04a2) (w 0x6c45e8251182d 0x54c30f826c939b 0x29cc37282fb0682 0x242c48f834f120e)))))) (q (q (q (q (q (w 0x2a0600d88bd04a2 0x99c48b883108c9 0x8dc12a83671502 0xd3c48382fb0682) (w 0x1d2c4918a730dca 0x1d54490875f123a 0x944485891f139a 0x14c489801b117a)) (q (w 0x99e313891e846f 0x52c29185ad07dd 0xfbe37282fb15d2 0x245c41883fd105d) (w 0x248c539825504d6 0x24843af891d0e96 0x242c48f89cd0eaa 0x244c00d88bd04a2))) (q (q (w 0x20be133891500a6 0x2b6c5558b0f1791 0x20bc1a2814511ba 0x241c17d83ef1222) (w 0x1bdc53986e5069e 0x1b2c11b874b1246 0x247413389150c8e 0x27343aa89210ebe)) (q (w 0x22f4128890b123e 0xfbe02989130036 0x75a417c2930185 0x24744418991140e) (w 0x1d2c49186f70ebe 0x247c4e687551242 0x8dc1d780531226 0x2a4459d8320846f)))) (q (q (q (w 0x29cc17d836706fe 0x1d54490834f120e 0x944485891f139a 0x14c489801b117a) (w 0x8dc387401b87de 0x245436586470036 0x247449086f704ce 0x1d2c3af87551246)) (q (w 0x14c489891f139a 0x14e2f685f48037 0x2e9211bc4390a09 0x946193832105fe) (w 0x24321f7c34d080d 0x1a1439549cd8c66 0x1fc444a88830802 0xd241bc880b0f12))) (q (q (w 0x1bdc212842305e2 0x10e428644238776 0x139c2f244258216 0xc9a3c4c21b0d0b) (w 0x13c44c74a738492 0x16a426985e4931f 0x2b6e2d7873a9503 0x149a574c4370a11)) (q (w 0x1bb44df4aff8dda 0x2c3e1cf8720937f 0x1c7a59dc57d0e45 0x2e9632f8701073a) (w 0x2ebe2788571046d 0x29125e4c4490a4d 0xd2c1994bd9840e 0x2fd6178811717d3))))) (q (q (q (q (w 0x1422603c7411819 0x141a606c507092e 0x2f742014bb5976a 0x305e331860a97bb) (w 0x2fd24e4c6f71391 0x273449e4c1d8796 0x148402c8524939b 0x30a624c863c984f)) (q (w 0x11560a384550a45 0x30b61dc81e9080d 0x30be37184f1184d 0x149a3d6c7ad0fc1) (w 0x25b43454c3180ae 0x1b34211496d8be6 0x30ce10285e68847 0x30de39a8beb0e71))) (q (q (w 0xc5261cc58d1391 0x30ee17886cd0692 0x280a61ec4f116e1 0x31062788c3f8202) (w 0x309a621c6c10e41 0xcca622c6b90d82 0x1c923d6c1c10f5a 0x7b42014c479626)) (q (w 0x16b62d6811a9893 0x28a2625c2f10629 0x78420145458a8a 0x1852626c3b91453) (w 0x13c44d44c4f89e2 0x314e21b850c98a3 0x2f1a62ac4f50a0d 0x16c42f246578cae)))) (q (q (q (w 0x315e3ae89f0978f 0x1cea62cca090629 0x1c7262dc4b10966 0x12542828c5d8d82) (w 0x1b5c2114c5f8922 0x29e61be8a788847 0x2f52630c3bb0665 0x2144234bd58fc6)) (q (w 0x31960fa840298c7 0x1492633c4b108cd 0x4140b44c6989ee 0x4e460f4c6b80f6) (w 0x27562b789d498db 0x4e46154c6f820a 0x31c63a086f29857 0xc8a639c5710a09))) (q (q (w 0x2d444e24c75820e 0x318e631816896a3 0x100a46fc6eb11bd 0x1dc2334c7786f2) (w 0x2d561f08b5498f3 0xd024e9c2d713a5 0x1bb45d44c7b8dde 0xf141e489e09753)) (q (w 0x183c158822e98fb 0x7a44514c7f8c16 0x7ec5284c8183fa 0x1a8c34f833294a3) (w 0x13d407d877c9907 0x6261b08188990b 0x1b0435d87450735 0x134c26d800e86c3))))))) (q (q (q (q (q (q (w 0x26861ef89a0990f 0xa84644c35b0501 0x9ca645c7210e3a 0xc52646c033004e) (w 0x13dc60142f585ea 0x4cc5004c038dd2 0x6260c481ce9403 0x28fe37b8385147d)) (q (w 0x1a024e1c56f1385 0x2ac2647c2c70982 0x1a242ed4c918dc6 0x3256372854c9927) (w 0x149a64bc3d31801 0x43c45f4c99827a 0x326e17d8c74917f 0x100a64ec2fb117d))) (q (q (w 0x8840654c9f83ba 0x1b1c1914ca189d2 0x32962788ae89947 0x1832653c8590c19) (w 0x88c20d4bbb9776 0x1bdc2c687288837 0x1284151863c9953 0x32ae2be87208943)) (q (w 0x21fa656c4b10bd5 0x120c2af4caf8c2a 0x32ce14b863c9963 0x311a476c63311d9) (w 0x2b6456a4c478aea 0x23b647688fe996b 0x31c247fc7471749 0x124c62f4ba58dbe)))) (q (q (q (w 0x2d9e36b8b6698bf 0x224a438c6dd10e1 0x1bc43db48938e02 0x2fe60f08bf88f6f) (w 0x313224ec7010939 0x1b3451f4c4d869a 0x24163a28904947f 0x29b247ac10711e9)) (q (w 0x120c3284a6d83ea 0x2d663748b588ca3 0x1d325f9c1e917e5 0x1b2c5d1474d8eba) (w 0x2a261678a889747 0x17162e284770b91 0x12722e4c6d316fd 0x1b54654449d8e82))) (q (q (w 0x76366801c96ff 0x31c648f80831165 0x32a648f8071127d 0x2e72571c0d515c5) (w 0x1b4c5dd4cb7848a 0x32e611f83169777 0x1bca65dc4990e49 0x17aa568c10715a2)) (q (w 0x2a0c3064cbd89ce 0x32fe36c894c9507 0x8ba660c6eb0d91 0x1bcc4ad403d807a) (w 0x2f7a661c3210d7a 0x40c1ac4bdf821e 0x41c05c8c7486b3 0x3316111816c8173))))) (q (q (q (q (w 0x22fe45f86c71331 0x11e421385810a15 0x1b744a1447988e2 0x97c1394cc7925e) (w 0x297e52f80a29993 0x24da665c6331289 0x26442fb8b670c8e 0x20fc41e8663109a)) (q (w 0xfd420785db0592 0x221c66145f783b2 0x105c38f896912b2 0x253426785ed0bee) (w 0x188c2c7863d12ae 0x22cc47589430c62 0x14402b89d30502 0x87c10488d90276))) (q (q (w 0x254c4a5892f03b2 0x18cc55c8a2d02d2 0x10bc2138549010a 0x91460685091352) (w 0x1b1c17f82fd0472 0xb945c983270d86 0x17de0838a730642 0x191c516cc2300a5)) (q (w 0x18c43118957129a 0x256446c85550d96 0xe641b386331296 0x332c2fb8239072e) (w 0xa02124c249117e 0x11ec03689d31992 0x1b1c17f8bb508f2 0xe5c1248323046a)))) (q (q (q (w 0x17dc1ca83990716 0x92666588bf020e 0x29521c5ccad0bcd 0xac434844798e82) (w 0xf6c1cd42b1854e 0xb0c14f8c8888f7 0x7444eb81b10366 0x12c027852283a3)) (q (w 0x17de563872e8587 0x17d4244864b13c1 0x2b82244c8ed0bf2 0x31e2226c6ed089a) (w 0x165c39448bf8872 0x83c0e74a738dfa 0x138c26c8008839f 0x28647680a0958f))) (q (q (w 0x2c5a56bc8ed15ad 0x23b43b74ae191da 0x647680008edf 0x1dd23bdc8ed0ef5) (w 0x23b43bc477591da 0x1f1647687c48ef3 0x1f023e3c8ed0f8d 0x23b43b947c191da)) (q (w 0x1e1647687848ee7 0x278213bc8ed04ed 0x23b408a49e191da 0x2c5e4768bfc822b) (w 0xbd25fec8ed18f9 0x14f42e142f591da 0x245c30e891e91db 0xf04514461d8da6)))))) (q (q (q (q (q (w 0x218406a842c9453 0x13c44fa8ba9046e 0x1cbc34385db0a92 0x3c2164c238b2a) (w 0xe2c3818ac70026 0x86c39085eb188e 0x308c48987550aee 0x187448e82d3114e)) (q (w 0x244448b891f1212 0x246c36a86d30dae 0x179a30ec1e10782 0x15dc10d872116ca) (w 0x308c3f24ac78eaa 0x7841e08b0b122e 0x2d94563891296cb 0xb4c453861d0782))) (q (q (w 0x18745fa8909123e 0xde44908377119a 0x1fc42038a2906ce 0x20fc44a81e10036) (w 0x10b2563c3c10fb6 0x1a6c2f14b6581f2 0x1c9437a872d0b06 0x1d4c1e085770e42)) (q (w 0x1cb437a8caa8aef 0x1d4c2bb89130b2a 0x1874563891d123e 0xde41bb8921119a) (w 0x2254514840706ce 0xf0400d87f1107e 0xde4535457783c2 0x24542be86cf1242)))) (q (q (q (w 0x141c57488cd0a92 0x15dc4ba80e301d2 0x1876296891109e2 0x245c3f1889d1615) (w 0x1e8c30f8bf5123a 0x10b443089090dae 0x15f4501823701f2 0xde41bb8921119a)) (q (w 0x247c37184f10782 0x2a5a34dc52d1222 0x1a7c1ff46a98d52 0x1fbc4c886a9062a) (w 0x6c30e869b1452 0x15dc50485950782 0x255c314894887ff 0x187631889568aef))) (q (q (w 0x152423f861b10fd 0x1dac4a685db13c2 0xb3c58586870cd6 0xfd44ac861d0d06) (w 0x18e40f485cd0e4e 0x1bfc37a8a1d12ca 0x1cbc15589cd0e5a 0x251a34dc5950782)) (q (w 0x1a6a310c6210c52 0x21143f884050c66 0xf040f487d51412 0x1a7e319801a8c53) (w 0x1a8435481e914e2 0x251e1e085950e5a 0x2c944a4c6231299 0x98c1394a978c3a))))) (q (q (q (q (w 0x2c2c459894d00fe 0x2a5c165861d05a6 0x6c31483190472 0x251c497834f118a) (w 0x1cb43508a710692 0xf040f485950d52 0x3c407e893e8c53 0x211434d8a96928f)) (q (w 0x18a418784030fee 0x2a5e1e0859503d2 0x14b450184f11285 0x1efe3df8836958f) (w 0x26ec18948379962 0x14325fac34f1452 0x1474220843917da 0x44c09e88671286))) (q (q (w 0x1fdc422808502d2 0x186c4a54bed81c6 0x2c2c3358489129a 0x1aac3508a1d0c72) (w 0x1cbc155872d0dfe 0x101430e85950782 0xd24462892f17da 0x207c3e8884f0626)) (q (w 0x2734314896b03d2 0x1cb43508a9717ea 0x12261e085950d52 0x1fcc420869b0809) (w 0x247c1e081e90912 0xffe31983fe8913 0x248230dc7790f89 0x2044407461d8c66)))) (q (q (q (w 0x2452335c4c90a62 0x1cbc58586210c32 0x15da30cc5950782 0x15de30c84650c5e) (w 0x34606780d10381 0x3bc0bb87a10f35 0x1dcc11d857682ef 0xad439686ff0c72)) (q (w 0xf0439781e9038a 0x132c05245778b2a 0x1043ba8793101e 0x15dc41285310a3a) (w 0x12bc0bb81910bb6 0x25ac0e081c5056a 0x34440d801f0c72 0x28743d483ff03d2))) (q (q (w 0x165439686ff0e5e 0x31fc21940418782 0x1ec412142b590ca 0x121415a82750be6) (w 0x129c5cb8b33101e 0x70a15ac7fd0c72 0x154c0c8880f095e 0x1dec3dd82b50bb6)) (q (w 0x146409387750ef2 0x1cbc31c86a910e2 0x1cb435586a1143a 0x3443cd80ef061e) (w 0x7c1e0859503d2 0xad61ff88250a62 0x9d613a85f30485 0x1ecc13a80450865)))))))) (q (q (q (q (q (q (q (w 0x12142408531104e 0x176c253866b0f32 0xfc0e181770322 0xad4401876f024e) (w 0x1aac35086390082 0x7a40688a1b003e 0x28743d487d907fe 0x165439686ff0e5e)) (q (w 0x213442289cd0782 0x100c3f787f10fee 0x18a41e081e9061e 0x18cc244403f8912) (w 0x1a8401f8a6f0036 0x16540f486a90e5a 0x188c48f403f8782 0x18cc068c94d0083))) (q (q (w 0x3440eb803f0da6 0x100a01fc03f0da6 0xfc44e87f90d3e 0x5a2093c1e90782) (w 0x1434042843910ce 0x29ac46c85490202 0x231449786cd147e 0x255c344805282ef)) (q (w 0x21343118631129a 0x18ac4a586cf112a 0x1b4c12a8b628323 0x18c44a6827312ae) (w 0x8e40e1c623010a 0x2164315894b0322 0x94a0c8c2cb112e 0x1c9414c8987191a)))) (q (q (q (w 0x8e413785f50c8a 0x1dac36781c30bda 0x188c318894b129a 0x5dc2a489590c56) (w 0x49c46281910bb6 0xb2c1a4834f0036 0x216442284050806 0x226c3fc884d12ea)) (q (w 0xfc44e8895112e 0xf04393830707ea 0xfe0f485950b9a 0x49e2f686651775) (w 0x5de3e087b9045d 0x1cba0c8c6df08f1 0x50c29241c38b1a 0x32ea137c4f90de2))) (q (q (w 0x124c2334275892e 0x303411b8027056b 0x1b0c38e43ff886a 0x1e64419855a8867) (w 0xc5400f822c88f3 0x9f41d3422d8626 0x1614407427d84f2 0xf7c39f43a78b16)) (q (w 0x10e4082850c8903 0x14340138466890b 0x47419944898872 0x125e17886dd0696) (w 0x5b2253c12f157d 0x25ea257c16b01aa 0x199439e44cb8dee 0x14c632789e089f3))))) (q (q (q (q (w 0xd8e1a083630685 0x154e03d81051989 0x21da141c6e70505 0x3d40b4455b8226) (w 0x35c21445778262 0x13c463940d7806a 0x188627882368c33 0x17d2314c2fb0681)) (q (w 0xc7a146c28b051a 0x113c5ef462f85fe 0x1a6e2b98ba08cd7 0x101a34fc9bb0801) (w 0x1ed43e0473d83f6 0x18cc48d47938482 0x1ece35e831e8f43 0x278202dc05b1861))) (q (q (w 0x28d424b47bb8cd2 0xccc067822c8fa3 0x9641a482f1062a 0xde45328a790146) (w 0x1f5c3f186f70d9a 0x132c44a8975113a 0xfe450340cf8776 0x21a444c80a30d1a)) (q (w 0x215c50d885b12ea 0x8b637b86650c8e 0x27821fcc10102cd 0x5aa3f9c64b0c92) (w 0x1b4c067480380ce 0x3960728b16819f 0x16462c8866f0e51 0x13d4181813f154d)))) (q (q (q (w 0x1ca61da8bb08cdf 0x204637d83710e1d 0x1a2a40dc6f715a9 0x31da40fc6910512) (w 0x1bac39f482783f6 0xefc1da87c49067 0x219657c8a069083 0x1f3a43bc02b0a19)) (q (w 0x19c50047cf8216 0x25ae01881b89237 0x2b544bdc6ab0c19 0x4ac3ba49bb8cca) (w 0xab4159860c9403 0xace1818aa4855b 0x17aa3d0c7a112a5 0x1d745974953841e))) (q (q (w 0x1bec3874a1d8732 0xe2413b87e8946b 0xdd411d83108713 0x283e07f8a0e8fd3) (w 0xd0a532c36d1469 0x29e635c86f51756 0xf3c1e982330501 0x2a5e3d08343068a)) (q (w 0x129625284a90d15 0xf7a254c66d0e5d 0x23ce3d083d711e6 0x6560cc81950179) (w 0x2df2386c6af0e19 0xd02552c6eb07ae 0x1ce2553c2350466 0x34a585c6eb07ae)))))) (q (q (q (q (q (w 0xbe2069c1710242 0x1e844b441218246 0xa063d0828085f3 0xe4241cc7a11071) (w 0x1e8454343918f42 0xe363d0838c92d3 0x19fa543c7a115ed 0x1e841ef467f8f42)) (q (w 0x2bde3d08b4287bf 0x2d3a1c9c7a10725 0x1e845334b2f8f42 0x2c8e3d08b2294cf) (w 0x2b3a59bc7a1166d 0x1e844524acf8f42 0x263d08008914b 0x27fa569c7a115a5))) (q (q (w 0x1e8417149ff8f42 0x3e3d0800e85c7 0x21e2009c7a10025 0x1e845f848798f42) (w 0xb763d082dc9687 0x2eda5a7c7a117dd 0x1e843a64b638f42 0x2eae3d08c8a8e9b)) (q (w 0x274a4d0c7a11341 0x1e8464349d38f42 0x7463d081d0976f 0xcfa240c7a10901) (w 0xedc3e247a1828a 0x20e04184669777 0x10b21cac39505f1 0x274a5efc0090026)))) (q (q (q (w 0x2fb620e8419079e 0xe3c57b89d312f1 0xfa4140497997da 0x1af417e88ba97df) (w 0x2c40c481d497e3 0xde438b41898266 0x308e357831297eb 0x30c61b483750f89)) (q (w 0x1c42623c37f1199 0x8c41914c779846 0x17b42fc4c79846a 0x281650288cc98fb) (w 0x17ea63fc2610681 0xe444f745fb8c8e 0x288a4f7c3e507be 0x2ac0614c8784c2))) (q (q (w 0x322e34288a69913 0x32361f183dd0501 0x116c25b84b90e69 0x7460bc81d09957) (w 0x8d41198a2311e1 0x3dc084882891e3 0x1be43f34a23916e 0x321e17d8c868fcf)) (q (w 0x32b61ba823b0625 0x2f7a658c2cd0801 0xf3c1404bdf801e 0x8c45ce8902879f) (w 0x1e8613087a08463 0xf3a0e8c12d03a1 0x1b413943cf87a6 0x51441543d384be))))) (q (q (q (q (w 0x440e84903827e 0x32ee1f18a1083a3 0xe325c7cb8f0801 0x2a1e5f68a8705ae) (w 0x2fb609a820b02cd 0x330e0a2813f127d 0x299a662c1df11d5 0x332617d8a93152e)) (q (w 0x325e17d8c9712d1 0x28a665cc8f03a5 0x4cc49f499b9336 0x138c42a4ccd825a) (w 0x190c5aa4ccf89b2 0x16c442a4b558502 0x16e62dc885499a3 0x2e02669c0cb1165))) (q (q (w 0x199457c4b8180d2 0x33561698ac895f3 0xc9a542ca85155d 0x21ca66bc0ff0722) (w 0xa143464cd98ff2 0xbdc60c8bb099b7 0x9643ba42f78dfe 0xbf412282809833)) (q (w 0x2e0266ec321064e 0x95c3064b8185c2 0x193429846698cd2 0x337e16684068a63) (w 0x2152543c21d150d 0x16e2670c5a50b5e 0xefc5c745b98b82 0x338e647873e971f)))) (q (q (q (w 0xefc0bb4ce583aa 0xcae1958b2699cf 0x119a674c23900a5 0x224440d4ceb8976) (w 0x29ee1f08a7a99db 0x30e2677c4d710a9 0x332a535ca6b1326 0x13842f54ccb8dce)) (q (w 0x1514665847a99e3 0x124c62d88550e0e 0x1cec10885e70bd2 0x215223dc3db0b66) (w 0x16cc61945458b4a 0x332e0be81b09867 0x33ce10a838d0839 0x101a67ac4cf0d21))) (q (q (w 0x32a67bc1fd05a6 0x15d442a4cf9815a 0xd2463045758aca 0x2bf44a24c6185e2) (w 0x21ee169887a99f7 0x2ab25ddc3b11775 0xb4c5924cfd8782 0xa460cb8290964b)) (q (w 0x256a32fc65f1389 0x27162c1859f154a 0x5da145c28b0711 0xe261da83bf059e) (w 0xc5a4ffc2b913fd 0xbe2145c3150516 0x23fe39c831791fe 0x1c0439b84bd1609))))))) (q (q (q (q (q (q (w 0xe4c32f8b2e99ff 0x1a0232fcb0507d2 0x1bc49f42c18582 0xa0e33b8282960b) (w 0x26ea33bc4b908cd 0x2b82597ca1b1322 0xa0a570c19f011e 0xa0e57b839d05f2)) (q (w 0xf3a02fc05f08cd 0x195c16e42f9996e 0x195e03d8b0485bb 0x2682354c9cb0d51) (w 0x2fba32dc65b0d2a 0x1a0454d469587c2 0x1c74589887e9343 0x2bd657a80529537))) (q (q (w 0x2c1626985b10bc5 0x1c72589c13502d5 0x2ab22bfc65d0afe 0x125443f4bef8fba) (w 0x268667f89a0892b 0x30c224ac4950e39 0x199c3dd4c31859a 0x15162a285e68f77)) (q (w 0x29c254ac0fd1529 0x1a7c18a46a98d52 0x126a34fc2f10776 0x1b54539449b8062) (w 0x48636e812094e7 0x318265bc2210d09 0x1b3c65c4c618dae 0x13e636984f89973)))) (q (q (q (w 0x1202265c6d30995 0x1b3455944818dd6 0x164636985909567 0x32b2069c4ef01a5) (w 0x1b2c2fd44ef8d9e 0x2d561c88b548bf7 0x2fd2602c6cd1809 0x1b2c5574bf58d9a)) (q (w 0x19a636d8668955f 0x196a172c2e519b9 0xd3c413465b8d32 0x2fc617d8bf0904f) (w 0x14c20c4c00b0311 0x18dc3f945318c6e 0x11ee3a8847a8c6f 0x1eea3f9c6d3165d))) (q (q (w 0x31e453346398c72 0x1f461a587d08f77 0x29e24ddc6d31375 0xf1417b4a678d86) (w 0x1a7e1a4869e85ef 0x15f419086c70a0d 0x99253cc3a5021a 0x12642ff87210542)) (q (w 0x15c438e86bb0a0a 0x9963aa86f30d72 0x622150c2011701 0x3c40e8418988ee) (w 0xbde36b82f683a3 0x30522ffc65f1175 0x13645ef465f8416 0x2cbe2cf8cfc9177))))) (q (q (q (q (w 0x10725c0c9890fba 0x2e02656c71f1966 0x33425c0c3bb0692 0x7944594cb38b4e) (w 0x2bae575816c99a3 0x304a2a2c38b0a89 0x15142ba8cdd8b5e 0x15164a2874519f6)) (q (w 0x17222bac6a90805 0x1f8c42c8c610a32 0x318228cc89d112e 0x145428b860b179e) (w 0x17b43328519155a 0x1b7c2ff45198776 0x1cc0b245ff8e82 0x17e220805e8d53))) (q (q (w 0xcc267dc66d0e61 0x2f561dd867117aa 0x24225e3c4d3178d 0x2d7c1404d018776) (w 0x44c6304b5f8726 0x3416367894a9a07 0xdd44208cfb0f89 0x8fc17a437586d2)) (q (w 0xbd636787e90622 0x15d21bacc3106e9 0x1c0c43f47e99082 0x33ee27988549863) (w 0x341e2b4857917bd 0x342607c84f51405 0x269a685c3d719fd 0xcc28642838506)))) (q (q (q (w 0x1c0443e898a8067 0x8d4119834490fb 0x8d627389528467 0x254e04a810b0371) (w 0x16c4686c0ad03a9 0x8dc08885069a1f 0x344638184f31546 0x27fe20c89ff0839)) (q (w 0x344e2b4857910a9 0x215215cc2b90501 0x3456360870316e2 0x25125e6c6231799) (w 0x23f42194d178a5a 0x1f12219c6c30d8e 0xc5247ec36b06f6 0x2c3c0884d1985e6))) (q (q (w 0x185428686c109ea 0x346e21b875d0ae2 0x24fa54ec0f91539 0x22743964d1d81f2) (w 0x7843e84d1f8fc6 0x11fc4f047d18772 0x3c00984269a43 0x10ee21f843b08fa)) (q (w 0x27fa21fc34f1269 0x13cc54649ff843a 0x27fa546c57d0e06 0x22024ffc39f0eba) (w 0xcda629c57118a6 0x11cc2e14337823a 0x1e6c07745c388de 0x229a077c9cd0ede)))))) (q (q (q (q (q (w 0x348e48e879b85a6 0x115c30b84c100b9 0x349605380c48983 0x10ac693c42718e5) (w 0x34a6004801308fa 0x15c44ec4d2b801e 0x15f40d947598eb2 0x27663758d0a8367)) (q (w 0x1412685c0ed1971 0x34be2b48d2d89e6 0x34c635d86c70681 0xfca699c245063d) (w 0x22e269ac27904f6 0xfaa69bc129023a 0x142a1f5c27904f6 0x24007842b0222))) (q (q (w 0x197421d847d0026 0x142c06c83049a73 0xfa45d5450b8d92 0x15f458743e98e02) (w 0x34ee3608504961f 0xe2a69ec3d915b5 0x19ec69e4d3f8446 0x9a422b86168cf7)) (q (w 0x8442e542698cf2 0x134c2f144578bc6 0x19e606a81108b97 0x33ee30a85cb19f5) (w 0xe64699863d0359 0x34ce2b8887f0d86 0x125a69ec4db0bc5 0x1b0463944979272)))) (q (q (q (w 0x34e462e8c729273 0x10aa62ec5710876 0x15fc0078d3988fa 0x31cc68487cf0d82) (w 0x10ee2b8843b18ba 0x7522bfc84d19d1 0x13d444247cf80aa 0x3176242850702ca)) (q (w 0x109a0d5c0ad0355 0x31742868133025a 0x4042be8c5d890a 0x33a669d872098e7) (w 0x342608381351991 0x102420182cf1775 0x2dec58e842c9a77 0x1efc2af4b1d8402))) (q (q (w 0x199c22189a48abf 0x137c26a8bde934b 0x35063328a7296f7 0x34ec47e83b719bd) (w 0x218c0b443b78f86 0x48c50048fd8a1a 0x31ce0ff8c729403 0x14a66fc4d519f1)) (q (w 0x146c3054cf9861a 0xb340bb451b8d62 0xbe43ad89ea8d63 0x2421549eb8732) (w 0x351608e8c609a87 0xd863a283e906c1 0x30021f4c4f3151d 0x1b1c35d8af70816))))) (q (q (q (q (w 0x3006266868a951f 0xd411b8a8f19d1 0x10d4674403592f2 0x1d742b88d330732) (w 0x327e1bb8c9e951f 0x1f043bc8a0117f5 0x2ab26a3c3b11776 0x286c4c885c90a2a)) (q (w 0x352e167868c9a93 0xc963918a570649 0x18a613186ef0c51 0x295e3a9875b1269) (w 0x35361bb81f514dd 0x22826a7c265123d 0x248a6a8c1f503fa 0x12641924d019a02))) (q (q (w 0x143436086c71676 0x15f408683a516da 0x1bfc1e2872c864b 0xb6455a8272874b) (w 0x1c04a824719ae 0x263255ac07f0426 0x43c127498d89e2 0xa7432d863c9677)) (q (w 0x29f45ed849d0c02 0x13c4290465b9646 0x1f1c59985da9647 0x164e2c985da9aa7) (w 0x1dd4407854f01dd 0x95c1954775939a 0x2c1a195c6d70792 0x30721e4c6b90d7a)))) (q (q (q (w 0x185424a4b078dae 0x13cc2b2870309ca 0x1a3a60ec5650bc6 0x9fc0c2468f99b2) (w 0x7dc0f088a284ff 0x9fe008827e99b3 0x1d746aac5a31839 0x9cc30082529aaf)) (q (w 0xb24318867c8c03 0x2b7430080710166 0x104457b825d1422 0x1c8438e839d0816) (w 0x27c423b86eb0dde 0x355c3ae87030aca 0x2ce11182250422 0x13cc30a86411a21))) (q (q (w 0x1c0c2b289f1179a 0x247a208c2230eba 0x240459684110166 0x25e448f40b3965a) (w 0x10463ae8b2d1202 0x1d743818b0f0166 0x159613289008167 0xe640d6860519d1)) (q (w 0x18062b8875d173a 0x346c26984b70911 0x11bc2b8875d19f6 0x2cc3ae86010876) (w 0x954653460184ca 0x299c3328345112e 0x241443f895b0d72 0x44427a80d516e2)))))))))) (q (q (q (q (q (w 0x10cc4ab8881006a 0x17b42b8875d0c62 0x253448f82651296 0x180410e8bcd197e) (w 0x17341fa89ab138a 0xd613285650822 0xbe438289d3082d 0xd462b8a1d0732)) (q (w 0x15943ae85710c02 0xd0435c8b02806b 0x105c16e82ed0eee 0xe643ae824d079e) (w 0x8c43a68b9d05f6 0x15c450e424d8e16 0x2ea4136424d849a 0x50c54b834504f2))) (q (q (w 0x2444181800b0de2 0x112429042dd806a 0x2ebc0888b4085db 0x27fc48882f989e2) (w 0x93401a82dd0ae2 0x9d41c5847c85bb 0xbe42b8839f043a 0x1d7400888f70c32)) (q (w 0xd412682dd079f 0x16a42e5424d8166 0x99401a894285bb 0x27ac13a8d328823) (w 0x1d7438582310732 0x102c13a80128463 0x50c13783430b52 0x2a1c4bc82f90606)))) (q (q (q (w 0x1bc430c8231079e 0x2cc3ae86010822 0x2e6201ac24d006a 0x16a41764231909a) (w 0x9be2d48c12849b 0x34a213ac6f11931 0x31b457e85710716 0xd411180b30eba)) (q (w 0x9bc6aa8d2a806b 0x2ce111875d15fa 0x349c007857105b9 0x532176c75d1aaa) (w 0x11f413789950422 0x13c4176426f801a 0x3554059803504de 0x1ae45a940b38eba))) (q (q (w 0x2ce61e80b284df 0x1c5a176c6a30e19 0xfa217cc7130d42 0x50c21343cf8ad6) (w 0x273c64143e98296 0x10461dd8a4d0806 0x1daa219c4bf016d 0x159639287230e02)) (q (w 0x1ec451812d1059 0x5b40b38af10102 0x18163638c0c8c03 0x11b20c0c1810755) (w 0x1b1c29046198a96 0x13245a4467d8d7a 0xdfc46783208d43 0x1fba386c30706ce))))) (q (q (q (q (w 0xddc01f47139782 0x1c961bc803e8e2f 0x53a31cc6390d15 0xbc424b414f81aa) (w 0xb964b482e4892f 0x23ba3a6c8070f81 0xbe23bbc9010c66 0x10bc2f8850d0a92)) (q (w 0x23de2b78afa8be3 0xb524bcc3cb0995 0x2ec216ac7850f96 0x2fdc30543c5878a) (w 0x2004210460d8c1a 0x152c5f147cb8f8e 0x21345668cb89003 0x271611f86cf1412))) (q (q (w 0x1a324e7c5730a19 0x191c33286f71336 0x27ae2b185e69337 0x27fe16981f70811) (w 0x2f72508c5630c29 0x20a50ec2f106f2 0x201c306408389ce 0x299e1788be8949b)) (q (w 0x308a13ac275102d 0x1b3c55983830476 0x2a1e319893e902f 0x10b254bc2fb1981) (w 0x82c0c44a87950e 0x16a461341898b62 0x2b762d18c26959b 0x284a43ac22310e9)))) (q (w 0x9841394afb83c2 0x2d063a28c1c9607 0x12a642084a90f89 0x2c225a4c1050a11) (w 0x2c2617d8b3900ae 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,1376313),(14,314474553264218049226603929629),(17,130868728892618215167950853),(18,7674638256168252850309),(25,120959433744517),(26,139103321989303),(30,1324087980348203017),(31,4685909879624235917343),(32,2031847),(34,13208400238163494363143),(41,13134604257418516668452),(45,1108003719927357575),(47,114362363207689),(65,1013418780964233361),(72,16711483504),(80,389300641935207681905832873525591345864708),(81,14020088513050473963580),(89,9335065929423644672132),(90,131401304367238),(92,8412530547011920011396),(103,314474553079777614694311190581),(104,2031718),(105,129660504112334830194294803),(107,7342691439533838475398),(112,7932901679850289528979),(114,231979223474086450316355096172058013672210891461009412),(119,1033125766064871882756),(138,14647012062339038109700),(141,122060220391559),(144,11437373172956122243091),(147,38387564200851427920691238),(167,7895918115861831000198),(168,963870386419859607),(169,1121500773102297223),(176,14429905031),(187,32038674285319895036256262),(191,9224371956933029240979),(192,623979815212817127169307402387),(196,8301967165713808564359),(200,1148557009912447198),(202,673467491848248150193405566990),(213,547232369144430752099806093448),(214,1153060608667295932),(217,9334899265998446346388),(218,66497856896837421320347788),(225,14093884489946423287870),(231,68010268423848631332905102),(232,67103500276667713489936531),(235,16711483494),(249,106389051217826614903808017),(278,108505778346419773397311553),(279,1324087980348203014),(280,15385107034411081965636),(281,135252212474006),(282,1153045214430224529),(283,14765670533),(288,1315079681447600132),(289,1315106069726666756),(292,1008912431551160473),(293,99517413433477),(294,1108009217821393103),(295,1031423832416747653),(296,887312492832915590),(297,1026919682631049348),(301,1468220762757849094),(306,16980582625),(307,1876136),(308,9076838540037728886919),(310,1035923583082487942),(311,138003139313814),(314,532377692803843070443608113206),(315,1806001728584532012),(318,864795044384989340),(319,89620802142363),(320,102266259734690),(321,9408979015305954599074),(325,3434483559903664782047502201150416448374669332),(326,13134604253569890099245),(327,130870204740245898366582796),(328,708130115659372115451963482134),(336,6383334645262242160775),(342,13208400238163494690863),(344,1657386790648406055),(345,63475357754257671850197139),(346,995408230879887496),(348,860289795288826018),(350,1107986125795221654),(352,1080995317645164711),(353,122060220211335),(362,32038895664264827462058000),(366,1153045214430683343),(369,869296994543485073),(370,7121258459653295325332),(374,1711436585126035507),(378,419245490366227134823456305071734728589318),(379,38387674912839417496821815),(380,1711436585126035516),(386,837769598330101906),(392,11363464596172608667668),(395,9408979014204631015586),(397,92369245610036),(402,1139542662422372509),(405,38387896273771052065546287),(407,11437260579666835849238),(408,93695551342177711003418671),(411,819741999438700567),(415,104465886920854),(419,1107989974220185750),(424,8412530547011919970436),(428,815239503753126021),(431,139104933036257),(432,77078356066364783519350943),(433,74357424264358147099312296),(442,67128589932964404224782481017440477216),(452,2576145826151573220057150113767430),(453,1153045214430617760),(454,869298643609600157),(456,851279847053607069),(457,1139514621721690274),(458,9408708777335999340706),(461,77380661420849020926410911),(466,14093884494344268242999),(467,119687567288493311217205314),(468,9298023808193998979227),(473,96718677547955176494858271),(475,3568273057008844520987282489614879135558271005),(482,14093884494345341984823),(484,9113547359708362563741),(486,7748667831708851914846762539794462),(487,140202430685341),(489,6494042136800291659911),(495,1148522920622260386),(500,7932987261437885997188),(501,864796144030818462),(502,99516540985477),(503,96716463925153332906426393),(504,17114800353),(508,87971467567254),(511,115462479855749),(520,2576175532481275687022846613389334),(525,9445746381771072995481),(528,178125984538628),(529,38388006967726499579748405),(530,14765236357),(531,887298196832829572),(532,896305396087570564),(533,950348591616016516),(534,92368775725188),(537,1004398385019617423),(541,633901773121827541579378098328),(543,1116998264529788953),(547,140202162249863),(550,127008694296791),(554,999917328669073543),(555,42540448154296152099453737660669501601),(557,1035945575865442438),(558,1108016912255041711),(560,52896666541324006669254792),(562,16711483492),(566,15053020595190753755202),(568,923326993851793540),(570,932334193106534532),(572,262472305979671133941301526556),(573,9408956502255955615903),(574,119860593524899),(576,77078245444448234050519202),(578,14765203589),(580,120960239321221),(583,126941195970631135958433804),(586,77380587633869427754893521),(587,2352974934330993490893130210418708),(589,108313439338637),(590,1148557009912176828),(592,131957302001805),(594,1657386792527716423),(595,100616052613267),(596,8195039304452853096163089016373292),(599,87971199082632),(608,609136323133350497794323972231),(613,14093884498193834369086),(622,1148554260596318343),(631,93091014645394101443641389),(636,38388006967746293205024816),(639,1148540514955755550),(645,5071211535724672334564730135298228),(652,2576158207668988381890030942478389),(653,108203214782563296826024019),(657,122060220711062),(660,9187334333253817720985),(664,309519165997544756919495245870),(669,129661795582611912733114394),(671,9076816019291618558130),(674,1148557009844699232),(678,139104933036225),(681,123708011389061),(685,130871791421452713095258162),(687,307041169708493860410606764060),(690,626472622134718654160500687036),(694,1139547059999326365),(698,21103847425351937794003856275733217300),(699,118207768846472),(703,15385327715191205191781),(712,14093884496543895789647),(713,106389051208812818512216095),(726,123709487833223),(732,1148554259388268703),(737,1008928926440464542),(738,1144037465621446814),(740,13208440776058035019846),(741,1153045214564942031),(759,140204444410049),(760,114853413662641073013882917),(763,38387564232372776082063408),(765,13134644792563807584292),(766,1724940787072729168),(767,42374274431837276079937585243319869602),(768,720660062951161872),(770,13758783636),(774,886463599936557923091402637390),(776,6752265019837868286089),(777,140204712665245),(778,15369732306),(780,1010196854899879905402200621122),(781,262463237744553761983627837444),(782,16913473660),(784,14765711493),(788,1040435979809628329),(791,103366241058963),(795,279807395833728110513388732462),(796,61146779985817524438604509915531132972),(798,1080994217999302828),(799,1144046262788341934),(800,15436906723),(801,1148555905367113890),(808,4612235513113841639501),(810,2271899778577775274351287710793772),(811,136349710696585),(812,1153061709319905485),(813,77380661434361466257318050),(815,1153045213557809305),(816,1121500773102297238),(820,13208377720165357772847),(821,968383333439651989),(823,100615985537171),(825,7674552683927042113669),(827,1076474674043977864),(828,6641530511650326749316),(829,9445881507353221144751),(830,122060220711091),(831,105015844151461),(832,1080995317645164718),(834,1013431976714305681),(839,11843318662559812943920),(842,1148522919883980959),(845,123709488013469),(847,314471831225602389870454898708),(848,13577312605488041173069),(852,5903647236803349586053),(856,2292174748148151892795913272614918),(859,127243944051482240049889330),(880,17114603688),(902,6678523079537558298685),(905,11843381719552337100862),(907,4685909879623765975069),(908,74355948493304303493226628),(914,4686035998006323879967),(916,14093884494345342033979),(919,1720444884026638398),(920,314470018906806646048475709472),(921,115461875736723),(925,1153061708313116862),(926,96717644530288698027540505),(934,1472735356159115308),(940,139104395993248),(944,14093884498192559169598),(948,824251101457080452),(951,1751936540138848260),(952,67102393472023290916814995),(953,1751958533056086060),(954,20771337599837721755763337266649415684),(955,163),(956,1823994134176776196),(957,1842008532686258180),(958,7748447747163028619411),(959,1032479775975929095683020595220),(960,103670074928321627548999702),(961,3514653),(962,1769972931565568044),(963,1445717610041311280),(964,1013431976714281105),(966,3252489),(967,3318029),(968,9998612718994336612418),(969,32038674276312695781498884),(970,3318031),(971,3481873),(972,14352044320389790793794),(973,756683909819277361),(975,129659360333134167904780296),(976,855784545857036423),(977,139104933036273),(978,1715933587817988144),(979,3547421),(980,3383583),(982,19608019637851744244579809760379093014),(983,3547423),(985,135802303979684),(986,3252517),(987,968382783818088601),(988,3252519),(989,76775866208404963610247316),(990,14499618272979467206722),(991,12876304794493026664514),(992,1783483730447679532),(993,14942340130748496445506),(994,1819512527466643500),(995,1842030525603495980),(996,124826092304153396034289690),(997,32039338435667140194697220),(999,67102725648525156399890567),(1000,26296534923593984560586777),(1003,3547445),(1004,3383607),(1006,3137847),(1009,3547447),(1010,117659019255833),(1011,126035128804232467466305562),(1012,4504923412821537818381296363627434114575237140),(1014,1144034165945630846),(1017,15237582624166085640230),(1020,3547457),(1021,3187015),(1023,3318085),(1024,14020088509751603503195),(1025,720660063086321799),(1027,3252551),(1028,3318087),(1029,126035018231867610875183154),(1030,3219805),(1031,14610298737421724516418),(1032,14020088509751603191861),(1033,3318105),(1034,3318109),(1035,940927521757194316084163289133),(1037,14093884498193834369118),(1039,1657386792661942317),(1040,6198858197875379323026),(1041,3514711),(1043,96718677692073663508422681),(1044,684627416702812184),(1045,1008886589873487968),(1046,657604719426961424),(1047,57128128270896396512624776),(1048,38388006967746293205008422),(1049,9408965508355497377975),(1050,69521167673649411661299865),(1051,2515281262251981717995589676318748),(1052,4422080338314117699579800034803847),(1053,1139534411655708806),(1056,14905541226988472623148),(1058,3514721),(1059,8412530547011919970441),(1062,3416421),(1063,3449189),(1064,3481957),(1066,136354073264332),(1068,3449191),(1069,3481959),(1072,118211594346631),(1073,7268841412844082880644),(1074,7748766872050815147557787460485182),(1075,1116993323170717828),(1078,292188005484523999757662027814),(1079,3481969),(1080,93694961046367352297766943),(1082,9408852909568585900185),(1083,120956212289669),(1084,1148541615004549255),(1085,13577312604388260847633),(1086,1153061709319733421),(1087,77380587633869427754893516),(1088,9445872508401713160340),(1090,7785255666367503343748),(1091,2576175538829464527169595507990557),(1096,3137893),(1097,9408969986663605567636),(1106,9408663734191759048854),(1108,92369245610118),(1117,8302016732800721682577),(1119,114362498031749),(1125,824258248953725061),(1127,84122639171612),(1128,9297978754048064987190),(1129,950367834143244420),(1135,9408965508355497320607),(1136,5645379301272462032926),(1137,711649014467035166),(1138,7895918079571503816727),(1142,8265145769249180598430),(1144,140198672515126),(1145,1148522920622260288),(1146,8117382633035467374724),(1147,140752589529248),(1150,66497672316802844511502468),(1151,5192928284428645743144262272819362),(1153,8264965591174996852832),(1154,9408979020254294057170),(1159,824251101054427268),(1165,5866771764703707406471),(1171,9445881489758954578080),(1176,9298194926832661831741),(1177,7932847631706153353351),(1179,141295700901952),(1180,139105067081924),(1181,2352920464364654436887582388551712),(1183,136349240836228),(1184,1031424932129906845),(1187,1116979029519540358),(1188,16644382822),(1191,9445881521099733975103),(1193,8117414157133615865989),(1194,14093884496544365264951),(1198,1153054010859307228),(1199,96716463916146683877253149),(1200,76473782579684604398510133),(1201,846776247090651269),(1202,14093884498194169839678),(1203,14093884498192558907423),(1204,869298644079460514),(1205,66498188942734347585355909),(1206,287236245327382477558554165316),(1207,139104932782273),(1208,1148536116574019782),(1209,14093884498192760234015),(1210,3416445),(1211,14056855885013754445856),(1212,115457101809203891151495199),(1213,13208422764408774385702),(1214,103366241173637),(1215,1153061708313116883),(1216,93696289450634738238152726),(1217,106692389477358200485765142),(1218,16846127252),(1219,1153060608667254932),(1220,93694961032856553415680031),(1221,1153061709319864540),(1222,140202833797270),(1223,140202162249881),(1224,3383679),(1225,3137917),(1226,123709488226454),(1227,14094073989),(1228,14094344325),(1229,38388006967746293205008432),(1230,309521886338996907253506474064),(1231,762606125262424593148619759641),(1232,633902378470275652120437309614),(1233,869282149525799048),(1234,108203214796074096110788687),(1235,1148557007965921468),(1236,120960373399705),(1237,1116981224716894238),(1238,3121473),(1239,140204712927420),(1240,1148557007965921461),(1241,9408979012007419617453),(1242,1148518521434792086),(1243,1490998),(1244,1148518522240098454),(1245,115465624213973144219402278),(1246,1035925232349929606),(1247,127008023134358),(1248,14093884498194169970782),(1249,15101214925),(1250,126034501646439364973199365),(1251,115758115495227372037423126),(1252,14093884498192558989367),(1253,3137857),(1254,67),(1255,123708212748436),(1256,135802303979668),(1257,869296994543542434),(1258,15101173908),(1259,67101249760377172994998414),(1260,9445881522746383933623),(1261,38387896287284599861264464),(1262,3023207),(1263,136349710721076),(1264,262470492037476332793191841836),(1265,14765670469),(1266,17181909175),(1267,103366241001619),(1268,12617949331),(1269,1153045214564933792),(1270,968383332164452484),(1271,631407152995754114171500994708),(1272,9445872513898734166197),(1273,9445881489758954447001),(1274,14765711508),(1275,1148522370866495638),(1276,1107989974219931795),(1277,9445872513899069612189),(1278,139654620700759),(1279,96718234826097957221376017),(1280,14647106643980540108804),(1281,139102315061396),(1282,756693258352181276),(1283,14093884496544566927422),(1284,3416373),(1285,1108003719927292039),(1286,13758603411),(1287,1139511323186667673),(1288,125909182669010),(1289,314474552120375780576875249695),(1290,213310356627460),(1291,314474553190503135476223541328),(1292,8301741982433502462088),(1293,3383655),(1294,2535593373953062369972965936988182),(1295,116010759012502),(1296,9335052421375286984858),(1297,6678405983748827086872),(1298,17114800321),(1299,9445881507353287975065),(1300,96718751334932021088870425),(1301,756692158841544836),(1302,309520072655074539185241554980),(1303,703187724824897537175839735820),(1304,15385147566807594008612),(1305,9445872513347166314664),(1306,14020088509751603200059),(1307,3121461),(1308,309521885637763895933809172505),(1309,3121509),(1310,6198822165229935403145),(1311,14020097521897922011165),(1312,13758603412),(1313,97020576938945859411132436),(1314,720660063086346385),(1315,87971199107217),(1316,1035950524204638342),(1317,314456417236916848212670988320),(1318,983032594407374501566931976270),(1319,87971467567237),(1320,711652310518341665),(1321,96716463898130635630575645),(1322,9445881522749001547998),(1323,141304224686144),(1324,87421443252359),(1325,93091568025198314727579684),(1326,15385147574505182167100),(1327,7708197100478817968404084289929252),(1328,1139531116677685405),(1329,93696104744499372399837215),(1330,14020088509751603241019),(1331,93696104730988573517619222),(1332,1139511323186667653),(1333,2576175539736011340463570250334263),(1334,309521886338924824917369618461),(1335,2352920464969264934159934936088608),(1336,2352920464969264934159934936055828),(1337,1720444884026613847),(1338,2535603292888877994092713793224736),(1339,309521886043632799601534566432),(1340,16980025501),(1341,77077212197062438848536726),(1342,103366375415972),(1343,14765711556),(1344,1013430876867518624),(1345,7261870196599025373776180410769446),(1346,7708197100478817968404084290191428),(1347,9798992004),(1348,309520072839492420532810653728),(1349,279807093454717276362448961568),(1350,1139532766213562525),(1351,76473413554725098937032873),(1352,103366375415941),(1353,99517749108884),(1354,66497856775238581711151237),(1355,9408965501757622247605),(1356,93694961046367352297668639),(1357,633901773896658352168423358624),(1358,8117414157133750182035),(1359,129359674799147903906914324),(1360,1144031964371361887),(1361,1126035161940942995),(1362,1148557008100139191),(1363,135252682399907),(1364,9408947493956987871391),(1365,14093884498192089227295),(1366,14093884491596093440062),(1367,14020088513050473963612),(1368,135254830145686),(1369,14020088513050473570349),(1370,6678482549341814923397),(1371,41875144472763756836151099224833032332),(1372,92919471218836),(1373,96718234826099057001496593),(1374,76169411045732989051043988),(1375,87971199107219),(1376,14765162565),(1377,14430011540),(1378,96718677547953526690521113),(1379,9335169480326216687641),(1380,2535581005434108737882547498123296),(1381,2576145825245690521095919175467039),(1382,9076811512392852299911),(1383,77378373754332164943773841),(1384,1153058405952585881),(1385,77380661164111952100982929),(1386,14093884496544566927454),(1387,2150128559605231334346751075393563),(1388,3137895),(1389,9445881514501254799550),(1390,9076811514592211124359),(1391,9076811512392852299974),(1392,3166850113202627106908418604445470220431294481),(1393,1108003719121903763),(1394,118210789040275),(1395,1117010917370028164),(1396,15369650324),(1397,8154397738164504699016),(1398,87971199107205),(1399,92369178075223),(1400,87971199090823),(1401,14093884498192089145375),(1402,287236245327382478658266857508),(1403,1139516821281816738),(1404,108203546882511666299068486),(1405,314474552120375780576875241497),(1406,1153060607928934560),(1407,1040449725517054102),(1408,9445818456959444705440),(1409,6752301057431852613767),(1410,1153045214430617759),(1411,11437553313092724842521),(1412,1148524020133961863),(1413,9445881521098123124919),(1414,115461875736729),(1415,1153060609606557853),(1416,118210654806169),(1417,824246703410585736),(1418,1067447680156934276),(1419,28317776302989068642133190450579977017154502541316),(1420,1013430327111630998),(1421,1040432131183132807),(1422,62870636630566821956829329),(1423,9298023808193663434908),(1424,135254360244374),(1425,135254830145734),(1426,2576145825245948775514051426123793),(1427,13208400242012121243686),(1428,1040435979809628310),(1429,963870386419851397),(1430,139104932864183),(1431,115457101755155196991250463),(1432,100615380787239),(1433,123314603042287727034376258),(1434,14130498728526183006240),(1435,9408663735841026490518),(1437,125906229543045),(1438,136904298733751),(1439,6494006103054195196039),(1440,1148557008301703387),(1441,815249400767201437),(1442,633901773896658357115890008261),(1443,115458654150789),(1444,115461875507333),(1445,2576175541550174941234547688718396),(1446,1148518522441425049),(1447,631425893781140035533712720034),(1448,77380661434330680401559725),(1450,77075699505508196780597405),(1451,968373436358566035),(1452,633902378470248625024578281678),(1453,1080994217999442092),(1454,9408956492909435797708),(1455,77380587498728999716487330),(1456,1026918033095172228),(1457,8043748802220791185540),(1458,756691059061342340),(1459,14093884489946423025695),(1460,936862535100989575),(1461,120960373399709),(1462,139102315258013),(1463,140202162667727),(1464,16980263117),(1465,1148557009845149877),(1466,120960373399685),(1467,1117015317564457119),(1468,1139547059596484767),(1469,119860794556561),(1470,9408979023552426025150),(1471,14093884498193632993367),(1472,314470925933311831188131192863),(1473,13134644792563942072388),(1474,14020097521898996146236),(1475,968387732626989206),(1476,14020088509750529499195),(1477,14020088509750529450013),(1478,1117010915759415428),(1479,7748672788607977055102741042888751),(1480,1148557009039663292),(1481,103366375415956),(1482,59489443474633136684720921599126396960),(1483,178126320082948),(1484,13134604257418516668484),(1485,389327891109150983242244042177918649106438),(1487,120960709066900),(1488,120960708944029),(1489,114861087508179586625601596),(1490,17114833145),(1491,108313439436965),(1492,15503909014),(1493,77380587633858430155210914),(1494,118207567093831),(1497,767558489734897463723427094553),(1498,9298167939327006572692),(1499,123709689569415),(1500,1108007568553853078),(1501,14905446628856175190060),(1502,9150553446643297149060),(1503,124826276771579287373799446),(1505,14056941461103860006980),(1506,2576175539735826751410799204818976),(1507,1013430876330262687),(1508,1108003719927685270),(1509,609133602644441514852582883474),(1510,231),(1511,2941239),(1512,108505446021268330798006310),(1513,119688342092277903713206338),(1514,314467903286622317148817997871),(1515,15237582630764162039870),(1516,716156463458975889),(1517,1148557009912430780),(1518,2393485284176568275008928950255638),(1519,119860593524904),(1520,14429888645),(1522,1108003719927685279),(1523,99517077823622),(1525,1080995317645164735),(1526,1013410532143866004),(1527,11474446833129337110590),(1528,633902378470167539337812926622),(1529,38387453493345594139607071),(1530,14020088505352482988085),(1532,86441664383096057816621070),(1533,767558491468895913001336619015),(1534,2576128490155799620174094440783916),(1535,13208400238163494838351),(1536,13577312605488510771217),(1537,140202431144134),(1538,14020088513050138124341),(1539,1148557009912316094),(1540,7637744759774295195784),(1541,103366241173657),(1542,14094540948),(1543,87971198992517),(1544,10738671749),(1546,1153045213557817503),(1547,13208945181965079560262),(1548,119989687923298944350830596),(1549,815239503753060485),(1550,1153060607929073883),(1551,87971199107207),(1552,87971601784967),(1554,87971199090821),(1555,1108007568553951367),(1556,1080994217999245484),(1557,9076622340863711936647),(1558,96717644530285399425548319),(1559,136904097587335),(1560,77380587588826833874542796),(1561,9445881507354093281437),(1562,309519165702432888233877053493),(1563,633902378359595187678180262094),(1564,115457101809195093984813111),(1565,93091900089111838659616788),(1566,16980304077),(1567,139102315061401),(1568,139102650605721),(1569,1153060607593439420),(1570,138003609215111),(1571,756690507694350397),(1572,96716463925156082222342169),(1573,93091568025198314727579668),(1574,11806208974138932191257),(1575,15369732311),(1576,120960708944025),(1577,1153060608935731348),(1578,14765162643),(1580,126034796609696959604080660),(1581,1153061706366836926),(1582,8117297063543438516372),(1583,140754468610253),(1584,11437553318590417379350),(1585,8412530547010913353876),(1586,96717644530288698296041501),(1587,1004416529646256264),(1588,1108007568822427798),(1589,10268885125),(1590,100616052613255),(1591,123708816695429),(1592,16644120592),(1593,1139499776838181017),(1594,99517749035161),(1595,7708078258235046477295710500200484),(1596,12148039828),(1597,1040435979809603750),(1598,13134604254669603110948),(1599,9076653868811560493191),(1600,711647912471830561),(1601,11437508280944943357974),(1602,99516138307731),(1603,9408663735840825065607),(1604,53199193144132843315757192),(1605,8302034753244129132560),(1606,860288145685758111),(1607,131957436235919),(1608,136904097587350),(1609,871543943833138935718927015968),(1610,139104932602039),(1611,74356059200793093166407842),(1613,100617461989529),(1614,100617462030469),(1615,96716463925153882997776413),(1616,72846082459332233862955144),(1617,116010624778388),(1618,15369691284),(1620,136349240860804),(1621,633902378359595182179548192902),(1622,5192923331761425220952177470046368),(1623,77380587633869427217940684),(1624,96718234826099057001693231),(1625,1117016417612955807),(1626,13245334269153927553118),(1627,1013431976714248337),(1629,824254950418931862),(1630,1153045214430232721),(1631,136354877857879),(1633,1116993323573371012),(1634,1116979575516307485),(1635,136353804632183),(1636,76775866167871466177216660),(1637,66499000473372251483439244),(1638,1116980129031184516),(1639,1117016417277452433),(1640,1116971876787429407),(1641,74961075454363176883257360),(1642,2535581005434108737882547497992209),(1643,6678505071188846551193),(1644,711647910324084761),(1645,13577312605488510509093),(1646,1153061707440578720),(1647,7637744768021773295752),(1648,1148554259522642124),(1649,631424986976148929156377723023),(1650,42374213577184149730500987348122329238),(1651,2576128482599459764189059174686726),(1652,1153060607593316540),(1653,936862535101046920),(1654,13171547294508356788318),(1655,9150670551779823460556),(1656,9445818456959310471328),(1657,77378373691277921869865113),(1658,13577312605487772336145),(1659,96718234970215894479208465),(1660,881448370804920226186556514355),(1662,115457101755155197461012511),(1663,9445881522749001294014),(1664,1144014372185055295),(1665,11437661439067005837365),(1666,136354743623733),(1667,139103053660328),(1668,76775866167871466177290393),(1669,93091014604860055328366597),(1670,67103020796430335752716433),(1671,68009715161141307633746065),(1673,139104865722574),(1674,139105067270350),(1675,136354474942489),(1676,93091568025199964062130196),(1678,1116979029250982020),(1679,11474446838078146068542),(1680,507587455961990950708201242668),(1681,1080956279209861169),(1682,62870046294216368882516103),(1686,14765744324),(1687,16980336836),(1688,116011228913830),(1690,1144019320927789214),(1691,711652309847171095),(1692,65894242622850078675615876),(1693,8194885795656482901274490455908384),(1694,1153045214564942029),(1695,9445746396615620960409),(1696,14093884491596093415511),(1697,65894242622850079749456006),(1698,93696436884977388666396697),(1699,1900382778440220122319243805644870331383765364067153362948),(1700,124826276857168574034927678),(1701,13577312605488510672941),(1702,2352999694038547350184795199275037),(1703,16980385960),(1704,702640713217089569),(1705,3925084980185476507737997389529068100477354016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720664,get4 s2720664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x321a59cc9911559 0xab45ca4b538272 0x1d2c61942ad8bda 0x2e760048a86972b) (w 0x2ebe26d8bb70026 0x179c1c585eb0b4a 0x1ac6924bb18e96 0x1fc44ba82f89783)) (q (w 0x28244ba8c7697c7 0x1b0424c8b4497d3 0x261e283850d130e 0x31a5a2c63312b5) (w 0x2d144914bf7814e 0xce01b8032968b 0xde06684b50185 0x16dc63444b58432))) (q (q (w 0x1b341bc8a6e9827 0x28e35780a294df 0x21443eb888b0626 0x1b34323805310a6) (w 0x15ec2b580088627 0x1bb42298ade9847 0x2b7e2b78cf08ddb 0x30ce06a80dd035d)) (q (w 0x1cca0c5c5410315 0x193c17c454189ea 0xa6c24d4733870e 0x7460ff81d08537) (w 0x6c60d883a90371 0xea61bf81f10811 0xc6262bc5a318d1 0x21443eb888b0146)))) (q (q (q (w 0x191c366805310a6 0x2d2621c8b488147 0x273a63bc56b0a0d 0x15cc2f249cf8202) (w 0x13d407d8506990f 0xa1c14283109933 0x7b40748a70850f 0x1caa188c2f10692)) (q (w 0x26443ba89c9095a 0x1fbc00f80e70086 0x29bc5388bdd0aae 0xd245258bc50806) (w 0xc4436b86f705e2 0x12b61bf86cd0776 0x1dd61dc83491311 0x5b4283802b11a5))) (q (q (w 0x85c2b989cf15e2 0x11bc23b85808057 0x2d8c224800891a7 0x1554467850696c7) (w 0x2f8c1d448cf8a92 0x259c4c98aae978b 0x224426549678dee 0x2f8e3718b229123)) (q (w 0x1722015c1010055 0x16544b34ca7845a 0x135467586729973 0x1bf456a4cc180f6) (w 0x201440387bd17a6 0x293652687c0900f 0x2a0a675c0030221 0x2b52541c7e310b2))))) (q (q (q (q (w 0x33ca678c83d1322 0x225a493c215124e 0x1b5c395889d1506 0x201e403860c9507) (w 0x2492679ca1b1322 0x2592483c9070c66 0x150c3644925966a 0x36606a80d90a4a)) (q (w 0x25c2292c0df0d91 0xeec4aa454392fe 0x286c4c8886492ab 0x133c0f948658cca) (w 0x1160228bfa83e7 0xc5e374831719fd 0x23fa4b2c1371345 0xc5a47fc7470dd2))) (q (q (w 0x2d8c29143178e8e 0x2cd6037846692e3 0x5da4c0c98112a9 0x1ec4424bfb808e) (w 0x221621c846680f7 0x259a14fc29f0139 0x116457f49678b3e 0x2bfe0828b4688b3)) (q (w 0x21aa43bc10510ed 0x277434542318462 0x28660808a1893bb 0x30bc64880d50851) (w 0x2c6754b4797c6 0x141406b854699d7 0x332e2b58cca81af 0x2cc65568b311375)))) (q (q (q (w 0xb6c171838d0369 0xb6e3838c36836b 0x2952171c7430cb1 0x1c0439c8bab058a) (w 0x8dc5a389f4858b 0x1d0c162465989e2 0x32c109809c8e87 0x25d45d14bab818e)) (q (w 0xeec1f74ba3909a 0x1994118868c87df 0x10e41f48ba88463 0x33f456c85c887d3) (w 0x30de4e5840295b3 0xae61ad82930571 0x2f0222fc45f0a4d 0x1b2c4004bc189be))) (q (q (w 0x86c2b98cbc9003 0x1584234855c997b 0x13ee27d853e88d3 0x73e0be85a7039d) (w 0x2c6a29fc59f0e61 0x22943dd455d8272 0x2a1a2b0c2fb1526 0x239a3ddc0f70212)) (q (w 0x11d258dc8ab03ca 0x2f7a67dc0f5020a 0x342267ec5630ade 0x305c39f4b4d969a) (w 0x2152355c6f50d56 0x74a60bc5630ade 0x1d1c4ec417b82f6 0x19ee3a8867a83a7)))))) (q (q (q (q (q (w 0x2a524ecc5a51681 0x83c6874a958426 0x34262b78d3c9683 0xe92408c6cd1021) (w 0x13dc56e43a58dae 0xf1636b83c489ef 0x2692067c423019d 0x1a9c28d44238db2)) (q (w 0x196e3a0865a8a37 0x33222a1c5bb0a85 0xd2c24b46a798f2 0x26963668be8892f) (w 0x6d2432c6d310c9 0x31e42b041b58432 0x158624188368433 0x11241bc37f1789))) (q (q (w 0x1b6428c40458db6 0x76e0ed8ae08a33 0x130a56ec6d91a8d 0x9e458f44d789ae) (w 0x289e3a78a2695c3 0x9d6214842b04e9 0x2aac214c9cb1451 0x2f1614285f4963f)) (q (w 0xbc41a586cd0629 0x31e637b8aae97d3 0x267e3668385133d 0xd4e1aa83530665) (w 0x2e521aac09b1781 0x16ac6134b958ae6 0x3e462a4bc18dd2 0x14fe1e0853e98ab)))) (q (q (q (w 0x1f524f5c5a713d5 0x22644c0479f8f3e 0xeec42f885b0fc6 0x149c2ad889c9303) (w 0x1ad435684eb12aa 0xd24538455b8776 0xb4c1f74cc985e2 0x15cc2124d0f83ee)) (q (w 0x5f42b385469a23 0x159e2798a1082fb 0x2b72294c3030a51 0x18cc4ac4a118662) (w 0x5e45da4add9242 0x60e27a877d0306 0x41c57f80291945 0x2bfe09d8c1e8efb))) (q (q (w 0xc8c1b382391459 0x2d42516c6470642 0x4040b6439d873a 0x307e3a7895c96a3) (w 0x291a1d4c2d30751 0x1e6450a4a47843e 0x346e35d8508942b 0x1ffe3e287ff172d)) (q (w 0xd8a21ec43d0a19 0x83c065445d88ba 0x1aa607e86a8972f 0x1bac0a485bf1561) (w 0xa8e1518b149a4f 0x2c562d98205190d 0x9216dc47705b5 0xa2416a4d298596))))) (q (q (q (q (w 0x2d8a16ac68b0d22 0x306c47a469188fa 0x2c062d78b0091eb 0x241a43ac5a510e9) (w 0xe64483496992d2 0x13dc566800e8733 0x2b3635d821889ef 0x7c08f812501dd)) (q (w 0xbc45378a7117ba 0x7640b340ef8772 0xfe60ff83f8824b 0x6d61c681b51911) (w 0xe364f082cd0ca9 0x2b5232ac5bb16b9 0x4ec22c4a6f95f2 0x224e449890688b3))) (q (q (w 0x24720afc15f1835 0x2a1a57cc62d0c66 0x2d76610812d825a 0x306e08580f9150d) (w 0x2d2a4cbc10b132d 0x4545e94b4b8dee 0x5f62d3817c822b 0x5e455886bd01c1)) (q (w 0x2a1a070c14101f2 0x13c408d80e1132e 0x16d40bf89ec81c3 0x15cc2f3417f8e0e) (w 0x16d463445a7843a 0x9445614bd38dd2 0x21841818a869913 0x13c45d48c6b106a)))) (q (q (q (w 0x50c5434835827a 0x16a45914d2b8296 0x2be657c89569647 0x130e22485a90985) (w 0xcfa591c4491645 0x2d8a699c04d0096 0x1bc40a18ae518ae 0x34f640889e095cb)) (q (w 0x10226a3c5490849 0x1abc62c468f8d1e 0x301253bca770fe2 0x28dc6024c598d5e) (w 0x109462a8a86980b 0x19d422985429aab 0x59c308816c88a7 0xdf61be87c68a87))) (q (q (w 0x1ad43568c050629 0xc52308c3790d9a 0xf5c1ce4c0598b2 0x21344ba8a5e873b) (w 0x6ba52fc6470d96 0x81c589418b8316 0x19c2154b138102 0x20ba033c1650d52)) (q (w 0x141a0d8c1b1015a 0x25d454246a99946 0x20be32386cb109a 0x10f60048c230879) (w 0xe32542c12d02cd 0xbe45c486470c9a 0x2acc69e438d859e 0x1cbc3ee8c609713))))))) (q (q (q (q (q (q (w 0x148429385830226 0x28ec63c472f8776 0x2b6e33a8ada98b3 0x2e1a644cc89120d) (w 0xe545674b87826e 0x13cc63b439595a6 0x2e8c2f88a5e959f 0x241a2f8c9750c8e)) (q (w 0x223c17c43218642 0x29641ac8a8495a7 0x4044664a85840e 0x7a40948bdc98ef) (w 0x6c1bc88dd0772 0xb1269ec6dd05e2 0x31c6914d578e82 0x1de41d284a89a47))) (q (q (w 0x39c3f780431322 0x292c5ee823f0476 0xddc6a685750806 0x474472404383ea) (w 0x134c5db8d428aeb 0x2469c44db89b6 0x239662389208013 0x2dd408780331945)) (q (w 0x191c0f68a749497 0x340448e88cd0d96 0x242a5bac90b122a 0x2dd65ba88e591ca) (w 0x32c06282950139 0x4c0078b9c852b 0xccc3ee8954973b 0xeec36b86b50d5a)))) (q (q (q (w 0x1f762a789e08d6b 0xc42004c00f0011 0x15e45ce431186ee 0x114c1418bb78ad2) (w 0x22743f18b0688a7 0x34e61dc8a1c988f 0x1b343878a3717d1 0x1a4c15587c4946f)) (q (w 0x21bc40b88110d16 0x1f6c3ef8a0912ea 0xd2450e42ab8c8e 0x1f7e4c98b848d27) (w 0xd3462448179036 0x204411f87fe9893 0x14c19589db1732 0x1b3442686650c8e))) (q (q (w 0x22544ba86f71566 0x2dc443f47ff9036 0x350e2b886151023 0x2fbe1dd8bef1a89) (w 0x1a3440482851081 0x21bc30684cb00a6 0x222c5ff8991109e 0x31e44ce88831112)) (q (w 0x199411685ed0da6 0x30d2116c6f70c8e 0x158c69642858bda 0x30763aa8c1c9013) (w 0x132a696c57318a9 0x272e1e08a291396 0xf2c3f1889d0995 0xeec50e4d45960e))))) (q (q (q (q (w 0xbc41dd8a70943b 0xe2622283889ab3 0x307468485cb1739 0x18743aa8571183b) (w 0x220c2648cf29a13 0x19943238aaf133a 0x267637b85ed0da6 0x15442e889dd100d)) (q (w 0x1b4c40d8591133a 0x199432386f70bda 0x17462178b988b23 0xb3c325823b15e9) (w 0x2ec466e8cfc900f 0xf8c136499d8e96 0x10b41818343068a 0x15f421243438ed2))) (q (q (w 0x15a406b850693bb 0xe5c4834bb18e06 0x27ac47b8bde872f 0x30563b18211182a) (w 0x1bca244ccab0911 0x2f7c4e18cab8d76 0x311c5564cdd8ec6 0x221c4908a33120e)) (q (w 0x248c31383cb122a 0x187c48b85830b5e 0x23743b1862d123a 0x76459e8909182a) (w 0x8744668223117a 0x24744b3846499e7 0x242460a88dd0c5a 0xfc44914d5b967a)))) (q (q (q (w 0x15c44908d5b1abb 0x1d8c67985e30a92 0x1b8c5914cf389a6 0x15c46ad89209abf) (w 0x26742f589230a92 0x134c6af891119e6 0x11cc6184cf38ec6 0x1b7c2d282da9863)) (q (w 0x25e44914d5b8c3e 0x2e6442589911ab6 0x30c449086470d96 0x20242b3842f122a) (w 0x245c6798cfd19ba 0x1d8c316891d0c3e 0x2cf44848c1511ba 0x19a45e78bb28ec7))) (q (q (w 0x241a404c6db04ae 0x10bc5c1497995a2 0x245c6278a7f122a 0x264c63c4b3d8c3e) (w 0x2cf25d9c6cb0b22 0x2ecc44a8549109a 0x189c48a86cb0b22 0x14b44888a251246)) (q (w 0x187c48b8919121a 0x18b448e87631226 0x173c3ff88ce8b23 0x248c41a8bb31212) (w 0x246448684f10bde 0x164445e87631226 0x247430f8917122a 0x31e22c8c50f0c5a)))))) (q (q (q (q (q (w 0x276c44a85d512ea 0x2a8433286f716fe 0x16444888a251246 0x187c48b89150c8e) (w 0x18b448e87631226 0x25bc49045918c4e 0x15a461845ef8b22 0x20d66238b668fff)) (q (w 0x25be69784371861 0x25bc5ef8cab16e1 0x24843ab862d176e 0x1aec657496f8b22) (w 0x2cf649086f30d72 0x229c1e5898303e5 0x82410f811311ba 0x140c231816d02d2))) (q (q (w 0x14b445e858d0036 0x2cf42a4857d119a 0x18b448e896f08de 0x325448485ef1222) (w 0x24843ab87631226 0x1a845fe44638b22 0xa340e18a7316cf 0x21344c8886f062a)) (q (w 0x20fc41e88430fae 0x2dec45381f31092 0x22a4037844b08ce 0x246400d890d01c6) (w 0x1634251847705e2 0x346c2a641c38d9e 0x189c48a85ed0386 0x233429688bd08c6)))) (q (q (q (w 0x199459e85490afa 0x1d8c489862d123a 0x24243ab8a33120e 0x244430f8917192a) (w 0x11bc2c889210bde 0x289449141c392de 0x113c59a41c38386 0x2ed428288a90926)) (q (w 0x2ed2146c43509e2 0x2902231c6c10e0e 0x5043b8454d8202 0x164610183db0b7e) (w 0x241a2f7cce30195 0x1704686475792fa 0x1dc636085088ec7 0x2e1a4b7c1c3123d))) (q (q (w 0x50429144498892 0x192c66d85f48283 0x254c54e842c92fb 0x28ce0858b64944b) (w 0x10b245dcacf1175 0x13c460683ff15c6 0x22fc29e8b7a87ff 0x12c15a4a73846e)) (q (w 0x2c8421a83ff0a0a 0x13c45b786e917be 0x128c12d42b59806 0x24843c28d07100a) (w 0x152448c8c7912fa 0x182412b82f708ca 0x1f8c1978c83008e 0x220c4258869113a))))) (q (q (q (q (w 0xeec5df855b155a 0x160c287890b0036 0x1b8c590811317c6 0x248c33286d312de) (w 0x247c30f8917056a 0x1e6c39840478882 0x237453981e10782 0x4f40a48d2b117a)) (q (w 0x2c84278890b0036 0x25bc5f185830dc6 0x245c15a89230cca 0x324a12dc91f0c3e) (w 0x244c2f987310522 0x320c62481ed11ba 0x22f450584f70bda 0x24543f187af119a))) (q (q (w 0x26a45f3842f086a 0x1414627889d1742 0x1fbc425890713ea 0x2efc3978047155a) (w 0x96c4848d011306 0x44c15a89230cca 0x2f8c48b8b210b06 0x6c48f861f0dc6)) (q (w 0x13c44b7890b0882 0x160c32c891e808f 0x1fbc2a48911177e 0x23946248411163e) (w 0x2874483810d119a 0x1c2c477801b022e 0x96e1fa83cb0dae 0xc6c36683791ab1)))) (q (q (q (w 0x38c00d825b117a 0x77463b88bc84b7 0x241a12dc25b03c2 0x25bc48542918d36) (w 0x247c6ae825b84b6 0xad43358906865f 0x31343f88a0917d2 0x242c49180e311de)) (q (w 0x241a12dc25b12de 0x23941bc810d821a 0x1f921ffc90b0e16 0xffc197891304b6) (w 0x1b34625425b92de 0x1fc418d8a090823 0xffc12d8403117a 0xee4197891303d2))) (q (q (w 0x6c071896f1216 0x2f4c5e48bde84b7 0x1a941998113065f 0x1ba44678c0d0e22) (w 0x6c438891109e2 0x2e22adc3b904b6 0x152448f86271496 0x156c17786af0e22)) (q (w 0x26444b989230fb2 0x13c422f40b9920e 0x44c48886df02d2 0x1a8c6418871123e) (w 0x22f412d801b0172 0x25cc49187d90772 0x19940eb40b99322 0x75e491891d0ece)))))))) (q (q (q (q (q (q (q (w 0xa3222fca2d120d 0x303423985cd0202 0x26441e6428d89e2 0x1fac37c88831472) (w 0x9dc56b89e105f2 0xd5c16686890d0e 0x7ec54488270812 0x1dfa13bc4c70d9a)) (q (w 0x9dc2ed43cd8d9a 0x24c00b8b470b06 0xd5c16687c50f1e 0x1fc441389ff0812) (w 0x2114517819d079a 0x2a7c54488cd0f06 0x10d453f85490af6 0x246400d890d0d9a))) (q (q (w 0xffc071847f11de 0x242c0fd84f1181a 0x313427f40178386 0xebc0a989091a02) (w 0x70c485801b0806 0x248c22782b48127 0x24c3f789911036 0x43c5f38b470b06)) (q (w 0x22f40fd8017120e 0x13c460683ff051a 0x2484477862d123a 0x70c485861f122e) (w 0x244418d8aee802f 0x54e00b87e48127 0x247446e8a850f35 0x3404484874912be)))) (q (q (q (w 0x7d463283630812 0x15ec4668abd15c2 0x1c3435d8ba70a1a 0x30346058c751526) (w 0x54c45e8ad10c0a 0x70c485861f0036 0x248400b8093120e 0x2aa42c181f282a7)) (q (w 0x2a1448e8681114e 0x2e449188dd0e92 0xeac1b189091872 0x15ec4668abd15c2) (w 0x1aec5d3850d0a92 0x302c63a8a930e1a 0x22f45688605181a 0x11bc0e1890b0c3e))) (q (q (w 0x5c04989071222 0x25d43f789911242 0x54c3fb88450fe2 0x24e00b89110a5a) (w 0x348a05ccb7b1639 0x119c22d80550c5a 0x143427a807b0926 0x242c30f88ef181a)) (q (w 0xb2c21a846f0386 0x1f5c3238ad280ab 0x54e31682f5123a 0x22402a88a90072) (w 0x100c2048a2f0552 0xf3454f87f10f06 0xde448c801b121a 0x70c4858627122a))))) (q (q (q (q (w 0x22f42a688cd0aaa 0x247213bc9110a5a 0x102431687f10be2 0x38c286849f00aa) (w 0x189c21a891504ee 0x70c48583790036 0x156488852d117a 0x303462a8a2b00cd)) (q (w 0x229c080857b087a 0x7d40fe88dd119a 0x22f402a81d903d2 0x248447780930a5a) (w 0x11cc23781c31216 0x241a00bc0171222 0xaa40a9405581fe 0xf343f884030812))) (q (q (w 0x233448a855503ea 0x22a408086270072 0x6c486831b07fe 0x70c48589211232) (w 0x2f5c3f7406781c6 0x237451483c10127 0x2f242c18bdf0b6e 0x70c485801b1922)) (q (w 0x245c36984f10dc6 0x165404940ff8c3e 0x241a0a9ca290782 0x5245f38909143a) (w 0x44c0a988dd028e 0x245c00d86d301fe 0xffc48581fb0c3e 0x215c35540ff8386)))) (q (q (q (w 0x2f741e68a39075e 0x241c46686db05e2 0x2f9c220810b1212 0x2d1c08981490a92) (w 0x324432c8c2f17c6 0x245c477801b0b7e 0x22f40fd80e30c3e 0x70c1ff86e31216)) (q (w 0xef40de8d52828f 0xecc204819d059e 0x20fc3c1891d104e 0xf3454f862d0fe2) (w 0x23342c085490a6a 0x10b4483810b046e 0x243406a814b17ce 0x38c2e689190036))) (q (q (w 0xffc278890b03f6 0x237412d89090386 0x22f407f8923028e 0xcbc4908067002e) (w 0x1b8c27880ff1246 0x19c45e80171242 0x42e330890681ff 0x19c45e80ff0fc9)) (q (w 0x2f4c292842c80cf 0x19045ef844f0e0e 0x32945b78439056a 0x1b8c00b861f09e2) (w 0x2f7a07fc0671586 0x8b404841478b7a 0x248c65289150d96 0x143c4fa854901fe)))))) (q (q (q (q (q (w 0x187c48b89211232 0x3fe03381c31216 0x24743238bc3155d 0x245c2f686cb0c5a) (w 0x2bba0a4c6f50c3e 0x24442e685c51456 0x10bc0a486c882a7 0x1b7c27a80df0a12)) (q (w 0xbec4388908837b 0x1b243ed890705de 0x13f40a4882f186a 0x10b40258467085e) (w 0x18b40de88dd123a 0x6c0a986df0b82 0x152448881c31216 0x189c48a85ed0c82))) (q (q (w 0x187c48b84b1096e 0x1ee03d8aee82a7 0x144cb843908ce 0x24444778153000b) (w 0x120a9c4b1096e 0x13d403d400591de 0x1ee477850908ce 0x24220dec06f15dd)) (q (w 0x52446e8a971532 0x241c4dd89230b82 0x30d43ed8857112a 0x18b412a891d105e) (w 0x242c00d81bd00ba 0x190425f85830386 0x12dc31389150bda 0x241a0dec61f122e)))) (q (q (q (w 0x1b2461a822d85fe 0x1b7c3168149123a 0x245c2f681c31216 0xde453541498c3e) (w 0x19bc0c18909120e 0x10b40a489230b8a 0x1ec21784fd037a 0x19043658153000a)) (q (w 0x187c4908627122a 0x244403381c31216 0x17342c0854901fe 0x14f45ef84b1096e) (w 0x23d40b64005802e 0x7640fd88bd15e2 0x241c0e1890b11de 0x526301835080f7))) (q (q (w 0x292c4d4850d0d8e 0x328a0a9c9070d52 0x1b1c2868a4b0292 0x54c57741498a0e) (w 0x34f42e089228307 0x30ac48e8909019e 0x245c242842d0c5a 0x1aec0e1890b0c3e)) (q (w 0x13d429688bd0d8e 0x141c2798bdf0a0e 0x5c49080050306 0x1607f891100ce) (w 0x10bc438882f0fb5 0x1b1c17d8b0d1212 0x18b448e8a2d05de 0x152431389150d96))))) (q (q (q (q (w 0x187c48b801b02a6 0x2bbc48381c31216 0xebc22e873e837b 0x142420186c10d8e) (w 0x30d42f8842f0fe2 0x247469e85ed1212 0x7a4313862d122a 0x1c9449186df06f2)) (q (w 0x187c48b88dd037a 0x9de00d81c31216 0x242461584250859 0x233407786c709ea) (w 0x9dc2a485550a0e 0x248c36f852d117a 0x6f41bc86cd0e4a 0x242c00d88dd03d2))) (q (q (w 0x187c48b86d90386 0xb3c53289e081df 0x214420482ad1116 0x17c45cc87f110ae) (w 0x2440dec6cb0c8e 0x10dc5ef89150946 0x24342868acf085e 0x70c48589190036)) (q (w 0x187c48b86d9002e 0x152403380ff1222 0x155446685510a96 0xde40c142779242) (w 0x24440e1890b04ee 0x24842a4806701fe 0x9de55b80c28307 0x2f7c43b80310361)))) (q (q (q (w 0x1434567842d144a 0x22f418381d11236 0x7f40fd807b114e 0x1554466818303b2) (w 0x5c0e1890b0a92 0x3fc488800501de 0x9da0c1c92100ce 0xc1c21688770062)) (q (w 0x1ec0e8850d144a 0x14077891b03b2 0x233449080ff1222 0x229c0fd88bd03ea) (w 0x19c0e1890b03fa 0x275c51e80c280f7 0x69604c81a50526 0x10b40d8cb7b0ce5))) (q (q (w 0x2640d281af02f2 0x7d4466891b08ee 0x1407780ad00f6 0x7ec45e80671242) (w 0x242c0fe88a703b2 0x1ee07f89110386 0x1a543b181b11455 0x1b34535892300f6)) (q (w 0x11dc0c188ef06f2 0x140778909015a 0x233449080ff1222 0x22f4033854303ea) (w 0x7f445381d903f6 0x28aa03dc1c31216 0x1ec483816706b2 0x3fc488800501de))))))) (q (q (q (q (q (q (w 0x229c0ec892100ce 0x242c0fd88bd03fa 0x2b3c5ef407b8386 0x7d4466807b02f3) (w 0x19c00b81c31216 0x59c3be8a2a80f7 0x2e20d2c90702da 0x1424165879b09ea)) (q (w 0x30d43f8842f0812 0x245448e85ed0be2 0x6941bc86270c5a 0x187c48b801b140a) (w 0x6340dd81c31216 0x5c0bc8aef08ee 0x3fc488800501de 0x1ec0c1892100ce))) (q (q (w 0x206c4c98a3e802f 0x119205cc9231542 0x25d45fa81798c8e 0x17ba0d2c1c31216) (w 0x22f4103808108c6 0xb2c3cd852d098a 0x100c20485db075e 0x6c0d287f1107e)) (q (w 0x244407785cd1216 0x24405c86df0d06 0x60c03d81c311ca 0x5c4668067000a) (w 0x248430f891701fe 0x3b40738c188103 0x104408983350f82 0x242467282f10762)))) (q (q (q (w 0x1b642e6854308c6 0x2e436f8a890d06 0x1f6c30f8917119a 0x1f5c20182a9075e) (w 0x1b342c2838d111e 0x243448c80810b16 0x1e6c48880ef040e 0x24400d87f10812)) (q (w 0x60c03d801711ca 0x248403380ff000a 0xe9a05cc1c31216 0x191c32682430f6a) (w 0xf344d28bf501da 0x14b445e80b912ea 0x24343668a890102 0x244448589190036))) (q (q (w 0x70c4728091119a 0x3fc0c1807b002e 0x5e441b407b9242 0x2a1445380818f36) (w 0x241c0e1890b0036 0x2334048807b15de 0x140778183002e 0x248403380ff1222)) (q (w 0x14a4410833e800b 0x241a00bc20b026a 0x18ac48f40679522 0x2e61d0890680f7) (w 0xc12077c245120d 0xc7c4834179860e 0x69619189068307 0x241a0d7c24b120d))))) (q (q (q (q (w 0x41c48341b1868e 0x7461938906820f 0x442121c963120d 0x4244834111860e) (w 0x3de07b89068213 0x241a079c0f3120d 0x40c48340fb81f6 0x43e08789068207)) (q (w 0x241a122c247120d 0xc1c1d6424785f6 0x9de17e89068497 0x241a129c30704a5) (w 0xe8c483428d863a 0xbbe4d489068527 0x241a17ac9b3120d 0x29a448342fb94fa))) (q (q (w 0xbfe1c8890685fb 0x241a182cb11120d 0xe4c483431b9526 0xc7e59b8906863b) (w 0x241a15ec2bd120d 0x2db4483424f849e 0xc9e5ab89068647 0x241a197c847120d)) (q (w 0x2e4c483434796e6 0xd5e4cc890686a3 0x241a1acc9b1120d 0x2d0c483438d97ce) (w 0xe4e4fd89068723 0x241a1d0cb4f120d 0x2e8448343a387da 0xeb64a089068757)))) (q (q (q (w 0x241a128c251120d 0x31d448343ed93e2 0x10f66318906885b 0x241a22ecc85120d) (w 0x3144483446397c2 0x926124890688e7 0x241a24fcc9d120d 0xc1c13e44fd8f66)) (q (w 0x13fe507890684fb 0x241a292c6a7120d 0x2fc448345299652 0x150e64b89068a6b) (w 0x241a2adca23120d 0x279c483458196aa 0x17be4f789068b83 0x241a2f9c9d1120d))) (q (q (w 0x29e4483460399ae 0x17fe2ff89068c13 0x142a330cc0b120d 0x2d7c483450b860e) (w 0x18a631489068cd7 0x10ea339cb4d120d 0x2a3c483443b860e 0x1a2655a89068d0f)) (q (w 0x241a34dc70d120d 0xb94483465b8cb6 0x19e6183867885cb 0x241a192c325120d) (w 0x2d4c48346a79932 0x15062a089068d53 0x241a355c9e9120d 0x86448346c19612)))))) (q (q (q (q (q (w 0x1c1e3dd89068433 0x241a183c30719d5 0x328c483470d9676 0x1d2646589068e5f) (w 0x241a3b1cc9b120d 0x18bc483477d959a 0x57e0af89068c5f 0x241a1cac395120d)) (q (w 0x292c483477f950a 0x1e3e5b589068f0b 0x34e20a4c149120d 0x199430647b38252) (w 0x15ec5ce460d8bda 0x18cc45e457b8ad6 0xd7c30e47b5918a 0x1d14629435f8dbe))) (q (q (w 0x24fa1afc35f12b2 0x1ea3ddc06b117e 0x1cbc1ab47eb8c4e 0x224017819f01d2) (w 0x119a017c0c5052a 0x188c25d894d0ba2 0xbe46c894b005e 0x91c314845f1299)) (q (w 0xd341a783af125e 0xbc45983a919aa 0x1fe43d3884f123e 0x305c17c888f1112) (w 0x1b2c4ea85e50a92 0xdfc4ab894b0c8e 0xbe49a88d903da 0x198c497889311bd)))) (q (q (q (w 0xea4346834d069e 0x191c2f887f110d6 0x24d416988d906fe 0x33844598227033f) (w 0x13cc283429593aa 0x275422fcc1710aa 0x25b433184808ba3 0xd3c26882470636)) (q (w 0x1a943de81bd1032 0x1c3c2ab854f0dea 0x2e64428888b05f2 0x7b41bf86470d96) (w 0x25fc28441bd8bda 0x143423385e10972 0x174425181bd085e 0x17c43f88c4d125e))) (q (q (w 0x83c4758041129a 0x173401782950176 0x24f44a887b50eee 0x252c4ea8ce112ae) (w 0x24d446c837f0fd6 0x2ec638402f86be 0x198c44988328177 0x1a341a7892f075e)) (q (w 0x23ac1d48c4d080a 0x17c40cf87f110d6 0x23640f6837f0c8e 0x2ec459893505a6) (w 0x2ee4a589d519c2 0x2ec01784d308bd 0x255c3f589d50f6a 0x2e644a4402f86be))))) (q (q (q (q (w 0x27fc48f87f1109a 0x10bc32386cb087e 0x24ba05dc9350a1a 0x101462683af18fe) (w 0x23ac2f887f1123e 0x1aec36384db162a 0x1a9c2838d55159e 0x22cc16981f70176)) (q (w 0x275467085730f12 0x1b1c19040bb926a 0xd9c1bc8507033f 0x24d401785730176) (w 0x1fac4a587b50eee 0x76a017c35f12ae 0x2fa41e387d50f06 0x2ee1c280e9092e))) (q (q (w 0x6f605d82e5123d 0x252c365893d12a2 0x894459867b0946 0xd9c1c28350852b) (w 0x2e64428888b0e2a 0x2c2c56d86f5129a 0x10bc14a892f07ae 0x172c2a488d90c8e)) (q (w 0x2c8c4a184d30bd2 0x169c4a586cb0ba2 0xa563a889d519c2 0x19d405d82e50c69) (w 0x1dc45858735125e 0x1ddc5918943052a 0x23644ab893d12a2 0x152433d84a30b4e)))) (q (q (q (w 0x17a411288b30b96 0x11ec47585d109a6 0x33843a8894b0d96 0x6f44a140bb93aa) (w 0x2ec37586e9125e 0x17a42a482251166 0x128c26985cb0cf6 0x11ec46c88eb0ba2)) (q (w 0x1b2c01787510b4e 0x254449e8ce11296 0x27541af87b50eee 0x9dc364402f8fd6) (w 0xfc401740bb8e12 0xa562698bae837b 0x7dc1698a7713fd 0xafc06542e586f2))) (q (q (w 0xafe17f821b056e 0xd461e082d31249 0xd7e26284cf19a5 0x2ee221fc6a512f5) (w 0x16343f9445f8dd2 0xdb61b6837c88f7 0x307c49f80d5005d 0x13c42d5898d1782)) (q (w 0xe0c11d8312805f 0xe0e296894286fb 0x255c269c631123d 0x14f424988548b4f) (w 0x14f62128d1c8927 0xc422e8c4f116dd 0x25d460243118772 0x17a311c6cd1412))))))))) (q (q (q (q (q (q (q (q (w 0x4640ad851d086a 0x16ac670894309c2 0x1bd43a787390b06 0x10d4041405f8d4a) (w 0x20e2d58ce11492 0xb4233802f08b5 0x1a0406382790936 0xc1c041873f191e)) (q (w 0x128c0de84e718e2 0x27fc16788b313c2 0x10402f8957123e 0x55c188892f0dd6) (w 0x1e7430886cd031a 0xaa416583af103a 0x188c3f88403158a 0x18ec37a81ed01d2))) (q (q (w 0x155c2a486fb0df2 0x251437b895b127a 0x1f5c44782f90aaa 0xd3c3578377133e) (w 0x83c3428944805b 0x1d3c4ab89ff1166 0x1fc420183af0736 0x1bd40f680e90c46)) (q (w 0xb447585b30a92 0x15544a286f712b6 0x267c3eb888f05f2 0xb61bb834f0d5e) (w 0x18542178b991295 0x1aec373894d0a0a 0x1bdc366895b005a 0xbe42a487d310a2)))) (q (q (q (w 0x1abc4cf87d7111e 0x270a016c377069e 0x44572802f89e2 0x21843108a868083) (w 0x2532020c04109e2 0x11342d188fb0cb2 0x357c376894c80bf 0x17c5ce408389e2)) (q (w 0x17e27889c30106 0x2ac4041c2370cf1 0x4406b80128553 0x19e408889950a46) (w 0xbc27886b9046e 0x160c27882a90023 0x1a9c54340d78b5a 0x35e2d680d708c6))) (q (q (w 0x31c14f829b0305 0x1af429180510d3a 0x139427b844f0586 0x1d94113893f0537) (w 0x1394316895d0bca 0x118c06b8583005e 0xaa635384f10a0a 0x18343fd88250a5d)) (q (w 0xc46332834d1302 0x2cc4ac88911705 0x16841e58311126a 0x24bc4ab895b11d6) (w 0x143c2e6894b118a 0x2a1c22785230226 0x2f0427b86d10b06 0xaa43bb8a870cb2))))) (q (q (q (q (w 0x118c28286a7085e 0x17c0208c4f09e2 0xaa606b8583005e 0x4455880d50299) (w 0x160c06b82a9060e 0x1a4429340d78082 0x93427b814d18ae 0x11f42d185468553)) (q (w 0x534213899504fe 0x3a0a6c2a90d72 0x9fe22789951632 0x17943b2829b044d) (w 0x8dc01784e512ba 0x17ea14dc4f10a0a 0x2d144a5895919da 0x2be4188c1830472))) (q (q (w 0x9ec1ae8c290e46 0xc420c2c42f030a 0x89c0598af90826 0x18fc13c82bb1072) (w 0xa5416e8a810986 0xa6c0c28547173a 0x9fc28f804b00a2 0x1414088842f029a)) (q (w 0x1af437186e9046e 0x313c27882a90d72 0xbc02f86070082 0x4463440d781ae) (w 0x3544ca80130b46 0x2e017800b0d4e 0x462d68463150d 0x35c00882370221)))) (q (q (q (w 0x9fa005c4f10016 0x1ddc28284270276 0xbc278848501ea 0x1fbc68789348023) (w 0x2c1c4ac87d90166 0x256c47588b31a8a 0x3e4212892f12ae 0x9fc462851f0f12)) (q (w 0x1b8c37485ad005e 0x17c008800b0522 0x135c00740418082 0x17940d086970a8e) (w 0x14402084e512ba 0x13c4227827f0a3e 0x1ae4008800b005e 0x3e421286e3127e))) (q (q (w 0x2a1a020c0110016 0x109407c804109ee 0xbc27880110016 0x134a005c4f10a0e) (w 0x15bc2b180131abe 0x31645c140118016 0x252c4ab895b12b2 0x14242178011129a)) (q (w 0x265437680d5194a 0x13c40098d5f0ba2 0x15bc2b185710a92 0x25f43a640118016) (w 0x213c437860d078a 0x22244458a1b1322 0x31e4365832b1106 0x4e37b86650bda)))))) (q (q (q (q (q (w 0x9c3dd8cfb010d 0x2ba4233862b0586 0x2564009894b086e 0x2544497895712b6) (w 0x128c3bb84f10a1e 0x1b44378894d0ba2 0x357c2d486ed049a 0x1ddc5ce829516c6)) (q (w 0x158c2b8854909e2 0x2e008800b0ade 0x2c008c62d09a5 0x4e1cc83208017) (w 0x59a013c2891789 0xbe1d18b5d020e 0x20bc5c580210f25 0x10632389751462))) (q (q (w 0x69202fc19708d1 0xf2c09340878d7a 0x62c0dc40b38b2a 0x35e3a3839c81ab) (w 0x11c207cc3491ab1 0x2f72078c0fd01e2 0x244207ec2f106ee 0x132a0a6c9430c66)) (q (w 0x2cac57641858fbe 0x68626a8b688317 0x6e619b85751251 0x22126c62d123d) (w 0x2fda004c4f509e6 0x1ac0d0427f80d6 0x250c29688c480d7 0x1de03b8a868343)))) (q (q (q (w 0xa7413f80c70c5e 0xb2c5ed85ff0942 0x12cc453836706ee 0x1a5467b8403080e) (w 0x323c1d78beb07c2 0x6c4778191180e 0x70c48581f50c3e 0xba0c8c683123e)) (q (w 0xddc45e802f840e 0x33dc201852d114e 0x7d400d81911a02 0x64648f81c31216) (w 0x2c4c339879b14a5 0x6c477852d117a 0x1b940e1890b03ea 0x196a13fc191123e))) (q (q (w 0xa2660383af193e 0x100c1b3866115dd 0x248c38b83c1048e 0x7d400d88ef0512) (w 0xa2648f81c31216 0x1ebc22184451735 0x1e0435a889d0a3a 0x4a436c8665165e)) (q (w 0x189c31e42918772 0x301c5ed849d07d6 0x1f143ca82911246 0xdac1bd82d3059a) (w 0x24244af8c2d06ce 0x246446e858f0512 0x7d430f89170036 0x1a0c48f81c31216))))) (q (q (q (q (w 0x6c438687688513 0xa6e10785e48523 0x1f12154c8a7098a 0x51a15dc779074a) (w 0x16d45d841478b6e 0x23bc15a844f16c6 0x2ec429042b596e2 0x2f945058147173a)) (q (w 0x1b8c27888ef16e2 0x1c5c4664147923e 0x70c4858a33071a 0x13c415a42c3923e) (w 0x2b645748914856b 0xad449185950586 0x2c48e8913008e 0x242c30f89170f46))) (q (q (w 0x247c37184f10386 0x341a161c14711ba 0x1e6c627843700d6 0x199456c8bf3122a) (w 0x24744898923008e 0x6c3d1800b056a 0x70c485861f122e 0x309c2c1814711ba)) (q (w 0x13c448f86e30586 0x3fc0058912808f 0x54a023c91f008e 0x61423240ff820e) (w 0x1c9c0e1890b1a02 0x51e48f861f122e 0xebc0f68c37140d 0x1e140868719119a)))) (q (q (q (w 0x187c48b801b0292 0x247c37281c31216 0xa4448a4149848e 0x25d42018aaf075e) (w 0x6c44e88950ff2 0x247c37281c31216 0x2b840334153848e 0xebc0d883630ed2)) (q (w 0x23340f681530e56 0x22f40a485490ae6 0x242c47782470ce6 0x11c48886d90386) (w 0x245c33286f70e16 0x19e48f86e50c3e 0x2d043468d290ed1 0x14c410780ad09b2))) (q (q (w 0x1cac6a088a7075e 0x21bc1d48b8f0e52 0x220c44587f91322 0x1c4425188cd111e) (w 0x6c2a48cfd0ae6 0x1b640e1890b121a 0x199437b80471222 0x1b3448f861f122e)) (q (w 0xaa4345414980ce 0x222c3fc886f13fe 0x5c38788bd111e 0x166c1d783bf0a62) (w 0x2b54394872b1a82 0x70c485890d0036 0x1bdc02389110db2 0x247c30f89170cca))))))) (q (q (q (q (q (q (w 0x51c0a480670d9a 0x25d45c28464802f 0x5e48f8017112a 0x247c033c75f12b9) (w 0x5c126891c828f 0x1e3c26d85e4802f 0x2b3c2b98c55040a 0x5c1ff88e506f2)) (q (w 0x247c0e1890b11de 0xb6c14a40178e16 0x187c0a381498bc6 0x5c491874b0dbe) (w 0x6c0404147923e 0x229c48f81c31216 0x2e54466820f0122 0x15244ce891f1246))) (q (q (w 0x247c00b8923028e 0x307200bc91f1a12 0x248a040c91f0eaa 0x23942f189cb0e96) (w 0x245c00d878909ce 0x24840e1890b0c3e 0x1b7c3a58148828f 0x51c3cd8a131246)) (q (w 0x6c48e80811242 0x24440e1890b0c3e 0x5c46e891f008e 0x19e48f806703b2) (w 0x2061dc812901f9 0x248c48e859f06a1 0x2794490874b0ebe 0xddc0408909165a)))) (q (q (q (w 0x3fc10b88a7119a 0x76403388bd0442 0x1b640e1890b0036 0x187c48b80471222) (w 0x19e00b88dd123e 0xffc47284e31175 0x6c29f84030f36 0x2aac44e87f90782)) (q (w 0x242c49080471222 0x322a0a3c91f0386 0x248c48e814703ca 0x1d543a5875f03ae) (w 0x242c03385e50bce 0x5c46e891f0386 0x2aac1e08c3680cf 0x51c3708922828f))) (q (q (w 0x77400d80471222 0x248448f81c31216 0x15c42b988cd11ca 0x70c00b88dd00ce) (w 0x11c3f24017923e 0x244c5d2800480cf 0xa220a3c91f002e 0x1e8c48e87ef04fe)) (q (w 0x244448f80050dca 0x52600b8913008e 0x2cbc598813511b9 0x24740a48a1b1322) (w 0x187c48b86e50f46 0x1448881c31216 0x2a8403388bd123e 0x244c0a38923008e))))) (q (q (q (q (w 0x6441444149802e 0x245c556889d0ff2 0x248c00289110c3e 0x5c48980471542) (w 0x242c0a381491a02 0xaea0a9c91f0386 0x35344c880ed0476 0x2f5436787ef01f2)) (q (w 0x245463281230256 0x18941bb80fd05e2 0x54c48e875312f2 0x22f40a489091a02) (w 0x51c4918aa100ce 0x243400d891903ea 0x244436c81c31216 0x1430f8917008e))) (q (q (w 0x48e48f80171226 0x248c5c08c7311b9 0x40407f89870e82 0x242c30f891711de) (w 0x18b448e89090afa 0x244c0028123119a 0x70c0238911002e 0x1b7c6ab40ff923e)) (q (w 0x244407f8aee8257 0x3fe00b8913008e 0x5da0a3c91f13ca 0xfc166812706d2) (w 0x1b3c4038bf30782 0x31cc57741498cca 0x2454192814911ba 0x70c485801b1232)))) (q (q (q (w 0x355401c83291542 0x3fc0a38753123a 0x11c488861f122e 0x23342be812b1246) (w 0x5c48980050246 0x247c313891f11de 0xddc01788a6802f 0x1fe44668c6519ee)) (q (w 0x2ab445e889d18e6 0x1c9c1dd852d0b8a 0x187c48b801b11de 0x11c48881c31216) (w 0x242448f80170b06 0x248a017cd4f1226 0xbe48f802f174a 0x954204847b0fdd))) (q (q (w 0x724103833f0f36 0x243c63689230b8a 0x279408288a90e82 0x7d41bb8067117a) (w 0x70c485801b119a 0x245c00b80471222 0x1734017891f0c3e 0x3fc0808aee81ff)) (q (w 0x22f207fc0471222 0x279448f412380ce 0x31ac03783428257 0x19c45e813502d2) (w 0x3fc09587410b8a 0x1b9400b80470c3e 0x19e2e6891f005e 0xe842e286730245)))))) (q (q (q (q (q (w 0x11c47785cd00ce 0xbc3728267002e 0x994489402f923e 0x247c048891f005e) (w 0x202c2898c60805f 0x1d8444e88950fc6 0x1b644918d010dee 0x5c2c180471222)) (q (w 0x187c48b85ed0d96 0x248448f81c31216 0xfc448482f1005e 0x1448989e512f2) (w 0x19e48a891f005e 0x2dd427c8cbd0f35 0x187c48b801b123a 0x340448a80051226))) (q (q (w 0xbc49089230dee 0x22f448f81c31216 0x6e48f862d00ce 0x23745ef825b13a9) (w 0x6c2d985af0b4a 0x244c49080171212 0x279448f802f000a 0x2b0200dc267123e)) (q (w 0x177440b8b8307fe 0x270444a884d123a 0x248c3af81c303ae 0x14489801b0e96) (w 0xbc49080170b06 0x245c02389110db2 0x2452002c91f0c3e 0x3192002c00504ce)))) (q (q (q (w 0x2c402e40178776 0xbe31981c28037 0x1224215404792b6 0x270c18386bb09ea) (w 0x19ec42a8c5f13aa 0xd641418af713b2 0x24042b889af0c26 0x55c1f887010eba)) (q (w 0x1512023c00b008e 0x17343da822307e2 0x1d643ff87ec80cf 0x2bf42b887eb1a7e) (w 0x11c03388c70446 0x1ffc5ce40478eba 0x15c43f58d3f0eb2 0x19e3ae822315fa))) (q (q (w 0xbe033802f1189 0x19e31e8d35082d 0x10dc00286310d0d 0x15c43ae839919d2) (w 0x1c9c03381ac80df 0x274c1948b05008e 0x18c443f87770e0a 0x19e2b8875d08de)) (q (w 0x1f6c5048d050629 0x2bdc1648255066a 0x274c03383670816 0x220443f80e30e0a) (w 0xbc41a580470dae 0xe2c237863300de 0xca458281b9097e 0x18c43bb802f0016))))) (q (q (q (q (w 0x1d742b885cb097a 0x159c21d40678c56 0xa5422b85ea8123 0x18c42b8875d0ffe) (w 0x1c9c3ae80670122 0x2c0178157008e 0x12017c00500de 0x19e164804785ae)) (q (w 0x2202037c65d1739 0x82c3ac40918e8a 0x1434431877c8163 0x1d8c08382ef0066) (w 0xa8c38187228067 0x30c2718ccf053e 0x77404040c38196 0x10f2040c3490dba))) (q (q (w 0x1c8207fc107048e 0x48e38089a104fa 0x1c82095ccb50b91 0x24fa0a3c71f16b6) (w 0x32ec17f85c10eae 0x5263d082471202 0x52466181090e91 0x1bac2f783408293)) (q (w 0x264c5554153848e 0x18cc0024191970a 0x6e61318004835b 0x1caa03fc07f0009) (w 0x1a844f041c38bfa 0x1c043a2871c83af 0x96e4e3872c849b 0x12124c2490009)))) (q (q (q (w 0x3bc0024245848a 0x1b6036800484c7 0x130430b82c7016d 0x4ec49f40b780ba) (w 0x29c49f42678262 0x9fe13b836484fb 0x200a139c2730009 0x67c2934283843e)) (q (w 0x13e09d8169009e 0x1fc435186af14b9 0xf4a0cfc40317ba 0x1b0c190428985ae) (w 0x5b40148a868523 0x2ae4002429f95e2 0x92612482a38446 0x12154c07b1295))) (q (q (w 0x41c12442b58a86 0xe142aa82f88493 0x4ec4f68b208577 0x9d62bb877704ea) (w 0x92413c82530511 0x9d4378892e84f3 0x104c3914275835a 0x15a400742898e3a)) (q (w 0x95405942c38af2 0x18c421989571266 0x1fac4a5828304f2 0x88c4a2896511d6) (w 0x1ba44ad852302d6 0x342bb89ed1642 0x253400281ad0276 0x3613a81ad08b2)))))))) (q (q (q (q (q (q (w 0x2d8a059c577150e 0x113c2788c3d1762 0x344c68a872084eb 0x1b5c68f8a6684f3) (w 0xd0412e82fe8507 0x12163c247154e 0x51441482d7893e 0x1bac1f381b1027e)) (q (w 0x26461980d485b7 0x9fa05cc27b0172 0xa44140882901ba 0xb1c12e80b90486) (w 0x156c2f781530362 0x2c0a05cc8b70dd6 0xd041ef82e101de 0x1405c826100d2))) (q (q (w 0x22e40ee81e5113e 0x1bac0ec824705b6 0x3bc21640b98eee 0x1a2447140d5848e) (w 0x127c54340dd9192 0x1ddc06a831f025e 0x2e600280b90d52 0x4e400a8863139d)) (q (w 0x6c206ac15f025e 0x78437588c907ce 0x238a0afc0b903da 0x17bc13081af01ee) (w 0x26e41198345063e 0x91c0af80050362 0x57e05c81e10dd6 0x9742c080ef05f5)))) (q (q (q (w 0x91c1638aa70682 0x3be00283e70dd6 0x4341c8825d02a5 0x3bc46d8247000a) (w 0x52077c0b903c2 0x23240a2813f05ae 0x7840f6815f01de 0x78446040b98172)) (q (w 0x52077ca5111ce 0x23220a9c82b03ea 0x228a0afc1f503d2 0x232447181f100e6) (w 0x5403988a08467 0x4bc11981dd03ca 0x7640b38af102da 0x41c5f64015820e))) (q (q (w 0xc6c6464015802a 0x59a119c2471a66 0x3540ec801500aa 0x5b400a818d0eee) (w 0x560ec801500aa 0x35641581e911c5 0x244a121cc811635 0x4bc06a81e9093e)) (q (w 0x35600a81350272 0x239c0fa80dd11b9 0x4e4097824301aa 0x235206ac015026a) (w 0x180c6a888ab03e2 0x1cc0148087057a 0x1ddc0ec810302c6 0x20aa039c0d5002a))))) (q (q (q (q (w 0x58c3be82330566 0x1492043c77700aa 0x2f6445540dd8dca 0x1cc04388d503e2) (w 0x541fa81d901aa 0x54e52c81528207 0x7c4455810301e6 0x764473808711aa)) (q (w 0x1cc06a801507ea 0x57c0a98d50810f 0x1cc00a805501e6 0x1ce06a8087024a) (w 0x90c46a80551489 0x1cc0dd81dd03d2 0x560ec801501aa 0x3c0d184e31a49))) (q (q (w 0xcf40268b41039a 0x29c35d86b902fa 0x32341508004801f 0x227c0fd88aa809b) (w 0x7dc0fe88c080e7 0xbec33f8b3e810f 0x3dc17f80991056 0xaf464683dd0212)) (q (w 0x1b9408580dd068a 0x35612388f9128a 0xa8459f8b6105f5 0x156c17f83ad0132) (w 0xd1415e8c8d0212 0x2314372810b01ba 0x91c06a81fb0eee 0x3bc0c680b903b2)))) (q (q (q (w 0x26600a808700e6 0xbfc01484610681 0xc840d28095191a 0x20a437280298636) (w 0x91c3bb88c50ab6 0x42401440d5831a 0x23e44a289030dca 0x51409f80d503f6)) (q (w 0x3bc04380730132 0xa600a81d9048e 0x9605584e70049 0x4fc0a282b7150e) (w 0x25419780c480e7 0x333c0a48109049e 0x1ae4372817d1986 0x2ac03983411a62))) (q (q (w 0xe42039c24707c6 0x1ce0398777048e 0x21e47581e11189 0x540ec8073035a) (w 0x1d2400240738052 0x51409f855b1052 0x5444f81e51172 0x1bca04cc073031a)) (q (w 0x95441888b10ebe 0x187464683670682 0xbf40d78757115a 0x22bc0038109049e) (w 0x4fc30f86e5105a 0x336445988b5028a 0x91c039809903ee 0x12003c0290172)))))) (q (q (q (q (q (w 0x3dc416807384c2 0x1b9406e83450212 0x2e412381f71166 0x1cc2ad4099800e) (w 0x231437280dd068a 0x2e412380990157 0x266003818d002a 0x5405c82470155)) (q (w 0x2a1a055c007031a 0x3dc08480d580e6 0x91c37280dd068a 0x24fa05cc0070172) (w 0x323417f81af0b82 0x24fa06ec90107c6 0x9b44de82b3004a 0x14a419f81490d76))) (q (q (w 0x9638380dd0362 0x34cc00782bf0be5 0x333c02681b1067e 0x240401280a7039e) (w 0x2ac0f080b911d6 0x76401480070132 0x23640f688c4800f 0x960398344801f)) (q (w 0xbea014c7a10009 0x6b4007404d84c6 0x1482003c015000e 0x2e7200ac4f104ea) (w 0x34d204cc5b50b76 0x158c111887513d6 0x2e62de84548157 0xd5206ec4b10925)))) (q (q (q (w 0x15cc3c440ef8402 0x3de38088fe81e7 0xcaa081c3790d35 0x36c06c41098ce2) (w 0x36e36b898081b3 0x2872085c41f1429 0x1b3c40341258692 0x5261bc8622827f)) (q (w 0x3fa019c2490065 0x8340da40ff8fd6 0x57e3698a6e82a7 0x3f20b1c6dd0f65) (w 0xd3c17240fd8692 0xca447888a48347 0x6c616f8004835f 0x120dac2e10009))) (q (q (w 0xba400241cd85ce 0x7861758004839f 0x120f2c2d90009 0x214002420184e2) (w 0x1e603c8004810b 0x1203ac0750009 0x1c4002406980d2 0x83612e800480e3)) (q (w 0x12119c25f0009 0x1b2c020400580fa 0x226c42e815e8083 0x11bc480897080fb) (w 0x1cc3db415f88ee 0x4f40b48947089e 0x131c2c94243810a 0x9761bc8c3a849f))))) (q (q (q (w 0x1b34359830b0be9 0x2140b2425f8c8e 0xd245218d3a84c3 0x280c430853c84db) (w 0x322138c4f10afa 0x2a1a024c0cd0092 0x326257816b0272 0x324253806d150d)) (q (w 0x3213dc5530446 0x52c19f400d80da 0x3d4543414b80e6 0xa46611842484ff) (w 0xa44601856b02fd 0x4bc543417f8ba2 0x4cc096412f8272 0xa861dc8cc8825b))) (w 0x2a1a159c1ad1289 0x15bc00500e2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(2,1122437),(3,100609676443681),(4,14161658060),(5,1843415),(6,7933045813729995841668),(7,1116978479695929377),(8,241),(9,1139516820543406132),(10,1139545960554881186),(11,792320012116377257676275900445),(13,62569216823395208158838919),(14,314474553264218049226603929629),(17,130868728892618215167950853),(18,1107986125593690247),(19,13134604253569890000941),(20,104465886863495),(21,123705931047065),(22,614056042955797040141665804313),(23,139103321989175),(25,990892534208340020),(26,139103321989303),(27,7637744768020833730696),(30,1324087980348203017),(31,4685909879624235917343),(32,69288544861295685473286328869292703773),(33,6378258787859984637345928530744111596724206686380807053262877),(34,886458763679823073326479589383),(35,12953460911),(36,7674638256168252833927),(38,103366375350324),(39,74356870853012241870020660),(41,13134604257418516668452),(42,86321931657268),(45,1108003719927357575),(47,12839492374438441623585),(51,8781519478279179124878),(52,9731907719),(53,113812608000135),(54,10268778631),(55,1139541013222342862),(56,1122439),(57,12282290311),(58,9731907717),(59,80274080735366),(60,10268778629),(61,2031845),(62,15790984946377372188742),(63,10268844169),(64,3210026233041367851037),(65,66498668413960677508685877),(66,1253513),(67,1116979579207557153),(72,9408979020254294057108),(73,11843381721201604542526),(76,140202699579596),(80,389300641935207681905832873525591345864708),(81,309519165776233357734404456468),(85,633893310272011227667870621849),(88,1139543211976679577),(89,7933045813729995849860),(90,131401304367238),(91,40878446666613352337753491002952319111),(92,118211392823431),(93,9408947487359112798260),(97,344406965955945965054546257237442011660420),(100,824246703007793284),(103,38388006967746290789048373),(104,2031718),(105,129660504112334830194294803),(106,100616522317956),(107,1148557006153900205),(108,9076816018191837995155),(109,108505778278839387553194006),(110,136354408931537),(112,122060220391581),(114,231979223474086450316355096172058013672210891461009412),(119,923325345322639495),(120,7563894739682481840262),(121,123709957578897),(123,77078356084380281809150114),(124,314471831225602389870454767636),(125,10000425012),(126,292173496603562474858977927190),(127,100615582826548),(129,801724854700613693),(131,10268876852),(132,4686022490508392587311),(133,3911115110478942609412),(134,10537312308),(135,10000310324),(136,5756068780064155664437),(138,21103644608692608973194863281422131204),(141,122060220391559),(144,11437373172956122243091),(145,348491518001465399547181101263222794846261),(146,314474553264073912597447180310),(147,38387564200851427920691238),(149,38387896287281850947977286),(150,87421443301508),(151,100615582834820),(159,34156213151735781605679149),(160,999917328065093779),(163,77380587633869427754631340),(164,126035128867268016493469716),(165,118210252169351),(166,1753174),(167,7895918115861831000198),(168,963870386419859607),(169,4462608014786254088084278891085960),(175,1117014767808667798),(176,14429905031),(177,309511306356250648310832168991),(187,32038674285319895036256262),(188,837769598262722613),(189,67102393593621030745907342),(190,9224385467181551575197),(191,1148538315932450973),(192,623979815212817127169307402387),(193,103366039732276),(194,38388006967746293205024828),(196,8301967165713808564359),(197,7896026206651404198021),(200,314474553079768619039928582175),(202,673467491848248150193405566990),(207,20771581025887237229109400102475399190),(208,136353804386401),(209,2535588436701712204813492971274257),(210,97867541938228),(213,547232369144430752099806093448),(214,249),(215,1148518522240204950),(216,12953460909),(217,9334899265998446346388),(218,11879686289),(220,15503646887),(222,1148549861475549332),(225,314473646569925404647941079102),(230,12953460881),(231,16174817457),(232,103365100077108),(233,1148557007093506231),(235,4103490942438518049781845644519863777363345452),(237,386578382959305066761281567924922548912145),(240,16174686353),(242,11879702673),(249,106389641527148872808505361),(256,1450149),(262,12282355879),(268,9076662876008936013876),(278,12013690932),(279,1324087980348203014),(280,314471832996706020120186093616),(281,11745419399),(282,1153045214430224529),(283,14765670533),(288,1315079681447600132),(289,1117010917370077337),(290,11074052148),(291,12282388532),(292,12953264180),(293,9298010295745312423989),(294,1148557009039925468),(295,106389641527147772424486943),(296,887312490618208308),(297,1026915284114505781),(301,2576168112700127722386565512773654),(302,11363757335096324431892),(303,107599010140682710992461875),(304,87971199107220),(305,11611185204),(306,16980582625),(307,1117010915356762244),(308,9076838540037728886919),(310,549915581042350186385196155090118658752532),(311,138003139313814),(312,1139547059596484765),(313,96768164659336),(314,1139532765945454754),(315,12550823988),(316,1153060609472446652),(317,123708011634841),(318,9150301213174770294916),(319,84122639843460),(320,102266259734690),(321,314473645684251975288625504278),(322,309519165776233375327597371445),(323,11363446580124563382292),(324,9335178530961013350561),(325,3434483559903664782047502201150416448374669332),(326,103914923008052),(327,130870204740245898366582796),(328,13825712261),(329,139100905906228),(330,15101280465),(333,8302034753246813479057),(335,743181909715222674),(336,287221736372633977464543240212),(337,123708011389076),(340,2031716),(341,8194863516362811662360588050694197),(342,7261894955399552817959096472166432),(344,1657386790648406055),(345,1835104),(346,9076667382909312974900),(347,1196169),(348,105016045478050),(349,14020088505352818434077),(352,1080995317645164711),(353,139103053660295),(354,77380661434359819607441570),(362,7464206541842064321423802859110416),(369,140204713058509),(374,1711436585126035507),(375,120960373170228),(378,9408979012007419551796),(379,38387674912839417496821815),(380,1711436585126035516),(381,103366375276596),(386,118210654576692),(387,702645114753835061),(393,309519165776233357734605922340),(395,77078356084376432981581986),(397,97868145918004),(398,1139514621251829812),(400,103366039601204),(401,139102315061300),(402,1139542662422175796),(403,968361341596360756),(408,93695551342177711003418671),(415,104465886920854),(419,1148557009845149748),(425,93696104726487173115076630),(427,14093951028),(428,1148557007965921332),(431,614071458125209349542170599505),(432,77078356066364783519350943),(438,15089999660526313381934),(442,67128589932964404224782481017440477216),(446,37783101291044110783127597),(449,136353803935769),(452,172882219891467661308025227170367893020711),(456,801736402056486964),(457,9445872513899069415476),(458,77380661164097658315481140),(459,106115556941876),(460,139101174472756),(466,1720444882952609847),(467,119687567288493311217205314),(468,96718677764131257143500817),(469,120960708747316),(473,96718677547955176494858271),(475,3568273057008844520987282489614879135558271005),(482,1720444884026351671),(484,9113547359708362563741),(486,126035128795207673676472340),(487,140202430685341),(495,1148522920622260386),(500,1040449724644516002),(502,9445872513898734166068),(503,96718751334929271772938265),(508,87421711753366),(520,93091900066591641499508756),(525,9445746381771072995481),(528,178125984538628),(529,13208377720165559361615),(530,14765236357),(532,115759332993862430590492697),(542,8412517022467934552116),(543,1612356293946564646),(547,140202162249863),(548,118211392823449),(553,77380661434351572800250018),(557,1035945575865442438),(558,84672462872628),(559,1148539965200187542),(561,14429495348),(566,15053020595190753755202),(569,120960708714548),(570,932334193106534532),(572,262472305979671133941301526556),(576,77078245444448234050519202),(578,14765203589),(583,126941195970631135958433804),(586,77380587633869427754893521),(587,287228385538451353318900047892),(592,131957302001805),(594,1657386792527716423),(596,8195039304452853096163089016373292),(598,314474552821352054828417941533),(599,87971199082632),(602,62569032400989367489888392),(613,14093884498193834369086),(622,1148554260596318343),(631,93091014645394101443641389),(636,38388006967746293205024816),(637,9076816019291618295955),(638,135802303840308),(639,1139511321576022068),(645,5071211535724672334564730135298101),(652,314470925933374893678213390389),(653,13208364209366274596947),(657,122060220711062),(666,633902378470167539337678536756),(669,129661795582611912733114394),(670,1117013664404250758),(671,314470018648552225717470101535),(672,13154541620),(674,1148557009844699232),(678,13758603417),(681,123708011389061),(686,1040432131183157383),(687,307041169708493860410606764060),(688,307041169708493862060008423452),(690,626472622134718654160500687036),(694,1139547059999326365),(699,118207768846472),(701,14832746653),(703,15385327715191205191781),(712,9408807857625299656851),(723,2031728),(732,1148554259388268703),(737,1008928926440464542),(740,13208440776058035019846),(741,1153045214564942031),(744,17114521807),(760,15385251158945677746236),(761,135802303709236),(763,38387564232372776082063408),(765,13134644792563807584292),(768,720660062951161872),(770,13758783636),(772,16979828788),(777,140204712665245),(780,1010196854899879905402200621122),(781,262463237744553761983627837444),(795,279807395833728110513388732462),(796,61146779985817524438604509915531132972),(798,1080994217999302828),(800,15436906723),(801,1148555905367113890),(808,4612235513113841639501),(810,1148554259388358860),(811,136349710696585),(815,1153045213557809305),(816,103366039642164),(820,13208377720165357772847),(821,77380587498725151291490356),(823,100615985537171),(827,1076474674043977864),(828,5756068781163868618805),(830,122060220711091),(839,2292184664665230442980263334379552),(841,309520675531379683284700364822),(847,314471831225602389870454898708),(848,13577312605488041173069),(851,14765154356),(853,12617670708),(856,2292174748148151892795913272614918),(859,127243944051482240049889330),(864,1148524020133584948),(905,11843381719552337100862),(907,4685909879623765975069),(914,4686035998006323879967),(919,116009483796532),(920,314470018906806646048475709472),(921,14020088508101261893661),(925,1153061708313116862),(926,96717644530288698027540505),(929,77078356160951921304895650),(939,103366039478324),(940,139104395993248),(945,100616321048628),(951,1751936540138848260),(952,16845930644),(953,1751958533056086060),(954,11437373174605322559519),(955,163),(957,1842008532686258180),(959,716156463324733492),(962,14765039668),(963,1445717610041311280),(966,3252489),(967,120960373202996),(968,9998612718994336612418),(971,3481873),(972,14352044320389790793794),(975,93391585744695292663595016),(978,1715933587817988144),(979,3547421),(980,3383583),(982,19608019637851744244579809760379093014),(983,3547423),(988,3252519),(990,14499618272979467206722),(991,12876304794493026664514),(992,1783483730447679532),(993,14942340130748496445506),(995,1842030525603495980),(996,124826092304153396034289690),(997,32039338435667140194697220),(999,67102725648525156399890567),(1000,26296534923593984560586777),(1003,3547445),(1004,3383607),(1006,20771337599837721755952508793843449885),(1007,14130777986341253455932),(1009,3547447),(1011,126035128804232467466305562),(1012,4504923412821537818381296363627434114575237140),(1013,229),(1017,15237582624166085640230),(1020,3547457),(1023,1153060608935755995),(1024,14020088505353087230043),(1028,2292167330481480409862809315434521),(1029,126035018231867610875183154),(1030,3219805),(1031,14610298737421724516418),(1032,77380587633869427754893522),(1033,3318105),(1034,3318109),(1035,38388006967746293205286972),(1037,14093884498193834369118),(1039,1657386792661942317),(1041,3514711),(1043,96718677692073663508422681),(1047,15385147569556373078084),(1048,38388006967746293205008422),(1050,38387453493340096380002329),(1051,309517654212968338040381743121),(1053,1139534411655708806),(1056,14905541226988472623148),(1058,3514721),(1062,3416421),(1063,3449189),(1064,3481957),(1066,136354073264332),(1068,3449191),(1069,3481959),(1072,118211594346631),(1074,15237582624166085443646),(1075,1116993323170717828),(1078,292188005484523999757662027814),(1079,3481969),(1084,1148541615004549255),(1085,13577312604388260847633),(1086,1153061709319733421),(1087,77380587633869427754893516),(1088,9445872508401713160340),(1090,114362497958021),(1091,2576175538829464527169595507990557),(1097,9408969986661927780404),(1106,9408663734191759048854),(1119,114362498031749),(1127,7748321630426986422324),(1128,9297978754048064987190),(1129,1135030266232430748),(1136,5645379301272462032926),(1142,8265145769249180598430),(1145,1148522920622260288),(1147,140752589529248),(1150,66497672316802844511502468),(1154,9408979020254294057170),(1171,77380661164105355031191705),(1176,9298194926832661831741),(1177,7932847631706153353351),(1179,141295700901952),(1180,139105067081924),(1181,2352920464364654436887582388551712),(1183,136349240836228),(1191,9445881521099733975103),(1193,8117414157133615865989),(1194,14093884496544365289527),(1199,96716463916146683877253149),(1200,76473782579684604398510133),(1203,314474553079768621790184005663),(1204,869298643609600052),(1205,66498188942734347585355909),(1206,287236245327382477558554165316),(1209,14093884498192760234015),(1210,3416445),(1211,14056855885013754445856),(1214,911231467592139176660731445293),(1215,1153061708313116883),(1218,16846127252),(1220,93694961032856553415680031),(1221,1153061709319864540),(1223,140202162249881),(1224,3383679),(1229,38388006967746293205008432),(1231,93091900048575593386844185),(1233,869282149525799048),(1235,1148557007965921468),(1237,1116981224716894238),(1238,3121473),(1239,140204712927420),(1242,1148518521434792086),(1243,1490998),(1244,1148518522240098454),(1247,127008023134358),(1250,126034501646439364973199365),(1252,14093884498192558989367),(1254,67),(1255,123708212748441),(1258,15101173908),(1261,38387896287284599861264464),(1262,16979828869),(1263,136349710721076),(1264,262470492037476332793191841836),(1265,14765670469),(1269,1153045214363123871),(1270,968383332164452484),(1273,9445881489758954447001),(1274,14765711508),(1275,1148522370866495638),(1276,1107989974219931795),(1278,139654620700759),(1279,96718234826097957221376017),(1280,14647106643980540108804),(1284,3416373),(1285,1108003719927292039),(1286,13758603411),(1288,28317776302992558027903688022739890441053253287940),(1291,314474553190503135476223541328),(1292,1013396238090027144),(1293,3383655),(1295,116010759012502),(1296,9335052421375286984858),(1299,9408924968811085684889),(1303,703187724824897537175839735820),(1306,14020088509751603200059),(1307,309521886043610281053641711636),(1309,3121509),(1312,13758603412),(1315,106113140965521),(1318,487303957775049238012145820516508590522412),(1319,87971467567237),(1322,9445881522749001547998),(1323,141304224686144),(1325,93091568025198314727579684),(1327,15385147569556372815908),(1328,1139531116677685405),(1329,93696104744499372399837215),(1331,93696104730988573517619222),(1333,2576175539736011340463570250334263),(1334,309521886338924824917369618461),(1336,2352920464969264934159934936055828),(1338,2535603292888877994092713793224736),(1341,77077212197062438848536726),(1345,314473646274732437080545615910),(1347,9798992004),(1348,309520072839492420532810653728),(1349,279807093454717276362448961568),(1350,1139532766213562525),(1354,8117414155484079988869),(1357,633901773896658352168423358624),(1358,8117414157133750182035),(1361,1126035161940942995),(1362,1148557008100139191),(1365,14093884498192089227295),(1366,14093884491596093440062),(1367,14020088513050473963612),(1369,14020088513050473570349),(1373,96718234826099057001496593),(1375,87971199107219),(1377,14430011540),(1379,9335169480326216687641),(1380,2535581005434108737882547498123296),(1381,2576145825245690521095919175467039),(1383,14698127508),(1386,14093884496544566927454),(1387,2150128559605231334346751075393563),(1388,314470925933374897526839713823),(1390,2064508),(1391,1153054010859167904),(1395,1117010917370028164),(1397,8154397738164504699016),(1401,14093884498192089145375),(1402,287236245327382478658266857508),(1403,1139516821281816738),(1405,314474552120375780576875241497),(1407,118208238657671),(1408,9445881516150522241184),(1411,11437553313092724842521),(1413,9445881521098123124919),(1415,1153060609606557853),(1419,28317776302989068642133190450579977017154502541316),(1423,314474552120375782776435367961),(1424,135254360244374),(1426,2576145825245948775514051426123793),(1427,13208400242012121243686),(1429,963870386419851397),(1431,115457101755155196991250463),(1432,945894395627069980082441085022),(1433,123314603042287727034376258),(1436,15237582624166085640254),(1444,14094114949),(1445,314474553264303625318252920892),(1448,87971467567240),(1452,633902378470248625024578281678),(1457,981902929958592674),(1459,33615953909756782696645977944067175188302676811820),(1460,936862535100989575),(1463,140202162667727),(1464,16980263117),(1467,1117015317564457119),(1468,1139547059596484767),(1470,9408979023552426025150),(1473,13134644792563942072388),(1474,14020097521898996146236),(1476,4237311749177297981555786200275051154778791982),(1477,14020088509750529450013),(1478,1117010915759415428),(1480,1148557009039663292),(1483,68009751991578509574258824),(1484,13134604257418516668484),(1486,14631420108),(1487,120960709066900),(1489,15385147566807593812028),(1492,15503909014),(1493,4219246330294658315468693994274948),(1494,118207567093831),(1497,21104030014092485154350856367713730626),(1498,9298167939327006572692),(1499,16980353230),(1501,14905446628856175190060),(1502,9150553446643297149060),(1503,124826276771579287373799446),(1507,1013430876330262687),(1508,1108003719927685270),(1509,609133602644441514852582883474),(1510,231),(1512,108505446021268330798006310),(1513,140202431144086),(1516,716156463458975889),(1518,2393485284176568275008928950255638),(1524,93091900066591091609247764),(1526,1013410532143866004),(1527,2576145825245948874594892160344089),(1530,14020088505352482988085),(1532,86441664383096057816621070),(1533,32039153918684608174850087),(1535,13208400238163494838351),(1536,13577312605488510771217),(1540,7637744759774295195784),(1542,14094540948),(1543,87971198992517),(1544,10738671749),(1545,1108005919286091926),(1547,136354543149262),(1549,10537312390),(1552,87971601784967),(1554,87971199090821),(1555,1108007568553951367),(1558,96717644530285399425548319),(1566,16980304077),(1567,139102315061401),(1568,139102650605721),(1569,1153060607593439420),(1570,138003609215111),(1574,11806208974138932191257),(1575,15369732311),(1578,14765236371),(1581,1153061706366836926),(1582,8117297063543438516372),(1586,96717644530288698296041501),(1587,1004416529646256264),(1589,10268885125),(1591,123708816695429),(1592,16644120592),(1593,1139499776838181017),(1596,14020097521898996146268),(1597,1040435979809603750),(1598,13134604254669603110948),(1603,1013431975908999325),(1604,968377283910877236),(1606,860288145685758111),(1615,96716463925153882997776413),(1616,72846082459332233862955144),(1619,38388006967746293205090369),(1620,136349240860804),(1622,5192923331761425220952177470046368),(1624,96718234826099057001693231),(1625,1117016417612955807),(1627,1013431976714248337),(1628,314474553079768624539298619423),(1631,136354877857879),(1632,7637834838364650610821),(1633,1116993323573371012),(1634,1116979575516307485),(1635,136353804632183),(1637,8080394567646874599564),(1638,1116980129031184516),(1639,1117016417277452433),(1640,1116971876787429407),(1642,2535581005434108737882547497992209),(1647,7637744768021773295752),(1648,1148554259522642124),(1651,2576128482599459764189059174686726),(1655,9150670551779823460556),(1656,13023973340269412933726),(1658,13577312605487772336145),(1659,96718234970215894479208465),(1660,881448370804920226186556514355),(1661,932334193576419462),(1663,9445881522749001294014),(1665,11437661439067005837365),(1669,93091014604860055328366597),(1671,96718751551107551914565649),(1672,15100780677),(1673,139104865722574),(1674,139105067270350),(1675,136354474942489),(1676,93091568025199964062130196),(1680,507587455961990950708201242668),(1683,140202162446495),(1685,118209782145156),(1686,15100780691),(1687,16980336836),(1688,116011228913830),(1690,1144019320927789214),(1691,711652309847171095),(1696,14093884491596093415511),(1697,9445872513900076605650),(1699,10537181277),(1700,124826276857168574034927678),(1701,13577312605488510672941),(1706,14765236358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8aa15ec2450ec5 0xafe0b4816700fe 0xb1e227804b1641 0x3216bc06d11c1) (w 0x2192006c00309e2 0xb664c88aad175a 0x1fba16dcc0f0191 0xa0216ec4071a92)) (q (w 0xf7c180833f041a 0xc0c06a42df914a 0x346206ac9b9136a 0x8ec2fa42e186e2) (w 0x9ca11dc6cd0ca6 0xf5c0a542e58472 0x2ce5a480b28297 0x2edc2da806f1315))) (q (q (w 0x2042037c31701ee 0x13c438081d3176e 0xe3c28540f780de 0x21fc4c587210932) (w 0xe52173c70106b2 0x88c20e42e9844a 0x2ac5808b9c85d7 0x106c56f835b0496)) (q (w 0x88c3bb892705d6 0x2e72055c1cf0492 0xa5217ec9eb0b62 0xbfe2f485e70ac6) (w 0xbfc2d785a51739 0x1e4543430191ee 0x1a4139406d80da 0xa4c026407980e6)))) (q (q (q (w 0x26c0548b9c809b 0x2e72024c0490196 0x12602484e309b2 0x2e72054c1330169) (w 0x4dc1308bd301e2 0x2d63bb8449088e 0x33d2022c0450c35 0x293c06440f185a6)) (q (w 0xe4a064c217010a 0xae413941338e02 0x8ec58b42b98676 0x2d60ff80b48477) (w 0x4ca126c65d0499 0x13c64441338e8a 0x13e23981070e36 0x1ba461e80990029))) (q (q (w 0x1a403b40158eee 0x149c2bb89ec80d3 0x13c409e808518d6 0x2663a38b5880ef) (w 0x1b2429580df02f1 0x295432083d10972 0x1c0418b874716fa 0x37e3bb84f10dd2)) (q (w 0x114a09ec25304e5 0x2d8a0bcc7770e8e 0xa440bf89ed141a 0x262129c7770ba2) (w 0x414543409981be 0x1bc32082e681bf 0xb8c2bc874702f2 0x5e63bb84f10dd2))))) (q (q (q (q (w 0x3de3bb874701ed 0xb9e69589f9150d 0xc0e27881071819 0x1c8a07bc0f702f1) (w 0xb8c32a41798d86 0xb8e3bb86e90e86 0xa0a185c01512b5 0x31141dd81130b06)) (q (w 0x27b449786f504de 0x35541388c551022 0x2314278807b13ba 0x1c9c3b587771882) (w 0x152400883118616 0xc5e0d685cd07ea 0x8dc5bb82751779 0x1c5c4758275987a))) (q (q (w 0x13c446c82e312b6 0x2d8c5de431f8eee 0x1ec61e87ff0657 0x1c5c3b588eb046e) (w 0xfd418f830b0e4e 0x1ddc27888d90b9a 0x362185c3170a92 0x30f46278b9d0c82)) (q (w 0x13c433c81111792 0x4460d6830a81b3 0x5fc29e8a4110a9 0x1ddc27884dd16de) (w 0x23642a4895b0617 0xc5e08889590aaa 0x452049c093104d 0x3e4092809301d6)))) (q (q (q (w 0x1b341bc83bb0dae 0x19bc543409383f6 0x2314049892f10c2 0x23ac2128b8d07f2) (w 0x25442a483170e4a 0x155446c8551127a 0x24e088895909e2 0x2b9c07182a1125d)) (q (w 0x5fc42a8b211482 0x256c3748b6f04a6 0x1ddc278803f03d2 0x256c40b894c81d7) (w 0x2e342c185bf1752 0x252c07588eb01c2 0x24c4ab807b084a 0x15541bc86cd11b2))) (q (q (w 0x24e088854912b2 0xec4167801f01c9 0x10241988a5b04ba 0x1fe43f187d7104e) (w 0xd3c17886cd06f2 0x24e0d68092803f 0xb62070c5b71739 0x3961dd87d91a06)) (q (w 0x2a1a075c7130805 0x2145278aff095e 0x24c00589448223 0x2545434093835a) (w 0x1a410d80370092 0x33404d8b9c8093 0x1a410d8ccf0092 0x1a604185068093)))))) (q (q (q (q (q (w 0x20e36986650385 0x193c55982870f49 0x1b0c16087368137 0x362066c9f7067e) (w 0x27d4282823707d2 0x3663bb86f109e2 0x23ac08983cb0505 0x9e450584bf1266)) (q (w 0x14f462282c700b6 0x9c44978ac70b9e 0x1ae41cf84f10a92 0x24c49a8b0f0dea) (w 0x496138892e822b 0x25ac5cf41c38696 0xcaa10dcc1b150e 0x2a7410d8003187a))) (q (q (w 0xe7c2a4820314c2 0x1bfc14540038eee 0x1f6c141866d1412 0x2c1c08b83cb106a) (w 0x9c4071892f05e2 0xc475859513ea 0x1c2c4a889350a92 0x45452b8957031a)) (q (w 0x252c3678093128a 0x9d2001c1c300f6 0xc5208ac77709e2 0x1f6c3d68a090326) (w 0x1b5c58381170796 0x24ba0c9c0e905e2 0x16540c980d981b2 0x7bc2a4811511d6)))) (q (q (q (w 0x252c367800311b2 0x6b44a288c500f6 0x6e43f9894c8327 0xd2c06c41c384aa) (w 0x231400185490326 0x3dc43f4003835a 0x1c04171806f80de 0x1524001895b126e)) (q (w 0x1c2c0d68093126a 0x276c4a640038eee 0x1ec4a58647179a 0x256437b85d50b9e) (w 0x6b44a2800312ae 0x25403a815281ef 0x54e3bb820312a6 0x236207bc01101ed))) (q (q (w 0xc4ac85551a8e 0x117a0c9c1ad128a 0x80c5c68a870f9e 0x86e2df83db0b22) (w 0x1ba40a583d705cd 0xaac1e18a668297 0x45c1a587c313c2 0x271417087ca84bb)) (q (w 0x25b4439886b0fae 0x202412e86670d16 0x38c2f686db06fa 0x191c5e68a41129a) (w 0x1ec0bf894b10aa 0xbc41a585d516de 0x86c475814b125e 0x24c49a89570326))))) (q (q (q (q (w 0x1b34462893d12a2 0x155446c854b0aa2 0x2514001895909e2 0x1ddc0d680f712b6) (w 0x155418588d88327 0x15244a2800312b2 0x6b407b895b0326 0xbc01a892e8007)) (q (w 0xe0058002805f 0x141c11b800d04fd 0x24d4001854909e2 0x26fa001c1ad0126) (w 0x252a006c4f100d2 0xaec3238035989e 0x23aa049c7d7111e 0x3de3328835022a))) (q (q (w 0x256c49b870100dd 0x25344ab83f501ee 0x231406c87770e16 0x2fa2037c00d128a) (w 0x24e1c280e90126 0xc2878bb30069 0x52a01ac93d12a2 0x13c401a895b046e)) (q (w 0x255c049892f129a 0x2514006806f12b2 0x262006c8c511b2 0x207c0eb40358b76) (w 0x26444378669078a 0x19943e687d31436 0x19a4526406f8bda 0x2d9c53340938db6)))) (q (q (q (w 0x217c50d87e310d2 0xc541c0836f0126 0xd2c17880e900de 0x17b436786650db6) (w 0x1bf467885da80df 0x119c262806f0b0e 0x148c00284390226 0x1ec5b18bbd1296)) (q (w 0x199441a88eb0b7a 0x143c194803512b6 0x7bc49e89510006 0x1ddc2518957129a) (w 0x3740028884806b 0x2d8c5e4852115ce 0x15e401a892f0de2 0x23642788569176e))) (q (q (w 0x344a288c50eee 0x5d43cc4005979a 0x349c3fe88eb049e 0x2e0c497848b0842) (w 0x21145f48a2f033a 0x22343eb87a7109e 0xaec11f888f1112 0x2ecc32380a312b6)) (q (w 0x143c4a6807b1296 0x7bc49e89510006 0x2f34006c38501d2 0x2364002803592b2) (w 0x164ab8945118a 0x15f44ab80f71299 0x2f344a2861312b6 0x1d425a406f824a))))))) (q (q (q (q (q (q (w 0x2b40ea8b8d012a 0x231203ac1cd0406 0x252a037c00500de 0xc287807b1766) (w 0x25344ab893d12a2 0x25140378959179a 0x54c03a857a8133 0x22cc2df83db0436)) (q (w 0x1d60f181f911d6 0x21bc1a988010c71 0x210c3f18975079a 0x13142ed8849107e) (w 0x44c0718ca908ce 0x290421a8a0d0b06 0x2c84323837d08fe 0x252c14888550a42))) (q (q (w 0x5fc03d8b6f04a6 0x24f400184f100ea 0x1b6c374834b12ae 0x25640028777129a) (w 0x256c462894500de 0x148203acbcd0132 0x29044ad865504a6 0x21844a58c1b1766)) (q (w 0xc28784f100f6 0x1bc44ab893d12a2 0x1d44978bcd129a 0x2514002806f12b2) (w 0x15f418840058022 0x7c068406f926a 0x25643238bf5111e 0xc03d894b00de)))) (q (q (q (w 0x23140fd893d12a2 0x2514002893512ae 0x2de40068958803f 0x23ac49788c5179a) (w 0x1b3c0fd871701f2 0x3a41bb807b1296 0x5401a400d918a 0x255c462800d12b6)) (q (w 0xa142178ac2801b 0x218460d8bcd129a 0x1bc00f8959125e 0xc4ab800d11b2) (w 0x252c2788005126a 0x16008894500f6 0x1042006cc131739 0xe14074834b0f3e))) (q (q (w 0xd63bb8280803f 0x25a2037c7770c85 0x1ddc1ef40758eee 0x28e3bb8af68133) (w 0x20ea06cc7770639 0x1ddc23a40f78eee 0x4563bb839081f3 0x1202092c77716c5)) (q (w 0x1ddc646414b8eee 0x5fe3bb866a82a7 0x31720c9c77718e5 0x1ddc1b0419d8eee) (w 0x78e3bb88fc83af 0x33ea0fcc7770589 0x1ddc01542038eee 0x86e3bb89ec8057))))) (q (q (q (q (w 0xae2019c7770065 0x1ddc17442378eee 0x9763bb82b484a7 0x1da138c77705bd) (w 0x2c00240778eee 0x9d607a806c800b 0x24d404284f10165 0x1fbc00b40b3800a)) (q (w 0x5e1bb834901ca 0x257c072c9ad17e9 0x263c4ac88eb0c8e 0x252c00b895b002a) (w 0xddc4ab800300f6 0x561a4894d000a 0x1da00bc5bb02bd 0x2cc00a892f0de2))) (q (q (w 0x2f3400288d9128a 0x256200ac0110016 0x90c49780cf1882 0x256c0598015000a) (w 0x643bd407792ae 0x162405f80bd08da 0x176c12c811f037e 0x21145318333049e)) (q (w 0x1fd43fb87d90f2e 0xb4c67b84cf0fde 0x7a436d834905e2 0x84c08840198772) (w 0x215423f80191166 0x24f4001801717a6 0x90c49780b312a2 0x2562001c005002a)))) (q (q (q (w 0x2a5401b856d0d26 0xb2c4598213012a 0xd9c3f78c2d19ee 0x99c1998bdd0fb2) (w 0x7a41dc80030226 0xd2436d80b511d6 0x90c059892f05e2 0x255c0028015010a)) (q (w 0x444a2894d00ee 0xc10b81108007 0xe5e68005002a 0xa002c0b901f1) (w 0x121c4b64003835a 0x562af8561091a 0x5e4ac802f1a2d 0x24d446280031286))) (q (q (w 0xde00183828033 0x1f5c170809b13c1 0x1de3668b89111e 0x1dc41882a71335) (w 0x1bdc23c80e9070a 0x25b203bc6470cca 0x1da04ac4870906 0x17b404a8951127a)) (q (w 0x1b344ad86650c8e 0x110c2cd812a80ef 0x33e4405409b8dee 0x350440b8895109a) (w 0x26c03b85970a72 0x1ec4a586470bda 0x1b34001894313fa 0xdc068895b0dee)))))) (q (q (q (q (q (w 0xde4ab8019118a 0xebc6988069067d 0xe14418818504aa 0x254449e8479031a) (w 0x23141a5892f0a92 0x25400189430136 0x1b3433286470bda 0xc4a188c50a5a)) (q (w 0xc24405406992b6 0x14e46a08817112a 0x252c2f680690b2e 0xc4a189fd00f6) (w 0x3444ad86f70d9a 0xde4ab8019006e 0x252034c7bf0ab1 0x16340344077891a))) (q (q (w 0x3a43f440958a6e 0x1f0c03481f506ee 0x1b3c03b834f002a 0x17c4068818802b) (w 0x1cf420081f709a2 0xefc16682ad0562 0x21bc1798b2702ee 0x11143fc880b10b2)) (q (w 0x227444a88971132 0x1bf429c8d410256 0xd3c04a8bef002a 0x1b3c2f68077027e) (w 0x20542ac40158cca 0x1bfc44c84a90a5a 0x108c2cd812b10b6 0x1dc00a846b0886)))) (q (q (q (w 0x252c36785ed027e 0x2f344a6866500f6 0x250c4fe8951127a 0x564ad88c50006) (w 0x22cc29682351289 0x2e1444787f913fe 0x23ac2a4807b1296 0xd3c4ad8379163e)) (q (w 0x1c2c3b380031286 0xdc00a88c507ea 0x139c14d401592ae 0x167c4a288eb0ae2) (w 0xa5201bc5830b1a 0x23ac1028c87151a 0x160c2c6859f128a 0xb4c266868e80bf))) (q (q (w 0x32cc14d406983ee 0x21b4673873080ef 0x17b41a781f705a6 0x49a04ac665027e) (w 0x21c1e0853f0d62 0x22cc273807711d6 0xb4c16e40b3812a 0x1f0c459800f1082)) (q (w 0x24f42cd803700be 0xde03d894b12a2 0xed450d842313c1 0x27fc59287ef077e) (w 0x11142e440b583ee 0x225c1668859045e 0x134455681270bee 0x1f0c3dc88191082))))) (q (q (q (q (w 0x2f6332880f0f7a 0x1f5c28e81590629 0x217c41186af0d5a 0x110c211807d0256) (w 0x24f401b80b5017a 0x1b3c1a789fd12a2 0x23142968665027e 0x1ec4a5895b0a32)) (q (w 0xc4a18bcd129a 0x23ac2148b2e806f 0x1a445984e700ee 0x199401b847f0c92) (w 0xd3c4ad8bcd129a 0xacc2b8807b1296 0xc4a188c50a5a 0x25842518d14806f))) (q (q (w 0x2541ba86450f86 0x27f44a8893d03ee 0xda403d894b069e 0x256c1bb88d900be) (w 0x1da034c0031286 0x110c56c88eb01de 0x1a445980bd09ce 0x252c09f8951127a)) (q (w 0x17c2b8866500f6 0x250c4ad837711b2 0x2ca034c0390006 0xe4034847f0c92) (w 0xddc46c805f1aaa 0xacc2b8803706d2 0x252c09f852d0a32 0x19944fe895100f6)))) (q (q (q (w 0x250c4ac8bcd129a 0xd3c4ad89570006 0x32c201bc8c50032 0x258202fc177077e) (w 0x191421785651272 0x23640298c7d0afa 0x17c1b38377061a 0x2c9c405844505e6)) (q (w 0x1b3c2f6813f0256 0x213442c807b1296 0x227444a88970ff2 0x165c2768d4117de) (w 0xfd41a780370dfa 0x2f344a686650032 0x255c462895112b2 0xc4a189fd12b6))) (q (q (w 0xde010810a8033 0x285c5c180530ca2 0x1ec4a586470bda 0x206c2cd86f712a2) (w 0x220c4448991109e 0x17e36680031286 0x17c034cc790551 0x256c00a801901a2)) (q (w 0x25d4034405f92ae 0x34402f8d41112a 0x6400a80031286 0x68200ac95712b6) (w 0x5c49a40198006 0x8ea00bc0031286 0xf0c3ec885101a6 0x1843e687d30faa)))))))) (q (q (q (q (q (q (q (w 0xe1400f899f092e 0x38c40488d91166 0x7644d5821d044a 0x25143a88301037a) (w 0x1ec4a585ed0a5a 0x24d44ab8951127a 0x1b3408e834b05e2 0xc4a180d1002e)) (q (w 0x33200bc8c5002a 0x1b0c4fb401f8b5e 0x7c3a883d71616 0x84410e8307029e) (w 0x25143a88301037a 0x34430380030032 0x24bc375893507ae 0x236200bc015002e))) (q (q (w 0x68c01688b301e6 0x252c0718647146e 0x23ac2d9807b037a 0x256436683790fa2) (w 0x23ac0eb8d42803f 0x26bc2b883670fa2 0xc4a187010e8a 0x23144a1892f003e)) (q (w 0xc00b801512ae 0x220200fc019128a 0x48c1268a9b034e 0x21f40fc809919c2) (w 0x1c043a289af0ae2 0x251400b83f5179a 0x5400f86eb0032 0xb4c02488b2805b)))) (q (q (q (w 0x305a024c9570596 0x17e10785e50356 0x17a034c7870811 0x1114031405f8b66) (w 0x17b4189860f047e 0xf45e6894d197e 0xb3c3e0878d0f72 0x100c204815b077a)) (q (w 0x23ac04381190766 0x1e7442b84e700be 0x5244598c710fe2 0x252c07186470346) (w 0x1b341bc807b037a 0x7c194802d12b2 0x544ab894312a2 0xc00b88c5069e))) (q (q (w 0x560088019128a 0x106200bc44b0035 0x8241ed80470146 0x23ac00cc74713e6) (w 0x6e2c6858f12b6 0x184c00c8cc511b1 0x5b40828ccc803f 0x6ca016c2091346)) (q (w 0x23640808215073e 0x704211816f15ae 0x1ebc42c86a112fa 0x225c12b884b10d2) (w 0x19940938d49113a 0x24f44a685ed155a 0xb5201ec3cb12a2 0x14442ec81e705ee))))) (q (q (q (q (w 0x216443785c9007a 0x49c44b889904ae 0x25342f68aad0cca 0x255c4a883cb179a) (w 0x6c03d894b0d9e 0x21401688eb1286 0x5449a800312b2 0x1aec2e18b7c80c7)) (q (w 0x269c408887f0816 0x192c14740778e02 0x2840c7830f004e 0x1ea436781c11312) (w 0x112013c0ed0fb2 0x2e642fc864b061e 0x33fc35d8509085e 0x3b401383af0786))) (q (q (w 0x21340ed80e301ce 0x176c424883f0f4e 0x133c03b85491a26 0x254449e821f1166) (w 0x23ac36785cd002a 0x256430988d905e2 0xc4a184230fb2 0x252c2f68a1b0cd2)) (q (w 0x1404233402792ae 0x28a022c811092a 0x2bac6568c5b07b2 0x1640228d130af2) (w 0x12bc0b6818b127e 0x1c04016807b02d6 0x20f40f9404592b2 0x1dc01388b30a92)))) (q (q (q (w 0x2f344a68045043e 0x24dc309801f11b2 0x1734194806312b6 0x250c00d807b12ae) (w 0xc4ac8085005a 0x219a00fc015126a 0x2cc41d78d311692 0x286c4c88d490386)) (q (w 0x80a013c07b1296 0x1ae43618d15004a 0x1214144886703c6 0x7cc34585490c8a) (w 0x87c46c88b3099e 0x21a441e8085042a 0x6c3328027004b 0x9e042892f05b6))) (q (q (w 0x2a940e988ed00ed 0xb6c013895b126e 0x7c4978bcd129a 0x24d42e68085005a) (w 0x1ec00a89571286 0x2da00fc00312b2 0x1574228826b0d8a 0x78c43380f5127e)) (q (w 0x7a02cc6ef090a 0x6c401a401f8022 0xaec267897680c7 0x87c46c88b30aaa) (w 0x1de00a81d9042a 0x22426280c51165 0x211451785db03e6 0xaec447888d0f4e)))))) (q (q (q (q (q (w 0x2364028855503be 0x12bc071810102aa 0x1dc0b682db02d6 0x252c47586470b1e) (w 0x250c00a807b005a 0x5403bc0850006 0x24d403b895680fb 0x7e0088015003e)) (q (w 0x4a449780d704e1 0x2564089801911d6 0x2ab44c8802480ef 0x255c4a683af0cca) (w 0x1cc0088bcd067e 0x3d4094893f125e 0x31ac0b4816b11d6 0x1dc00d802d12b6))) (q (q (w 0x44c001894312b2 0x1f400dc015010a 0x7e00f89350b4e 0x29ec39f80a902f5) (w 0x1bc01a88d90792 0x73402381b1070a 0xd9c00c841512b2 0x24d41ed80150412)) (q (w 0x16342c7895b11d6 0x7c00189430b06 0x3d4082827c8033 0xb2012cbd903aa) (w 0xb649a8015010a 0x253201ecbcd0079 0x25644a18bcd004e 0x9e49a80150006)))) (q (q (q (w 0x6445981e70079 0x1b3c4a1802d11d6 0xc4ac807b1296 0x9c49a80150036) (w 0x4f200dc95712b6 0x10540aa8d3500ae 0x734523818b095e 0x9c194801b043e)) (q (w 0x7c1b38935010a 0x1ec00a802d12ae 0x7ca00dc95b0006 0xce445987e1108a) (w 0x105c12a821f075e 0x255c0428273008a 0x269c2a4861311b2 0x1c040a38297053a))) (q (q (w 0x331c4978b9100f6 0x25643a3827903a6 0x24bc1788129126a 0x6c3a3827903a6) (w 0xd9c49a801512b2 0x640018943003e 0x2d4200cc02d11d6 0x236449a8215010a)) (q (w 0x5400f8019070a 0xbc402140198022 0x6e36783bb0692 0x4042a6898510fd) (w 0x252c00d88d90afa 0x24f44ab876b00f6 0x27f42e6801512a2 0x256c2c6801907ea))))) (q (q (q (q (w 0x44001894312b2 0x29ac2eb80ea8037 0x6c36683790dee 0x644fe83490776) (w 0xc4a1895b0b1a 0x7e07a80de8037 0x27740f14027814e 0x592016c57d0202)) (q (w 0x4d433781010cae 0x288442a403d83fe 0x744ac82c316e2 0x287c1d781c9038e) (w 0x24fc0398017067e 0x31ac0b4816b01ea 0x250c2c689fd010a 0x1c5c47581350006))) (q (q (w 0x24bc00a895b0032 0x1a644b040178036 0x30fc62189850ed6 0xfc4ac83670afa) (w 0xf408088eb0e4a 0x6c497801711b2 0xfd42e6801512b6 0x13bc5dd40178032)) (q (w 0x1fc45008a0901fa 0x7d41db83a70f86 0x162c2c2834905e2 0x1f0c076826c8037) (w 0xddc36782f10036 0x34200dc58b0b0a 0x1a200ec0e71422 0x245a4403d8692)))) (q (q (q (w 0x81c0128ccd19be 0xf416582d31166 0x11fc32480fd075e 0x160c00d85170ba6) (w 0x24bc4a18951127a 0x252c00a8003198e 0x641bb895700f6 0x1dbc3c580648037)) (q (w 0x6540cc80c10076 0x211418a85db01ce 0x1fdc11f8a090f2e 0x102449d87f10fea) (w 0xd2417882d3099e 0x16e2012c3770d9e 0xebc06581d509be 0x38c00f8a71014e))) (q (q (w 0x344c242819d199a 0xd24178801719be 0x1ec4a586cf0032 0x180201dc015040e) (w 0x1fc4504831501c6 0xbc401d82cb0812 0x252c36780190692 0x81c04281bb00f6)) (q (w 0x7201dc0151166 0x1f5c63283151a16 0xaec44787f90fc6 0x25642aa86471512) (w 0xddc00d80250076 0x250c0ab8951127a 0x24bc1a482f10006 0x1ec4a586cf0032))))))) (q (q (q (q (q (q (w 0x6e00a808512ae 0xebc39d8c5b0ced 0x44c66686930872 0x25643b685b910aa) (w 0x15340ff83cf04c2 0x6c46c81010326 0x5c1fa85cd010a 0xc663892f0032)) (q (w 0x12840db401b802a 0xd9c0b7857d0aca 0x2f743d689590202 0xee4094816311b2) (w 0x6c475858f0102 0x250c1fa85cd002a 0xd241788003198e 0x4403d8019125e))) (q (q (w 0x7600f816c8037 0x215466684391981 0x4042a683cf04c2 0x7a445988d911d6) (w 0x6c0ec81fd03ea 0x6e00b8019002a 0x9609a8c6b01a9 0x23ac00d8017002a)) (q (w 0xee00189430b1e 0xd1414e829902f1 0x7c0da807300f2 0x121443381e304e2) (w 0x1aa01ec0850dd6 0x31a01fc01f0a06 0x12dc0a581b5012e 0x219c45f84b90976)))) (q (q (q (w 0x344c26a803f02d2 0xf63808085007a 0x9401e802d0455 0x1f22016c08505b6) (w 0x2ccc56b86f909da 0x176c1de87c70992 0x211464f83b3049e 0x223c441888d0ff2)) (q (w 0xf62aa82bb1512 0x1214204854901c9 0x5a4459886705a6 0xf446c81010426) (w 0xc4a18951127a 0x9447586cf0076 0xde404282db03b2 0x6c01689590c8e))) (q (q (w 0x173400c83f5002e 0x1ec4a58957002a 0xc6411c8078807b 0x38c00f81b504be) (w 0xde436782bf04e2 0x21416d80250456 0x2224427888f0fae 0x256432388d90576)) (q (w 0xfd400b801b005a 0x252c00a85cd0032 0x2f3422d403f80f6 0x4e424288bf11a6) (w 0x176c262803f10ce 0x155415d888d108a 0xec00188d90456 0x21416d81d9004a))))) (q (q (q (q (w 0x6c01689590c8e 0x173400c83f5002e 0x1ec4a58957002a 0x25dc5fa4025807a) (w 0x219c26784850a92 0x40410981691166 0xb44ac8647004a 0x173404282db03b2)) (q (w 0x6c00c801707ea 0x252c00a803b12ae 0x59a00bc01100f6 0x6ec66682d7003e) (w 0x24d44a285530446 0x6e3ef8af28033 0x256c012c7510601 0x23ac3f5894b0036))) (q (q (w 0x24bc00189430032 0xe144ab80150446 0x251449a802f12b2 0xa8a00dc8d9002e) (w 0xb64a289350202 0x6e00a80170036 0xee2cc81750fcd 0xd6c12580191a69)) (q (w 0x73c175802f0836 0x251400a801b0eca 0xbc0558935002e 0x251400a801b0eca) (w 0x540168935002e 0x23dc42a4019802e 0x6e10589eb0cbe 0xb4c45980a70185)))) (q (q (q (w 0x38c00f869f0596 0x1d9c2b8819d090a 0x1fac4a586cf0036 0x23ac105837712ae) (w 0xfd44a188d90102 0x5c4a280150006 0x6400a808512b6 0x5243f8401b925e)) (q (w 0x22cc13083a901c6 0xd242428cb7199a 0x24bc04088eb0416 0x252c32380031286) (w 0x5400b89450fd6 0x62400e402d92ae 0x2142d9802d182e 0x23ac105854512b2))) (q (q (w 0x250c49788d90102 0x6c4a280030032 0x338200dc015002e 0x762f385eb0922) (w 0xb66968acf0091 0x25640798cd102c5 0xc4a1854519c2 0x542a682170692)) (q (w 0x12a201ec017128a 0x167c29983a51026 0x2274277803d12b6 0x1dd43ed87e31412) (w 0x28644a58ccd11d6 0x250c4a887eb1a22 0x5c4a2801502ae 0xc4ab834905e2)))))) (q (q (q (q (q (w 0x6400a801b010a 0x9c0b3401b925e 0x82c0f0807f1942 0x2b7c4f58cee804f) (w 0xf6105874f144e 0x72c0568c170bc9 0x78403f8ca1004e 0x12b40f888b309d2)) (q (w 0x2c44ac803d12b6 0x6449789510416 0x5400b89450036 0x9c04088ea804f) (w 0x24bc00c80031286 0x332c67785e4804f 0x85c63780311966 0xc608089cf0ae6))) (q (q (w 0x333450c8d2d00d9 0x5400b89450062 0x256c3a7801c8063 0x1dd43f1889d1556) (w 0x1d644ac803111d6 0x236410b8573139e 0x540018943004e 0x644978017128a)) (q (w 0x9d416d40198036 0x16200dc20b17da 0x2b2c4ac894d0ae2 0xb4c0ec88eb0322) (w 0x7616d82211166 0x1b1c43e8867035d 0x15c44828745090a 0x278c5d140278fd6)))) (q (q (q (w 0x101466a87f10a92 0x1cc50f833f075e 0xb6c0ec8169003e 0x7e32382d3010a) (w 0x17843b8894f19a9 0x121421c8ce10a92 0x7c433815d18de 0x256c375802712b2)) (q (w 0x8841bb88b3003a 0xb6c4a5893503b2 0x250c3f5827b0036 0x236404289570006) (w 0x6400b89450192 0x24d2001c011002a 0xa00ac959005e 0x1ac5ce4003835a))) (q (q (w 0x14b415940179a5e 0x6e0a28a868033 0x18a00ec20d0681 0x18dc600401f808e) (w 0x23dc17e402793c2 0x16f4070402f85fe 0xf62a886188063 0x2e72017c211005d)) (q (w 0x2f1c4c2800902fa 0x9201fc57313aa 0x81401f4043843a 0x2e40a08a86807f) (w 0x2edc21c81250b7a 0x13c44fa85090ad2 0x4dc224800c808b 0x11661e8044801b))))) (q (q (q (q (w 0x24ba024cb8d11d5 0x153c01d4059869a 0x3ec0d2403b89da 0x94a031c003045a) (w 0x15ea032c0030ea2 0x13c43c78327000a 0x15cc3c740058006 0xc0c1406b8006)) (q (w 0x1be00181a480db 0x74203bc0030641 0xc08640798006 0x1f600180fa80f7) (w 0x8b203fc003021d 0xc12040818006 0x25600182468113 0xa3204bc00304ed))) (q (q (w 0xc1cc40a18006 0x2a600182928147 0xbd2055c00305dd 0xc4ef40ad8006) (w 0x2ce00182fa8163 0xc1203ac00300e9 0xc18d40b58006 0x2e600180d8816f)) (q (w 0x224a05ec0030645 0xc1a340bf8006 0x30e00181148183 0xeaa062c0030ead) (w 0xc12840c98006 0x33600183ec8197 0x1172067c0030879 0xc23140d38006)))) (q (q (q (w 0x35e001835681ab 0x13f206cc00308e5 0xc27f40df8006 0x396001853481c3) (w 0x5fa073c0030be5 0xc19240e98006 0x3b6001866081d7 0x233a077c0030d4d)) (q (w 0xc2a040f38006 0x3e600186aa81eb 0x86207dc0030d81 0xc39740fd8006) (w 0x41600186088203 0x1dfa083c003020d 0xc02a410d8006 0x43e001878480ab))) (q (q (w 0x102088c003072d 0xc05d40418006 0x45600182488177 0x912009c0030025) (w 0xc003411f8006 0xce0018032800f 0x98a07fc00301fd 0xc02641238006)) (q (w 0x496001825c809b 0x13a094c0030579 0xc181404f8006 0xe00181328257) (w 0x30440968abf150d 0x44403b412d9842 0x1abc5e8843e8223 0x4b2099c6d71506))))))))) (q (q (q (q (q (q (q (w 0x1b5c49741358416 0x35408d8a868273 0x3435e80ce8237 0x1fac083812b026e) (w 0x1606a8004801b 0x30f403e80310235 0x1b2c5364031808a 0xc446c89590dee)) (q (w 0x1163f5894b000a 0x31607c80c5150d 0x33e03e807f150d 0x1be03f811f00dd) (w 0x83403980b90189 0x2540268153067e 0x1f40a180fc809b 0x2540b0806f150e))) (q (q (w 0x6a4073407d8de2 0x309207ec1671792 0x4c40658a870352 0x13c42bd80fd0276) (w 0x2d605a80d9020e 0x3415f80d504cd 0x364628107016a 0xd4c0e284ab0125)) (q (w 0x36c44e87e30f5e 0x19942f68aad15b2 0xeec4a58951129a 0xb3c09c8bcd0fd6) (w 0x1fbc62681fb07de 0x45c1a68595177e 0xd3402288eb125e 0x169c49783bb001a)))) (q (q (q (w 0x1f449a82b31286 0x1d6c31e400d9286 0x1fac05180cd0e46 0x140c6338bb6808b) (w 0x39c06f8123008a 0xadc590852304de 0x35405180f90436 0xd425e806680fb)) (q (w 0x1c0c3828c450b8e 0x48c1394045808a 0x8a420a40678362 0x140c01a8017008e) (w 0x19f462280e706ca 0x86c27881151796 0x2a1c03e805700ce 0x15a40c382b701aa))) (q (q (w 0x5e01880a301f2 0x25c10082c90069 0x119c281801300f2 0x2edc00b84b1097a) (w 0x14410d8031008a 0x2a1c03e805700ce 0x28c07c82b701aa 0x5e08f80788027)) (q (w 0x1bc40b081250189 0x1fc00b4045812a 0x1ec0884017950e 0x5e07c8016808f) (w 0x32e202bc4f10179 0x1406488eb0a92 0x122002c7eb1296 0x25344c88ba912e6))))) (q (q (q (q (w 0x15545578bb31106 0x24bc2d3800511b2 0x252c4a8893d008a 0x3406a89590dee) (w 0x163f58943128a 0x176c4a68b391079 0x10342a4835f179a 0x28c0a38723081e)) (q (w 0x1263f58957075e 0x18dc4a684cf13b5 0x31c15282691166 0x128c258817502e6) (w 0x311412d801f07e6 0x1afc37a87051a2a 0x2744ab80490d72 0xebc69a80110c7a))) (q (q (w 0x4e402880710226 0x11400b807d0026 0x28c4a5893d0e4e 0x23640f78c3d01aa) (w 0xc4475859500ae 0x1fac4a28115118a 0x6b400680051286 0x4bc02682be800b)) (q (w 0x8341f1833e801b 0xc60d685a68027 0x2312022c0190009 0x1400c8049822a) (w 0x2940ba879080af 0x43447581c50382 0x108c35080f11166 0x22643d7885910de)))) (q (q (q (w 0x96412b889d112e 0x16343328127155a 0x7d44a883bb139a 0x2140b4811301a2) (w 0x231408382a9126a 0x2b7408288d90062 0x32022c045000a 0x231456e810701c2)) (q (w 0x114497809500de 0x3ca006c0050032 0x25d40818c790d8e 0x27241dd88951696) (w 0x1b2c2c686d5126a 0x6446282a90c8e 0x360068031000a 0x24bc094812f01fd))) (q (q (w 0x1400c800d118a 0xacc0d68057035a 0xfa006c00b000b 0x6c009403f80f6) (w 0x25403780c30cde 0x11613381688037 0x5a006c00d0299 0x33c07b405780ea)) (q (w 0x136661804c80cf 0xdfc03b807b11b1 0x604069407586ce 0x5c0678a87016e) (w 0x12449a407d80de 0x13e41fe81848093 0xfec4cd407f8062 0x1fc1fb803100fe)))))) (q (q (q (q (q (w 0x1dcc3d8808880ff 0x1b1c03540898042 0x65c4b34047808e 0x24e0068031110e) (w 0x28e3f581ad1295 0x2f344598b251299 0x3b414f83670442 0x1b1c080859f03ba)) (q (w 0x4d405580ef11d6 0x231446c83bb0162 0xc41328105125e 0x2960028571001a) (w 0x227404f87af17f1 0x5442cf8b2f00ba 0x34287803111d6 0x2e5a02ec92f02ae))) (q (q (w 0xb2c45980a709ce 0x14543f787311a1e 0xeec00680051a92 0x110402e80310cca) (w 0x4cc06d860b04aa 0x28c36a86650bda 0x3ac007811d0776 0x19c0ab80310d06)) (q (w 0x1fac002800d125e 0x1c45e6894d00b2 0x14052826500ce 0x2064010800080bb) (w 0x13440908b830bea 0xb4c32887e3109a 0x13e4041889d112a 0x142e683bb12aa)))) (q (q (q (w 0x26c32386cb0dee 0x11142f6807f0cca 0x60068031194e 0x2b7405189cd136e) (w 0x644474407f80ba 0x230c01581351262 0x2b7400680310c3e 0x221c497409f800a)) (q (w 0xac47588d903ba 0x3401888c5026a 0x1402e8add0146 0x29403f809e814b) (w 0x2bea03fc05d0146 0x343418005005a 0x23aa016c07b0062 0xb6002802d007e))) (q (q (w 0x2364007837f14e9 0x24bc02c83bb005a 0x2b7432386cb0dee 0x55c051803100ba) (w 0x28ec5c2402d80fe 0x1dc11c83670bf6 0x14343638101085e 0xc42b9807b00d6)) (q (w 0x7b40cf403f800a 0x41a688d71262 0x3436a83bb023a 0x60188add0c8e) (w 0x266c65383890309 0x2344496892b1062 0xb430f803f0002 0xc402e8add00fe))))) (q (q (q (q (w 0x605189cd001a 0x1456e82650029 0x8c40448af4805b 0x10201fc0310cca) (w 0x20c44a86510fba 0xb2c20a83af0996 0xdcc1c389ab007e 0x142e683670126)) (q (w 0x1b2c49a8951139a 0x17b4006809b0c8e 0x1bdc018894b0212 0x1fac4978001005a) (w 0x286c28d86b6807f 0x20c44418889065a 0xfc5c28185102e 0x1b5401886650bda))) (q (q (w 0x1b2c49786f7001a 0x1fac000802d1296 0x24d402388d901a2 0x60d680050002) (w 0x352c5fd402d8066 0x5d40b982af0c6e 0x1ebc43781c1038a 0x49c44e88990886)) (q (w 0x25343328b2f15b2 0x24f44a883290062 0x41446c80071296 0x46400a83c10b3e) (w 0x23ac2b8802d118a 0x404a806f009a 0x1fac006800515ba 0xebc0c24005979a)))) (q (q (q (w 0x2f3403e894d0052 0x644475801b1986 0x3401883f500ea 0x1bc002870b1296) (w 0x1e3f58001012a 0xd9c44a857f0165 0x1bdc000881715aa 0xc400286470d96)) (q (w 0x5a002c7eb1296 0x4c02b401b824a 0x23ac1ea8cc30052 0x2f344a680050b3e) (w 0x1bc0068007126a 0x60d68001012a 0x1954364804f01c9 0x13c409586e90e02))) (q (q (w 0xfd40a6895b118a 0x1fac00086070c82 0x2edc0f28c08800b 0x48c0558035013a) (w 0x14436380970c0a 0x41400b80ed00f2 0x10d40044007810a 0x2c468980ab0a1a)) (q (w 0x13540578baa801b 0x2a40f2800d08de 0x8ac59580070172 0xfd4042816d057e) (w 0x41400280b10a1e 0x2314058895b0122 0x1fac56e85a70d06 0x40406b40058002))))))) (q (q (q (q (q (q (w 0x2140b48ccd023e 0x1446280078162 0x250c0608958800b 0x12006c00112b6) (w 0x89a006c00d0a5a 0x8cc0eb827303ca 0x3a40508071120a 0x19c0018301015a)) (q (w 0x15c44d781bd0e8a 0xfd4008800d128a 0x25644ad800502ae 0x112001c0010fd6) (w 0x2314042810701aa 0x15ec06440059286 0x2ed404084fa801b 0x4e0678a870a0e))) (q (q (w 0x191c08983b9033d 0x111c4ab8b2111d6 0xdfc00984dd089e 0x25140fd800d11b2) (w 0x2c06a84f10ba2 0x256c4a186e90e16 0xc30386410002 0x1b6c00280590552)) (q (w 0x67a002c7eb125e 0x4b2014c9570c8e 0xdb2016c8c503fe 0x17c450d803d0cd2) (w 0x128c43588691516 0x191c43d82d3099e 0x2b3c2a68957173a 0x84c2c788b30022)))) (q (q (q (w 0x5b415988eb03b2 0x273402a802b005a 0x1400182a90bda 0x2314042892f12a2) (w 0x176c2648ad68057 0x1eac41f81c1049e 0x2b2416682cf0be2 0x15542c7801112ae)) (q (w 0x254400282a9139a 0xc01588d906fe 0x5a4089816d03b2 0x23ac1dc8085020e) (w 0xb649788c5000e 0x22cc2f887f11575 0xacc008822112ae 0x23ac0ec83b9005a))) (q (q (w 0xaa4083800702da 0xdfc4628085125e 0x1e001802b11b2 0xae03d80110379) (w 0x21c1dc80110051 0xac46c837f11d6 0xda014c00112b6 0x2e8c2668bff0a9e)) (q (w 0x1a441b8a1b14be 0x27fc16987ef0fe2 0xb6323837f0bda 0xb445984e700bd) (w 0x255c0de80cf00e2 0x2364014800f0022 0xc15480190056 0x256c4a88607197e))))) (q (q (q (q (w 0x1c08e805902ae 0xe0008005125e 0x1654380bf1545 0x1bac04a83e50039) (w 0x1bac0678004800f 0x48c11b80b2800b 0xd141a0804b0132 0x1bc061800500e6)) (q (w 0x1600386eb012a 0x181c320800312b6 0x3443f5800107ea 0x1e2e8800c8007) (w 0x1b4543804b046d 0xa006c09500c6 0x44ad4003835a 0x108c01b80528003))) (q (q (w 0x119a007c6471706 0xadc10d8c2701ba 0xd9c07a8505002e 0x25d441782f9085e) (w 0x191c06a86e909e2 0x252c00080c112b2 0x16c17240118fd6 0x4c029801f00e2)) (q (w 0x24d4320894d0176 0x1ba400384f10006 0x256432386cb01aa 0x1fac4a580010182) (w 0x1ccc1278d20802f 0x195433488011716 0x20fc42b888b11d6 0x444288447184e)))) (q (q (q (w 0x253400b80130bda 0x7bc2aa8bcd0c82 0x256446c86cb0c8e 0x30400386e901aa) (w 0x25442e6800109e2 0x1fac00180491296 0xc4024892f0706 0x102003c9cd0006)) (q (w 0x123a008c9750e66 0x19342ab808f099a 0x19a42ab80108027 0x5e2f6884d001e) (w 0x13ac2ce84a50a39 0x15242ab85050216 0xf1c19c4019885e 0x6400882ed04ae))) (q (q (w 0x286c3f1882310d2 0x8400b885f10ba 0x21343238b8300a6 0x22008c03b12ea) (w 0x11fc28288790b96 0x265c1800f085e 0x21e4217897f0a09 0x2784331847f0026)) (q (w 0x222c3998b8b004e 0x108c0048851109e 0x2abc29d888c8013 0x13b437c81750b32) (w 0x3bc0048a86802f 0xdcc51a4009821e 0x20742a78018803b 0x2da460b401990d6)))))) (q (q (q (q (w 0x6400b80090bbe 0x191c3658951085e 0x215c00589431296 0x66a004c7eb10d6) (w 0xe1c046877b02e2 0x5a00cc9e108da 0x7400c40178a9e 0x213c3d3888b0026)) (q (w 0x245c1885310a2 0xe432386cb12a2 0x250c42b8423002e 0x263f5894b0016) (w 0x1b2c5c18431001d 0x4c11e89e0801f 0xa3a009c08b0046 0x844f0838705a2))) (q (q (w 0x222c00e80130862 0x3c4298851109e 0x19a4004808b00c2 0x17b400888570846) (w 0x191c3658951139a 0x331c03288b303d6 0x24bc3a8802f1a6e 0x6f4067807101c6)) (q (w 0x5c02481570d06 0x944d5800b1286 0x449a804311b2 0xc0038945002a) (w 0x25343f585a71296 0x48c0064007979a 0x6e463d834511e6 0x25403786eb0006)))) (q (w 0x1407d801a8007 0x1c37580030c82 0xd687eb0002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h44 h60 h64 h92 h100 h106 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720664 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3641,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z805,(R Z1628 u64 64),(R u116 Z2580 116)⟩,⟨⟨(R u100 Z185 100),Z3868,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1906 37),Z2855⟩,⟨⟨(R u106 Z498 106),(R Z4012 u60 60),(R u106 Z498 106),(R u106 Z498 106)⟩,(R u121 Z1274 121),(R u106 Z2152 106),(R u121 Z3132 121)⟩,⟨Z656,Z1517,Z2379,Z3333⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,(R u1 Z45 1),(R u1 Z45 1)⟩,Z821,(R u37 (R u1 Z1672 1) 37),(R u116 Z2682 116)⟩,⟨⟨Z305,Z3896,Z305,Z305⟩,(R u85 Z1111 85),(R u101 Z1941 101),(R u57 Z2915 57)⟩,⟨⟨Z525,(R Z4032 u20 20),Z525,Z525⟩,(R (R Z1337 u92 92) u122 122),(R Z2217 u108 108),(R Z3207 u122 122)⟩,⟨Z698,Z1543,Z2402,Z3441⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z904 u20 20),Z1765,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z379,Z3931,Z379,Z379⟩,(R u85 Z1168 85),(R u101 Z2000 101),(R u121 Z2940 121)⟩,⟨⟨Z551,Z4102,Z551,Z551⟩,(R Z1389 u92 92),(R u101 Z2311 101),Z3291⟩,⟨Z747,Z1563,Z2428,Z3521⟩⟩,⟨⟨⟨Z152,Z3816,Z152,Z152⟩,Z970,(R u116 (R u100 Z1856 100) 116),Z2802⟩,⟨⟨Z455,Z3966,Z455,Z455⟩,Z1220,Z2051,(R u121 Z3027 121)⟩,⟨Z602,(R u85 Z1487 85),(R Z2355 u42 42),Z3308⟩,⟨Z783,Z1595,Z2477,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R u65 Z23 65),(R u65 Z23 65)⟩,Z809,(R Z1632 u64 64),Z2610⟩,⟨⟨Z247,Z3876,Z247,Z247⟩,(R u21 Z1080 21),(R u37 Z1911 37),Z2875⟩,⟨⟨Z502,(R Z4018 u20 20),Z502,Z502⟩,Z1289,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3144 121)⟩,⟨(R Z669 u69 69),Z1524,Z2386,Z3341⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3727,(R u65 Z64 65),(R u65 Z64 65)⟩,Z825,(R u101 (R u65 Z1698 65) 101),(R u116 Z2688 116)⟩,⟨⟨Z333,Z3905,Z333,Z333⟩,(R u21 Z1131 21),(R u37 Z1970 37),(R u57 Z2922 57)⟩,⟨⟨Z531,Z4055,Z531,Z531⟩,Z1341,(R Z2221 u108 108),(R Z3232 u64 64)⟩,⟨Z713,Z1548,Z2413,Z3460⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,Z924,(R u100 Z1796 100),Z2765⟩,⟨⟨Z403,Z3940,Z403,Z403⟩,Z1180,Z2025,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z557,Z4144,Z557,Z557⟩,Z1395,Z2329,Z3295⟩,⟨Z760,Z1571,Z2433,Z3534⟩⟩,⟨⟨⟨Z173,Z3826,Z173,Z173⟩,Z981,(R u37 Z1875 37),Z2813⟩,⟨⟨Z471,Z3974,Z471,Z471⟩,Z1226,Z2057,(R u121 Z3037 121)⟩,⟨(R (R Z615 u92 92) u108 108),Z1501,(R u106 Z2361 106),Z3314⟩,⟨Z787,Z1599,(R Z2486 u108 108),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3666,(R u65 Z31 65),(R u65 Z31 65)⟩,Z813,Z1646,(R Z2619 u52 52)⟩,⟨⟨Z264,Z3880,Z264,Z264⟩,(R u85 Z1103 85),(R u101 Z1932 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z506,(R Z4024 u20 20),Z506,Z506⟩,Z1309,(R u44 Z2172 44),(R Z3181 u64 64)⟩,⟨Z678,Z1532,Z2390,Z3384⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R u65 Z862 65) 85),Z1731,(R u116 (R u100 Z2692 100) 116)⟩,⟨⟨Z344,Z3914,Z344,Z344⟩,(R u21 Z1142 21),(R u101 Z1986 101),(R u57 Z2926 57)⟩,⟨⟨Z542,Z4063,Z542,Z542⟩,Z1363,(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u60 60),(R Z3236 u64 64)⟩,⟨Z719,Z1554,Z2417,Z3488⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3780,(R u65 Z125 65),(R u65 Z125 65)⟩,Z932,(R u100 Z1801 100),Z2770⟩,⟨⟨(R u1 Z411 1),Z3945,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1198,(R Z2033 u36 36),Z2999⟩,⟨⟨Z561,(R Z4156 u60 60),Z561,Z561⟩,(R (R Z1420 u20 20) u60 60),Z2343,Z3300⟩,⟨Z773,Z1583,Z2437,Z3566⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3830,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u116 Z1028 116),(R u101 Z1890 101),Z2824⟩,⟨⟨Z486,Z3986,Z486,Z486⟩,(R u57 Z1239 57),(R u121 (R u106 Z2093 106) 121),(R u121 Z3041 121)⟩,⟨Z619,Z1507,(R u106 Z2367 106),Z3318⟩,⟨Z791,Z1604,Z2560,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3690,(R u1 Z36 1),(R u1 Z36 1)⟩,Z817,(R Z1655 u92 92),(R u116 Z2675 116)⟩,⟨⟨Z287,Z3884,Z287,Z287⟩,(R u85 Z1107 85),(R u101 Z1937 101),(R u116 Z2896 116)⟩,⟨⟨Z519,(R Z4028 u20 20),Z519,Z519⟩,Z1313,(R u44 Z2179 44),Z3187⟩,⟨Z689,Z1539,Z2395,Z3408⟩⟩,⟨⟨⟨Z88,Z3747,Z88,Z88⟩,Z883,(R u106 (R u100 Z1753 100) 106),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z352 u69 69),Z3919,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1157 85),(R u101 Z1996 101),(R u121 Z2935 121)⟩,⟨⟨Z546,Z4078,Z546,Z546⟩,Z1367,(R u37 Z2281 37),Z3260⟩,⟨Z723,Z1559,Z2424,Z3501⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3787,(R u65 Z129 65),(R u65 Z129 65)⟩,Z956,Z1811,Z2793⟩,⟨⟨(R u65 Z440 65),(R Z3958 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1214,Z2046,(R u57 Z3013 57)⟩,⟨⟨(R u44 Z569 44),(R Z4165 u60 60),(R u44 Z569 44),(R u44 Z569 44)⟩,Z1470,(R Z2350 u42 42),Z3304⟩,⟨Z777,Z1588,(R u44 Z2453 44),Z3572⟩⟩,⟨⟨⟨Z181,Z3837,Z181,Z181⟩,(R u85 Z1060 85),(R u101 Z1898 101),Z2851⟩,⟨⟨(R u106 Z492 106),Z4000,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u57 Z1251 57),(R u121 Z2106 121),(R u57 Z3111 57)⟩,⟨Z645,Z1513,(R u106 Z2372 106),Z3325⟩,⟨Z795,Z1608,(R Z2565 u52 52),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,Z806,(R Z1629 u64 64),(R u116 Z2583 116)⟩,⟨⟨(R u100 Z186 100),Z3873,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1076,(R u37 Z1907 37),Z2859⟩,⟨⟨Z499,Z4014,Z499,Z499⟩,(R u121 Z1277 121),(R u106 Z2161 106),(R u121 Z3137 121)⟩,⟨Z657,Z1518,Z2382,Z3337⟩⟩,⟨⟨⟨Z61,Z3722,Z61,Z61⟩,Z822,(R u37 (R u1 Z1677 1) 37),(R u116 (R u100 Z2683 100) 116)⟩,⟨⟨Z308,Z3897,Z308,Z308⟩,(R u85 Z1112 85),Z1958,(R u57 Z2918 57)⟩,⟨⟨Z528,(R Z4033 u20 20),Z528,Z528⟩,(R (R Z1338 u92 92) u122 122),(R Z2218 u108 108),(R Z3209 u122 122)⟩,⟨Z702,Z1544,Z2409,Z3451⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z906 u20 20),Z1782,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z400,Z3933,Z400,Z400⟩,(R u85 Z1169 85),Z2009,(R u121 Z2941 121)⟩,⟨⟨Z554,(R Z4130 u60 60),Z554,Z554⟩,(R Z1390 u92 92),(R u101 Z2316 101),Z3292⟩,⟨Z748,Z1565,Z2430,Z3522⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3818,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z971,(R u116 (R u100 Z1860 100) 116),Z2806⟩,⟨⟨Z459,Z3968,Z459,Z459⟩,Z1222,Z2052,(R u121 Z3028 121)⟩,⟨(R Z612 u92 92),(R u85 Z1488 85),(R u106 Z2356 106),Z3309⟩,⟨Z784,Z1596,(R Z2482 u108 108),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,Z810,Z1635,(R Z2615 u52 52)⟩,⟨⟨Z258,Z3877,Z258,Z258⟩,(R u21 Z1081 21),(R u37 Z1912 37),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u106 Z503 106),(R Z4019 u20 20),(R u106 Z503 106),(R u106 Z503 106)⟩,Z1290,(R (R u106 Z2168 106) u122 122),Z3158⟩,⟨(R Z670 u69 69),Z1527,Z2387,Z3351⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3730,(R u65 Z65 65),(R u65 Z65 65)⟩,Z827,(R u101 (R u65 Z1703 65) 101),(R u116 (R u100 Z2689 100) 116)⟩,⟨⟨Z334,Z3909,Z334,Z334⟩,(R u21 Z1133 21),(R u37 Z1971 37),(R u57 Z2923 57)⟩,⟨⟨Z532,Z4058,Z532,Z532⟩,Z1346,Z2222,(R Z3233 u64 64)⟩,⟨Z715,Z1550,Z2414,Z3462⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3775,(R u65 Z116 65),(R u65 Z116 65)⟩,Z926,(R u100 Z1798 100),Z2766⟩,⟨⟨Z404,Z3942,Z404,Z404⟩,Z1182,Z2026,(R u57 Z2951 57)⟩,⟨⟨Z558,(R Z4145 u60 60),Z558,Z558⟩,Z1397,Z2332,Z3296⟩,⟨Z768,Z1572,Z2434,Z3546⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3827,(R u100 Z174 100),(R u100 Z174 100)⟩,Z982,(R u37 Z1879 37),Z2814⟩,⟨⟨Z473,(R Z3978 u60 60),Z473,Z473⟩,Z1227,Z2064,(R u121 Z3038 121)⟩,⟨(R (R Z616 u92 92) u108 108),Z1503,(R u106 Z2362 106),Z3315⟩,⟨Z788,Z1600,(R Z2487 u108 108),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3668,(R u65 Z32 65),(R u65 Z32 65)⟩,Z814,Z1648,(R u116 Z2624 116)⟩,⟨⟨(R Z270 u5 5),Z3881,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1104 85),(R u101 Z1933 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z512,(R Z4025 u20 20),Z512,Z512⟩,Z1310,(R u44 Z2174 44),(R Z3182 u64 64)⟩,⟨Z681,Z1533,Z2391,Z3385⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3742,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R u65 Z868 65) 85),(R (R Z1734 u36 36) u42 42),(R u116 (R u100 Z2693 100) 116)⟩,⟨⟨(R Z348 u69 69),(R Z3915 u60 60),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1144 21),(R u101 Z1987 101),(R u57 Z2927 57)⟩,⟨⟨Z543,Z4070,Z543,Z543⟩,Z1364,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u60 60),Z3240⟩,⟨Z720,Z1556,Z2418,Z3489⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3783,(R u65 Z126 65),(R u65 Z126 65)⟩,Z934,Z1808,Z2771⟩,⟨⟨Z429,Z3948,Z429,Z429⟩,Z1202,(R u100 Z2042 100),(R u57 Z3010 57)⟩,⟨⟨Z563,(R Z4157 u60 60),Z563,Z563⟩,(R u21 Z1449 21),Z2344,Z3301⟩,⟨Z774,Z1584,(R u44 Z2440 44),Z3568⟩⟩,⟨⟨⟨Z178,Z3832,Z178,Z178⟩,(R Z1036 u92 92),(R u101 Z1891 101),Z2829⟩,⟨⟨Z488,Z3988,Z488,Z488⟩,(R u57 Z1242 57),(R u121 (R u106 Z2096 106) 121),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨Z621,Z1510,(R u106 Z2368 106),Z3319⟩,⟨Z792,Z1605,(R Z2562 u52 52),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3716,(R u1 Z41 1),(R u1 Z41 1)⟩,Z818,(R Z1657 u92 92),(R u116 Z2677 116)⟩,⟨⟨Z288,Z3885,Z288,Z288⟩,(R u85 Z1108 85),(R u101 Z1938 101),(R u116 Z2897 116)⟩,⟨⟨Z520,(R Z4029 u20 20),Z520,Z520⟩,Z1314,Z2181,Z3200⟩,⟨Z692,Z1540,Z2399,Z3412⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,Z901,(R u106 Z1755 106),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z353,Z3921,Z353,Z353⟩,(R u85 Z1159 85),(R u101 Z1997 101),(R u121 Z2937 121)⟩,⟨⟨Z547,Z4086,Z547,Z547⟩,Z1384,Z2299,Z3261⟩,⟨Z724,Z1560,Z2425,Z3505⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3789,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z957 u20 20),Z1817,Z2794⟩,⟨⟨(R u65 Z441 65),Z3962,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1216,(R u100 Z2048 100),(R u57 Z3014 57)⟩,⟨⟨Z586,(R Z4166 u60 60),Z586,Z586⟩,(R u85 Z1475 85),(R Z2351 u42 42),Z3305⟩,⟨Z779,Z1589,(R Z2459 u64 64),Z3574⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3854,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1062 85),(R u101 Z1901 101),Z2852⟩,⟨⟨(R u106 Z495 106),Z4004,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u121 Z1265 121),(R u121 Z2109 121),(R u57 Z3112 57)⟩,⟨Z647,Z1514,(R u106 Z2373 106),Z3327⟩,⟨Z796,Z1611,(R Z2567 u52 52),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,Z807,(R Z1630 u64 64),Z2586⟩,⟨⟨(R u100 Z187 100),Z3874,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1077 21),(R u37 Z1908 37),Z2863⟩,⟨⟨(R u106 Z500 106),Z4016,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1282,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3138 121)⟩,⟨(R Z665 u69 69),Z1519,Z2383,Z3338⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3725,(R u65 Z62 65),(R u65 Z62 65)⟩,Z823,(R u37 (R u1 Z1678 1) 37),(R u116 Z2684 116)⟩,⟨⟨(R Z323 u5 5),Z3899,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1129,(R u37 Z1959 37),(R u57 Z2919 57)⟩,⟨⟨Z529,(R Z4047 u60 60),Z529,Z529⟩,(R Z1339 u122 122),(R Z2219 u108 108),(R Z3210 u122 122)⟩,⟨Z707,Z1545,Z2411,Z3456⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R u1 Z103 1),(R u1 Z103 1)⟩,Z920,Z1785,Z2753⟩,⟨⟨Z401,(R Z3937 u60 60),Z401,Z401⟩,(R u85 Z1170 85),Z2011,(R u121 Z2943 121)⟩,⟨⟨Z555,(R Z4138 u60 60),Z555,Z555⟩,(R Z1391 u92 92),(R u101 Z2317 101),Z3293⟩,⟨Z749,Z1566,Z2431,Z3524⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3821,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,Z979,(R u116 (R u100 Z1863 100) 116),Z2811⟩,⟨⟨Z462,Z3971,Z462,Z462⟩,Z1223,(R u100 Z2054 100),(R u121 Z3029 121)⟩,⟨(R Z613 u108 108),Z1496,Z2358,Z3310⟩,⟨Z785,Z1597,(R Z2483 u108 108),Z3587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,Z811,Z1641,(R Z2616 u52 52)⟩,⟨⟨Z261,Z3878,Z261,Z261⟩,(R u21 Z1085 21),(R u37 Z1913 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u106 Z504 106),(R Z4020 u20 20),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1293,(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z3179 u64 64)⟩,⟨Z671,Z1529,Z2388,Z3353⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),(R u116 (R u100 Z2690 100) 116)⟩,⟨⟨Z335,Z3910,Z335,Z335⟩,(R u21 Z1140 21),(R u37 Z1972 37),(R u57 Z2924 57)⟩,⟨⟨Z539,Z4059,Z539,Z539⟩,Z1352,(R u44 Z2230 44),(R Z3234 u64 64)⟩,⟨Z716,Z1551,Z2415,Z3465⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3776,(R u65 Z117 65),(R u65 Z117 65)⟩,Z927,(R u100 Z1799 100),Z2767⟩,⟨⟨Z405,(R Z3943 u20 20),Z405,Z405⟩,Z1191,Z2027,(R u57 Z2953 57)⟩,⟨⟨Z559,(R Z4151 u60 60),Z559,Z559⟩,Z1400,Z2333,Z3297⟩,⟨Z771,Z1579,Z2435,Z3563⟩⟩,⟨⟨⟨Z175,Z3828,Z175,Z175⟩,Z985,(R u37 (R Z1888 u5 5) 37),Z2815⟩,⟨⟨Z476,(R Z3981 u20 20),Z476,Z476⟩,Z1231,(R u57 Z2076 57),(R u121 Z3039 121)⟩,⟨(R (R Z617 u92 92) u108 108),Z1504,Z2365,Z3316⟩,⟨Z789,Z1602,(R u57 Z2490 57),Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3670,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z815,(R Z1653 u92 92),(R u116 Z2627 116)⟩,⟨⟨Z284,Z3882,Z284,Z284⟩,(R u85 Z1105 85),(R u101 Z1934 101),(R u116 Z2886 116)⟩,⟨⟨Z515,(R Z4026 u20 20),Z515,Z515⟩,Z1311,(R u44 Z2175 44),Z3183⟩,⟨Z684,Z1537,Z2392,Z3388⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3743,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R u65 Z873 65) 85),(R u106 (R u100 Z1749 100) 106),(R u116 Z2695 116)⟩,⟨⟨(R Z349 u69 69),Z3917,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1145 21),(R u101 Z1988 101),(R u57 Z2928 57)⟩,⟨⟨Z544,(R Z4076 u60 60),Z544,Z544⟩,Z1365,Z2276,Z3258⟩,⟨Z721,Z1557,Z2420,Z3491⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3784,(R u65 Z127 65),(R u65 Z127 65)⟩,Z936,Z1809,Z2776⟩,⟨⟨(R u65 Z434 65),Z3952,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1203 u20 20),(R u100 Z2044 100),(R u57 Z3011 57)⟩,⟨⟨Z564,Z4161,Z564,Z564⟩,(R u21 Z1452 21),Z2345,Z3302⟩,⟨Z775,Z1585,(R u44 Z2446 44),Z3569⟩⟩,⟨⟨⟨Z179,Z3833,Z179,Z179⟩,(R u21 Z1044 21),(R u101 Z1894 101),Z2849⟩,⟨⟨(R u106 Z489 106),Z3992,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u57 Z1245 57),(R u121 (R u106 Z2100 106) 121),Z3105⟩,⟨Z622,Z1511,Z2369,Z3321⟩,⟨Z793,Z1606,(R Z2563 u52 52),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3718,(R u1 Z42 1),(R u1 Z42 1)⟩,Z819,(R Z1658 u92 92),(R u116 Z2678 116)⟩,⟨⟨(R Z298 u69 69),Z3886,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1109 85),(R u101 Z1939 101),(R u116 Z2903 116)⟩,⟨⟨Z522,(R Z4030 u20 20),Z522,Z522⟩,Z1331,Z2196,(R Z3205 u122 122)⟩,⟨Z694,Z1541,Z2400,Z3433⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,Z902,(R u106 Z1756 106),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z377,(R Z3922 u20 20),Z377,Z377⟩,(R u85 Z1166 85),(R u101 Z1998 101),(R u121 Z2938 121)⟩,⟨⟨Z548,(R Z4097 u60 60),Z548,Z548⟩,Z1385,(R u101 Z2304 101),Z3262⟩,⟨Z740,Z1561,Z2426,Z3517⟩⟩,⟨⟨⟨Z139,Z3791,Z139,Z139⟩,Z967,(R u116 (R u100 Z1847 100) 116),Z2796⟩,⟨⟨(R u65 Z443 65),(R Z3963 u20 20),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1217,(R u100 Z2049 100),(R u57 Z3015 57)⟩,⟨⟨Z592,Z4167,Z592,Z592⟩,(R u85 Z1481 85),(R Z2352 u42 42),Z3306⟩,⟨Z780,Z1591,Z2464,Z3575⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3861,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1066 85),(R u101 (R Z1904 u69 69) 101),Z2853⟩,⟨⟨Z496,Z4008,Z496,Z496⟩,(R u121 Z1268 121),(R u106 Z2148 106),(R u57 Z3117 57)⟩,⟨Z648,Z1515,(R u106 Z2374 106),Z3328⟩,⟨Z797,Z1617,(R u116 Z2571 116),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,Z808,(R Z1631 u64 64),Z2594⟩,⟨⟨Z188,Z3875,Z188,Z188⟩,(R u21 Z1078 21),(R u37 Z1910 37),Z2869⟩,⟨⟨(R u106 Z501 106),(R Z4017 u20 20),(R u106 Z501 106),(R u106 Z501 106)⟩,Z1288,(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z3143 121)⟩,⟨(R Z666 u69 69),Z1520,Z2385,Z3339⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3726,(R u65 Z63 65),(R u65 Z63 65)⟩,Z824,(R u101 (R u65 Z1692 65) 101),(R u116 (R u100 Z2687 100) 116)⟩,⟨⟨Z331,(R Z3900 u20 20),Z331,Z331⟩,(R u21 Z1130 21),(R u37 Z1961 37),(R u57 Z2921 57)⟩,⟨⟨Z530,Z4052,Z530,Z530⟩,(R (R Z1340 u92 92) u122 122),(R Z2220 u108 108),Z3211⟩,⟨Z709,Z1547,Z2412,Z3458⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,Z923,(R Z1787 u36 36),Z2764⟩,⟨⟨Z402,Z3939,Z402,Z402⟩,(R u85 Z1171 85),Z2019,(R u121 Z2944 121)⟩,⟨⟨Z556,Z4141,Z556,Z556⟩,(R Z1392 u92 92),Z2325,Z3294⟩,⟨Z753,Z1570,Z2432,Z3525⟩⟩,⟨⟨⟨Z172,Z3823,Z172,Z172⟩,Z980,(R (R u100 Z1866 100) u108 108),Z2812⟩,⟨⟨Z465,Z3972,Z465,Z465⟩,Z1225,(R u100 Z2055 100),(R u121 Z3036 121)⟩,⟨(R (R Z614 u92 92) u108 108),Z1500,Z2359,Z3312⟩,⟨Z786,Z1598,(R Z2484 u108 108),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,(R u65 Z27 65),(R u65 Z27 65)⟩,Z812,Z1642,(R Z2618 u52 52)⟩,⟨⟨Z262,Z3879,Z262,Z262⟩,Z1102,Z1931,(R Z2883 u64 64)⟩,⟨⟨(R u106 Z505 106),(R Z4021 u20 20),(R u106 Z505 106),(R u106 Z505 106)⟩,Z1302,Z2170,(R Z3180 u64 64)⟩,⟨Z676,Z1530,Z2389,Z3378⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 (R u1 Z842 1) 21),Z1712,(R u116 Z2691 116)⟩,⟨⟨Z336,Z3911,Z336,Z336⟩,(R u21 Z1141 21),(R u37 Z1974 37),(R u57 Z2925 57)⟩,⟨⟨Z541,(R Z4062 u60 60),Z541,Z541⟩,Z1362,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u60 60),(R Z3235 u64 64)⟩,⟨Z718,Z1553,Z2416,Z3467⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3778,(R u65 Z118 65),(R u65 Z118 65)⟩,Z929,(R u100 Z1800 100),Z2768⟩,⟨⟨(R u1 Z408 1),Z3944,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1197,Z2031,(R u57 Z2955 57)⟩,⟨⟨Z560,Z4152,Z560,Z560⟩,Z1406,Z2339,Z3298⟩,⟨Z772,Z1580,(R u44 Z2436 44),Z3564⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3829,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u116 Z1019 116),(R u101 Z1889 101),Z2823⟩,⟨⟨(R Z481 u42 42),(R Z3982 u20 20),(R Z481 u42 42),(R Z481 u42 42)⟩,Z1235,(R u57 Z2080 57),(R u121 Z3040 121)⟩,⟨Z618,Z1506,(R u106 Z2366 106),Z3317⟩,⟨Z790,Z1603,Z2537,Z3614⟩⟩⟩,⟨⟨⟨⟨Z35,Z3674,Z35,Z35⟩,Z816,(R Z1654 u92 92),Z2646⟩,⟨⟨Z285,Z3883,Z285,Z285⟩,(R u85 Z1106 85),(R u101 Z1936 101),(R u116 Z2890 116)⟩,⟨⟨Z518,(R Z4027 u20 20),Z518,Z518⟩,Z1312,(R u44 Z2177 44),(R Z3184 u64 64)⟩,⟨Z687,Z1538,Z2394,Z3395⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3746,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R u65 Z875 65) 85),(R u106 (R u100 Z1752 100) 106),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z350 u69 69),Z3918,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1156 85),(R u101 Z1995 101),(R u57 Z2929 57)⟩,⟨⟨Z545,Z4077,Z545,Z545⟩,Z1366,(R u37 Z2278 37),Z3259⟩,⟨Z722,Z1558,Z2421,Z3500⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3786,(R u65 Z128 65),(R u65 Z128 65)⟩,Z954,Z1810,Z2790⟩,⟨⟨(R u65 Z437 65),Z3954,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1213,Z2045,(R u57 Z3012 57)⟩,⟨⟨Z565,(R Z4162 u60 60),Z565,Z565⟩,(R u21 Z1461 21),Z2349,Z3303⟩,⟨Z776,Z1586,(R u44 Z2448 44),Z3570⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3835,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1895 101),Z2850⟩,⟨⟨Z491,Z3998,Z491,Z491⟩,(R u57 Z1248 57),(R u121 Z2102 121),(R u57 Z3106 57)⟩,⟨(R Z643 u5 5),Z1512,Z2371,Z3322⟩,⟨Z794,Z1607,(R Z2564 u52 52),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3719,(R u1 Z43 1),(R u1 Z43 1)⟩,Z820,(R u37 (R u1 Z1666 1) 37),(R u116 (R u100 Z2681 100) 116)⟩,⟨⟨Z300,Z3895,Z300,Z300⟩,(R u85 Z1110 85),(R u101 Z1940 101),(R u57 Z2914 57)⟩,⟨⟨Z524,(R (R Z4031 u20 20) u60 60),Z524,Z524⟩,(R (R Z1336 u92 92) u122 122),Z2215,(R Z3206 u122 122)⟩,⟨Z697,Z1542,Z2401,Z3437⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3759,(R u1 Z99 1),(R u1 Z99 1)⟩,Z903,(R u106 Z1758 106),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z378,Z3927,Z378,Z378⟩,(R u85 Z1167 85),(R u101 Z1999 101),(R u121 Z2939 121)⟩,⟨⟨Z550,(R Z4098 u60 60),Z550,Z550⟩,(R Z1388 u92 92),(R u101 Z2310 101),Z3263⟩,⟨Z742,Z1562,Z2427,Z3519⟩⟩,⟨⟨⟨Z141,Z3792,Z141,Z141⟩,Z968,(R u116 (R u100 Z1854 100) 116),Z2797⟩,⟨⟨(R u65 Z446 65),Z3965,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1219,(R u100 Z2050 100),(R u121 Z3026 121)⟩,⟨Z596,(R u85 Z1482 85),(R Z2354 u42 42),Z3307⟩,⟨Z781,Z1592,Z2476,Z3577⟩⟩,⟨⟨⟨Z184,Z3866,Z184,Z184⟩,(R u85 Z1069 85),Z1905,Z2854⟩,⟨⟨Z497,(R Z4011 u60 60),Z497,Z497⟩,(R u121 Z1271 121),(R u106 Z2150 106),(R u57 Z3118 57)⟩,⟨Z651,Z1516,Z2375,Z3331⟩,⟨Z804,Z1618,(R u116 Z2579 116),Z3639⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
