import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2742549 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86871082516496) (lf 57349) (lf 57349)) (lf 123708011454623) (lf 1581121) (lf 68727060930661)) (node (node (lf 92918464454789) (lf 98966650126366) (lf 92918464454789) (lf 92918464454789)) (lf 6789194545579406164104) (lf 1679555) (lf 827445)) (node (node (lf 10268876933) (lf 139649252048936) (lf 10268876933) (lf 10268876933)) (lf 91880723694654925561987088) (lf 1769668) (lf 3277077)) (node (node (lf 837756402579759250) (lf 15034024032) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466222637210) (lf 9371954918371161194702) (lf 3162443))) (node (node (node (lf 1089541) (lf 131951059927056) (lf 1089541) (lf 1089541)) (lf 1368227) (lf 7121298999747529801888) (lf 62129856897103)) (node (node (lf 918828892453707908) (lf 11274616867) (lf 918828892453707908) (lf 918828892453707908)) (lf 1925307) (lf 14027432077) (lf 140754468831420)) (node (node (lf 47832446984211) (lf 105565330604086) (lf 47832446984211) (lf 47832446984211)) (lf 132503030800529) (lf 14564384921) (lf 3309861)) (node (node (lf 86322065875085) (lf 138552827412566) (lf 86322065875085) (lf 86322065875085)) (lf 139101174472891) (lf 1153045214162190496) (lf 3211615))) (node (node (node (lf 1006706695) (lf 123155503644696) (lf 1006706695) (lf 1006706695)) (lf 8412490009117514285188) (lf 125907571875973) (lf 8855513644349823500462)) (node (node (lf 82209907429036952849055752) (lf 15033172003) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906349229) (lf 16040714439) (lf 141304224686273)) (node (node (lf 7895918115861830975622) (lf 13423345728) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1396149973036613654) (lf 53332555816989) (lf 3309867)) (node (node (lf 8191210140627843104918) (lf 139653278580836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1564735) (lf 1071984270166769830) (lf 3342701))) (node (node (node (lf 13356032135) (lf 10469531676) (lf 13356032135) (lf 13356032135)) (lf 100616656707719) (lf 8486466154191170060422) (lf 141303419363561)) (node (node (lf 15944596496403) (lf 17046986878) (lf 15944596496403) (lf 15944596496403)) (lf 12819226767) (lf 132506252353743) (lf 3449251)) (node (node (lf 101715094446217) (lf 15033983072) (lf 101715094446217) (lf 101715094446217)) (lf 101717107875993) (lf 52232909938719) (lf 3277117)) (node (node (lf 35736342732817) (lf 139654083887216) (lf 35736342732817) (lf 35736342732817)) (lf 106115691405495) (lf 132506789404873) (lf 3506553)))) (node (node (node (node (lf 286727) (lf 98965710602256) (lf 286727) (lf 286727)) (lf 123705863938193) (lf 1441187619047702576) (lf 110016824868412175078228012)) (node (node (lf 110512261111941) (lf 13087522846) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034123400) (lf 1794255) (lf 1892567)) (node (node (lf 12147990677) (lf 13087703092) (lf 12147990677) (lf 12147990677)) (lf 132503030849705) (lf 14497120404) (lf 3473689)) (node (node (lf 51131384569883) (lf 1925320) (lf 51131384569883) (lf 51131384569883)) (lf 68723839311931) (lf 1843297) (lf 3293515))) (node (node (node (lf 1409392645) (lf 85772107743256) (lf 1409392645) (lf 1409392645)) (lf 55528088969221) (lf 9445602264933327044768) (lf 69826438291535)) (node (node (lf 96216999387271) (lf 12214255651) (lf 96216999387271) (lf 96216999387271)) (lf 4094042157) (lf 1062963875027648652) (lf 210015244632126)) (node (node (lf 100615582834835) (lf 117659958689846) (lf 100615582834835) (lf 100615582834835)) (lf 1387141674136010772) (lf 15101272265) (lf 3227943)) (node (node (lf 720662262378037388) (lf 15033262176) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115557138605) (lf 129757943210180) (lf 3440993))) (node (node (node (lf 2617434119) (lf 15771828248) (lf 2617434119) (lf 2617434119)) (lf 56628003282983) (lf 1630279) (lf 62129856946257)) (node (node (lf 7674638256168252850316) (lf 15435874339) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228259887) (lf 16040714383) (lf 1157564759124345024)) (node (node (lf 1253401) (lf 126456722931776) (lf 1253401) (lf 1253401)) (lf 1396149973036613654) (lf 12839366271999406604316) (lf 3326257)) (node (node (lf 1318945) (lf 138553901154406) (lf 1318945) (lf 1318945)) (lf 35738356211759) (lf 57731273498665) (lf 3309935))) (node (node (node (lf 13745036271621) (lf 123155772080156) (lf 13745036271621) (lf 13745036271621)) (lf 127005875298439) (lf 119310502109321) (lf 141303419314353)) (node (node (lf 29138736029701) (lf 11274838056) (lf 29138736029701) (lf 29138736029701)) (lf 35737416622121) (lf 132505178579145) (lf 3547567)) (node (node (lf 7969822190145161576596) (lf 15436636262) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288604825) (lf 123710025195735) (lf 3350935)) (node (lf 53328528744465) (lf 106115691372703) (lf 132506789388457) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 13087408144) (lf 1335429) (lf 1335429)) (lf 7084274890716363292816) (lf 106115691421873) (lf 139104396091597)) (node (node (lf 110512261243017) (lf 125354929586206) (lf 110512261243017) (lf 110512261243017)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 25233924200)) (node (node (lf 30238247673875) (lf 125356405981236) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766697) (lf 188022797295638) (lf 3326235)) (node (node (lf 51129237020685) (lf 17047289982) (lf 51129237020685) (lf 51129237020685)) (lf 35738221912093) (lf 1585320401457250336) (lf 3359063))) (node (node (node (lf 10000343173) (lf 92369177608216) (lf 10000343173) (lf 10000343173)) (lf 125905692598437) (lf 581699) (lf 110621361574202983892762670)) (node (node (lf 96217938911367) (lf 548899) (lf 96217938911367) (lf 96217938911367)) (lf 7315365933) (lf 6375989319) (lf 1153061708313116862)) (node (node (lf 100615582834823) (lf 12214689846) (lf 100615582834823) (lf 100615582834823)) (lf 103915996881045) (lf 1008925627905540248) (lf 3424553)) (node (node (lf 1302559) (lf 138553498501216) (lf 1302559) (lf 1302559)) (lf 139101174472877) (lf 1062977070777794724) (lf 3539297))) (node (node (node (lf 10134560903) (lf 139648178307096) (lf 10134560903) (lf 10134560903)) (lf 56628540203047) (lf 12027736546106338197510) (lf 62129722499121)) (node (node (lf 1812111379) (lf 1925283) (lf 1812111379) (lf 1812111379)) (lf 4228243471) (lf 62128917192781) (lf 3187075)) (node (node (lf 1261021641035644936) (lf 12885884992) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12819292311) (lf 69825498701915) (lf 3506485)) (node (node (lf 18144022437905) (lf 983147) (lf 18144022437905) (lf 18144022437905)) (lf 69823350956079) (lf 66528037642341) (lf 3457393))) (node (node (node (lf 9740061023700435124228) (lf 15771861020) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1384489) (lf 7969930299079227113608) (lf 9445818464107209818288)) (node (node (lf 10268876947) (lf 123156577386536) (lf 10268876947) (lf 10268876947)) (lf 35737416605737) (lf 132506252353737) (lf 3227913)) (node (node (lf 1269787) (lf 16107724912) (lf 1269787) (lf 1269787)) (lf 864792845495894168) (lf 123710025162911) (lf 3473729)) (node (lf 88521357631633) (lf 140200686117023) (lf 1049465172316979368) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 125353990062096) (lf 1597575) (lf 1597575)) (lf 1335331) (lf 106115557105825) (lf 8855504637150434525356)) (node (node (lf 95118293082253) (lf 131951999451166) (lf 95118293082253) (lf 95118293082253)) (lf 1433763) (lf 7315628109) (lf 17181941996)) (node (node (lf 30238247673863) (lf 131953475846196) (lf 30238247673863) (lf 30238247673863)) (lf 132504104607917) (lf 14967038103) (lf 3490079)) (node (node (lf 85837127663781805736280084) (lf 14362173526) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 95509714830349899919622172) (lf 1013431976446263456) (lf 3539287))) (node (node (node (lf 11074183301) (lf 10201096216) (lf 11074183301) (lf 11074183301)) (lf 99517413499013) (lf 13758963909) (lf 140203907735727)) (node (node (lf 44532435656713) (lf 1638435) (lf 44532435656713) (lf 44532435656713)) (lf 12684992677) (lf 14966989007) (lf 141304358904033)) (node (node (lf 118208171532435) (lf 138550679928886) (lf 118208171532435) (lf 118208171532435)) (lf 103366241058964) (lf 1558297154291458074) (lf 3162411)) (node (node (lf 105014032031887) (lf 15772450916) (lf 105014032031887) (lf 105014032031887)) (lf 139100905971869) (lf 1612349146718330950) (lf 3506535))) (node (node (node (lf 11208351879) (lf 92369446043676) (lf 11208351879) (lf 11208351879)) (lf 88859811120685952352403462) (lf 118210990497927) (lf 13577312605488242360368)) (node (node (lf 10403094675) (lf 1335416) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 12396716465226540220432) (lf 3260675)) (node (node (lf 101715094462613) (lf 1638595) (lf 101715094462613) (lf 101715094462613)) (lf 101717107974313) (lf 53332690001951) (lf 3473719)) (node (node (lf 53328528793617) (lf 17046683755) (lf 53328528793617) (lf 53328528793617)) (lf 69823216672815) (lf 13282196222757368004648) (lf 3375481))) (node (node (node (lf 92919001325703) (lf 139648446742556) (lf 92919001325703) (lf 92919001325703)) (lf 10920940892388331929636) (lf 8560262142083443753096) (lf 991333)) (node (node (lf 86321931657349) (lf 15771959336) (lf 86321931657349) (lf 86321931657349)) (lf 35737416572945) (lf 8855446076609906966728) (lf 3293455)) (node (node (lf 87421711769747) (lf 16913031292) (lf 87421711769747) (lf 87421711769747)) (lf 1414164371881811994) (lf 122610245099679) (lf 3195205)) (node (lf 106113677910169) (lf 140200551833759) (lf 909419) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 9663963152) (lf 155653) (lf 155653)) (lf 88521223381137) (lf 35738356260913) (lf 62129722662989)) (node (node (lf 110510650499205) (lf 100066161770526) (lf 110510650499205) (lf 110510650499205)) (lf 8560118009301034123428) (lf 1794253) (lf 2089191)) (node (node (lf 12147957909) (lf 100067638165556) (lf 12147957909) (lf 12147957909)) (lf 91882494582086001678942224) (lf 1769620) (lf 3375385)) (node (node (lf 981886983818403986) (lf 15302459492) (lf 981886983818403986) (lf 981886983818403986)) (lf 1548349) (lf 9371954918371161194654) (lf 3195211))) (node (node (node (lf 872488965) (lf 9664659472) (lf 872488965) (lf 872488965)) (lf 1351717) (lf 9445602264933595545776) (lf 62129856897071)) (node (node (lf 9961593105863934074886) (lf 11275624488) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1053944579064430754) (lf 15906480325) (lf 2089087)) (node (node (lf 47832447049751) (lf 12214362166) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607889) (lf 123709622509769) (lf 3326245)) (node (node (lf 103914386186381) (lf 139652339056726) (lf 103914386186381) (lf 103914386186381)) (lf 103916399665309) (lf 1876069) (lf 3318163))) (node (node (node (lf 2617319431) (lf 125354526933016) (lf 2617319431) (lf 2617319431)) (lf 8412526040113556504708) (lf 15369609413) (lf 9372026984762365821102)) (node (node (lf 6493974569610265067656) (lf 15033720928) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218125) (lf 13893165199) (lf 141304224555201)) (node (node (lf 7896026205551489900690) (lf 117660629778496) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 170428463505446) (lf 68725987057741) (lf 3326251)) (node (node (lf 8191210140627843104910) (lf 15772467302) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738356244535) (lf 1908841) (lf 3211631))) (node (node (node (lf 7305658333200028598407) (lf 13087506460) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127004935774343) (lf 8486466157489704943750) (lf 141303419347177)) (node (node (lf 29138736029715) (lf 98967321215016) (lf 29138736029715) (lf 29138736029715)) (lf 16040452239) (lf 123709085573265) (lf 3482023)) (node (node (lf 119309428007049) (lf 15301640259) (lf 119309428007049) (lf 119309428007049)) (lf 106115288703145) (lf 69825364418639) (lf 3211583)) (node (node (lf 53328528777233) (lf 16912449656) (lf 53328528777233) (lf 53328528777233)) (lf 106115691405471) (lf 132506789404841) (lf 3539321)))) (node (node (node (node (lf 9518817198302440767492) (lf 100065222246416) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677861009) (lf 1441187619047702560) (lf 139104396091621)) (node (node (lf 92919001391241) (lf 13423067166) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034107016) (lf 1925327) (lf 1892535)) (node (node (lf 12147925125) (lf 13423247412) (lf 12147925125) (lf 12147925125)) (lf 106114751783057) (lf 1761367) (lf 3490073)) (node (node (lf 33537319477269) (lf 16107765872) (lf 33537319477269) (lf 33537319477269)) (lf 33539064504349) (lf 53332690051153) (lf 3342667))) (node (node (node (lf 2483200005) (lf 86871619387416) (lf 2483200005) (lf 2483200005)) (lf 88255274378863047984037892) (lf 9445602263833815416992) (lf 69826438291503)) (node (node (lf 113809185431687) (lf 12215148598) (lf 113809185431687) (lf 113809185431687)) (lf 4094009381) (lf 5436465223) (lf 210015244501054)) (node (node (lf 118207768879251) (lf 123157516910646) (lf 118207768879251) (lf 118207768879251)) (lf 103916265447589) (lf 15101272217) (lf 3309863)) (node (node (lf 846764701413228692) (lf 15772418144) (lf 846764701413228692) (lf 846764701413228692)) (lf 106115557138589) (lf 129757943210148) (lf 3473761))) (node (node (node (lf 4764917767) (lf 131951596797976) (lf 4764917767) (lf 4764917767)) (lf 30239321546759) (lf 56630687948871) (lf 62129856913489)) (node (node (lf 7674638256168252850312) (lf 15436374118) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449485359) (lf 8781650092566125265038) (lf 1157564759124213952)) (node (node (lf 13745439023113) (lf 12885778496) (lf 13745439023113) (lf 13745439023113)) (lf 105015777091735) (lf 12839492372788972978204) (lf 3375413)) (node (node (lf 18144022470681) (lf 139653412798566) (lf 18144022470681) (lf 18144022470681)) (lf 35738356211743) (lf 66528037642343) (lf 3342703))) (node (node (node (lf 22541666164741) (lf 125354795368476) (lf 22541666164741) (lf 22541666164741)) (lf 8486285992611741450374) (lf 128107668971721) (lf 9445818464107210014928)) (node (node (lf 10182836931262867980292) (lf 13087604776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 62125695688745) (lf 114912724066449) (lf 3383707)) (node (node (lf 7969822186296669536392) (lf 1925187) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 864792845495992488) (lf 140202833862875) (lf 3375425)) (node (lf 53330676293657) (lf 140200686117047) (lf 128108474212521) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 13422952464) (lf 1597573) (lf 1597573)) (lf 8264866511433774596240) (lf 106115691421857) (lf 139104396091565)) (node (node (lf 6198790635083801870468) (lf 126454441230366) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433773) (lf 1679437) (lf 2072701)) (node (node (lf 47830433718291) (lf 126455917625396) (lf 47830433718291) (lf 47830433718291)) (lf 97318390276241) (lf 188022327394326) (lf 3490077)) (node (node (lf 51131384569877) (lf 123159664394326) (lf 51131384569877) (lf 51131384569877)) (lf 68723839311917) (lf 1585320401323032608) (lf 3424599))) (node (node (node (lf 11074084997) (lf 98966247473176) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 1614019) (lf 140203907735783)) (node (node (lf 113810124955783) (lf 1597475) (lf 113810124955783) (lf 113810124955783)) (lf 11879686309) (lf 7449731143) (lf 141304359002353)) (node (node (lf 118207768879239) (lf 15772074038) (lf 118207768879239) (lf 118207768879239)) (lf 103366442524836) (lf 1794139) (lf 3457321)) (node (node (lf 86441664369572614550798358) (lf 139653010145376) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472861) (lf 1892455) (lf 3359079))) (node (node (node (lf 11208302727) (lf 86871887822876) (lf 11208302727) (lf 11208302727)) (lf 56628540137479) (lf 118211393167559) (lf 13577312605488510992464)) (node (node (lf 1812127763) (lf 16107044899) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 53331750395921) (lf 3195139)) (node (node (lf 1261025489527685128) (lf 138551351017536) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12282290327) (lf 53332690034719) (lf 3522869)) (node (node (lf 35736342749209) (lf 1925240) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956063) (lf 62129454227497) (lf 3482023))) (node (node (node (lf 84122371432583) (lf 131951865233436) (lf 84122371432583) (lf 84122371432583)) (lf 26940786663433) (lf 8560226109437932765320) (lf 9445818464106941382832)) (node (node (lf 99516339626131) (lf 125355600674856) (lf 99516339626131) (lf 99516339626131)) (lf 62125695672361) (lf 123709085524113) (lf 3326217)) (node (node (lf 50029859676187) (lf 983107) (lf 50029859676187) (lf 50029859676187)) (lf 1531963) (lf 140202833862863) (lf 3506497)) (node (lf 106113677910173) (lf 105015911309471) (lf 1080992019110232232) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 126453501706256) (lf 1335443) (lf 1335443)) (lf 303139) (lf 141300197728433) (lf 9298240007368015970476)) (node (node (lf 112710479126669) (lf 10604183582) (lf 112710479126669) (lf 112710479126669)) (lf 1532079) (lf 6241755149) (lf 140754468831420)) (node (node (lf 47830433718279) (lf 12080578612) (lf 47830433718279) (lf 47830433718279)) (lf 132503030833297) (lf 999917878962077846) (lf 3522847)) (node (node (lf 85837127663781805736280076) (lf 15772336214) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 95509714816837451367415836) (lf 1153045214564909216) (lf 3440987))) (node (node (node (lf 13221666949) (lf 13087473688) (lf 13221666949) (lf 13221666949)) (lf 125906229502117) (lf 125907840344261) (lf 132507191861423)) (node (node (lf 44533509398537) (lf 1638563) (lf 44533509398537) (lf 44533509398537)) (lf 11611185293) (lf 16040730831) (lf 141304358904001)) (node (node (lf 100615985488007) (lf 139650191573046) (lf 100615985488007) (lf 100615985488007)) (lf 846777897163456660) (lf 14967070875) (lf 3195179)) (node (node (lf 122608365592731) (lf 131956697071716) (lf 122608365592731) (lf 122608365592731)) (lf 139100905906333) (lf 1612349146718330918) (lf 3539303))) (node (node (node (lf 13355835527) (lf 98966515908636) (lf 13355835527) (lf 13355835527)) (lf 100617059377319) (lf 127007083520135) (lf 13577312604388730732592)) (node (node (lf 10403111059) (lf 16912449571) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 123709085573321) (lf 3293443)) (node (node (lf 88520954929289) (lf 14362001475) (lf 88520954929289) (lf 88520954929289)) (lf 101717107974297) (lf 69825498701903) (lf 3506487)) (node (node (lf 53330676293663) (lf 17047576702) (lf 53330676293663) (lf 53330676293663)) (lf 69823216672799) (lf 132506789404901) (lf 3424633))) (node (node (node (lf 110511187370119) (lf 10603487262) (lf 110511187370119) (lf 110511187370119)) (lf 10920940888539839889416) (lf 647245) (lf 991285)) (node (node (lf 99516339658901) (lf 131952670539816) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446953) (lf 8855378520966094717072) (lf 3457297)) (node (node (lf 102815008792731) (lf 17046683715) (lf 102815008792731) (lf 102815008792731)) (lf 12819341499) (lf 140202699612319) (lf 3227975)) (node (lf 123705863954585) (lf 140200551768223) (lf 1941739) (lf 3539327))))) (node (node (node (node (node (lf 286725) (lf 10939924496) (lf 286725) (lf 286725)) (lf 123705863938201) (lf 35738356162593) (lf 62129722662957)) (node (node (lf 92919001325701) (lf 105563719991326) (lf 92919001325701) (lf 92919001325701)) (lf 8560081976655523119240) (lf 1925325) (lf 2089175)) (node (node (lf 99516339626117) (lf 105565196386356) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783081) (lf 14497120404) (lf 3408153)) (node (node (lf 1286173) (lf 15436677222) (lf 1286173) (lf 1286173)) (lf 35738222026805) (lf 9371954918370892693662) (lf 3244363))) (node (node (node (lf 1409359877) (lf 138548129792016) (lf 1409359877) (lf 1409359877)) (lf 55528357437477) (lf 9445602264933595545760) (lf 69826572574799)) (node (node (lf 9961593105864873598982) (lf 12080021539) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1417261) (lf 13758931085) (lf 69826438225983)) (node (node (lf 47832446984199) (lf 13087719478) (lf 47832446984199) (lf 47832446984199)) (lf 8855301943827497320616) (lf 123709622509721) (lf 3162407)) (node (node (lf 103914654638229) (lf 125359358771296) (lf 103914654638229) (lf 103914654638229)) (lf 139100906021045) (lf 130307766132901) (lf 3375457))) (node (node (node (lf 4764803079) (lf 126454038577176) (lf 4764803079) (lf 4764803079)) (lf 1368103) (lf 15369543813) (lf 9372022478413690945710)) (node (node (lf 7674566190327676371080) (lf 15301640227) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1433647) (lf 16040845519) (lf 141303419248833)) (node (node (lf 7896026205551489900678) (lf 123158187999296) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 170428463505430) (lf 53332555702301) (lf 3178801)) (node (node (lf 8191210140627843072142) (lf 131956831289446) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738356244511) (lf 62129454243941) (lf 3244399))) (node (node (node (lf 1122313) (lf 13423050780) (lf 1122313) (lf 1122313)) (lf 100617059360903) (lf 119310502125765) (lf 141303419347153)) (node (node (lf 15944596496389) (lf 100066832859176) (lf 15944596496389) (lf 15944596496389)) (lf 8781505959783715618958) (lf 132505178595473) (lf 3514795)) (node (node (lf 6789122479188201341064) (lf 15302418532) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288703129) (lf 69825364418591) (lf 3277119)) (node (node (lf 53330676293661) (lf 17046683768) (lf 53330676293661) (lf 53330676293661)) (lf 140200686117051) (lf 128108608430249) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 105562780467216) (lf 1106053) (lf 1106053)) (lf 123708011454617) (lf 1441187619047604256) (lf 132507057823949)) (node (node (lf 110511187435657) (lf 117658348077086) (lf 110511187435657) (lf 110511187435657)) (lf 385069) (lf 1794243) (lf 1761463)) (node (node (lf 6641530511650192507012) (lf 117659824472116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132504104607919) (lf 52232641372183) (lf 3522841)) (node (node (lf 51129505521685) (lf 1638520) (lf 51129505521685) (lf 51129505521685)) (lf 35738221977645) (lf 1585320401457348688) (lf 3178833))) (node (node (node (lf 78582687194285503361908741) (lf 10200834072) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 88255274414894044026257412) (lf 1597507) (lf 110620845065368920025317422)) (node (node (lf 96217938927759) (lf 12885426211) (lf 96217938927759) (lf 96217938927759)) (lf 7315234853) (lf 6376005711) (lf 1720444884026638398)) (node (node (lf 87421443301511) (lf 125356540198966) (lf 87421443301511) (lf 87421443301511)) (lf 103916265447573) (lf 14564270233) (lf 3326247)) (node (node (lf 846764701413228684) (lf 131956428636256) (lf 846764701413228684) (lf 846764701413228684)) (lf 139101174472885) (lf 127558718357668) (lf 3490145))) (node (node (node (lf 4765048839) (lf 10201530392) (lf 4765048839) (lf 4765048839)) (lf 56628540153895) (lf 56630687883271) (lf 62129856913457)) (node (node (lf 7674638256168252833928) (lf 876579) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243495) (lf 1712209) (lf 1157564758318907584)) (node (node (lf 10330320810210796666888) (lf 15772155968) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12416639127) (lf 1826911) (lf 3391797)) (node (node (lf 35736342749213) (lf 16107044971) (lf 35736342749213) (lf 35736342749213)) (lf 69823350956087) (lf 62129454243881) (lf 3375473))) (node (node (node (lf 22541666230281) (lf 126454307012636) (lf 22541666230281) (lf 22541666230281)) (lf 8486322021408760414342) (lf 128107668906121) (lf 9445818464107210014896)) (node (node (lf 86321931657363) (lf 13423149096) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622097) (lf 132506252353741) (lf 3178761)) (node (node (lf 7969822190145161576584) (lf 1925315) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 864792845495992472) (lf 123710025195679) (lf 3408193)) (node (lf 53330676293649) (lf 106115691307167) (lf 132506789159081) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 117657408552976) (lf 1204359) (lf 1204359)) (lf 8265006124671624773776) (lf 141300197744825) (lf 139104127590605)) (node (node (lf 9887797121270329483268) (lf 10604077086) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1532077) (lf 6241787981) (lf 1711436585126035516)) (node (node (lf 30238650343447) (lf 12080472116) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833321) (lf 1540282755446259734) (lf 3522845)) (node (node (lf 51131384569869) (lf 125358687682646) (lf 51131384569869) (lf 51131384569869)) (lf 68723839311901) (lf 141302345375905) (lf 3473751))) (node (node (node (lf 11074117765) (lf 100065759117336) (lf 11074117765) (lf 11074117765)) (lf 125906229469349) (lf 1630403) (lf 132507192058031)) (node (node (lf 113811198828687) (lf 1335363) (lf 113811198828687) (lf 113811198828687)) (lf 12685025453) (lf 7449862223) (lf 141304359002337)) (node (node (lf 118209782161559) (lf 131953610063926) (lf 118209782161559) (lf 118209782161559)) (lf 103366442524820) (lf 6376104027) (lf 3506473)) (node (node (lf 86441664369572614550765582) (lf 126459138850916) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 103915996946589) (lf 61029942616135) (lf 3424615))) (node (node (node (lf 13355786375) (lf 10469269532) (lf 13355786375) (lf 13355786375)) (lf 88858040197222780681601030) (lf 127007486189767) (lf 13577312605488510992432)) (node (node (lf 1234000593027235859) (lf 16107462768) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 11879702695) (lf 62128917192721) (lf 3227907)) (node (node (lf 1261025489527668744) (lf 139650862661696) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 855785096552431766) (lf 53332690001999) (lf 3359031)) (node (node (lf 53328528793625) (lf 16912449643) (lf 53328528793625) (lf 53328528793625)) (lf 69823216705591) (lf 66527500738601) (lf 3539313))) (node (node (node (lf 92918464454791) (lf 10469965852) (lf 92918464454791) (lf 92918464454791)) (lf 57727649128487) (lf 8560262138234951729288) (lf 9445818463007429755056)) (node (node (lf 10537312403) (lf 126455112319016) (lf 10537312403) (lf 10537312403)) (lf 35737416605713) (lf 132505178546321) (lf 3178765)) (node (node (lf 10404369013426501156891) (lf 1597560) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228358203) (lf 123710025097375) (lf 3522881)) (node (lf 123705863954589) (lf 140200551866527) (lf 1925227) (lf 3441023)))) (node (node (node (node (lf 1597587) (lf 9664552976) (lf 1597587) (lf 1597587)) (lf 319523) (lf 141300197695665) (lf 1957999)) (node (node (lf 95118293049477) (lf 138549069316126) (lf 95118293049477) (lf 95118293049477)) (lf 1925295) (lf 14027432133) (lf 17181941948)) (node (node (lf 47832447000599) (lf 138550545711156) (lf 47832447000599) (lf 47832447000599)) (lf 106114751733905) (lf 15101272279) (lf 3178789)) (node (node (lf 85837127663781805736230924) (lf 131955757547606) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115557187765) (lf 1153045214564843680) (lf 3178845))) (node (node (node (lf 13221798021) (lf 13423018008) (lf 13221798021) (lf 13221798021)) (lf 125906229436549) (lf 15369576645) (lf 140203773452463)) (node (node (lf 82209907429036952849072140) (lf 14362001443) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906218149) (lf 14027448463) (lf 141304358772929)) (node (node (lf 118208171532423) (lf 12885450816) (lf 118208171532423) (lf 118208171532423)) (lf 1499191) (lf 14899962010) (lf 3244331)) (node (node (lf 7010483411371519295630) (lf 15301804132) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 7084401006900703232156) (lf 1612345848116068390) (lf 3228009))) (node (node (node (lf 11208417415) (lf 100066027552796) (lf 11208417415) (lf 11208417415)) (lf 96218610196615) (lf 7896134315035445444742) (lf 132507192107217)) (node (node (lf 84672462880915) (lf 16912769148) (lf 84672462880915) (lf 84672462880915)) (lf 11745419407) (lf 132505178595529) (lf 3326211)) (node (node (lf 119307280507017) (lf 14362894422) (lf 119307280507017) (lf 119307280507017)) (lf 106115288719529) (lf 69825498701855) (lf 3522871)) (node (node (lf 35736342732825) (lf 16107110512) (lf 35736342732825) (lf 35736342732825)) (lf 96114251527134608856825886) (lf 128108608659657) (lf 3449251))) (node (node (node (lf 110512261111943) (lf 10940039198) (lf 110512261111943) (lf 110512261111943)) (lf 10920940892388331929608) (lf 12175328519692063703106) (lf 1024101)) (node (node (lf 10537345173) (lf 11275272232) (lf 10537345173) (lf 10537345173)) (lf 62125695639569) (lf 8855446076609906966672) (lf 3522833)) (node (node (lf 120407194837147) (lf 17047249022) (lf 120407194837147) (lf 120407194837147)) (lf 12685107355) (lf 122609976598687) (lf 3293511)) (node (lf 106113677910161) (lf 7084410014100092207262) (lf 1958123) (lf 83572547584016))))) (node (node (node (node (node (lf 155655) (lf 92368640737296) (lf 155655) (lf 155655)) (lf 106113677893777) (lf 11806208975238779502624) (lf 68727060930637)) (node (node (lf 110511187370117) (lf 10603749406) (lf 110511187370117) (lf 110511187370117)) (lf 8560118005452542083208) (lf 1695939) (lf 2089143)) (node (node (lf 10537312389) (lf 12080144436) (lf 10537312389) (lf 10537312389)) (lf 97318524493969) (lf 1605780) (lf 3424537)) (node (node (lf 51129237069845) (lf 1638507) (lf 51129237069845) (lf 51129237069845)) (lf 35738222026781) (lf 9371950412022486253726) (lf 3260747))) (node (node (node (lf 2483101701) (lf 139647641436176) (lf 2483101701) (lf 2483101701)) (lf 29139809902597) (lf 9445602264933595480224) (lf 69826572574767)) (node (node (lf 87420906365063) (lf 12080930868) (lf 87420906365063) (lf 87420906365063)) (lf 3288703013) (lf 15906480269) (lf 210015244632158)) (node (node (lf 87421443301523) (lf 13423263798) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 119311441666201) (lf 3211559)) (node (node (lf 103914386137229) (lf 126458870415456) (lf 103914386137229) (lf 103914386137229)) (lf 139100906021021) (lf 130307497435301) (lf 3408225))) (node (node (node (lf 2617368583) (lf 10201423896) (lf 2617368583) (lf 2617368583)) (lf 30239724216359) (lf 8412634141899923931268) (lf 1974385)) (node (node (lf 7674638247921714299016) (lf 15302156388) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288719399) (lf 14966972559) (lf 1157564759124345056)) (node (node (lf 7896026205551422750854) (lf 125357211287616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 170427993604118) (lf 68725987057693) (lf 3244337)) (node (node (lf 8191210140077751713934) (lf 15436021862) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 69823350956091) (lf 66527500755045) (lf 3285391))) (node (node (node (lf 22541666164743) (lf 117658213859356) (lf 22541666164743) (lf 22541666164743)) (lf 127005338427527) (lf 128107668906183) (lf 141303419347121)) (node (node (lf 29139004497941) (lf 105564391079976) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 123709085556937) (lf 3522821)) (node (node (lf 7969714099905612644488) (lf 15435874371) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973658265) (lf 105785658223678075989245982) (lf 3326271)) (node (node (lf 35736342700049) (lf 139654889193596) (lf 35736342700049) (lf 35736342700049)) (lf 106115691372719) (lf 132506789388489) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 9664225296) (lf 1204357) (lf 1204357)) (lf 123708011454609) (lf 1441187618913386528) (lf 132507057823917)) (node (node (lf 110512261177481) (lf 123155906297886) (lf 110512261177481) (lf 110512261177481)) (lf 385059) (lf 1925339) (lf 139653413519542)) (node (node (lf 1237015) (lf 123157382692916) (lf 1237015) (lf 1237015)) (lf 132503030849681) (lf 188022797295686) (lf 3293467)) (node (node (lf 33537050976269) (lf 16913072252) (lf 33537050976269) (lf 33537050976269)) (lf 35738221977629) (lf 1585320401457348640) (lf 3211601))) (node (node (node (lf 9463472261) (lf 10939990040) (lf 9463472261) (lf 9463472261)) (lf 99517413531813) (lf 565315) (lf 110621361578709332567638062)) (node (node (lf 113810124972175) (lf 12886237248) (lf 113810124972175) (lf 113810124972175)) (lf 4094009357) (lf 7449747535) (lf 1720444884026638398)) (node (node (lf 100615985504407) (lf 126456051843126) (lf 100615985504407) (lf 100615985504407)) (lf 101716973625493) (lf 123709622395033) (lf 3375401)) (node (node (lf 846764701413179532) (lf 15033368672) (lf 846764701413179532) (lf 846764701413179532)) (lf 106115557073053) (lf 129757741613220) (lf 3514795))) (node (node (node (lf 9597689991) (lf 138548666662936) (lf 9597689991) (lf 9597689991)) (lf 56627600613383) (lf 12027664488512300269574) (lf 62129856716849)) (node (node (lf 1204243) (lf 1925155) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 62128917192783) (lf 3162371)) (node (node (lf 1261025489527685140) (lf 131954281152576) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12819292327) (lf 53332690034775) (lf 3424565)) (node (node (lf 53328528793629) (lf 16108052592) (lf 53328528793629) (lf 53328528793629)) (lf 35738356146207) (lf 66527500754985) (lf 3441009))) (node (node (node (lf 9739988966106397196292) (lf 10469859356) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8486322024707295297670) (lf 8560262142083443769540) (lf 8892402629997261095088)) (node (node (lf 99516071190675) (lf 117659019165736) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446959) (lf 123709085556881) (lf 3211529)) (node (node (lf 7969822190145161560200) (lf 16107044931) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 833265998702641304) (lf 123710025162959) (lf 3440961)) (node (lf 88521357631641) (lf 140200686117039) (lf 1080992019110461608) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 123154966773776) (lf 1335431) (lf 1335431)) (lf 8265006124671490523280) (lf 141300197744817) (lf 139104127590573)) (node (node (lf 86321394720901) (lf 15771877406) (lf 86321394720901) (lf 86321394720901)) (lf 1925293) (lf 7315529805) (lf 141304224653501)) (node (node (lf 47830836387863) (lf 15772057652) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766673) (lf 1540282755446259734) (lf 3359007)) (node (node (lf 85835946946058649289785356) (lf 126458199326806) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 33538661785629) (lf 1153045214564909264) (lf 3490135))) (node (node (node (lf 13221601413) (lf 105563317338136) (lf 13221601413) (lf 13221601413)) (lf 125905424130181) (lf 1459221259950268482) (lf 140203907735759)) (node (node (lf 927837190414786694) (lf 1597603) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906250925) (lf 14027448519) (lf 141304359002305)) (node (node (lf 100615985488019) (lf 12214796342) (lf 100615985488019) (lf 100615985488019)) (lf 101167217803412) (lf 6241869851) (lf 3522857)) (node (node (lf 105014166282383) (lf 15301697636) (lf 105014166282383) (lf 105014166282383)) (lf 139100905971885) (lf 61029808136231) (lf 3457383))) (node (node (node (lf 10134610055) (lf 10940022812) (lf 10134610055) (lf 10134610055)) (lf 88859811084653856798556166) (lf 113812943986823) (lf 13577312605488510795824)) (node (node (lf 10134659219) (lf 983075) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 12396644407632502292496) (lf 3252619)) (node (node (lf 84122774184073) (lf 1638467) (lf 84122774184073) (lf 84122774184073)) (lf 106115288719541) (lf 69825498701911) (lf 3424567)) (node (node (lf 35736342749201) (lf 16913358972) (lf 35736342749201) (lf 35736342749201)) (lf 69823216705567) (lf 66528037642281) (lf 3252619))) (node (node (node (lf 110510650499207) (lf 138548935098396) (lf 110510650499207) (lf 110510650499207)) (lf 57727112241161) (lf 8560262142083443769480) (lf 1024121)) (node (node (lf 12147925139) (lf 11275165736) (lf 12147925139) (lf 12147925139)) (lf 62126769446957) (lf 132506252353681) (lf 3211535)) (node (node (lf 10404369013426501148690) (lf 16912449603) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228341787) (lf 140202833862815) (lf 3547567)) (node (lf 88521357598865) (lf 105015642808479) (lf 893035) (lf 3473791)))) (node (node (node (node (lf 873787397950718084) (lf 15771762704) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351843) (lf 141300197695649) (lf 69826572574823)) (node (node (lf 918828891648401540) (lf 139648580960286) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532067) (lf 15906513101) (lf 16980476092)) (node (node (lf 47830836371475) (lf 139650057355316) (lf 47830836371475) (lf 47830836371475)) (lf 132504104607913) (lf 14564384969) (lf 3227941)) (node (node (lf 88521223397525) (lf 14362280022) (lf 88521223397525) (lf 88521223397525)) (lf 106115557187741) (lf 9445746397715736690848) (lf 3277149))) (node (node (node (lf 1105927) (lf 117657945423896) (lf 1105927) (lf 1105927)) (lf 6641602578041397330052) (lf 13490495621) (lf 9372026984762366017710)) (node (node (lf 82209907429036952849072136) (lf 14362632278) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12684992653) (lf 14966972615) (lf 141304224686305)) (node (node (lf 6715326495144419672198) (lf 13087801408) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638307581975) (lf 68725987057755) (lf 3260715)) (node (node (lf 8191075032088930599054) (lf 138553766936676) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9298023808194401632412) (lf 13208364209916567142438) (lf 3309933))) (node (node (node (lf 13355901063) (lf 105563585773596) (lf 13355901063) (lf 13355901063)) (lf 127005338443943) (lf 8486430125394151096454) (lf 132507192107185)) (node (node (lf 1220629) (lf 17046683683) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 114912858284177) (lf 3350935)) (node (node (lf 101715631349909) (lf 15033172035) (lf 101715631349909) (lf 101715631349909)) (lf 106115288719513) (lf 69825364451415) (lf 3440955)) (node (node (lf 53328528777241) (lf 138554572243056) (lf 53328528777241) (lf 53328528777241)) (lf 96114251522628260181950494) (lf 128108608659625) (lf 3473785))) (node (node (node (lf 84122371432581) (lf 92369580261406) (lf 84122371432581) (lf 84122371432581)) (lf 10920940892388331913224) (lf 1695949) (lf 1024053)) (node (node (lf 99516071190661) (lf 138549740404776) (lf 99516071190661) (lf 99516071190661)) (lf 62126769446929) (lf 14564237461) (lf 3391763)) (node (node (lf 120409073901723) (lf 14362935382) (lf 120409073901723) (lf 120409073901723)) (lf 12819325083) (lf 140202699514015) (lf 3342663)) (node (lf 123705863954577) (lf 9371810785588751548590) (lf 1941613) (lf 85771570872336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x102a235c46b09f1 0x143a4f4c1cd0796 0x24d24f5c44b0aaa 0x1a7a4f6c92f0b96) (w 0x1f743d449ef8706 0xed419d49f18e0e 0xcea11cc1050472 0x1aaa4f9c1050466)) (q (w 0xfbc15149f587b6 0x156428a43e587ca 0x27de3f9879087df 0x1e5437187b70b79) (w 0x1e563f987548dc7 0x27ee1a289f98e06 0x15744fa49fd829e 0x28063f687ea93ff))) (q (q (w 0xa441ec82470685 0x1b5c38e873d0456 0x2c36786d50da2 0x1c7630f86a88457) (w 0x124405080ab018d 0x1ac434383fc9407 0x182c01d844687fb 0x281634c85010a06)) (q (w 0x281e0cf80d90301 0x1444504c9f70e05 0x1b843fa86aa9417 0x48c1a246e18f26) (w 0x283e3f987f0941b 0x146a508c6e10a21 0x1412509c56f08a6 0x285e0858a15887e)))) (q (q (q (w 0x24421f7c11707dd 0x286648c891d0c16 0x239a50dc1fb02d9 0xa8a50ec36706ca) (w 0x5b250fc3e307da 0x14b44c64a2183f2 0x8d42d84a23909a 0x14b44854a25887a)) (q (w 0x28a635b869c944f 0x2542515c1030a05 0x28b64d7889b0402 0x1a62517c7ed0ed9) (w 0x253c4a38a318c16 0x1f9c3c14a3392a6 0x1bde23e86f7146b 0x214451bc3ad1451))) (q (q (w 0x28ee41b8a39909e 0x1fc451ec7f30f49 0x1d3a520c591147f 0x172c32c474f8fba) (w 0x279435b89509487 0xfe41aa4a4593c6 0x292630585a8948f 0x14b44a04a4b887a)) (q (w 0x239c1b08920949b 0xd7c1b488e4949f 0x28f43c84a4f949e 0x1eb63d787ac947b) (w 0x28bc3a64a518ee6 0x2956343892094a7 0x1b943fc4a5792aa 0x20c41b1883694b3))))) (q (q (q (q (w 0x10e42804a1d943a 0x8d44dc82a294b7 0x146a52ec21f045e 0x14b44934a5f88b2) (w 0x298e1e686aa94c3 0x1a72532c7f30ed5 0x171c4d24a678d6a 0x29ae3ca876a94d3)) (q (w 0xa8a536c10310b5 0x10e42844a6f8622 0x29ce0f781be94e3 0x1a7a53ac4f10b41) (w 0x40c4854a778bfe 0x29ee081890294f3 0x1c4a53ec60b0d41 0x40c48f47138dca))) (q (q (w 0x2a06081891894ff 0x11f43a087a30f11 0x3dc19a4a838522 0x2a1e07b801e950b) (w 0xcea544c31f0845 0xeb434e4a8b845e 0x7e41f88428951b 0xa4436f8742951f)) (q (w 0x2a4613083548e87 0xee434e4a9387d2 0x29b607e8a6c952b 0x2a5e47183611205) (w 0x2a5c1b3835b11c9 0x21641b0885c952f 0x2a6e3f6874c9533 0x25d646c8975003d)))) (q (q (q (w 0x2a7642585d11085 0x42454fc3b90669 0x2a8e12d83549543 0x10343f8ca650fe1) (w 0x2a9611a833894cb 0x2a9e487820d1209 0x2aa610f8221050d 0x1dbc3edc7dd0fb5)) (q (w 0xc7c360842a9557 0x1ece3f987b2955b 0x19b2557c60b0cd5 0x1d041484ab18c16) (w 0x179413182888e83 0x2ad61fc81c49567 0x144255bc7f10e39 0x1e943c8c6eb0f22))) (q (q (w 0x7a55dc5911573 0x7a444c87d1112 0x2aea55ec1310252 0xc7c1444abb8aae) (w 0x2af449d4abf8bda 0x29ac2054abd92fa 0x1bac3aa83469583 0x2a1e0858a868dd7)) (q (w 0x103a561c08d02cd 0x29ac1a04ac58392 0x2b1e1e683428683 0x2b061e68ac10685) (w 0x5ba3f5ca2f0fd5 0x14ec2c040f981f2 0x7140de84bf145f 0x2b2e21e85ac9593)))))) (q (q (q (q (q (w 0x143a566c1db1055 0x1e4a372c6e50f2e 0x2b3e3fa87938fba 0xf4c2064ad18a1e) (w 0x1f743ab4ad383b6 0x1aac1a187578fea 0x1cf43eb86d495ab 0xaf430d4ad78016)) (q (w 0xa2a56cc5a90b5a 0x186e30d82b7057a 0x1cc256dc3b70545 0xe9456d47318fba) (w 0x2b763d6859095b7 0x14f256fc5570a1d 0x18542d44ae182fa 0x2b961e6840c95c7))) (q (q (w 0xe9e1d383bb0545 0xffa1ddca3f0d55 0x2b9e0e281bf06fe 0x1e5a36ec6df0db9) (w 0x2ba63ad86df8f5e 0x2b52575c0f30669 0x102a576c55d07b6 0x163a577c58f14a2)) (q (w 0x2ba41a34af1947a 0x203c0f8886095d3 0x1c36374870c95e7 0xebc50f4af582aa) (w 0x2bde0f9842b0852 0x164a57cc4d50b21 0x1b540054afb899a 0x5ec0e046d58dae)))) (q (q (q (w 0x2bf603681528daf 0x1cda57fc7430f95 0x1ba43ae47378dd2 0x2c0612f82a28ebb) (w 0x1d4a581c17b0359 0xc7421047538dd2 0x2b5e56b8290960b 0xa42583c23b0665)) (q (w 0x1e1423e473d8e7a 0x2c261ce82a28f0b 0xe8e1da83a30545 0x1eac3e8c7d30fa1) (w 0x2c2e2c9865b0f57 0x1c12586c57b15c1 0x1f523a6c74d0fda 0x1ba63ba865b0dd2))) (q (q (w 0x164a15cc2b90669 0x185c2d54b0f93e2 0x2c4e08a83489623 0x2c560f581df10bd) (w 0x1b3e36886cf0015 0x1082368c3db1625 0x1f4c3994b1787d2 0x1a9a58cc7090e67)) (q (w 0x163a3cbc79714b2 0x1b440a4a5983be 0x2c7608c81529637 0x1c1a58fc1fd0841) (w 0x2c863b787078fba 0xf2c1a44b23829e 0x155c5788ade964b 0x2ca608b8882964f))))) (q (q (q (q (w 0xb4c31683c715fd 0x140a57fc6a70d56 0x193c2c84b2b81be 0x2cbe22285ac965b) (w 0x2cc62078b2102a5 0x6aa599c0e902a9 0x2640644b3582f2 0x145451e8590966f)) (q (w 0x2ce618d80c8947b 0x2cee47785571201 0x3d459ec17901b9 0x32c04d84f8967f) (w 0x3125a0c2030186 0x1fcc3974b4380fe 0x22c065472f8eaa 0x2d160be81aa8eab))) (q (q (w 0x159c23e8a350f41 0x1e8604b8b428acf 0x103a51ac2dd016d 0xea45844b4385f2) (w 0x1d5619087548753 0x19521a0c3410819 0x2c8c2074b098bfe 0xe540ee840e9647)) (q (w 0x15941e986aa968f 0x2d2e15b869a9693 0x1a9a5a6c0ad0195 0x1f743fa4b4f8c3e) (w 0x2d4e28e850496a3 0xea25aac06d1025 0xa8a5abc3ad13ae 0x1de21cfc39f075e)))) (q (q (q (w 0x90419943af8fce 0x18ac5414779852a 0x10d454346298c52 0x5bc0198336950f) (w 0x15944fa4b5981fe 0x1f743fa86ae93eb 0x40c19b46af8f6a 0x1abe35785ba96b7)) (q (w 0x1ed25aec4e70b41 0x1f4c3db4b5196a2 0x13842b7859e8f6f 0x2d86081833496bf) (w 0xa8a5b1c0ad05c9 0x10ac1f083e70632 0x27dc3ec4b65884a 0xa8a5b4c51116cf))) (q (q (w 0x5ec1c04b6b87c2 0x2dbe0bd81aa96db 0x5a25b8c5cf1309 0x40c2824b738a56) (w 0x2dde24f85a096eb 0x2a5bcc4a70141 0x15a428d46dd8dba 0x175c2ea89ba96f7)) (q (w 0x278417e882696fb 0x2e0605681c496ff 0xcda5c1c0a70195 0x1fc43564b85847a) (w 0xae615c8336970f 0x2e26007800d028d 0x20825c5c61f0ca9 0x1dd25c6c2fb05f2))))))) (q (q (q (q (q (q (w 0xb740e247758eee 0xd525c7c3f706aa 0xd40d74b9185aa 0x2d2456785109727) (w 0x2bc2654b958aca 0x141421e8240972f 0x178423b4b99866e 0xbf440c4b9b89e2)) (q (w 0x540a14b9d9376 0x1f743da4143828a 0xec41d082a2828b 0xf9c5c884288f6b) (w 0x2e461f483548fbb 0x2e6a38dc7770e35 0x2aac2064b9b88b6 0x2e862958a2a973f))) (q (q (w 0x262a5d1c5fb0d31 0xeb419a4ba58bae 0xd415d8240974f 0x28d602c8a349753) (w 0x9b25d4c21f1751 0x17f4322426d8442 0x118e21a84628c8b 0x18fa320c5fd0c81)) (q (w 0x10d422f463f8bfa 0x117621a845c88bf 0x284a223c433088d 0x8841374a138a46) (w 0x9ae110826a84df 0x190a230c43508c1 0x17ec30c46438bfa 0x90610f82408c33)))) (q (q (q (w 0x90a11fc21f047d 0x14845ba4243843e 0x18262fb86089757 0x96212ac21d04a9) (w 0x87412b4259843a 0x10be217843684af 0x114221bc431089d 0x17e4317444f8862)) (q (w 0x18be2fc863088a3 0x8b2316c5f90c59 0x4ec549422d8436 0x2a4e03e8ab28c63) (w 0x1e82559c8e11579 0x48c59247a18406 0x2c961db8b4a957b 0x1de230dc5fb0c35))) (q (q (w 0x12345024779853e 0x18a62fc8628940b 0x8aa501c0191405 0x1b6c005422b8436) (w 0x1b4e369800a8db7 0xb2005c6d90015 0x1bfc06a402d8dce 0x1b6639c829081ab)) (q (w 0xa42373c73b0521 0x1d7c1bc42918e7e 0x1bfe3c0847c86f3 0x11f239cc78308f9) (w 0x1e2423e473b8f0e 0x11f63c5847c8e7f 0x1c5a29cc79b0a71 0x1fb406a47178fe6))))) (q (q (q (q (w 0x1bee3e986fa81ab 0x1c62385c7af0e15 0x1ddc38a47198f5e 0x1bf63bb86fc8e2b) (w 0x1c92016c7770059 0x1f9436c47258fca 0x1bfe3f286fe8db3 0x1b9a369c7e70da5)) (q (w 0x1f9c39c46e78fce 0x1bc63eb86f08e73 0x1ca238fc7d70e3d 0x1f5c3bd47298fae) (w 0x1dde3eb87bc8ebf 0xa42005c7c70015 0x1f1c39d42918f8e 0x1be63d186f88e77))) (q (q (w 0x1df2387c7a30e1d 0x1e8c36d477b8f46 0x1cfe3d1873e8db7 0x1c8a3b3c7690ecd) (w 0x1da438847238ed2 0x1cb63b4872c8e23 0x1d22379c7690de5 0x25b400f47498ed2)) (q (w 0x121e243801e8ed3 0x7a219c433003d 0x10b400f477d9166 0x10d621a801e885b) (w 0x7a240c481003d 0x23ac00f448d891a 0x1e0e4b2801e8f03 0x7a3c3c959003d)))) (q (q (q (w 0x25e400f4789927e 0x1e6e4be801e8f17 0x7a3d1c971003d 0x249400f47af92ba) (w 0x1f1e4b4801e8f7b 0x7a3e9c83b003d 0x242400f47d792c2 0x1f9e408801e8fcb)) (q (w 0x124200fc863003d 0x22dc248401d803a 0x4e00984908fdb 0x1fb200cc0190921) (w 0x23443b4449191a2 0x1df610c877c8ed3 0x18c2216c8b50859 0x228c3c0463186ba))) (q (q (w 0x1e0e46387828f03 0x1e223c3c8bb0f0d 0x23743c54789915e 0x1e6e470879a8f17) (w 0x1eba3d1c8d50f45 0x22ac3de47af917e 0x1f1e46587c68f7b 0x1f5a3e9c82f0fa5)) (q (w 0x229c3f247d79186 0x1f9e40287e68fcb 0x281200fc857003d 0x3450147ed8906) (w 0x283453584068fe7 0x17544c144078796 0x179c21e8478900b 0xcc120481189e2)))))) (q (q (q (q (q (w 0x25d241dc3370572 0x274c0098019003a 0x4c4094843290c7 0x22de1e58a0c9167) (w 0x1fec461c75d0689 0x48c1ed89f511a3 0x242611a833691d7 0x1864492c2c10d39)) (q (w 0xa1c1598242927f 0x90e13185e51526 0x11da4accaab0815 0x24ea4aec4f10bda) (w 0xcda4b0c3d30796 0x174448849658466 0x17444f049699232 0x174449a496d9382))) (q (q (w 0x17444c14971925a 0x171c2e889c492f3 0x24fe49f869892fb 0x19dc4fac679137d) (w 0x281627085969407 0xf2c4934b4b8ae6 0x19ec4884bad9116 0x24fa5d8c679175f)) (q (w 0x2ece34c85010946 0x2daa203c38f080d 0x10ac212830b062e 0x2ed61f3842896d7) (w 0x2dae5b587b50616 0x30a5dbc51f0a09 0xcca5dcc2d705c2 0x1de63bc8bbb8072)))) (q (q (q (w 0x109459282d70546 0x2b5a5decba70856 0x2ef2127c249049e 0x1de419a4ad7875a) (w 0xc5c18582a28ef3 0x9fc03280cc977b 0x2efe13882231752 0x16ea5e0c1110da9)) (q (w 0x2f1630f8bc3849a 0xf5413c82250e81 0x1aaa112c3d9067e 0x134423e4bc78aa2) (w 0x180c23e4bc9899e 0x2f242c8865b0ab6 0x1b7436d8225178e 0x53c03580670222))) (q (q (w 0x1b745e4422582aa 0x2ea419c4bcb978e 0x180c3294bcd835e 0x2f242a886a6979f) (w 0x2f3c23e4bd18c9e 0x16442ad85510d4a 0x2f4e1ea874317a2 0x5525eac64f0d51)) (q (w 0x2f6636a8bd781ca 0x163a53bca770cb5 0x2ef22a9c5410aa6 0x9f25edc42716da) (w 0x16425eec153067e 0x103a5efc6590d4a 0x17e432a4be185f6 0x86c13c4be38bee))))) (q (q (q (q (w 0x15e45704be5843a 0x5e409c80dc97cf 0x2ef44114be981e6 0x2f725f5c8d913a6) (w 0x20625eec7370e1a 0x18225f6c89103fa 0x1b723dfc73f0f7e 0x19c36e4bef8232)) (q (w 0x28fc2c74bf180d6 0x2fce0888344947f 0x9f4114824b0dba 0x8a65f98bf104fe) (w 0x1f7a5fac68d126d 0x174c4de4bf78e66 0x15442c74bf98bae 0x24ec1f8888297f7))) (q (q (w 0xfa41f5889e97fb 0xd5c1994bfd97fa 0x3006032827e97ff 0xe6e1cd82910ec1) (w 0x21ac601c1091799 0x301e6018866980b 0x7240ef86791809 0x2c3804c0984e2)) (q (w 0xac07581190017 0x5540a9827f17e6 0x1cdc386875d17ba 0x81c28f8b548e03) (w 0x9c40848c030a06 0x303628f8b2a9817 0x21e44358865044a 0x1c3419387011816)))) (q (q (q (w 0x15045fd47018e6e 0x38436e8bc917f7 0x896033806b044a 0x2efc159c2b30481) (w 0x9c4282843f0672 0x2efe28f87e30e6e 0x11c425283170141 0x29c22c80c50196)) (q (w 0x2efc07b810b0f36 0x2cac0a74c0b8a3e 0x147c605889f022a 0x1f8c38688271322) (w 0x13340368065030a 0x302e25280a09657 0x8ac0628471054a 0xcfc053845904f2))) (q (q (w 0x42c0a787830222 0x2efc28f80df01ee 0x89444888191306 0x133459583db07aa) (w 0x283c39b870d0eba 0x1f443f087ad0fb2 0x1ac03281850fbe 0x1f8c5ee806d00ce)) (q (w 0x1f7c3e8870114ee 0x1f6450787e10f5a 0x2efc4c8422b8fc6 0x2efc4c1433f904e) (w 0x2f1c5e482291032 0x1f8c39b875d067e 0x135426687d9141e 0x6cc0c3858e867f)))))))) (q (q (q (q (q (q (q (w 0x224408a855d029e 0x61e5e38bc90452 0x4640358bcb1655 0xcfc06f814f02aa) (w 0x2fcc3ec8a0f0e1a 0x1b7219fc7e30eba 0x9e413f824b00d6 0x11f411487bf055a)) (q (w 0x16442a08545096a 0xcfc32d86590b26 0x1d74349822b17e6 0x1f7c3e887010e6e) (w 0x1f6450787e10f5a 0x8945f6422b8fc6 0x270219fc4d507b6 0x2f7419f8b2b8cf2))) (q (q (w 0x283c3f187370e1a 0x1f443f087ad0fb2 0x2fb219fc6910fbe 0x61c5e481b10452) (w 0x227a0c3c4d5178e 0x8a40fe8bc90aa6 0xcfc0c389c1104e 0x1cdc386875d09aa)) (q (w 0x1f6450787e30e36 0x29dc34887e10f5a 0x1eb43e887010456 0x1f643f087df141e) (w 0x24b20c3c6910fc6 0x2f940c3822b8cf2 0x1a343ef87d117c6 0x302434887e30e6e)))) (q (q (q (w 0x251a0c3c68517f2 0x1c341e68bdd044a 0x8965f1873717ca 0x8942068229128d) (w 0x1d743ba8bfb1792 0x8965f1873717ca 0x251a19fc1f110bd 0x1a3449045538cf2)) (q (w 0x2efe346893a8e03 0x16ea19fc33f1019 0xf42234bcb8c3e 0x1624366869c981f) (w 0x53a0c3c1870c8e 0x303a608c11101c2 0x1a140c34c0f8946 0xf6c2ae86ac830f))) (q (q (w 0x305633c89629827 0x8a423e4187830e 0x2f7c24c84b50a6a 0x164c2c8865b0cb2) (w 0x26525efcbe317ca 0x61e0c38c178cf2 0x7240ef8c0310e9 0x306e34489c69833)) (q (w 0x181432a8c1d8c3e 0x235c1ec83d50e86 0x1cdc1144c1f93a2 0x2f1460d42298eba) (w 0x235c11487bb1843 0x25cc4e88bfb1792 0x27445fd8bc9183e 0x1ecc6104c1f92e6))))) (q (q (q (q (w 0x2fc2611c7a51843 0x8a43868bdd1822 0x2fec60f8bc90faa 0x25cc4e888d71846) (w 0x2fe460e86588453 0x2f7461087cc97bb 0x30644de8bf90452 0x147c4c64bdd84e2)) (q (w 0x2f7443a81090a06 0x4242814bdd93ca 0x2fd43428bdc97e3 0x15f42bc886297bb) (w 0x61c5ee899e983b 0x2f7607086da830f 0x2f7a60fc61f0b71 0x89639b875d044a))) (q (q (w 0x4c00c801d0f11 0x1a1411289549843 0x24f43d687d9141e 0x1f843ef87d1128e) (w 0x217c38086910fc6 0x1f8c3ba840f1286 0x2c541c18bf90d22 0x8960c383ad0772)) (q (w 0x2f7a612c68512a9 0x27945fa89730452 0x1eb44de8bf90d0a 0x1dcc3ca87310fa2) (w 0x103c3b5876f0ee2 0x8944cf895110ea 0xe0c1d683b9162a 0x18943534187830e)))) (q (q (q (w 0x4c00c879a844b 0x20c066422993b6 0x1dc5c14731812e 0x2f7e1f884269707) (w 0x332613c3570841 0x25c041801309be 0x30ae04c80c29853 0x1a344964c2d814e)) (q (w 0x309e1f48c26985f 0x202a1ebc3d70d55 0x2f02618c1fd0d1a 0x193c3534bc18232) (w 0x37c2834c338b22 0x9cc1258bd8986b 0x2f662a287850686 0x2f445ea83d50e85))) (q (q (w 0x10cc0878a5e97a3 0x37c07b810b029e 0x264428f85030a02 0x16442a68a2911c2) (w 0x1a245e189ca97ab 0x2f543278c378d0a 0x1c0617d87009873 0x1efc4da861f0ca5)) (q (w 0x2f442c985450d12 0x30cc5fd855b185e 0x30ee4b188c5136e 0x30dc21383eb1259) (w 0x2f544e0864f0d6e 0x19e44a38c051876 0xbec173869304e2 0x1f8c38682f305d6)))))) (q (q (q (q (q (w 0x1eb43ec8a0f0f66 0x1a443ef87d10fc2 0x2f642c94bd597f2 0x24a46088bd117a6) (w 0x156c2ae888d184e 0xbac1738c3317f6 0x1f8c386875d05e6 0x1f843d687d9141e)) (q (w 0x22f434887df0fa2 0xbec4a1899912b6 0x2f4c51489a297a7 0x2f544ca8943180e) (w 0x2fe40c382fb04e2 0x1a344414bd39812 0x2fb25eac5910aba 0x193c33c86a70aba))) (q (q (w 0xbf43808c3117aa 0x1f843d687d9141e 0x20025eacbf90d22 0x2fb25ecc20703e6) (w 0x304a602c2fd0cf2 0x154a603c55d165a 0xbec5ea8c07180a 0x1f843d687d9141e)) (q (w 0x2efa5eacbf90d22 0x30925dfcbd50d0a 0xbec5ea8bbf1872 0x1f643d987e30e1a) (w 0x2fe434887e10f5a 0x2f5608a8344977f 0x30245e98bbf182d 0x1a244a44bbf830e)))) (q (q (q (w 0x1c0461282fb178a 0x1ecc5df83ad1286 0xbec5fc86910fb2 0x4f452f4701830e) (w 0x10fc07b897514bf 0x2efe28f85010a06 0x30440a980e517dd 0x2efc4c64bd382aa)) (q (w 0x2fbe4cf85910a9a 0xf541a1827317a5 0x1fec3a1875d0e1a 0xbcc1758bd11792) (w 0x2f4e2ae889a97a3 0x2fec5e8859117de 0x2f464b989d111ae 0x300a5f7c27302a5))) (q (q (w 0x2f42602c3ad040e 0x1aaa5e8c99f1846 0x2fe45e84c07941e 0x1a3449b83ad1832) (w 0x208c4cf8c0510ea 0x61c17d895105fa 0x27920c3c70104e2 0x267c0c38bd18d0a)) (q (w 0xa443b241878e02 0x111a1eec37507ba 0x6bc28384a5006e 0x147c28144a58212) (w 0x301632885928e03 0x25d2604c1871405 0x26f2608c7311706 0x30244f18c138cfa))))) (q (q (q (q (w 0x2f4c4f24187830e 0x302606f850497a7 0x306609c813d12e9 0x308e16482cb0d59) (w 0x2f7a612c0df02a9 0x287c2134c3183e6 0xeb46014c338c26 0x2f7e35d8bde9807)) (q (w 0x30de26c86ff0f19 0xcd261cc9cd12de 0xfdc5b14c3b86ae 0x54c139834696c7) (w 0x11f261ec70d0eba 0x178433747498e92 0x2f7e0fe8bde987f 0x16f2005c00b01d5))) (q (q (w 0xb1c2dd40eb8096 0x12d42dc4c418596 0xeac43b44b58962 0xeb461d4c43875a) (w 0x12602480ea988b 0x54c075c70d0fc5 0x31261d6869a988f 0x312e1ab83ad0665)) (q (w 0x24d21f5c3eb0845 0x313649c89210d82 0x1b543cf80e10a95 0x24f2627c7850e76) (w 0x31464bb896f0d82 0x1a82629c613143d 0x17e43534c339866 0x315e1e386aa98ab)))) (q (q (q (w 0x27544a58a3713b1 0x1acc35b894e98b3 0x255436089e098b7 0x1aec4f34c5d98b6) (w 0x317662e89df12a6 0x1a42075c0eb0d21 0x9ec62fc7330fbe 0x164425786a698c3)) (q (w 0xf42194c638ab6 0x140c28f898298cb 0x151c435810918cf 0x3dc3c14c698cf2) (w 0x53c06f8c6698d7 0x7c428f84a498cf 0x1d02636c3b917e2 0x1ac20586db070e))) (q (q (w 0x37c4e08155079a 0x26dc28f85030d0a 0x4640888963118a 0x31b4435898318ce) (w 0x1c3463381151122 0x1a4440c87e30eea 0x319e17c82e905e2 0xeb4637c6c10d39)) (q (w 0x30bc633894718e3 0x2c760338b1c98cf 0x2f6a633cc67137d 0xee436086a118a6) (w 0x21ac4a388911032 0x77c0f581d503d2 0x31a44df8c670392 0x19e44dd89b9118e))))))) (q (q (q (q (q (q (w 0x147c50b4bdb830e 0x934015827a98cf 0x1a2403589b502aa 0x231408886db18d3) (w 0x1d0461e8b1d12c6 0x1c3439b88c5136e 0x21ac636889098e7 0xe241c38115137e)) (q (w 0x31cc1e1840b187a 0xba40f5868d125a 0x1dd417c881905e2 0x26d2636c6910fc6) (w 0x31a436e4c738d12 0x44458e8963118a 0x93421b85bc98d3 0x31a43bf8689136a))) (q (q (w 0x164c61e84ad163a 0x1cdc3d987ad0b1e 0x1f8c3ec87e10e1a 0x1e0a61ecc2f0d22) (w 0x31a6009801d0032 0x77c4358c031405 0x251c1388c3d0392 0x2f6e33c8bdb18da)) (q (w 0x53a601c10b0f15 0x2c6413f4c3d81d6 0x23745ab4c6d82aa 0x4242834b57875a) (w 0x1b041918c3298eb 0x22ec4c488131116 0x3192619c98f1316 0x2aac3484c65843e)))) (q (q (q (w 0x146a63bc40f1557 0x1a4263cc10f0a9a 0x25346104c7b8fc6 0x31f6309869a9843) (w 0x1acc34e4c7f876e 0x320e00e84349903 0x1a144e083cd185d 0x1a443f18775081a)) (q (w 0x19e45ed894703d6 0x30be51b8a0297b7 0x26fc1d68c6f1375 0x61c33c8bdb0cee) (w 0x17542e78c7297b7 0x314c33a4bdb97b6 0xbc43a04c53884e 0x1acc63f4c6f85d2))) (q (q (w 0x4c00c87ae98e7 0x108a642c99b003a 0x305a643c35707d2 0x301c3b54bdb97b6) (w 0x322e0f88c109913 0x298a3b2c76507bd 0x2f6c6094c8d947e 0x3dc15c8b98991f)) (q (w 0x4f45e94b99942e 0x25d422c851b0d0a 0x153434683711732 0x267a5e9ca1711b2) (w 0x2a0a5facbdb17ea 0x1a344cf4c9198ae 0x32565078a629927 0x55264bcbdb1319))))) (q (q (q (q (w 0x283c3564b219642 0x2e1e5c3840c9933 0x9c40a4851f17a5 0x2efe60e8bbe97a7) (w 0x1dbc0d981890815 0x53c38187070e2e 0x37c5df889b022a 0x21d4646851f0a06)) (q (w 0xf3428f8bf114b6 0x279464b8bf517a6 0x2f6c4a8899f0d0a 0x306460e851a8313) (w 0x2efe3ca83448e2f 0x267a5e9c3f10d61 0x42461d4bd197a2 0x31c44f14bf58756))) (q (q (w 0x61c4ee8189191e 0x19f44f1418997b6 0x32360fe84269833 0xc8c27a81fd18a5) (w 0x18743534c538d82 0x54c4fc86d0991f 0x147c52d46d1822a 0x1d5e3ab89fe93f3)) (q (w 0x3042252c3ab0949 0x2fa419184a509ea 0x21d44a8889b1046 0x77c0f581d503d2) (w 0x267c4ee81890392 0x140a0c3c18717b6 0x28fc355418981ee 0x15042a28c36894b)))) (q (q (q (w 0x28fe590840c93ff 0x2c861518adb18f9 0xd125edc3b910e1 0x1d743dd4c11879a) (w 0x156c2a887848f77 0x325e3ae834298fb 0x8a64ed801d0451 0x163a64ccc990f49)) (q (w 0x2c640a94c9b94a2 0x164a64ec27d1633 0x151c2c74c9f89a6 0xc6418682a29943) (w 0x328e10f83328633 0x108a652cc7f07c9 0x27c42c84ca78632 0x7a655c1551953))) (q (q (w 0x320a656c1090216 0x322641c45308b2 0x643d14caf861e 0x1daa658c9cf003a) (w 0x3dc6564cb3977e 0x2efe1e68bbe995b 0x32d603b84f508ed 0xf345df876b0819)) (q (w 0x3226644840c996f 0xcd21a0c24d0681 0x26c0d74bbb9776 0x32ee30886989973) (w 0x32f618780ad0191 0x32fe08483a30669 0x2232660c0a70185 0x1de46534cc3822a)))))) (q (q (q (q (q (w 0x331625d8642994f 0x331e47983591259 0x332608a83cb0689 0x1642665c4a3088d) (w 0xf2c0da44b5896a 0x9441a14ccd822a 0x94c1a34ccf8792 0x12bc25585b899a3)) (q (w 0x1e2225ac4b519a7 0x32c06680a7012e 0x1d4040878899ab 0x32c01780c899af) (w 0x336e17a840e99b3 0x28266ec7ad0fc1 0xbe06480cb005e 0x167a66fc10f06a9))) (q (q (w 0x130c231459f89b6 0x338e25f846299c3 0x339604380ff02dd 0x2ed2673c6bf0d31) (w 0x2d941d087b50632 0x2ed634588f496cb 0x23ea674cab90b1d 0xd52675c8f30ba2)) (q (w 0x9941aa4ced80c2 0x2d963608b6499df 0x196a678c07f02dd 0x13545854cf389aa) (w 0x4b40b64b0b85fe 0x1ab267ac07303ee 0x1440b74cf78c3e 0xae41204cf982d2)))) (q (q (q (w 0x238a67ec33719f7 0x2d442dd4cff8cf6 0x340e1d98a289a03 0x502682c11d0a21) (w 0x2ef4210414180ae 0xd40614d0783fa 0x342e21e85009a13 0x14742814d0d8a52)) (q (w 0x34464fb85129a1f 0x19d2689c2d504d5 0x2b3c5a74d1589e2 0x2dae1078b6a959f) (w 0xd0a583c3b5160d 0x4742894d17843a 0x346e3ca87d89a33 0x3476280803b0a05))) (q (q (w 0x53a07cc08501f1 0x7ac0a74d1f81ce 0x155c1e686e09a43 0x349631c86b09a47) (w 0x2852693c67b12e5 0x10f44ab4a15820e 0x34a6283867912c6 0x34ae4b18d0d12ad)) (q (w 0x34aa696cb670d21 0x13c44ab4d2b8cf2 0x34c605a81c49a5f 0x34ce1b382350675) (w 0x34d62b784db0b31 0x34de33d8a2b120d 0x1a7269cc3b30d41 0x11142834d3b8766))))) (q (q (q (q (w 0x141621e85049a7b 0x1ac2698c5751a61 0x346269fc6370afe 0x1a6a6a0c7d913ee) (w 0x2b2a6a1c6170762 0x182c2d54d45846a 0x2826504814e9a8f 0x7dc5614d499a32)) (q (w 0x282650485169587 0x352e0fb808b02c9 0x47421881df1a91 0x32ce659840a9a93) (w 0x2f5228bc11d0a2d 0xf3438e4d4d87b6 0x128e25186189a9f 0x6cc38cc7190eb5))) (q (q (w 0x354608a8cc90796 0x354e266854d0b2d 0x298a6aac43d0b51 0x155c5a74d578aae) (w 0x1e41b482889ab3 0x35762f58aca9ab7 0x10f45db4d5f846a 0x358628f8500976f)) (q (w 0x7a457c4d63887a 0x359e07e85029acb 0x255a6b4ca1f0841 0x34de4b98d370a5a) (w 0x256a6b5c7d90d21 0x34ac4b94d6d9ac2 0x35be3618d3a9a57 0x1a826a8c1d31aa1)))) (q (q (q (w 0x8342cd4b7796ee 0x29ac45b4d718d86 0x7742054d7393d2 0x35de2b88a5e9aeb) (w 0xf2c6bcc1d30815 0x35f618f86749af7 0x24226bfc6c31519 0x28c26c0c3670206)) (q (w 0x40c2824d838d7e 0x361e2b4853c9b0b 0x14f26c4c3cd0811 0x12ec3584d8b8ad6) (w 0x12742d04d8d8972 0x127624e85009b1f 0x30422c3c1fb0b0d 0xbec32c4d91823a))) (q (q (w 0x36561e686a89b27 0x20ea6cbc10f0689 0x179c4ab4d998122 0x36762e186909b37) (w 0x35b2694cd2912e5 0x37c08488611a92 0x19ec483843d1a52 0x34ac4af892312ae)) (q (w 0x248e4b98c1512e6 0x34a60f2838f18ed 0x102a22ac45508ed 0x15642c74d2b83ca) (w 0x244296816e9a93 0x36162968d849adb 0x20e433c896312ae 0x349c48389731246))))))))) (q (q (q (q (q (q (q (q (w 0x40c29085029247 0x367e34689229a4f 0x155c6d0c68712f5 0x1a2c4b34da39246) (w 0x3696078850492cf 0x4c46d3c07b02d9 0x36ae0808b849b53 0x1a626d6c6bf14f9)) (q (w 0x36c63058daf8d66 0x10c46968da30a1d 0x368e04884789a5b 0x31126d9c6b50d31) (w 0x3bc19b4db58206 0x2440b64db7846a 0x36666cc816a9b73 0x28926ddc431183d))) (q (q (w 0x25bc4ab88e90c16 0x36f62e185cb0b9e 0x34bc35f8d9b155d 0x155c6dd895f12de) (w 0x16e430e868712f6 0x1f644fb87b30a1e 0x25dc4b18dbd0d22 0x256c21886770cf2)) (q (w 0x241e491867b120e 0x259a557c3590669 0x241e6cf8923120e 0x16b2697c3591211) (w 0xfd45b64d9b89fe 0x36ee16c86429b3f 0x29ba6dec2350665 0xc241444305860a)))) (q (q (q (w 0x1542314a6f84be 0x130623784790982 0x217a6dfc03d047d 0xb3c12a4dc18772) (w 0x2e5a6e1c5b90b7a 0x7ac5664b9789be 0x37161d3869e959b 0x4c00c801d0fa5)) (q (w 0xdfc0c14dc79092 0x372608e834486ff 0xdec1514dcb8f2a 0x1a7434c82c11b9b) (w 0x273c0098cb09b9f 0x37460e58d1e9963 0x19021bfc37f037d 0x113a264c2e30992))) (q (q (w 0x155c28846418956 0x200c04588a09ba7 0x1c726eac2ff05f6 0x2d226ebc75d0ff6) (w 0x37663b58b49941e 0x171c4508d2f1189 0x36ac3be4ddb8b9e 0x1df26d5c1310252)) (q (w 0xad41404ddd81ee 0x1b417c8a3e9bbf 0x2f2e5e588c8947f 0x8742f385dd11a6) (w 0x1f643d988b90b86 0x378e08589649bc3 0x23126f2c67711ad 0x37a611a8de78cf2))))) (q (q (q (q (w 0x379a6f5c68711bd 0x1a1c46f86911bc2 0x2f926f0c5c311ae 0x8344164ded85fa) (w 0x9ec469806d16ca 0x200c10d821d1bda 0x233c10c86c316d6 0xd6407f896496d7)) (q (w 0x37c6081882c9bdf 0x1df26f9cd2f1bcd 0xa1a6fac0ef01fe 0xa1a6fbc2330062) (w 0x37dc3be80511bd2 0xd646f080d706a6 0x19dc46d435391ae 0x233c10c8adb1bef))) (q (q (w 0x37e61ac833311ae 0x96c1aa82d70505 0xd4c1ac8de11bf2 0x2e5608b8b9486a7) (w 0x37cc46b8de906a5 0xd646f1435391ae 0x37ce6228df69bd3 0x36ac6f34df991ae)) (q (w 0x2d8c4014dab91ae 0x16ec17382f90c3a 0x1f6439b87b317ca 0x2e54348887b0fc6) (w 0x37e44568dab105a 0xd4c450821d06aa 0x1a3445e868711be 0x235c34588c91bb6)))) (q (q (q (w 0x11cc2d38ba89b57 0x200c27a80c70cde 0x19445c844911a6 0x9ec2de82fb05f2) (w 0x1f6439b87b317ca 0x86c10e86910fc6 0x37cc4564ba99142 0x376c1a98de11752)) (q (w 0xb7c16e82d511ae 0x2ea634588c9066e 0x1dd442a81cd0815 0x1a4446d87e3153e) (w 0xfdc456887b0cee 0x2ea46d583c107ce 0xcd446483831bb6 0x285a5d4c8d70d16))) (q (q (w 0x15342884a178a5a 0x37ce278866e9b57 0x5026fcc67911ad 0x187440182e516c6) (w 0x2f942dd806d05ce 0x1c3439b87b302a2 0x35c34887e30fb2 0x37c10e810f06a2)) (q (w 0x1a2c46485cf1752 0x1a340a483531142 0x2e5443d414191ae 0xd541f383f7115a) (w 0x22f434388df0282 0x112403141418d1a 0x2d8e2de806506a3 0x5065d481411be1)))))) (q (q (q (q (q (w 0x504132810b1bb9 0x2d8c0aa41419752 0x1f64058870d0f66 0x1a4443d810f0fc6) (w 0x37ac10e8b95187a 0x21543be81dd04ca 0x22b4085810901ee 0xd6c41680df06ae)) (q (w 0x228446b85cf0282 0x1a2c4644b6386a6 0x22f25b1cb631753 0x1d7c3e24deb8d1a) (w 0x2d8e5b18dea8f8b 0x11cc33c843d1189 0x1124469880309ea 0x16f417d82f900ca))) (q (q (w 0x1cdc3d98be504f6 0x86c10e87e30fb2 0x1a4445c8df191ae 0xd4c4508de11bb6) (w 0x5041ab88ad16c6 0x236a0a0cba911ae 0x3784525c6771496 0x234c45c85d5118a)) (q (w 0x235c1a988a10bae 0xea40818c3a96c7 0x2ea60a088cf0432 0x1b2c6edc60b1189) (w 0x19bc23b852f0cf2 0xbe440184f50ce6 0x187c4698ba9115a 0x16ec45c84490c3a)))) (q (q (q (w 0x1a2c46f88c90b7a 0x1f643d98de10d0e 0x9ec0328be505ce 0x235c34887e30e6e) (w 0x22845b1821b043a 0x1afc6fb46cb86a6 0x23042ab86a69753 0x237c30e87d9141e)) (q (w 0x200c27a866f0c66 0x86c10e827b00da 0x2f9417d88d305ce 0x37c446487e30e6e) (w 0x20b445c8691115a 0x228436588d716c6 0x19d45d48de106a6 0x22b417d88d309ea))) (q (q (w 0x22e45f282e71bc2 0x1b2c416806d1006 0x1a443f1873704f6 0x22845b1821b043a) (w 0x37da5d4c8d706a6 0x2d3c4ff4b6b96d6 0x12d42c8858f10aa 0x1a2c0e482071192)) (q (w 0x22c435583c10842 0x1f6450787b3119a 0x2f9417387e10f5a 0x1b2c416806d1006) (w 0x1a443f1873704f6 0x2d8c10d821d11ae 0xea41ab83531142 0x237c10c8141119e))))) (q (q (q (q (w 0x2dac46085570d0e 0x5061ab868711be 0x1a443f187371752 0x235c1a988a116c6) (w 0x1f8c39b81408d97 0xd4c4508b630d22 0x376c46d414191ae 0x234c4ffc6770cf2)) (q (w 0x1b2c0a088ad05f6 0x1a443f1873717ca 0xd4c4508b6311ae 0x16ec46441419bd6) (w 0x1b2e036815486a7 0x2b1a5b1c103174d 0xbec5f2472f8e5e 0x1a244644b6b8bae))) (q (q (w 0x351a5d4c8a10b9e 0x237a6edc8c5046a 0x8745638de18d0a 0x1d643db85ba9bd7) (w 0x2b6c6fa83349be3 0x37de143825f04c6 0x234c46f872f16d5 0x1cbe10e86bf0d6a)) (q (w 0x2b1c6fdc7951ad5 0x23126ffc21d1bfb 0x174445c8d459a8a 0x22846ff8e018b86) (w 0x234c45688df0e5e 0x1afc36186b511ae 0x22f2397c1411152 0x8746f58347023a)))) (q (q (q (w 0x1df403e8b9a9bd7 0x3dc45088c911a6 0x140c2ea85c70ba2 0x14a46858c67118a) (w 0x36ae6d585968efb 0x17446a2cd451141 0x36ac27888d30bae 0x14a43be88bd023a)) (q (w 0x1cbc6f5875b0dbe 0x5044548ba1105a 0x1f6434888b90b86 0x2e844168deb0f2a) (w 0x2a323bec1411152 0x1cbe3be88ad0e5e 0x175c45083631b79 0x1df61d6860b11a6))) (q (q (w 0x235a6d5c3c11a2d 0x8ec588472f8e5e 0x380e0fc84249bff 0x200a6fdcdfb068d) (w 0x2f9403682e7191a 0x1a443f1873704f6 0x22845d4821b043a 0xf3445683ad06c6)) (q (w 0x20b40a088a90782 0x37725d4c8d7117a 0x147c633850514be 0x22e435588c50a9a) (w 0x345c3ae87fb0cf2 0x22f40a088a91752 0x2bb443d4ba991ae 0x504454821d1752))))))) (q (q (q (q (q (q (w 0x22f46f0872f1182 0x77c61a814e95db 0x231421e8a9510aa 0x1cbc46086791172) (w 0x4741a3875b0e16 0x22a446b882d15da 0x2312576c21d0282 0x1754525c8b91496)) (q (w 0x234c5d4c6910b86 0x1e5439987d916d6 0x175c46947598eb2 0x1ba5d4c6911752) (w 0x114417c87cb0de6 0x16f4225827b17ca 0x2324228c5cf0b76 0x1cdc3d98b6b0d06))) (q (q (w 0x22f45d487e30fb2 0x1d6456388df0d0a 0xd9c1b288a1115a 0x1410e8aed0292) (w 0x235c147821b0012 0x11423acc1411152 0x86c0048005043a 0x1ecc3f18737051e)) (q (w 0x7b440140058fb2 0x2626684f50b22 0x17b400489ff0cd5 0x16f430e850d1172) (w 0x1f643d9821d0b76 0x376a004c7e10f5a 0x228400485c30b8e 0x1a1445e811d000a)))) (q (q (q (w 0x237c323872f1182 0x235c3f1875d068e 0x1610e81411152 0x108c53e831f194d) (w 0x1d644678219075a 0x22e451288c48013 0x170c2e389ff1142 0x1410dc6911752)) (q (w 0x235c1e08009115a 0x86c68d8d16800b 0x50445488d7000a 0x170c33c8a4a800b) (w 0x1a0c464421b8d22 0x235a002c8df000a 0x874563428f8436 0x22b46d5800888a3))) (q (q (w 0xa3c3f1875d08a2 0x1600281411152 0x175c2e88d451171 0x234c34885c30013) (w 0x37da147c8d7000a 0x23244628091046a 0x172c2e888b91142 0x233c10c85c30bae)) (q (w 0x14469875911ae 0x22b41d6842288a3 0x1d645f28b6b05ce 0xf0439b800511a6) (w 0xa3c3f1875d1a2e 0x11440a088a911ae 0x9746fa8d4a93ff 0x375417f82811006))))) (q (q (q (q (w 0x21540f28c7705ce 0x8641c18adb0772 0x1d6439788c1119e 0xd1c087800511a6) (w 0x231411a8451043a 0x21ec4ff88a11bf2 0x1f8c3ae8d170796 0x50445488d7051e)) (q (w 0xa3c0818d32851f 0x37e446289ff1142 0x22b41d68dbc851f 0x22846fc88c5051e) (w 0x36f2147c75913fe 0x235c6f383ad0eb2 0xf04173842288a3 0x1d7439b8d1717ca))) (q (q (w 0x22845d485d70fc6 0x50445483ad08a2 0x235c00288d30eb2 0x2ea45fb8b6a88a3) (w 0x22b446b800511a6 0x1a1445e475988a2 0x380434849ff823a 0x22846f587950fb2)) (q (w 0x20b422888ad0eb2 0x234c0a088a9051e 0x27ba002c8d7000a 0x7b432d8c770bfe) (w 0x16aa147c2ff09aa 0x235a228c2350bd6 0x1d663ca87d90d22 0x2f9440182e7163d)))) (q (q (q (w 0x36f44504a259bda 0xf6c43d8a251497 0x1d7439b8d170782 0x19e446286910fc6) (w 0xeb435b88d711be 0x289600281411152 0x1f8c39b8b6b1495 0x22b433c8691118a)) (q (w 0x3402525c8d7144a 0xd4a576c71d0c3e 0xd4e10e861d0c7a 0x143429a85450acd) (w 0x12d432785910b26 0x97c46485bb0b7a 0xf04056835305ca 0x27a4205834710f6))) (q (q (w 0x1ecc3d688a11006 0xbec17f87750eba 0x1f8c3ec87e105ce 0x1a8c46b869118ee) (w 0x79446688b1043a 0xd4c56088de86a7 0x2b6c1dc885503ca 0x28944568a4b0706)) (q (w 0x22a44678219043a 0x86639788c10282 0x1f643d986891795 0x235c08e8691117a) (w 0xf344568365105a 0xd4e0a088a9043a 0x22841b389ff1059 0x1a443f1873716d6)))))) (q (q (q (q (q (w 0x237c35b88ad11ae 0x1d6468b834706a6 0x504454821d0432 0x37f446f4219800a) (w 0x1b0435988d7115a 0x22a410e821911a6 0x1b3210cc0050282 0x1439788d70436)) (q (w 0x87456387950fb2 0x237c0a088a90802 0x23143be84508283 0x175c2e888a11172) (w 0x1436088d311ae 0x234c00488d68437 0x86c45681410d66 0x1600282190b86))) (q (q (w 0x3662004c3671a95 0x7e46b441418a5a 0xd8c1ce8dbc8433 0x146f288da8437) (w 0x87621e8506800b 0x235a1a9c1d51a91 0x14bc53a439d8cf6 0x129c161861888a3)) (q (w 0x1c43798bc88acf 0x1cbe6918dd28c7b 0xda47014759823a 0x200e1838b4c8efb) (w 0x14ac281482d8116 0x21ee25c85a090ab 0x1682450c4950a95 0x1642454c4f10a52)))) (q (q (q (w 0x43c28848ad899a 0x22e65a88b4e9163 0x16002839d1149 0x35da1cecd371071) (w 0x1adc6a148398a46 0x22f62968da4914b 0x2592408c5291021 0x1ae45a548c186b2)) (q (w 0x23262e385ba918b 0x34d2466c32317bd 0x178c53748cf8a46 0x235e1b38db691a7) (w 0x2f1246dc5290a05 0x171460f48df8b9a 0x101e0e6840692cb 0x33324ffc01b1731))) (q (q (w 0x31745194a2583a6 0x90e00682429497 0x1efa537c6b51765 0x1aec65247bf8bee) (w 0x28fe0f38a3e94eb 0x16125a5c1f119a9 0x2f0a2c1c5830912 0x1f412145858b92)) (q (w 0x173c2ea89b48487 0x23f4047882296a3 0x20642e3881a96d7 0x23f403e89749733) (w 0x2ece1178c4a9753 0x2f0e00280e517b9 0x20f25e2cb7111d9 0x159c0d74b5596aa))))) (q (q (q (q (w 0x184c18d86748acf 0x2f2e12683468637 0x144a5eec4f30b41 0x4740a84bdf8226) (w 0x2fde16c8cc497cb 0x165a60fc9b918d1 0x279a61ac4f10a52 0x323649c8c698d0e)) (q (w 0xd1a652c1130a21 0x119428147bb8f76 0x60a232ca870a0e 0x329e0e281c703de) (w 0x18ba662c121068d 0xa9c116462f859e 0x335607f8cf0999b 0x4ae09580ef02d1))) (q (q (w 0x2d6e0818cfb16b5 0x278a678c67d1371 0x280c4de4cfb9406 0xeb4680ccfb0cfa) (w 0x346e33b89d29a2f 0x111c2834d3593ae 0x15742ac89a29a6f 0x22342ab889e8abb)) (q (w 0x25e44c5455d8aba 0x40c4848d1692f3 0x151c412490986ca 0x48c2884d178ffe) (w 0x351633c89d29a87 0x242419a4d699372 0x2692484c3650206 0x15942884d778cf2)))) (q (q (q (w 0x26ba6d5c1231b4b 0x19dc4d84db79aee 0x376e33b89ae9bab 0x262a6eec6771341) (w 0x743f34de189aa 0x379640f80190026 0xd5243dc87b0b35 0x14026f3c3e906ba)) (q (w 0x29045a74deb8a3a 0x336e0f38cda9483 0x6ac17082bf1b99 0x29ce0e08a730352) (w 0x373602880550a35 0x6fa6f6c55f0d4d 0x45c6d24df583fe 0x45c2b085109b4b))) (q (q (w 0x25864b086e08ac3 0x2a0a6fbc77f089d 0x37e6002855f0ac6 0x37f627784e30025) (w 0x380649f86170d31 0x163a701c1d302a5 0x2bfa702c591092a 0x143144aff800a)) (q (w 0x93e002824e8c53 0x1b4a367c0050d9d 0x1436e46d3800a 0x1b5600286d48dbb) (w 0x1d0236dc0050db5 0x143a14741800a 0x1cf6002873c8e87 0x1b9a36cc0050db1)))))))) (q (q (q (q (q (q (q (w 0x1414846e7800a 0x32460028c908523 0x31ba541c0051505 0x141cd4c6f800a) (w 0x313e0028c4e8737 0xf72005c0050015 0x145e043dd800a 0x2f061e98d78800b)) (q (w 0x35e636d872b04ad 0x381e49685c7125d 0x228439dc73b0f3d 0x228617a8a828f3f) (w 0x17143574e09986e 0x1b3c37646af8c3e 0x1c82705c0710d9f 0x643eb4e0d8db6))) (q (q (w 0x383e4d5801d0026 0x384630884e90cd5 0x31ba709c6dd08f9 0x3856205840f0786) (w 0x2132650c1e51941 0x1a4270bc8430cf2 0x16ea3e7c7cf0fb6 0x1a4412687d90f66)) (q (w 0x386e0e7882a9c33 0x387610685250b41 0xb0616182c1035d 0x1704580c2211601) (w 0x1bfc3ce85489c3f 0x1e761ac83328a93 0x38862aa854f0f09 0x2e12711c2cb0c59)))) (q (q (q (w 0x27a2712c0ff06b6 0x27a61e5834514d6 0x10fc080852d0a11 0x273c18f88f894d7) (w 0x38a62fd869a9c4f 0x38ae2fd85dd1aa9 0x1172716c67b13a5 0x19dc4eb4e2f80aa)) (q (w 0x105c2088e291c63 0x3ec424441193a6 0x1e143af844e882f 0x38d633d89169c67) (w 0x38de0b680d702dd 0x38e609481310ed1 0x389e2e585cf1c4d 0x3552589c24d1625))) (q (q (w 0x312448b4e3b8bf6 0x17ec33b867b13ae 0x38c271fc9d31c7b 0x274c71f8e418d82) (w 0x17ce21e85f29c87 0x88c2d585af0b66 0x273c2e685fb04f2 0x38ec4c44e4591f2)) (q (w 0x39262d985f31c8f 0x1a443ec89f71b49 0x276c09d899b112e 0x35c34387690d1a) (w 0x8fc71c8c3b1b8e 0x123c2458485052e 0x93449983550b9a 0x38d271cc24511f2))))) (q (q (q (q (w 0x16bc4e98e39047a 0x39144e785fb1c92 0x26e4721841105ce 0x274a208c41d0836) (w 0x104439987df0d22 0x23e472189cf0b9a 0x16ac2f985ae8823 0x104471f441b8bf6)) (q (w 0x17ce126827c8823 0x38a271cc68d1265 0x390e14e89d716ae 0x2d6a722c12d0ed1) (w 0x35142084a17942e 0x351671689168823 0x275c5ab86b71c51 0x17ac71d4e49853a))) (q (q (w 0x275c35b8e3c9c97 0x290a726c9d31a36 0x1b0c70784d50f9e 0x37941738e271c7a) (w 0x1214247848b063a 0x273c72689db0c3e 0x10464eb8411063e 0x274a3e7ce471371)) (q (w 0x1baa208cd1b0822 0x1b746fb4de5823a 0x389e34589c29bef 0x177471ec679183d) (w 0x123c4e984111386 0x10464c484850916 0x262471dce3b1c79 0x122c24789d30822)))) (q (q (q (w 0x121471d4411890a 0x262271dc48f0916 0x36fc2d44e2b9c56 0x17ec14b8dbf8b56) (w 0x393609085109c8f 0x393e07780ff0ed1 0x5402e8059194d 0x3ec077818280bb)) (q (w 0x17c02d8ae69ca3 0xec06c843480bf 0x32de08e8cb68077 0x348c28a4e5383d6) (w 0xd6c5ad4d238aae 0x395633c89b896b7 0xa744dc8a5d0b55 0x1f8a52ec5fb0542))) (q (q (w 0x297448b4c97992e 0x21c272bc67b0cf2 0x1a0c4ed4417882e 0x396e38e89c29cb3) (w 0x1da272ec3c91505 0x1a144ed4e5f8466 0x1f3a731c3cd1cc3 0x294c2044e658b8e)) (q (w 0x214119828694a7 0xcdc07d83be9ccf 0xefe15082970666 0x1f8c3ae824d158d) (w 0x18ae315873c9cd3 0x276a735c3b9122d 0x1b3c0374e6d8d0e 0x113409285128d9f)))))) (q (q (q (q (q (w 0x39c66698c369cdf 0x39ce4e98e3b1311 0x35a273ac1eb0819 0x9c419289890bce) (w 0x39cc208829d052e 0x105e0f284168823 0x104447c85eb1ca9 0x10464e989891ce6)) (q (w 0x38dc67a80f90ed1 0x3b40938d4a81f3 0x39de4f78c769ad3 0x3bc07f8da90ed1) (w 0x39ee295816e9cf3 0x15dc49983cb112d 0x17f41e086b10d0e 0x39fe2f38e549cfb))) (q (q (w 0x337a740c24f04f1 0x17a472a4cdf8782 0x1a4272ac9d31ce6 0x14bc4c44e739cd2) (w 0x3a163118a829d07 0x1ab220bc1eb082d 0x155c08e83cd11a2 0x348c2db8ad491a3)) (q (w 0x4741e688d10aae 0x34162a68d049a47 0x225c438808b01f1 0x76c0f28849103e) (w 0x3e60e481eb03da 0x2a0a64dcc9b081d 0x298a301c6050c06 0x2b445a74a6594ca)))) (q (q (q (w 0x117e02d845e95a3 0x145a71fce3f1299 0x297447c45178aae 0x273c720894c94bb) (w 0x2cfa71fce3f13a6 0x39fc3374e41826e 0x26242fd85fd0822 0x313a73fc9d3139e)) (q (w 0x55402380290936 0x1b405f80c104fa 0x207c29a855b05f2 0x133427a85930b22) (w 0x1cdc37e87ad1cfe 0x1a443f187e10e1a 0x276c47c896b0bea 0x26ac71f81eb0d66))) (q (q (w 0x273c68d89d70d7e 0xa64c4884913a6 0x262401485c31c75 0x1a644eb402993a6) (w 0xa62fd80291a36 0x21c4023c3b90d3d 0xa472a89ce817f 0xee411f841a8053)) (q (w 0x191c2fd82970d3e 0xf1c354441b8052 0x135c3c786e70a6b 0x232430284ab0492) (w 0x125c20d89b912ca 0x16cc30f8b8b1486 0x1f6450787b30bea 0x175c34887df0fa2))))) (q (q (q (q (w 0xa447c82fb13a6 0x77443884110e62 0x26ac4c484f30392 0x92642481e7103e) (w 0x39aa20dc5290b31 0x21c42fd869f0d02 0x143a302c84903ba 0x18144dc4e3b8956)) (q (w 0x26244e185dd0c0b 0x17ec0238e469c7f 0x21c41248e3f0c0a 0x11a124c84903ba) (w 0x17ec34f46058bf6 0x1dd4124840f0706 0x274c2eb86910fc6 0x38c401488f905f6))) (q (q (w 0x1b0c34c424993a6 0x1b426b4e3f8bf6 0x253471f8e309c8f 0x9264d589d30492) (w 0x1a7a72ac7431791 0x77c4a688710766 0x1a9a735c5fb03d6 0x2d5c6a246498c92)) (q (w 0xa745d1869f0d9a 0x162435186470bf6 0x19dc12489d70052 0x17ec6d9424993a6) (w 0x2f2a73fc9db1a8b 0x1a0c4e14bcb823a 0x24cc08e8347049a 0x276c34386851336)))) (q (q (q (w 0x1a443f1875d0492 0x274c47c85d71092 0x14fc5e442498052 0x1b7229fc58f0b22) (w 0x389a743c1130236 0x3a265078029169e 0x274c3488e8b8fb2 0x389a746c3cd1266)) (q (w 0xf344998e8d0b96 0x39f2713c02913a6 0x389e71389db0d6a 0x77443886051c69) (w 0x38fe71f894c9cfb 0x143a6cecd9d1cad 0x3a2c6ce4e578892 0x24ca745c9d30492))) (q (q (w 0x36743ec8dcb1d12 0x39fc4e988490492 0x389e4eb8e3f1c4e 0x1f6271cce631c71) (w 0x9246ce8e7f980e 0x1a144ed8e3913a6 0x26ac713899b1c7e 0x389e4e9867713ae)) (q (w 0x1a4271cce8b1cd9 0x4744e98b6996d2 0x17443e74e3f9092 0x274c01487cf8b86) (w 0x3a2e378873c9d13 0x147c0668d1d0141 0x262404781fd0766 0x2be4266881f0d3e))))))) (q (q (q (q (q (q (w 0xf6c44b8e6b0b22 0x398c4a6868513b6 0x38fc3f0899b0f5a 0x38e44998e890d22) (w 0x10442fd8485052e 0x274c71380290492 0x39b214bc9d71092 0x24cc34589c319ee)) (q (w 0x283c14b899b1c7e 0xa44e986910fb2 0x274c73f86909c4f 0x3a2414b8e271cc2) (w 0x26e214bc9d30cee 0x151c52c4e279c56 0x152424a865894b3 0x25ac2fa81dd080a))) (q (q (w 0x194a202c0291092 0xbdc6fc84950932 0xf441e38405081e 0xa44b585f50d4a) (w 0x1f7c3e887e30eea 0x157c2b189d30d22 0x39f42054405852e 0x1f8c3ba84050a93)) (q (w 0x276c4e988490d22 0x17ec34f83830d0e 0x275c5d186c3129a 0x39f442444059356) (w 0x2e8c361894d13a6 0x141c29484468ac7 0x37e66f48d2f0a06 0x6640a780d302ed)))) (q (q (q (w 0x18144388df901be 0x1d043878e2d122e 0xf1c2b1840f05ee 0xa42fa848507a2) (w 0x1c5438687750492 0x274c42486910fc6 0x1a1c4ed85650abe 0x17ec34f8383052e)) (q (w 0x15245d186c3129a 0x1b0c1c1894d080a 0x275c2fd8ba30d3e 0x1a443f187751356) (w 0x2532069c9d31092 0x1ad436189db1b22 0x1d7406989331746 0x21244e986910fc6))) (q (q (w 0x3302069c9ab13ae 0x69c07a876900ea 0x79c44b8871103e 0x10440e481d303ba) (w 0x270a0ccc2491092 0x1dac50786891a9e 0x1a3449983cd0816 0x140c1c1894d0332)) (q (w 0x147434f86c31a3a 0x266c34289db1746 0x275c01485fb01a6 0x155c73640d39356) (w 0x47402183468333 0x38843788070880b 0x924138896b0bea 0x2fa124c025052e))))) (q (q (q (q (w 0x17ec26885930a8a 0xa3c20282488a93 0x4744a6814f02a6 0x6644ed89331c92) (w 0x1c343ae82970aae 0x15243ef87d10fc6 0x1a443f087ad1cd6 0x275c069884913a6)) (q (w 0x1a1436641998052 0x398c20583831c52 0xa42c486470802 0x1a7a124c8491cd6) (w 0x24cc124894d16ae 0xa740cc899b0d1a 0x1a443f187750bf6 0x38d406989d713a6))) (q (q (w 0xa44e987cf13a6 0x34e1e0840a8053 0xa64e986770051 0x6661e883c70e81) (w 0x26246d48e4f02d1 0x7ec014835b1d06 0xa41e98897025e 0x283c3458e5a8493)) (q (w 0x9244e986910fb2 0x207c0f0840a852f 0x19c471484f70706 0x1dd414b89cf0d7e) (w 0x17ec2fe86910fc6 0x181443889d30822 0x390a124c94d0492 0x102214bc9d70d86)))) (q (q (q (w 0x286a2b1c5fb13de 0xa404583670a56 0xbfc47c881f1b2e 0x1dd43ae856305f6) (w 0x158e14b894d13ae 0x225a302cc7b13a5 0x18143ae8563141a 0x275c1248933079a)) (q (w 0x2e8a124c297129a 0x275c12489cf0d7e 0x924693899a8493 0x2413542498052) (w 0x1a2c02e8a351c9e 0xa8414e8355038a 0x4bc1ad848f0916 0x9c36a405d8052))) (q (q (w 0x331413c827d024a 0x18b471182cf0692 0x17d43c287390f86 0xa5e39b875d12d6) (w 0x240b28079016d 0xa41b3848b053a 0x123c57381c11ca2 0xa7415083ff0052)) (q (w 0x158e0818028816f 0x38d44e986770491 0x38c2124c9d31356 0x9244ed89ab1a8a) (w 0x17f46f9424993a6 0x170c4d584110bf6 0x175c52e46058492 0x262430289cf0ba2)))))) (q (q (q (q (q (w 0x38d412485c313a6 0x32543ec424993a6 0x1bc629680288c0b 0x207c1e081f700b9) (w 0x9240148af91912 0x21c454f8e3080bb 0xd6c02e81e5082e 0x2b4c44b86051266)) (q (w 0x1f8c3ba802905f6 0x276c34887e10f5a 0x1a7a02ec9d30492 0x1744a68d35075a) (w 0x122c2c485810bf6 0x276c2ab850b091e 0x39e46cc405d8492 0x4bc1ad85e70de2))) (q (q (w 0x7b440f46058052 0x92426684f50b22 0x19bc2f38a168de3 0x10442fd85fd0de2) (w 0x1a443f087ad0aae 0xd6c4e789d30492 0x20ec0b247cf8052 0x276c3e789889093)) (q (w 0x1da23e7c8f900ba 0x207c01080a702f2 0x1b4c57381c110e2 0x1f0c0e481e503da) (w 0x12cc14b862d1c0a 0x1ab45e3824715be 0x4940908897192e 0x2efc6d583cd021e)))) (q (q (q (w 0x1f3c49983ff1cd2 0x25ac150829d0802 0x123c24585890b02 0x27dc3f185570a16) (w 0x1f843d687d9141e 0x274c12489db0d22 0x390a123c8f900ba 0x253468d89d70d82)) (q (w 0x23e402e89cf048e 0x91e5078b4e80bb 0xa8634882978fb2 0x1bc433743ff93a6) (w 0x17f44c486050f87 0x1f843d684110bf6 0x270c1ff89cf0d22 0x9244ed85570d16))) (q (q (w 0x2d243ec460593a6 0x26223e7c9d30d22 0x1644266866f0bda 0x1f3c44b86050392) (w 0x1a2c4e183ff139e 0x155c20885fb0bfa 0x276c34887e10f5a 0xffe02e89d30492)) (q (w 0x381464488a1103d 0x2b7c0e481f70966 0x1ab45e380b7059e 0xf340878897192e) (w 0xffc4998bbf1b56 0x25ac2fa840118ae 0x122c2c485810052 0x27dc2ab850b091e))))) (q (q (q (q (w 0x1f843d687d9141e 0x274c12489db0d22 0x24244a640b780ba 0x38d4014805d016e) (w 0x17b43e1405d93a6 0x2de20885fb0bfa 0x2fa1ffc68700b9 0x245c12485fb03ca)) (q (w 0xbec4e985fb1cee 0x2fc6d789ce817f 0x385205fc05d0bf6 0x1b6c367838303da) (w 0x9e411180270672 0x93473785f3198a 0x25ac2fa86831386 0x1dd402e80290292))) (q (q (w 0x27dc3f187370eba 0xffc49986910fb2 0x273c17d824913a6 0x30fa247c94d0ac6) (w 0x10442fd85fd0de2 0x23e405f8e308bfb 0x27cc722460593a6 0x21c400483b91ad2)) (q (w 0xd9c12481e5082e 0x15045ed44178052 0x163c2678a830d3e 0x25ac2fd85f50b22) (w 0x2a0a378c2490a92 0xf0c37885550a9e 0x31dc20582c905ee 0x1f8c3ba896b0bea)))) (q (q (q (w 0x1a443f087ad0a92 0x9244e983ff1266 0x23e440f841713de 0x245c2fd80bf051e) (w 0x22dc44b87df0fa2 0x24cc34887e30eba 0x2fe12489d307fe 0x25c145846b0199)) (q (w 0x2409687690466 0x21c440f8d690116 0x7240f281ed01f2 0x1624208848b090a) (w 0x3e601483670492 0x49c0968e5f077d 0x31dc17f881f0012 0x1f8c3ae88b7112e))) (q (q (w 0x158c1ff89330d22 0xa41b389d3129a 0xe0c6998cf0877f 0x158c47c80f9077e) (w 0x273c05f89d7091e 0x22dc44b89170052 0x253434887e30eba 0x2fe4e983ff1266)) (q (w 0x9ba07cc5fb1b5d 0x8cc14582810bc6 0x35a41dfc12d0ed2 0x21c440f808b0012) (w 0x104414e81e503da 0x105e01483670492 0x22c0048127077d 0xa41b38411053a)))))))))) (q (q (w 0x2de05b89888013 0x2a0a14ec543193d 0x102c16482f50786 0x1dd44b585f518ee) (w 0xffc49986910fc6 0xf2420642f593a6 0xe241c9874305da 0x153c14e847d05ea)) (q (w 0x2440f80b70aaa 0x3e44eb8563082e 0x22dc44b80bf0c0a 0x1f843ba875d0f5a) (w 0x17d44a686910fc6 0x1744e9824912d6 0x2648b83ff1266 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012062339038109700),(4,1058451472528367668),(5,19949194611137382822494212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(20,1925272),(22,130868728892618215167950853),(23,515044718053547161499015979150),(29,7342691439533838475398),(35,139104060088477),(36,1612345848115683335),(46,139653748162647),(47,5152281744856110891827563379024007),(105,1441256888481579040),(106,1878015339741216787),(117,18858582120),(149,65289927187903518518485139),(160,68916188137913341705371796),(161,963870386419859607),(162,3449191),(195,8412530502476195242009),(196,14496997523),(204,14905541226988472623148),(268,4746561748935957752424567479197849),(269,1031430430090764457),(270,15369576596),(274,1720444884227965007),(276,1144034165945630846),(277,125356540370998),(278,10773348927599370608644),(284,828761848849604741),(287,810742502202318980),(288,1026915284316102788),(289,69823878703367138647023751),(291,1860056472676524126),(292,1925216),(295,2150190453584585897409895756611588),(298,10846928735012546469894),(299,10847144907794660253702),(300,10847144912193109417990),(309,1035923583082487942),(310,1035927981128999046),(311,1035927981531652230),(327,911200337936751537397774688273),(328,1806001728584532012),(331,1697926886091186270),(336,4686017992406525075550),(345,1026918033095172228),(348,101167217877140),(352,1067448230181314708),(386,8633945523490613698722),(396,8892384591956164354210),(397,77380587593332631719485585),(415,7084274891259944075280),(416,255035295425001063863829135382),(424,6124994650490130194503),(425,12986944727638752878617),(444,1891545932383084570),(447,4503234731599910820776388678795406),(461,307041168527758110209454997532),(462,548888),(463,8633945525139679756445),(465,8633927506343123763357),(467,9335106447525364908189),(468,8633945525140149616802),(471,3219781),(477,194072325898302),(491,1720444882952609823),(494,311992928795602618697247981598),(498,9408893426020367302818),(501,77380661164111953577566384),(503,12618009843414641926169),(510,633902377916765217126861881502),(514,11437373169105750794247),(515,26296534901074886576562205),(525,1013431975909335200),(534,80273342496835),(535,178127595208773),(537,887298196832829572),(538,896305396087570564),(539,1468220762757849094),(547,1026932878649892996),(551,1468229558850871302),(552,9445818456958035034265),(554,70126220906302428560302216),(558,963883583378350214),(559,1035941177416278159),(560,1035945575462789254),(561,1035945575865442438),(562,905332938656465030),(574,15053020595190753755202),(576,923326993851793540),(579,932334193106534532),(582,986377388634980484),(584,119860593524899),(590,14497226957),(593,1080994217999245484),(594,4685909895569302077472),(602,108211847831768195266109472),(608,591805464962424588981524570308),(612,131957436235919),(642,125908578541716),(651,103367843486942513972305945),(666,1720444884026400827),(668,1891563526716874778),(671,8276094665860639745236720700375072),(681,125357211459648),(686,1144031963700273247),(688,1540281106178498585),(691,72544293960492768682025108),(705,1144037465621446814),(706,13208364209366676987945),(707,628941550262556261794629034137),(719,77379554490087314904653984),(761,89464348038150891925479432),(766,106394364515203814892748865),(769,2292182188181463838263381710028846),(772,13429788191944442740780),(780,1080994217999302828),(781,623994324093810174514053849224),(788,314470321470415540720478142508),(789,119688342114800850189107244),(790,13503521126143398363182),(791,13503584176538181550119),(792,869295344739147911),(798,153825244086824920865227695141825403731972),(799,1144046262788341934),(800,1468229559052197894),(801,1144046262788145326),(802,1144045712428351662),(804,14093884491596496093265),(855,38387564200851427920691238),(869,10330361346455935025169),(871,19948161548430509430849540),(872,38385424085766964454301704),(873,1769950938648330244),(874,1787965337157812228),(875,67102393593621030745907350),(876,1751958533056086060),(877,1823994134176776196),(878,1842008532686258180),(879,3514711),(880,188574767759422),(881,1544791853705510950),(882,235851553103942),(883,1769972931565568044),(884,11843318661460032880688),(885,227052842434582),(889,3350793),(891,9998612718994336612418),(892,3318031),(893,3481873),(894,3547409),(895,14352044320389790793794),(896,14430052500),(899,3449113),(901,3514649),(902,3547417),(903,3318043),(904,3350811),(905,3514653),(906,3547421),(907,65289927277984856847450232),(908,2547999),(909,3547423),(910,1720444884228038718),(911,3252517),(913,3350821),(914,3186983),(916,3252519),(918,3350823),(919,4685909891719199383574),(920,62871559003799854209179781),(921,3481897),(923,3547433),(924,14499618272979467206722),(925,12876304794493026664514),(926,1783483730447679532),(927,14942340130748496445506),(928,1819512527466643500),(929,1842030525603495980),(932,11252991316006586122306),(934,2531609),(935,3449141),(937,3547445),(938,72845455238512379174199438),(939,1400689309610598431),(940,4685909891719199383577),(942,3547447),(943,3252551),(946,120897230824728158263427102),(947,3350847),(954,3547457),(955,3252585),(956,8412562077158187901096),(957,3318087),(958,77378373754336013704224921),(960,756685010740740136),(961,1026900988382969956),(962,14610298737421724516418),(963,109960961769604),(964,864771401797632064),(965,1134987379439861884),(968,227055460081686),(969,3449175),(970,3383607),(971,188574767890526),(973,1143994578694602878),(974,846777347407683748),(975,2515281262251981717995589676318748),(976,7674552683927042113669),(977,1080944183911415920),(981,3023201),(982,3514721),(983,963850593599782998),(985,3383655),(986,9335106449725394895010),(987,3481959),(989,197366028484630),(990,819735405523927094),(991,307042076661112988414421516332),(994,3006791),(995,1035908187637710950),(1000,3481969),(1001,684627416702812184),(1003,1008886589873487968),(1005,3449209),(1006,77378373727311667563593878),(1010,810728206269186100),(1011,657604719426961424),(1013,3121473),(1014,9445872508950864920776),(1016,3137857),(1017,38884340957047103400135936313234882695),(1025,62870599741582824055120008),(1026,1026930674324283433),(1032,1085493419378811016),(1046,62870599741582824055185553),(1052,1013428127148531847),(1053,8412544059460069523593),(1060,564556275180313725687492165780),(1066,15100747924),(1073,119860593524856),(1085,1153045214162182304),(1092,711649014467035166),(1106,1148557008569901229),(1108,1153054010859135136),(1110,1585381974309847072),(1112,188026622558295),(1113,7268841412844082880644),(1115,1396163717603188767),(1116,1616862092798517342),(1118,125907571515539),(1120,824258248953725061),(1121,238048428613654),(1122,1148550411231887567),(1124,13208413752811003355174),(1126,9408924951217557463185),(1127,1013428127551529120),(1128,38387453493357689371549721),(1129,8892371076208741654664),(1131,1031423831812808851),(1133,15101141140),(1135,13208440776058034642985),(1141,69824827285535),(1155,991299),(1156,106115020169369),(1169,1491011),(1170,140754468839597),(1183,1153060608935755980),(1196,1697892797807820832),(1198,72846082639502610793832584),(1200,103674760797668853661835295),(1202,13208440776058035019846),(1203,12281757763),(1204,8855464075059792781364),(1206,9372026978707803414633),(1208,8855464076159304409142),(1210,80273342496888),(1212,1080989268317249641),(1214,1080990362527146085),(1268,2398346975798534316054),(1269,1540287703919812687),(1270,8855473083358559150134),(1272,2892057),(1273,6936804533563372576901),(1274,138553766936697),(1275,3383639),(1276,14430085321),(1277,154485544902678),(1278,2287643980713353723924),(1279,7969898764534845603987),(1280,3416445),(1281,16913301625),(1282,9445818456959444779215),(1283,837758051981418645),(1284,28412966809682178847457300),(1285,154487692648470),(1287,3383679),(1288,572008835561537558),(1289,1013428127551529110),(1290,118760745967749),(1292,8744567407048492089396),(1293,68010047175512486482985096),(1294,833265441161150488),(1295,8633945526239057166495),(1296,65289115531152180200521864),(1297,14563606552),(1298,86441664383096057816621070),(1299,119309092462644),(1300,140204712665276),(1301,14496997529),(1302,725145517147291678),(1303,9371954918370892693659),(1304,140754468872421),(1305,9445597725044983496768),(1307,140204712665269),(1308,7121258447555781427224),(1309,6678405971103772573720),(1310,29319919505397767626555414),(1311,2398355975300804935697),(1312,38387564200849228897583136),(1313,111225640025578959729721392),(1314,1157494381789249600),(1315,9408668240539762811030),(1316,1139543212447015108),(1317,7084117246034754437184),(1318,119309897769024),(1319,833250047998476328),(1320,2892097),(1321,1391648023146627120),(1322,140200617967670),(1323,105561572507702),(1324,12987070831177568067609),(1325,14497194185),(1327,8191327264457543114887),(1328,119309226680374),(1329,1720444882952658999),(1330,38386863053418398023548960),(1331,140204712927420),(1332,8412724170455587283040),(1333,13490135173),(1334,84122639171612),(1335,9408979020254294057176),(1336,118761014763668),(1337,38884421972781735581290032291088875668),(1338,631425893486019157450353451170),(1339,111230510303786040438685744),(1340,109961431654452),(1341,819739254820618292),(1342,1153060609002873020),(1343,1143998427991883828),(1344,1080948033208582196),(1345,262470492037476332793191841836),(1346,103366442524819),(1347,896315842521899142),(1348,77380144655278989490192553),(1349,6936804533563641110676),(1350,140754468479157),(1351,77380661164109754017243289),(1352,7010591510957722353799),(1353,8523301086745796616327),(1354,140754468380829),(1355,833250047327371304),(1356,6825997952930667626524),(1357,3416373),(1358,8855464059666629992472),(1359,1139511872942481556),(1360,139100570427549),(1361,7010591510958125162646),(1362,1031427680908943508),(1363,6641553030194527731764),(1364,1044936279962443912),(1365,21542936680),(1366,76473450290566917828976800),(1367,846777347407683732),(1368,77380587593335931865440432),(1369,9371635123209427206198),(1370,77077212179048040338997390),(1371,1445725306958438462),(1372,194070111248406),(1373,4685909891720205828118),(1374,11437373174605322436639),(1375,72845197092194933510815880),(1376,4685765761687045324832),(1377,65289410566464070132859025),(1378,1441240395807162416),(1379,1396185707835744294),(1380,5152286701149998147341654684778638),(1381,127558718398628),(1382,711652310518341665),(1383,1544804498760589406),(1384,4685981958111276752966),(1385,11806488217657465503775),(1386,572008833883758630),(1387,42540427894171886084087061399695802528),(1388,76171182126846890114384068),(1389,9335106447525834768546),(1390,1932097572764778528),(1391,1540300898059345990),(1392,122060488827037),(1393,1139538264443166916),(1394,11806488200064608370720),(1395,5152281742740121736583994464714894),(1396,188569935462422),(1397,846777897163399315),(1398,4685981958661636341798),(1399,29319919527907518889558048),(1400,1544788004811014176),(1401,725166955677581328),(1402,1950076232515354632),(1403,633896029395834128106291191965),(1404,12987016787982039646225),(1405,1585381974309830688),(1406,10330361346455935041553),(1407,7748194939218750706909761958846508),(1408,8634116660276118233255),(1409,6936818032816711508108),(1410,58337681405931763667304593),(1411,1031425481885720733),(1412,13577871053491706593328),(1413,279807093712985204192258031633),(1414,140202430685341),(1415,1265564827779727392),(1416,1139538264442904740),(1417,93695551328666361425813529),(1418,864776896871931929),(1419,58337607600940521033564319),(1420,1337586683192983560),(1421,7895855029175781105673),(1422,10330424401798990340103),(1423,58337681405931764137058449),(1424,633901773564589914151189856418),(1425,19647258394216945212899348),(1426,1153060604975915181),(1427,4685909894469454970912),(1428,6715326459403781218327),(1429,139653278580857),(1430,106389641590200916993515552),(1431,127558718095493),(1432,19647258394216945212899336),(1433,10330415389651463372805),(1434,6936696435076882399379),(1435,62870636653085369849487502),(1436,72845455256526777146785932),(1437,9371909852130196578344),(1438,716158662482231443),(1439,87421711728787),(1440,39881383643390443131807643919503704200),(1441,11806208974137992675345),(1442,8080520668986331078804),(1443,11806479192864883712025),(1445,4219216619733235869011128433573952),(1446,62870636662092569238446216),(1447,1720444884228038750),(1448,1035953266741813289),(1449,123709488136340),(1450,900803498021822473),(1452,7969822201690503454853),(1453,8412539555860442194052),(1454,9445746394416463552672),(1455,77380144799408473029337248),(1456,103366442524825),(1457,1139516820946329753),(1458,626470506292979722898237571232),(1459,3088727),(1460,544992735825420310),(1461,905298849701363728),(1462,855787295844065437),(1463,6936818032816711508116),(1464,1035937873579024425),(1465,8301863583471933505684),(1466,118760410620057),(1467,77380587521266241387331744),(1468,1067447680156934276),(1469,8302021240249378193558),(1470,1080989263015518249),(1471,9372026932528314458153),(1472,67102393539577835217404049),(1473,62871559003799854343397511),(1474,1031425481885515909),(1475,38387453479834795660148768),(1476,963870386419851397),(1477,111225861386506744800010288),(1478,1080943079768596521),(1479,67102172214685994126139542),(1480,7121271975399778410646),(1481,6936718953624775065733),(1482,572004985794191385),(1483,71939277553794800009076881),(1484,8486529173794392449040),(1485,72846304040972138493051015),(1486,8855464055267173736489),(1487,1697892797807722528),(1488,15100977305),(1490,1080973869852729385),(1491,1139516820946329748),(1492,7416248718502241697832),(1493,118210654806169),(1494,900819991635959871),(1495,125356406153316),(1496,15302295673),(1497,9334921796642577686697),(1498,100616589066280),(1499,125908511432852),(1500,7047444454062500708488),(1501,103366442524805),(1502,8633945523490613641361),(1503,1860056469454905366),(1504,11806488200064943775769),(1505,14942159953224739758086),(1506,1035937876733272169),(1507,1720444883154198590),(1508,123314603042287727034376258),(1509,11437445244293988294681),(1510,68915708509049480019157140),(1511,111225344864159682825683021),(1512,8456699990),(1513,9445881514501053358239),(1514,1396149973036556313),(1515,10330320812410021150725),(1516,869283249304879120),(1518,9445746394416194781329),(1519,1540278906014343187),(1520,11806425149670160670752),(1521,1657386792460812336),(1522,10330568524683177787400),(1523,120410952949917),(1524,968373436358566035),(1525,869296994543140880),(1526,8412584580857035210768),(1527,84626615338612293112111126),(1528,14496997533),(1529,1396149973036507155),(1530,106115154485405),(1531,1144046262788169905),(1532,125351909728297),(1533,12987079838376621506589),(1534,869299739899117598),(1535,869298094457921700),(1536,10921089541962830520356),(1537,9297974246605583335548),(1538,106389641581193717604556832),(1539,227057674731582),(1540,14497120277),(1541,887303695062114436),(1542,14430052373),(1543,1067478469435760805),(1544,1396185707835744278),(1545,15301845112),(1546,15301812291),(1547,125358687854678),(1548,16912416869),(1549,14429388902),(1550,1004420928095117432),(1551,1026940575633997924),(1552,981897982156210240),(1553,1720444882952527919),(1554,1261089811427696648),(1555,58337607596435821894566047),(1556,4746623650774252489188737853563013),(1557,53199119357155448965939336),(1558,435807185773826451725500874887),(1559,1148543262258536569),(1560,77380661164111953040498845),(1561,495234353321644931649737310224),(1562,1153054010859307209),(1563,277330608654923736974124138512),(1564,72539681652918763341316112),(1565,869298094457921684),(1566,4464580457792821968916),(1568,1612345848115896367),(1569,869298644079050780),(1570,1139516820879220884),(1571,1697874653382623240),(1572,1153060608667033781),(1573,1139516820879220900),(1574,9482446177196128600118),(1575,168797668150216573936684183442075429158916),(1576,1157493281471881280),(1577,42041724006838508032711102438137127057),(1578,210015244607582),(1579,1720444882952659003),(1580,815220810108985408),(1581,1157565308946219072),(1582,1157494381789184064),(1583,19932323944),(1584,4464580462741496823816),(1585,14094897809208430420000),(1586,108312969494662),(1587,118210990350469),(1588,138550747054204),(1589,8412530531066719535204),(1590,257506036793989633953746812936),(1591,14905446628855839596585),(1592,139104395731125),(1593,1148557009375109293),(1594,13154820253),(1595,4464580475937112850464),(1596,972895730300346391),(1598,119688342092277903713206338),(1599,1153060609002479789),(1600,140204713058492),(1601,579421832775745762476176982148),(1602,981902380337037398),(1603,77378373745326066475860127),(1604,4685896368825487982624),(1605,515043811359123902082040602744),(1606,138546921832502),(1607,210022760964190),(1608,519972560299795235629690440237428496515116),(1609,12281905238),(1611,207262103035942),(1612,1589840494832894014),(1613,29319919527907518755242016),(1614,257506036793998641153001570312),(1616,12987070831177568362525),(1617,103366442524835),(1618,1540282755445891091),(1619,4503234731298638596562915014361230),(1620,1265564827913945120),(1621,29319919473846178935898120),(1622,99515802632220),(1623,72845455265533976401526924),(1624,1080983771162443888),(1625,2398355985748178763798),(1626,72846340893919642727358599),(1627,38386604798997517329235993),(1628,7564011834922329342097),(1629,140754468872397),(1630,72845455265533977341075596),(1631,8633904988344986910877),(1633,7895918079571503816727),(1634,1396163716931960851),(1635,8412548563055132721192),(1636,1396151622303997977),(1637,1067478469435760772),(1638,10773348927599706152964),(1639,1396172513696210991),(1640,1396172513024851975),(1641,1612345848116158543),(1642,65288783476248604302254213),(1643,7084310912915574169664),(1644,7674638256168252850309),(1645,11806208974138261053457),(1646,3088737),(1647,828762947890700311),(1648,1035945575395221638),(1649,1035950524204638342),(1650,65289410679069454651039877),(1651,139104396083425),(1652,3579091739247999451158),(1653,8855464068462723014696),(1654,7342659926432953843847),(1655,7010591510958125006983),(1657,111225344855152483302244369),(1658,7969822189595405721735),(1659,14093884491596093440062),(1660,7969822190145161560199),(1661,16913301628),(1662,8412544059460069523588),(1663,98967321780264),(1664,2064612),(1665,140204712665245),(1666,1540353673946128409),(1667,4746561749540568281227065086435473),(1668,53198824209243672341971077),(1669,15369699529),(1670,15369773257),(1671,15101255828),(1672,227054990180374),(1673,1035925232349929606),(1674,77380144848956865694474416),(1675,9297861653862831333392),(1676,1540278906014588953),(1678,1769605),(1679,10330415389651731947542),(1680,10330613566177009647636),(1681,38387195238940657437827097),(1682,9445881516150320775343),(1683,14429888665),(1684,36573843402994765661601821),(1685,11806353092076257116189),(1686,544992736026746947),(1687,1031424932129874068),(1688,68009715161149554038136982),(1691,1026932878649491588),(1692,1153060608667033757),(1693,140754468479133),(1694,15369142405),(1695,9445881516149314142367),(1696,1697904892972556313),(1697,1540282755446136863),(1699,1139543212447015076),(1700,12986944727638752886815),(1701,55616823417926319323906193),(1702,1396185707164459033),(1704,3468280650071825137689),(1705,1153045214161264721),(1706,129757943210185),(1707,14093884482798926438455),(1708,14093884491596093464663),(1709,70124818773587398310961287),(1710,125907571646628),(1711,125907571744937),(1712,14430052548),(1713,15369691337),(1714,12987016787982039588881),(1715,14496800921),(1717,27649843304),(1718,7416419872882147139732),(1719,139103321989277),(1720,9335065933273479258265),(1721,3210026235790281138205),(1722,11806208975238779346969),(1723,125359358943328),(1724,252559716987521837668862312452),(1725,11806208974138932191257),(1726,77380144848956864553558185),(1727,139103321989301),(1728,125906229469337),(1729,139104396026081),(1730,125907571744921),(1731,123709756727450),(1732,11806488200064943972400),(1733,140202833830042),(1734,1153061706366836926),(1735,9445746394416463519904),(1737,111225344864159681416273961),(1738,1720444884026400823),(1741,1044961022195302549),(1742,206723957989497),(1743,1148521271623147677),(1744,12281954371),(1745,70125667467947571225632921),(1746,1540300897387798553),(1747,65289410679057909309161607),(1748,65289410679070554162667655),(1749,1540300897387995167),(1750,1139543212245655740),(1752,140204713058533),(1753,140204713017569),(1754,1139516820879220889),(1755,15302656096),(1756,65289410679062857581273238),(1757,1144046262788145329),(1758,1031427681110368425),(1759,8707908163810620702888),(1760,9334917296341484306460),(1761,886453928013460628651850924038),(1762,9335115479463631274141),(1763,981897982155882520),(1764,1396163717401862169),(1765,1860034479021023257),(1766,999917878961578119),(1767,9445872505100694831266),(1768,10330415389101976133654),(1769,1540300898059345942),(1770,138553498476640),(1771,1400689310684733502),(1772,1445725305213296671),(1773,15033409632),(1774,138552827387990),(1775,57128534157826009028919432),(1776,1080973868241920017),(1777,101167217844357),(1778,1860034478551121945),(1779,7121267464103569645718),(1780,100617462030469),(1781,15101255876),(1782,1720444884026613847),(1783,824258248953766021),(1784,1400679964231917606),(1786,68010268423848631332905102),(1787,30830486412040401280090116),(1789,544992733207773206),(1790,8634089656273022886021),(1791,1139538264442970285),(1792,1153060608935559341),(1793,10330469432297236119560),(1794,1585320401457225760),(1795,8486529194685113376822),(1796,152464114477142015958780054190553332850734),(1797,19948751844240868136501252),(1798,1319590975911280644),(1799,1008926177124515936),(1800,77380587593335931865243849),(1801,262470492037476332790507159556),(1802,1000352269719158943043713048608),(1803,15302066200),(1804,4464607518978239553577),(1805,5829855727764107403288),(1806,9445746393866908999833),(1807,589330189420618157237992784041),(1808,119687567288493311217205314),(1810,1031424932129742981),(1811,15772475492),(1815,963883583378350217),(1817,262474119257666047147430658054),(1818,15772057721),(1819,7969822190145161552008),(1821,1540282755446349903),(1822,1026940575633997945),(1824,100615985537171),(1827,831924723608170158328480210953),(1828,1148547110549233788),(1829,129207985840297),(1830,1540282755446136851),(1833,38386973832963681350451225),(1834,2292174757820739162940200808988716),(1835,188029843783767),(1836,15772475518),(1838,17614096554156082120668585983862038572),(1842,1058473463901921383),(1843,70124486754712069675884677),(1844,13909417045358889328681),(1847,1540287703248461831),(1848,59485224703725318499778094362798866448),(1849,38387859353261304466300969),(1850,11806353092076257017881),(1853,8301863583471933489288),(1856,3300654586388159899674493626128887334977028100),(1858,18777597050402363529304283675741339692),(1859,15089828501747556081668),(1861,1193512179262144556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742549,get4 s2742549 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742549 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17400486771c91 0x1b52004c9d3122e 0x19ec004405d824a 0x2564348400993a6) (w 0x266c6938028816f 0x264e98e350012 0x196a05fc4cd08e1 0x175471340f98562)) (q (w 0x170c4e98e651386 0x155c72c429d8012 0x26e42e889cf0bfa 0x36743f087ad1c96) (w 0x242e18e651386 0x274c14e88f90492 0x38d2124c99b1312 0xa4124894d1212))) (q (q (w 0x1a244e9829d11f2 0x242e18e651386 0x46c0a8400993a6 0xe440cc402980ce) (w 0x62e0c584088493 0x3a1c36e844d0a25 0x24b434389c0853b 0x143c25986a685db)) (q (w 0x130c053846285eb 0x16821dfc4730196 0x190428743ff83fe 0x105e1dc8bcc8823) (w 0x9fa235c3ad1b81 0xbc439e448580da 0x10ac361888e8917 0x123e1d68357184e)))) (q (q (q (w 0x24e444e83571721 0x158e1dc8a668a93 0x17d613d8ccd04f9 0x17ee4968c45137d) (w 0xd222fec17b0379 0x272a302c6a90b6e 0x247a320c68b0d0e 0x1d82378c9030d0e)) (q (w 0x26421ccc3990522 0x249a3b0c9270d0e 0x1ec3c547698d0e 0x3ec1ad8a9e8f87) (w 0x1f3e343892a81f7 0x2f8a40fc22d04f1 0x1a1c49a487185f6 0x228651c8832912f))) (q (q (w 0xae012802b04fd 0x1aaa47cc0a700c5 0xecc490491786ea 0xbac39e493390ba) (w 0x179c2d8494d85e6 0xf3c39e49598c16 0xb4405243c5878a 0xb4662c8914814b)) (q (w 0x244448e8db11231 0x179c2d443cf923e 0x25124c4c60b12d7 0x26ca4cdc6bf0d82) (w 0x1ad44a249ab8d86 0x26ac4aa49b98d6e 0x1adc52a49ab9372 0x270e12685be9373))))) (q (q (q (q (w 0xd122edc5db0b51 0x1a0c4a449cf8242 0x247c341891293a7 0x276e30b823e93af) (w 0x102a4f7c24d089d 0x24620c6c193031a 0x24444898a190bb6 0xf9600483e4941b)) (q (w 0x1fca151c0090545 0x2450f47f38012 0x287e0048af6942f 0xe8a1d3c009074d) (w 0x2456c43a38012 0xea600483a8946b 0x1ed21cfc009073d 0x2456d47b58012))) (q (q (w 0x4e00480129473 0x2ef252ec00915ad 0x2400c4a9f8012 0x76004801c8033) (w 0x2c8256bc00918a5 0x246144ad98012 0x2bde0048cbe95b7 0x29d218cc0090631)) (q (w 0x245b24a758012 0x2d260048c829643 0x373a5abc0091a0d 0x241824b658012) (w 0x2e460048dc4860b 0x29ca5d1c0091bf9 0x2410c4a738012 0x2ef60048e1e8433)))) (q (q (q (w 0x1082004c0091601 0x4c3f24b0185ce 0x2f6e09d8354979b 0x30a642e868710f1) (w 0x1d0261fc2fb0cb5 0x328c52e4c538792 0xb0430c4c7b875a 0x6bc640869f094e)) (q (w 0x129e00e878a8583 0x1f1a160c3b90581 0x320e009801d0032 0xcfc0fe81f30ffd) (w 0x8d42f485ac867f 0x7400c8bcc992b 0x10ac18883e4979b 0x17a41414c9f884a))) (q (q (w 0x285c1828420997f 0x327c1d083049983 0x229c44081f9151e 0x2a22547c3690d6e) (w 0x743c04a7594ea 0xc142144a898026 0xec41d083e5199b 0x29d264fc6b7193e)) (q (w 0x29d61d68ca30d6e 0xda410c82310515 0x328e1fd8d248433 0x341e19a8cf19472) (w 0x71268dc3fb0545 0xdfe09680b306fe 0x16b2024c0491b85 0x642534d258bbe)))))) (q (q (q (q (q (w 0xe343a044a78026 0x4dc3c14385870a 0x14bc048895c9a67 0x17a430585b08a5f) (w 0x341e3598d069a6b 0x1ac26a2c21f066d 0x7dc3ff4d4f87f6 0x80c40041ef83de)) (q (w 0x22220f7c1ef10a6 0x32026b4c01b0022 0xa22678c6b319e2 0x34926c8c3210bda) (w 0x2b40614d97846a 0x2a460988a909b33 0xc5618483150545 0x37426cec5ed050a))) (q (q (w 0x5ec1514daf822e 0x6bc0d580991b83 0x1a2c4a44dc3874e 0x373e34388e49b8b) (w 0xa8a6e8c2350f39 0x20da1f9c3f707e6 0x19405f4df39142 0x18a05fc1550b22)) (q (w 0x7a6fcc25d0162 0x37f6009801d0032 0x32ec678857b0afe 0xe9a70fc8570d66) (w 0x26c06681af060e 0x5e45394e2389d6 0x389e24f847294e7 0x38a627885ed0ce5)))) (q (q (q (w 0x2a22715c7b50845 0xf841514a898032 0xe9c5b782a287c3 0x273c166825696df) (w 0x5ec6604e2d998a 0x2372718c1ab1983 0x1e2271ac21f1896 0xfdc1aa813b026e)) (q (w 0x23045578a3904b6 0x9845ed4e39915e 0x17ac182828a9c7f 0x592721c2350436) (w 0x29ca722c079025a 0xc4450b4a73824e 0xf823bec77d0856 0x4dc3e943e187ce))) (q (q (w 0x28e41f98e3f1546 0x213c4608aaf0572 0x29ca724c82b105e 0x8bc1f94a738036) (w 0xfdc5514e4b8f3a 0x392e51c8e4a9c9f 0x39462b685751799 0x396635f84e10b39)) (q (w 0x1b5e1f986d70545 0x35a2313c6270ca9 0x35a600b82211bce 0x213c4258a311085) (w 0x396e03c87869bcf 0x5a2580c3c11601 0x25d272fc12f03f6 0x1962730c13b026e))))) (q (q (q (q (w 0x377c19947ab8f56 0x8c45884ddf845e 0x36460478d909623 0x398e093812d12e9) (w 0x2a2e1d58a8b1c61 0x38c627184ef10c5 0xa2a6cfcd9f0545 0x3462732c5ed0612)) (q (w 0x97414446e38dc6 0x4740a74d198612 0x39b62ba88629cd7 0x24fc34c849f0b39) (w 0x218a73bc6b50aee 0x7a44114e798af6 0x39fe06588229cfb 0x30b2741c05312e9))) (q (q (w 0x17a42d54c2d80ea 0xb5c0e24e898c16 0xb5451c8dbc9d1b 0x17ac747c2870516) (w 0x1ef2748c2350122 0x49c4484e93824e 0x1841374e958f06 0x16842c385969d2f)) (q (w 0x1a6423f8483093e 0x2aa47474587927e 0xc4c6164e8f846a 0x133c2258a3c985b) (w 0x9442dd4a3d8aaa 0xecc4824e998c46 0xbbc2064e9b90b6 0x3a7e24086189d3b)))) (q (q (q (w 0x3a2271ace35115d 0x15cc4314ea1846a 0x15fc73c4ea38ad6 0xa2416d86b09cf3) (w 0xe9451c83150c72 0x189a752c367066a 0x18742e0462785de 0x3aa6743847c9d4f)) (q (w 0x3aae26682e70cb5 0x3a4a756c17912e9 0x29442074e93825a 0xf0c72e4a518b26) (w 0x3abe16a826e9cbb 0x3ac609b813b0f15 0x164a1eec2cd07b9 0x53a759c1e909aa))) (q (q (w 0x11242394eb583a6 0x4c43c34eb780ca 0x8841414eb98252 0x112c7094ebb843e) (w 0x11247534e13889a 0x3af626a86589d4f 0xc4e18983070545 0x2c5a75fc68b126d)) (q (w 0xbfc6794b17863a 0x314e1e18c529d83 0xec41d08a171999 0x1a623bec1f90efa) (w 0x1a1c4f24ccd8c2a 0x108a762c5571d87 0xd7418f861307c2 0x3b26096879a9d8f))))))) (q (q (q (q (q (q (w 0xbfc3d581ed15f1 0x4b43c447ab89aa 0x45c75a4ecb824e 0x3b361d3869c9d6b) (w 0x3a2610f8e8911a9 0x9fa574cae90a21 0x22941f24ecf85ce 0x2bf60f48afc914b)) (q (w 0x313a768c1e90d95 0x23c4014ed3899e 0x108c3098a169dab 0x276c2d6469b8d36) (w 0x8f42d649db8b52 0x192c3534ed78882 0x17546a388c69db3 0x3b6e2e1821f1146))) (q (q (w 0x23b25becb7d19d5 0x175c4394ba5974a 0x2445544ceb90b2 0x175c4254edd9176) (w 0x175c4714edf9062 0xda475d4ee19232 0x241414ee3905e 0x86c11a8b11060a)) (q (w 0x20bc1b48edc8437 0x210c6ad845c860b 0x19b45de860b096e 0x3b8c3da86350ce6) (w 0xe841d88009063e 0x23d42eb89c48763 0x110411b8d2488bb 0x349653e88908883)))) (q (q (q (w 0x1f760fc812f0fb9 0xf826adcdf1068d 0x3b6c46a4df19766 0x1e1a76dc5d704e2) (w 0x3b8e00e80130032 0x1174772c68b11c9 0x3ba653e89c09dcf 0x3b9a3a6c74d0651)) (q (w 0x26d2773c8fb0b96 0x2b8a775c9bb0b96 0x28747484ae38876 0x3a4647388af106e) (w 0xa8a776c3090cdd 0xb543364eef87ea 0x3bce5b682a29de3 0x3a9a778c2df1de1))) (q (q (w 0xfd468d4ea7848a 0x3bd626f80c49a37 0x136c77bc5750b2d 0x185c1f98ef29df3) (w 0x15fc7714ef38d3e 0x125c3df4efb8af6 0x3bfe03381529dfb 0x3c062cd8b5d1ca1)) (q (w 0x24fa641c57b1905 0x44c1274f03893e 0x3c161bd83bc849f 0x364a781cf030d31) (w 0x80c0b24efd9dfa 0x3c2617783849e0f 0x3a12785cdcb0e05 0x26c2544e858c42))))) (q (q (q (q (w 0x12a630a843b09d6 0x302a529ca530651 0x147468e4037806e 0x2a461b08a909817) (w 0x399a749c12f1d25 0x175c4384e6786ce 0x2e9e1b18ba690e3 0x2e2a53ac36314e9)) (q (w 0x173c2f94f0d8b96 0x1b3e1ce86ce8be7 0x37da506c6931419 0xd8c7214df78862) (w 0x367e1d18d9e9c87 0x38ca3bec3690ef9 0x311471c4e338862 0xdfe00a837e9c73))) (q (q (w 0x2a2a724c3591c91 0x7b45854a8b86c6 0x180e2fb86029617 0x3b1a709c4311c25) (w 0x177c10d4ec78d82 0x3a162fc8e848437 0x38b2660c1f31981 0x23c7114007800e)) (q (w 0x258619e89609c47 0x2bfa256c4ad1c75 0x7c46164aff98aa 0x38b61ac8e38985b) (w 0x29ca1bfc48906fd 0x7cc54540ed81da 0x86e1b1821a94e7 0x3bca4b0c6a312c1)))) (q (q (q (w 0x15ec6e34a8b874e 0xfd61fa8ad89c73 0x1e1a56cc56d0b2d 0x28e2779c07f00e6) (w 0x115c23942218442 0x1306260866a9e1f 0x190a335c56d1cd9 0x37e423b85c1097a)) (q (w 0x18e22d826300c6 0x12f6312861f1bed 0x1b5a736c2b10ca9 0x18b236bc3f31702) (w 0x15dc67847c58f8a 0x5fe0bf83809703 0x53a1c0c5cd04f1 0x1bac3814f1183ba))) (q (q (w 0x7940f588289e27 0x62e0c5840c9e2b 0x3c5e0a9806508e5 0x353a78cc3a50ef1) (w 0x353e46c8d9f1cf2 0x167277ac0af1de9 0x138c2ce4f1b83ea 0x2d9416b86728b3b)) (q (w 0x159e2b3869e96cb 0x3c7654a86bf0772 0x21261ad812f1091 0x54a573ce8d15cd) (w 0x1e543838e8d880a 0x3b5278fc76b0ede 0x96c1444ed589ea 0x2abc1d28a39062a)))))) (q (q (q (q (q (w 0xbdc17787429e43 0x3c9651c83349e47 0x23d2793c80511d9 0x23d65a888f30b8e) (w 0x2d4647885cf134d 0x3ca62e585cf11f5 0x3cae47885d71359 0x1ab276dcedb1145)) (q (w 0x155c56f8c971d4e 0x325e3ec8a0f13ee 0x10d256ccad9183d 0x171c4e54ea788b6) (w 0x171c4894f2d9382 0x29a44d34f2f9222 0x16d62da850e94d3 0x2aca798c13b0f35))) (q (q (w 0x2112559c33d1bde 0x3c926f7c8430b8e 0x1a72799c09111a6 0x171c4654f359472) (w 0x171c4c24f37918e 0x1a0c4704f399306 0x234c7178bbc9e77 0x3baa79ec29b0c6a)) (q (w 0x1744439497d92fa 0x17444634eeb90d6 0x172c4894f3f91aa 0x2444c54f419232) (w 0x172c4c24f439096 0x1a044de4f459316 0x2fec2558c369e8f 0x208a7a4ce050b22)))) (q (q (q (w 0x283c57f4f4b80da 0x282e505814e9e9b 0x282a56ecbc915b9 0x1dec2084f4f8226) (w 0x104408d85108823 0x103c1c1869c8ef7 0x1c9c02182589ea3 0x14227a9c27f0dce)) (q (w 0x2b2c29489db0072 0x23e27aac5dd087a 0x116c09d8f5780ee 0x155c4eb4f5984d2) (w 0x3d6e4f8814e93af 0x18d43394f5d8b22 0x276c01c8b929ebf 0x2e4e2ee843d1596))) (q (q (w 0x226c5ae866b0b35 0x25444d786c3145a 0x3d8e2ff86989ec3 0x16840e884f31045) (w 0x26bc36185291ec2 0x5527b2c1c912a2 0x19ec48140eb81d6 0x1a627b4c68b1ecf)) (q (w 0x3da475f4925924a 0x3da633d89049d7f 0x2ec4506843d1215 0x247a506c6790cf6) (w 0x45c5054f6b8d06 0x175c5064f6d8ab2 0x1a043c14f6f8d22 0x3dce309869e9ee3))))) (q (q (q (q (w 0x2b7a7bac67b123d 0x116c7ab4f778862 0x19ec48c4f5784d2 0x3dee4eb85109ef3) (w 0xffa7bec67b1065 0x2644413852909e6 0x26ca1ffc9b3113e 0x10327bfc6bf0d66)) (q (w 0x3c260cc840b1e12 0x2f727c0cf6f19fd 0x41c0d74bdd8a52 0x2bc0e24f83812e) (w 0x2b2a7c3c5751f0b 0x12e40654f898bba 0x16ba7c5c0af038a 0x243a2d7c6150886))) (q (q (w 0x14a47804f8d8cf6 0x3e3e6e989e49e03 0x33a2148c2910ec9 0xb5c15147658aae) (w 0x3e462ef8f4685af 0x2cba7c9c2f70331 0xe443a04237846e 0x3e4c2074b2f870e)) (q (w 0x157c29c4f938816 0xe2c1cb87408a73 0x3e5e4fb8dd29f2b 0xe127ccc6831275) (w 0x3c267848f93051a 0x23e27cdc56d0a79 0x3dec4874f9d80ea 0x3e7e3da869c9ef7)))) (q (q (q (w 0x1b0c7804fa18c6a 0x36ac0e488811ef6 0x1f6438689f7029e 0x3c0608e85b30fc6) (w 0x116c10e80f50fc9 0x77c30e885b0b82 0x1c343fc814f0d4e 0x2ba43cc86df048a)) (q (w 0x343448789d70a22 0x179408e8bb10882 0x16cc75f867b1216 0x247a220c67b1ed6) (w 0x3dee08e8683177e 0x19ec4828f011215 0x1f6433d8f7b1ed6 0x3afc2d984411f02))) (q (q (w 0x2cd607a8b348883 0x98c5b780f512e9 0x2c4411b85c104be 0x144c4de861d0892) (w 0x23640e486810d52 0x1fec7c888751136 0xf343ad875d0dbe 0x11046088eb51e22)) (q (w 0x254475f811d029e 0x30444a84f018882 0x47478087030f2a 0x1e42780c4411d7e) (w 0x1a0c4f24f7b823a 0xca4153840e9f23 0x3c047c842a7871a 0x10e43354f018882)))))))) (q (q (q (q (q (q (q (w 0x3e9624986189f47 0xa127d3c5571ef5 0x1a0411189bd0bbe 0x1d743fd86aa9f53) (w 0x1c0c1ed8dca9f57 0x3d94294814f1ec2 0x100408e8589131a 0xb946e081c29ec3)) (q (w 0x1d1a6e0c4bb0972 0xaa418085d90eee 0x195c3298329058a 0x1f34111861d0c86) (w 0xa142e085a30e96 0x116c2ff86191f4e 0x370427c869f0bca 0x26c26686c113ba))) (q (q (w 0x285c06180cb0d3a 0x25d41318c2d014e 0xecc7c18b35063a 0x75443a88231136) (w 0x1940e481df03d2 0x4742d98151029e 0x2364351840104e2 0x1c0a180cf61135e)) (q (w 0x26bc18085d99f4e 0x11047808f911ec2 0xc06220891b1d7e 0x190e4c68f551e8d) (w 0x1c0c3ca8c111f21 0x254432189af1a42 0xc042208ebf023a 0x27dc6e98f908caf)))) (q (q (q (w 0x3d1a3a3c11d0e06 0x263443a83b31726 0x1d1c0a781c903be 0x110408e8643135e) (w 0xc0632b8ebf0602 0x3722321c6831201 0x3e5c38146579f56 0xc04220891a8e8f)) (q (w 0x11066ab88508603 0x1dde419867b1099 0x1a2c49343018602 0x355e345885c9727) (w 0x26ba780c5290a09 0x742194f558cf6 0x111422184910032 0x3d860f580b68887))) (q (q (w 0x1ec27b2c4310a1d 0x240a37ec0c10dfa 0x360c5d84fab8d16 0x3bfe08d8efe9f5b) (w 0x26327d7c7a51159 0x1b7c6e989af11b6 0x19ec4a88c110eb6 0x374a608c0df023a)) (q (w 0x2efc3ec4fb1823a 0x394c32686909f67 0x19361e68c9711a2 0x179432688db121d) (w 0x2a326c0df1216 0xd244e7802b0496 0x1dd43ae87370316 0x3e0477082fb0fc6))))) (q (q (q (q (w 0x16cc48c864d11c6 0xf3419e8923023a 0x3ec46c1890e8317 0x2ec41a2875b0dbe) (w 0x24140c583cd023a 0x3afc1808c111236 0x1a8c3708f8e8317 0x39f2125c557023a)) (q (w 0x10c4ba81531f06 0x2cd45748d79007e 0xf641ed889b03e6 0x4747d387030496) (w 0x26bc2ab833d1246 0xecc2d982711ade 0x10841858dc28c9b 0x226c57e81f31046))) (q (q (w 0x47412583c107b6 0x23646b789af0766 0x26bc2ab87910e06 0x19341b788fd1ade) (w 0xcf406f867b10ea 0x39c75f818b023a 0x62e18080e301d2 0x37c485821d1761)) (q (w 0x62e180818b1236 0x54a125c3db1421 0x1a2c7cc43018e06 0x1936341887886df) (w 0x62c341867b13c9 0x273e33d89dc8eb7 0x1442584c2d31611 0x382a608c1170ab2)))) (q (q (q (w 0x325e49188e5080a 0x3b4a594c11d1651 0x54c2c88e05008a 0x15641f7856106a6) (w 0x13e21f7c11703aa 0x62c7b54d6f9b82 0xdf41de418b8eb6 0x157e2af8510877b)) (q (w 0x1dda6bcc1f11b85 0xbec69447778316 0x17fc2668c3e9a53 0x201a6e0c6990b42) (w 0x221273ec2fb05fe 0x15346b889550aca 0x3b4e05380c49d7f 0x3ea2031c5e500c5))) (q (q (w 0x1d4c204832905ce 0xc1c02f47538eea 0x16642e0828509f6 0x18742ef85af06fe) (w 0x298c35489bd0a9a 0x14ac19482230d02 0xf343a987fb0802 0x17e49b826313ca)) (q (w 0xde471881711f35 0x208c37380a70196 0xb9c17f82f70e4e 0x2b1c20482c704ae) (w 0x2a6c3a787950eda 0x9c42d9805f0e96 0xf3401f89dd13a2 0x226c03189e5126e)))))) (q (q (q (q (q (w 0xe3c3a987991b56 0x24dc43a8263079a 0x57c33d89e512ea 0x3c408080fd02c2) (w 0xdac3bb852b01be 0x14ac34585030802 0x1e646d5405f8eee 0x1e450d87531136)) (q (w 0x16620afc3cd04c6 0x15342d7837f09f6 0x283c53189bd00f6 0x88c0fd8cf51436) (w 0x294c44d876b0d02 0x23f417d84070812 0x21d41e6838f02be 0x27944ee893712ea))) (q (q (w 0x3c408080fd0cf6 0x17c281852b01be 0x17e3bb852b0d16 0x1ee1ed81231421) (w 0x12742a6866b1136 0x8343618d710b42 0x19ec4f28951126e 0x17c3bb852b0d16)) (q (w 0x14ac031890a80bf 0x48c4b0851082bf 0x57c1b543798aca 0x3c408087e502c2) (w 0x240c1bc88810802 0x7845cf415f923e 0x1e44048e7d1f02 0x16cc0af816d19ea)))) (q (q (q (w 0x1f9453689190a56 0xf343bb80f10202 0x246c48183791102 0xde444081fb123e) (w 0x57e481891f0eee 0x2a4133807306a1 0x1ed427d86e10a2a 0x1a7468683db0246)) (q (w 0x153472885871102 0x35c42d0887b093a 0x57c4828aa70d86 0x142c07881010fca) (w 0x247c45387770a56 0x140c345805f1206 0x25d202fc7770a56 0xe3c4f440738cf6))) (q (q (w 0x19ec49b88751136 0x40407e8073025a 0x14ac281810f01e2 0x2a602f868b0eee) (w 0x279449b824b1135 0x1cc0968ebf0cf6 0x43c29580f10202 0x1ddc34580a910aa)) (q (w 0x11145d8407380be 0x4b43f281010a12 0x14ac1bc8881024e 0x2ee418584288153) (w 0x2840ab815909f6 0x140c6b38d0d0f6a 0x161c5c4869d1c02 0x168443d849d1ca2))))) (q (q (q (q (w 0x241455386c31ae2 0x247c48d89030152 0x14ac02f8073114e 0x17e34587770a16) (w 0x17e02f8f55121d 0x7424884330a01 0x13b4039c0190026 0x11442d0887b0fda)) (q (w 0x102a054c6bf0a56 0x21d41e9838f1bb2 0x19ec4f289511136 0x8140fd820d0392) (w 0x3d543bb805f0152 0x22041bc8faa8247 0x2a9c3bb80a903f6 0x48c48f890f0152))) (q (q (w 0xf8202fc77700be 0x48e21186750c26 0x53a0abc24d0dd5 0xe5c1ee41599e26) (w 0x2ac4703415f868e 0x39c50541618b86 0x60a0fdc11d03be 0x2c40e281bd0a76)) (q (w 0x347428180f10866 0x131c2c041838a02 0x1ea125c1c1037a 0x43c0c142678aae) (w 0x60e1728245068e 0x7121a8c687126d 0x2b47c581bd145e 0xeb46d88bb086f3)))) (q (q (q (w 0x1a721eeca2906ff 0x19e4463437f86fe 0x102633c89b4880f 0x108a228c6791121) (w 0x3ba2263c31f06c6 0x14ee48f83ad0cf2 0x161e34986791465 0x1a6a2d0c11d15f9)) (q (w 0x16be1d6831f06c6 0x19d60fc836514b9 0x1a6e5928a7d0481 0x271a393c795116d) (w 0xd945b1474f8d06 0x1e6602a87f28ea7 0x312c6438bbb0d35 0x1a6e1d685af06ae))) (q (q (w 0x354242acccb0a0d 0x99c44940d181a2 0x1d1e3a3814e84cf 0x4323a6c74d02a9) (w 0x8340544961803a 0x2586009896093d3 0x1a0c35885f116c9 0x23142b986370a52)) (q (w 0x2eec1204a1189c2 0x286e1d68c4b06ae 0x23ca517c57f1945 0x1b46194a338cf2) (w 0x4740a781510392 0x15940e58a0a94a7 0x1e5458989c69417 0x3c07b885494bb))))))) (q (q (q (q (q (q (w 0x15ac6c58c350302 0x36cc5c08a111b8e 0x21444178f191976 0xcf454a8ba106e2) (w 0x2a9e343883490ab 0x14a42838c0f066d 0x38f2558cdb30a06 0x2e0450881811b16)) (q (w 0x3dc2038cbb152a 0x5241b88f191562 0x2ac2508c33d1656 0x19e41764ab186e2) (w 0x137409142ed9422 0x2582091c31f0bda 0x299c281856b034a 0x3dc69b44dd9976))) (q (q (w 0x38f46c58181001e 0xa6c54a8cbb1702 0x2caa007cb2b1e6a 0xc240078e290c72) (w 0x38fc3c4400f9e6a 0x132c3cc846092c3 0x1ac472c821105c2 0x122423f85731702)) (q (w 0x31fc79a863b09c2 0x18ec33985e31656 0x13842858f350612 0x6dc23084ca85c3) (w 0x1ac434183fd1cb2 0xa7c47086370ae6 0x2e8417080170532 0x13842858bb1152a)))) (q (q (q (w 0x1a741d38210836f 0x38a429783090642 0x3be426284bf11c2 0x14a44548c35118a) (w 0x28dc5d841b7836e 0xb8622185008533 0x242a1d3c24d0dc5 0x28dc68683fd8cf6)) (q (w 0x2e846b383bc88c3 0xef62958a671b16 0x3c12262c6791375 0x165c1028d8d1742) (w 0x8162b9852b10f6 0x1bc2297c3ad1ee9 0x118414c46378cf6 0x18ee26d859688c3))) (q (q (w 0x9fa3ccc0d70219 0x3bda462cb8d16aa 0x3c2c75a4ac789c2 0xd741f54b138796) (w 0x34fc5178eee87d7 0x33c42bf8c82964b 0x2d5665d88cb1226 0x2d8e60f857b19e1)) (q (w 0xde25b2c6791305 0xd1c087818302c6 0x21120b1c2e5048a 0x21720c1c86d03be) (w 0xb145974b8183be 0x2e365978e149713 0x10325dcc5450b25 0x2e341e48c0f85d2))))) (q (q (q (q (w 0x40c0fb8848971b 0x30ce0728e869093 0x161a641cb2f18ed 0x140a643c647146e) (w 0x77c42b4d518a5a 0x30cc7684857905e 0x2d6e5358b5a9867 0x359e4a3837f1381)) (q (w 0x1eb457e8f490a2d 0x1f643f0870d13ee 0x145e08e85570fc6 0x2ba47d382770601) (w 0x47428b869104ef 0x1ec44886751086 0x23cc4b188c7136e 0x3db442143018aae))) (q (q (w 0x1a6c6da80df1122 0x1a4c180892d0bf6 0x2a5443588c70c8e 0x31ec1b288428603) (w 0x21ac18081c903be 0x359c33d8911152a 0xc066bb8679128e 0xfd669f8a2f07e9)) (q (w 0x113a28bc1db1a91 0x16dc16784b30f8a 0x494356834315be 0x4962ab8dd3079a) (w 0x336a167c0fd1aa1 0x12ce61b8a830722 0xb3c43545fb98c6 0x19d60f581e51086)))) (q (q (q (w 0x1a6e46383f516c5 0x24b434d8d731121 0x1a6e64083830d0e 0x145e39387a50a2d) (w 0x2a543e2c69b10d5 0x32ec33d8911145f 0x492574c3010cf2 0x2d8e3ca89f7141e)) (q (w 0x1f64348827515a9 0x155c1e68c8916c6 0x38145fd85fa84eb 0x1f843ba87ad0b22) (w 0x155c5078c570fc6 0x1a4434588f48bf7 0x31ee16285fb15ab 0x210c63d87d915a9))) (q (q (w 0x231c4db8f3516b6 0x24b454a886b12c6 0x191c479867504ea 0x2ba44e0867b1222) (w 0xc061808b650cf2 0x35da56ac3d1181d 0xeb467f43018602 0x303e1d68a7c95d3)) (q (w 0x31ee06482bf005d 0x1412180ca310601 0x313a69fc941149a 0x2c740a78d4981ca) (w 0xfec4424d67823a 0x35c62a685590d62 0x35ce5d883ad0aa5 0x1ff26c5c1df1cd5)))))) (q (q (q (q (q (w 0x1a726dac84b15f2 0x78c3fe4d739ae6 0x395c2384dc79052 0x373a6ecc52d011a) (w 0x133c2a0873f18a6 0x23ec480885905ee 0x380654a88e911ee 0x3804714c2fb0989)) (q (w 0x1eb42c785911c0a 0x1dd4207840b0fc2 0x2ec45be86910fc6 0x38061808d730706) (w 0x24fc47284931cb9 0x23ec48082f70d0e 0x153c71488e911ee 0x103c2058e010aaa))) (q (q (w 0x35cc34887e30eea 0x38061c1830116fa 0x38a607e8d5111d9 0x20a40818d5110c9) (w 0x7ac0f28bb1152a 0x2392700cd731c02 0x13443438a830786 0x23dc47d890105ee)) (q (w 0x1cfa164c2c911d2 0x103c7c9864f1bda 0x381463184c51c7b 0x1eb43f187750b22) (w 0x31544fb8f770fc2 0x1a443ec8a0f0aae 0x2a5467f4e5196fa 0x39440f28e5990b2)))) (q (q (q (w 0x214c42487fe9cbb 0x2ec454a885d1052 0x397426282fb1b12 0x7ac0ed81e503da) (w 0x1dd41c18e011ca2 0x2df46b986910fc6 0xb4c32a48498602 0x39463df8a831c03)) (q (w 0x239a424c8490d39 0xeb47bc4ae995d2 0x228272ec301129e 0x240c6b38501144e) (w 0x241434982d10d0e 0x150433d890b087a 0x38142c787e30e1a 0x1f843d68591099e))) (q (q (w 0x1a443ec89f71eca 0x340c61048a18bae 0x19ec74d4dfd9bfa 0x359c52a48a19142) (w 0x25042a08d851476 0x22841d6846b18b2 0x163c3f1870d0d26 0x1eb42c884cf1c0a)) (q (w 0x1f644fb8f650fc2 0x2552450c5d70d22 0x2286450852f8a5e 0x270e4e1850d1ab5) (w 0x229412686b10c3a 0x241445389d70de2 0x1a443ec87b30cf6 0x270a4ebc54d0bae))))) (q (q (q (q (w 0x35c44a4861d049a 0x22bc52a82a30d06 0x24944eb83ad074a 0x175c34887d90f66) (w 0x1f761af87dc9387 0x21b24e1c9c30a5d 0x11ac74d49d78d06 0x228262cc67b1477)) (q (w 0x21245748e5d1386 0x10f429685009143 0xbc6c684f91387 0x22943da8a9f015a) (w 0xeb445388091102 0x1a6430a89250742 0x13e66c28940805f 0x73c6f9802f120a))) (q (q (w 0x28ec0c281df03c6 0x14bc0e486930cf6 0x1a7445088490602 0x2dfc6798826805f) (w 0x23423c452f93c2 0x333463d48a18a5a 0x2222492c0ad03fa 0x29ac1af820b1b52)) (q (w 0x2004415852d117a 0x10a25bfc8831116 0x20ca1afc20b06be 0x240c1f3835f1b4a) (w 0x22021afc30b00f6 0x2024185835f124a 0x1eb42c88af9099a 0x1a443ec87e113ee)))) (q (q (q (w 0x24644538ee10f6a 0xeb41d985570cf6 0x1a8c285816286bf 0x323c3f1875d015a) (w 0x1a443ec8a0f0aae 0xfb43ee84291206 0x20cc40488810616 0x77c0f181cf0f6a)) (q (w 0x19ec51d88a71dc2 0x7241d683a10766 0xc04424802f06be 0xd7e21e8dd882c7) (w 0x3941f743a19282 0x2d3c6e243ef9eda 0x28ec5fd8d671242 0x20341d088370cf6))) (q (q (w 0x381457c84cd099e 0x283c3d6858f0b22 0x1f643f0870d13ee 0x155c34986910fc6) (w 0x10a62eb894b127a 0x29343eec8b11585 0x221408189259282 0x78c0e78837101a)) (q (w 0x19ec51d890503be 0x155c34887d913ee 0x58c4a784290bae 0x2124017830115d2) (w 0x2be40128c96805f 0x1eb40a98d8b1c9a 0x1f843ae870d13ee 0xcf42ab87e30fb2))))))))) (q (q (q (q (q (q (q (q (w 0x3b6455d4163823a 0x1a4428886df0ff2 0x155c47d811d02c6 0x9de08e827682c7) (w 0x2462017c02f0d39 0x3b3a214c67b0ea6 0x36144c54abb80ca 0xc04424867b1232)) (q (w 0x21cc54a8f789587 0x2fbc2074ae983ca 0x1f643ba870d0dd6 0x11725f7c11d0fc6) (w 0x323e7948c7b8d06 0x23ec44b8bef0d22 0x27845748ac31096 0x2b0e180802f0706))) (q (q (w 0x1cfa5f7c24d1ab5 0x1eb47028bfb18c6 0x6643ec87e1141e 0x31dc05b869105e2) (w 0x1a2c22e4c978aae 0x21cc64b8ccd9e52 0x24d433d8919152a 0x27344b7838304ea)) (q (w 0xc045618ae911f6 0x13341af4ac3805e 0x23b2574c59111da 0x33ce33d88e31b0a) (w 0x1345e14d719092 0x27dc3758d8b0a2a 0x314c3f187d90e1a 0x31dc05b869105ee)))) (q (q (q (w 0x21646478dcf023a 0x23a41c18cff152a 0x2ee26e2c83111ee 0xf0c3f08a830f5a) (w 0x2dc34882f70592 0x21641628c8f18ee 0x239467f8a951472 0x37142aa854f0d0e)) (q (w 0x228c47b89011ae2 0xe0c017830111d2 0x175c63b42c99586 0xe0c6798c8f85f6) (w 0x33fe6478cfe9ae3 0x16445fd82f71ca9 0x283c3d6840f18ae 0x1f8c3ec87e10eea))) (q (q (w 0x371466686909b8b 0x2164162816311ca 0x20c467f8a951472 0x23dc16485571ae2) (w 0xc0464788e91146 0x2b0c1c1802f1092 0x21266a8890a8593 0x33360f2867b14da)) (q (w 0x1b3a67fc1eb1efa 0x39bc13c8cc5004e 0x1a0c436824d0be6 0x33fc54a88791852) (w 0x1d740f581ed03ca 0x1f8c3ec89f70e6e 0x1b3e2eb82fb0d22 0x30a60178ccd0591))))) (q (q (q (q (w 0x2174345824710d9 0x155c3ec8c29152a 0x1f8c3ba86cf1b12 0x396417d85d70d22) (w 0x2b0c1c182c903ca 0x2d3c4224c29805e 0x30a44148a950eee 0x1f6450786cf0aae)) (q (w 0x79472c85d70d22 0xbc56182c903d6 0xb262968504805f 0x59a017c02f0d39) (w 0x36144c046cf9162 0x21a454a8f8c9587 0xbc1d68f8c9853 0x33fe0178f8c999b))) (q (q (w 0x103c0ee8ac31081 0x3cac6bb8cff1556 0x33344a282fb0706 0xbc4788301135a) (w 0x8b2017c02f1852 0x1cf413c871f004e 0xc06311824d0be6 0x2fba017c02f0d39)) (q (w 0x17744c0471f8c3e 0x145412284490b82 0x372a561c11d068e 0x195430e8ac30d4a) (w 0x27dc3f1875d0bfe 0x1a443ef87d10fb2 0x1a9608e871f134e 0x309a561c41d02dd)))) (q (q (q (w 0x159a5f7ca1b062e 0x107e5508109083e 0x103c20582f718a5 0x31dc1248e74984f) (w 0x308c73a424983ca 0x240459d85fb07a2 0x23a428586470d66 0x283c3f1877511ee)) (q (w 0x1a7a614c1e50fb2 0x39d41c18b2f1612 0x65a584c1e518ee 0x1c3407281550046) (w 0x134453b4ccd8e2a 0x31dc58483830e7e 0x333404a4cff83ca 0x2ee204ac3770336))) (q (q (w 0x2e0c3c0419b89a2 0x23e25c1c1f10e62 0x1e04192807704ca 0xe0c34f8f83056e) (w 0x2cfc5c182e718ee 0x43c08e81f111ca 0x143c288887f0892 0x1334267879f0ac2)) (q (w 0x38142c7859111da 0x216447b88e90d26 0xade0f5840111f6 0x152a192c1090581) (w 0x30cc61b454b8e76 0x1644631847d1ba6 0x155c0ef8bfb1c0a 0xbc36085528e77)))))) (q (q (q (q (q (w 0x107406548f98b12 0x354220eccf5014e 0x29fc6a84b838206 0x1d4c48f4c339322) (w 0x19ec3a989109ae3 0x35c23a9c679128e 0x27026b8c5570d6e 0x155c33c89470d6e)) (q (w 0x317439d884a9b13 0x373e0358e869b8b 0x2fba6e2c9cd1b89 0x15142c64bef875a) (w 0x1ac5eb4dd989a2 0x24b45f78bb097af 0x318c40c8bed1ace 0x163c5fd8af91122))) (q (q (w 0x1adc0ef83ef1382 0x19e44db89471086 0x1a4c7b28dc51bb2 0x283c4fb87e30e1a) (w 0x1a443f087ad0fb2 0x16e21f7cd8916fa 0x318a310c6210896 0x1eb43ec8bed941e)) (q (w 0xecc20f4bef8fc2 0x1ddc12389b4883f 0x21ac35b841f1382 0x1f6433c89bb128e) (w 0x1d4c1f78b7d0d22 0x16240178a3311f2 0xfbe2c4802f1b12 0x273220fcc5513b1)))) (q (q (q (w 0x3a1c289475390e2 0x26d617c848491f3 0x324220bc109082d 0x283c3d68ad517f6) (w 0x1f845f783910eea 0x1a4464b87e30fb2 0x244264bc1e50aae 0x9d4496867b16b6)) (q (w 0x28cc0f28c97100a 0x191c4b189b707de 0x162401786b31382 0x3ec5d74d678cf2) (w 0x155c1f78a63125a 0x162401786b31382 0x283c33c8d6710d6 0x26c69b4d898fb2))) (q (q (w 0x2b407e8cbd0f42 0x39566c486909a6f 0x9d47b780fb1259 0x20142e786751b12) (w 0x28cc6b3886b1caa 0x1acc4e0864707de 0x201633c8589005e 0x27dc50787070e75)) (q (w 0xf44259876b0ede 0x30dc17c8c89078e 0x7ac2ab8bfb0b22 0x18b474387ca8967) (w 0x2b545eb86a70a22 0x1dd438689f7141e 0x155c25987b10f4a 0x12ce64b85cf03d6))))) (q (q (q (q (w 0x1f2e3fa879315bd 0x155c2c88c630956 0x27dc50782f495bf 0xbd62ab8adf0f4a) (w 0x2b7e0f584b38966 0x7c411189b51031 0x4241dc84170672 0x1f8c39b867b1222)) (q (w 0x21ac5ca88910d22 0x2704402884315be 0x191c2c4802f0d66 0x28cc1f789b712c6) (w 0x1a2c49644178cf2 0x105c4dac8f504ea 0x28cc402884303d6 0x1acc4e0864707de))) (q (q (w 0x105e33c8589005e 0x20161c882f1081d 0x1f6c34885cf15fe 0x1e943d48775141e) (w 0x155c0f28e050f62 0x25c223447b88f6 0x307c0be85070352 0x3f46e18d3709ca)) (q (w 0x19d442188911032 0x7240f581db03da 0x26d43484447918e 0x111c70287a90fb6) (w 0x105c249847b10d6 0x191c35989c10aae 0xfbc5198589005e 0x314c49644178cf2)))) (q (q (q (w 0x15045ad84478e7e 0x111a272c963136e 0x13942c7854f0d0e 0x111e0f28963136e) (w 0x1f8c3ba854119fd 0x139634887df0fa2 0x13942c7854f1ca1 0x133c4c184471086)) (q (w 0xe0c1c8838714ee 0x34a4647840d1222 0x258c4db869303ca 0x162401784010d9a) (w 0xfbc33c89bb05f6 0x1eb43f187751466 0x1a443ef87d10fc2 0x159a223c41716fa))) (q (q (w 0x1b9a3d4c0fd0406 0xc943b18911071a 0x224408e81f107be 0x163c2a585610a22) (w 0x1a8c4b189b70d26 0x24424dac37510d6 0x22441c281f1064a 0x26d42a785590e7e)) (q (w 0x195416987a91086 0x29dc34f84cf0bfe 0x26dc647840d0706 0x1f8c3ba82fb12c6) (w 0xa3c40c87d913ee 0x1eb44dd87df0fa2 0x1ea643586910fc2 0x1ea40e48325175d))))))) (q (q (q (q (q (q (w 0x1b34519844710d6 0xfbc2c4802f0802 0x111e33c841716fa 0x12642c986751305) (w 0x1f4422384d1187e 0x1a443f087df0f5a 0x19e420b8b7d1376 0x2ed21f7ca3307de)) (q (w 0x20c40b188e5048e 0x1eb457c880715d2 0x1a443ec87e113ee 0x1adc59d890107de) (w 0x239c36088fb0a16 0x276a20bc589005e 0x111e21e8d8514d6 0x111c41881631dcd))) (q (q (w 0x23b448084170b86 0xbc47386c10d6e 0x238a0b1c3ef0b12 0x58c42c867b18ea) (w 0x58e1f788ed087a 0x162401786c11ed1 0xbc36083ef09f2 0x3f469f44178b12)) (q (w 0x88c55d44f990be 0x179c4ac866f08e6 0x18742248941087a 0x1cec3cf8ded0a1e) (w 0x16442668417106e 0x252c2ab8bef0b1e 0x1b043058c5118ba 0x162401786930c8e)))) (q (q (q (w 0x1cdc386816307de 0x1f6450789f70fc6 0x105e34887e10f5a 0x209a214c429129d) (w 0x20321afc99106be 0x12c71943a18742 0xa84337c50f0a22 0x1adc20f835f0e77)) (q (w 0x10a426a84cf0742 0x163c2c88541099a 0x1eb43ec8a0f13ee 0x35c2214c6910fc2) (w 0x36147b447a98cf6 0x10a621487a91282 0x130c0808ac319b1 0x1074238879b08c6))) (q (q (w 0x10f429688bd011a 0x15744c8882703f2 0x10f4450441d8d6e 0x10744c888270bba) (w 0x1adc4ec441d8d6e 0x384c33747a99296 0x37cc168811317ae 0x1a4c33d850f0a22)) (q (w 0x1f644fb87e30e1a 0x1f843d6858f0a82 0x315439d42d18d22 0x37142a084cf05a2) (w 0x1a4c7b2858f0b22 0x283c4fb87e30e1a 0x1a443f087ad0fb2 0xa746fb42d18852))))) (q (q (q (q (w 0x53c0a980e100ce 0x1f644fb8e870a26 0x11f43f1870d17ae 0x19c6d0892280cf) (w 0x153c33d8df30f52 0x10a416885570aaa 0xd7a033c6910d26 0x2a7a14ec3a10d6e)) (q (w 0x1dc06581bd02f6 0x2cd4114879b0166 0x12a444f8bfd1f06 0x45c08e83b317b2) (w 0x21e44c888e1104e 0x2ce08786b710a2 0x15fc057833f1569 0x47461088851242))) (q (q (w 0x20dc42f84a9022e 0x2cc3668941101a 0x14cc288810f053a 0x1ea426784d50f3e) (w 0x3d942c4869318ba 0x2fd47bc429d899a 0xb3c425811d189a 0xb4634988731316)) (q (w 0x21941fe83651541 0x177407e886c86bf 0x10f4296846f0a12 0x2fd4493442986be) (w 0x261441e8777023a 0x3004239457f90ca 0x10f47c485dd0446 0x964035827c8e77)))) (q (q (q (w 0x1cec422811d1d0e 0x1cac3bf84290afe 0x2d3c3278411089e 0xb4c224804b05a2) (w 0x2f1c6f6850f0a22 0x31545f786cd0f3e 0x1644266829d0d46 0x1cdc3498f650b1e)) (q (w 0x1f6450789f70fc6 0x19c34887e10f5a 0xbc1f78163082e 0xb3c42f42598b12) (w 0x135420e829d9282 0xe742a58593099a 0x153c2aa850b0292 0x155c3d4869318ba))) (q (q (w 0x32c1858d7885a3 0x53c057807701be 0x3e0c05982290f36 0x164c41384cd0952) (w 0x7cc59a854b1d66 0x23844bd83b315c2 0x214443c855d1322 0x1c3428586930d6e)) (q (w 0x15343f087ad0fc6 0x2ce2a785550aae 0x35e406582d9172d 0x144c06f80650892) (w 0x1f8c386814f02a6 0x107605787d913ee 0x308420e811d1371 0x203419f84cd0952)))))) (q (q (q (q (q (w 0x152c5708eb30b26 0x250441b885f110a 0x2cc49e88af0d9a 0x156462e87a905a2) (w 0x15342ab85550a9e 0x1a4c20b806704b2 0x58c1f78589005e 0x19e34887e10f5a)) (q (w 0x2ce43c82cf1321 0x13e212cc0fd0a11 0x2ce2ab80b30d6e 0x8a43cd8457172d) (w 0x2b845ec8adb166a 0x15744c8852f0766 0x153428586b710f2 0x1072168c5590aae))) (q (q (w 0x4746fe841789be 0x20344dc8ae1067e 0x250441b885f110a 0x2cc16888af0d9a) (w 0x194c17382fd0c3a 0x66c2c984990cb6 0x156462e864709a2 0x124c702854d0aae)) (q (w 0x1f7c3d687d100ce 0xbc34986910fc2 0x19e0b183ef0b12 0x2ce2e184471749) (w 0x1b043058d551281 0x1a2c13b893485a3 0xb4422e80b31dbe 0x175c2e78c5d0aae)))) (q (q (q (w 0x1a4c0b180670b86 0x19e1f78589005e 0x2a020b1cbf10eed 0x9de3608d510cf6) (w 0x262a20ec2cf10e5 0x262213bc6c104ee 0x25044a78429887a 0xfbc2c4802f04ee)) (q (w 0x13ac26f822884ef 0x13e64e18990889f 0x894337452f8d6e 0x1f6450789f70a82) (w 0x1a443f087ad1bb2 0xf040b8824a844b 0x19bc2998bc70a72 0x1624285858d099e))) (q (q (w 0x894288810f083e 0x1f6c0e4888b048e 0x1adc20f81cf13ee 0x1eb46ec87d9141e) (w 0x244a0b8c6910fc2 0x270c0b842258cf6 0xbc1f782770a5e 0x13e20b8c0670b12)) (q (w 0x1adc1f781710aae 0x9620b8c589005e 0x21e4125c43d0a5a 0x19ec53644f99322) (w 0x14b421e85090a5f 0x5c61f7817106be 0x1e2467a868706d5 0x293449281030202))))) (q (q (q (q (w 0xdaa1afc941117a 0x33d405381c507f2 0x29ac6c287891d96 0x22141af854d117a) (w 0x7240f181cf101a 0x25042c4802f0d9a 0x96442f435f949a 0x2504526843d06be)) (q (w 0xfbc13b864702e2 0x1a443ec89f700ce 0x9662ab824682e3 0x108403b8eab1da5) (w 0x141c07b832f0fa6 0xeb40508a170bfe 0x8f411d85a915c6 0x21147c485dd0eee))) (q (q (w 0x2144415843d04b2 0x215c6e3884b107a 0x7240c281df039e 0x144213bc6c10d6e) (w 0x262c2ab82590afe 0x1b0435b89f71322 0x3de21afc589005e 0x1b0443985070212)) (q (w 0xdae21e8589005e 0x21e428381091ee9 0x10f42c4802f0d6e 0x60c7d38d568a73) (w 0x8922bfc829048e 0x15fc12c8c750eee 0xd7c1b58539087a 0xfbc3ef87d104ee)))) (q (q (q (w 0x1f640b88589005e 0x18fa12cc0670d22 0x11cc5cb830b0bba 0x2bc03b84570196) (w 0x12a47c182290f36 0x2b844138b35089e 0x214443c81e90766 0x9642a685570aba)) (q (w 0x1b0413b835f087a 0x1624017850b0d6e 0x1f6403381c907de 0x5c434887df0fa2) (w 0x26e44c486cc8453 0x2a847b44259887a 0x2c5412c833d06e2 0x5c41148941106e))) (q (q (w 0x19c1f78589005e 0x77c63a8cea82e3 0x117421e8edf0eee 0x1b047948ba50166) (w 0x253a114c589005e 0x8a447385d705a2 0xbc03381710b86 0x225a033c3ef0b12)) (q (w 0x12428a4171971a 0x153c2a0858e8093 0x9663df8e008453 0x10341c883870e86) (w 0xbec6478bc9099e 0x1f7c3e887e30eea 0x1f843d68e050b22 0x1acc4c842778d22)))))))) (q (q (q (q (q (q (q (w 0x9dc4c58c9705a3 0x1eb411486931c0a 0xd7e4c386910fc2 0x66c39f8b8d0ed1) (w 0x15544c886b31316 0x23b44c3835f0aae 0xfbc2d18589005e 0x5241ce87e30eea)) (q (w 0x1a443f087ad0452 0xdae1f789c300ce 0x9661c88259165d 0x262a22ec6831389) (w 0x14e62c4802f0d66 0x2d8c49380fb07f9 0x1f641f784f910ca 0x19c29c836b0d22))) (q (q (w 0x15fe2ab89908a73 0x1b6c2db822704f1 0x3ec48583850822 0xe740d8811f175a) (w 0xb4c02589870292 0x3bec0578ca6823f 0x47c4458b3502f6 0x185408786551dc6)) (q (w 0x6ac288850f0bfe 0xe0c29983c10d3e 0x1e7c07e8203081a 0x219440982fb191e) (w 0x381426788ed130e 0xfbc349858f0b22 0x27dc3f187370eea 0xdac0a4839d0fb2)))) (q (q (q (w 0x100432386cd051e 0x1eb429c8589005e 0x1a443ef87d10fc2 0x4b43c3411f80ce) (w 0x2b47c18411838a 0x3b46bc838307f6 0x204c4458c8f01fa 0x7bc47688bb10ca)) (q (w 0xa3c08f854d0ab2 0xbc29c86470d9a 0x1f4403384010b12 0x270c1b586910fbe) (w 0x30a4418411f87de 0x27dc7b2898b06be 0x2bf21afc6910fb2 0x273423e8c391d0e))) (q (q (w 0x212c5eb8e3b06d7 0x8a43f1870d11f6 0x27dc7b28e050b22 0x1a443f087ad0fb2) (w 0xbc1af843d1312 0x47c1f785a30b12 0x155c168435f80ce 0x143478b42d19316)) (q (w 0x262416845398892 0x19be06f821c8b1b 0x11347888bc302e1 0x1b3438687750a1a) (w 0x23ec4b780670802 0x1624017884b139a 0x5c41d3889682e3 0x212c20086cd0fc6))))) (q (q (q (q (w 0xb4421e858d11f6 0x19c08f835f0d22 0x11742c4802f07de 0xb4421e858d0d9a) (w 0xfbc2c4802f06be 0x313a0b8c0670802 0x3c440a98515008a 0x3d841bb8ccd1d0e)) (q (w 0xbbc17b8b2f1506 0x20c45e4873f1612 0x1c343ba869311ee 0x8a43ef87d10fc6) (w 0x1f644fb8f650336 0x1eb42c884cf0b1e 0x9da022c6910fc2 0x1a4c7b280450ea6))) (q (q (w 0x1f7c3e887d913ee 0x1a443f087ad0452 0x309c47240458c8e 0x13941778687165e) (w 0x1cfc3f187750b26 0x1eb40cd88e911ee 0x3d8213bc6910fc2 0xbdc5978a83012a)) (q (w 0x1cfc3f1871505de 0x1eb40cd86ff0dea 0x39d204ac6910fc2 0x162c04a8c7704b2) (w 0x23dc418873f04ee 0x1f8c3ba869311d2 0x1f843d6828f0336 0x25634887df0fa2)))) (q (q (q (w 0xe1c72886871245 0xbec647840d0722 0x1142aa80950ea6 0x5c4323819b0d9a) (w 0x162401786930452 0x19c20083ef0b46 0x1f843d687e30eea 0x47c34887df0fa2)) (q (w 0x25621e896a808b 0x219433d8bf11215 0x2542c4850b0a62 0x47444b41718c16) (w 0x1b34425851104b3 0xfbc2c4802f02e2 0x27dc022811f0802 0x5c634880670fb2))) (q (q (w 0x19c41882b7100d 0x11408f87d913ee 0x16440b884d50c8e 0x9de34887e10f5a) (w 0x9c1558e8b00dd 0x21142db827d04f2 0x1be224883d0e76 0xaac035802b0059)) (q (w 0x1b9c369842f055e 0x4741ef8763075e 0xb4c03785610226 0x143c2ff804b0caa) (w 0xe0c1ba869f0a22 0x21c4647840d0f3e 0x1b34351827705f6 0x5c432384d5099e)))))) (q (q (q (q (q (w 0x16447028f65099a 0x162401786930b1e 0x19c20083ef0b46 0x27dc3f187370eea) (w 0x1f443f087ad0fb2 0x11408f86910fbe 0x7141fc88e4805b 0x2bc20b810f023a)) (q (w 0x228c34884a91512 0x23b40f8854d15c2 0x1acc47d828f100e 0x20c459d885910fe) (w 0xfbc2c4802f0a16 0x1a443ef87d100ce 0xb42ac8045023e 0x182c04a857e8097))) (q (q (w 0xac768406f8d66 0x164c26c836b05f2 0x25bc37f854b0f1a 0x7c420b4171939a) (w 0x1f8c3868afd1042 0x124c658825911aa 0x2264570898b02e2 0x1bc36688731096)) (q (w 0x1c3420085890d26 0x1f843d687e30e6e 0x153c2aa854d0d22 0x934317406f8ab2) (w 0x1f241ef82790caa 0xa3415582b10ece 0xdd47288bc90e7e 0x185c36b417189a2)))) (q (q (q (w 0x2bcc289869f021e 0x22d44308887101e 0xa3c0b884311246 0x323c206838314ee) (w 0x12c03782fb10e2 0x155c2aa854f0ab2 0x47c022802d0a9a 0x168c2c4802f0d26)) (q (w 0x1cdc3ba806707de 0x1f443ec89f70fc6 0x2162016c6910fbe 0x19c01681e51c52) (w 0xfcc7798378808b 0xa4c187812f167e 0x2d8c07e8d79124e 0x219445d888b1026))) (q (q (w 0x1a443ec850b1322 0x7b40f281db0392 0xbc3598067005a 0xfbc30580950b12) (w 0x1be20e898a8097 0x19c01681e50096 0x2564e188648097 0x47e34f83b907f9)) (q (w 0x1f7c3e88c3f0bfe 0x3bec20841718d22 0x47c34b8615166a 0xfec0b884cd0f42) (w 0x222c4098d79015a 0x7b40ed81c91176 0x162420086470d9a 0x25407e82c901fa))))) (q (q (q (q (w 0x12c2c4802f03ca 0xfbc033802d008a 0x8740848f7c808b 0xfbc0228829107a) (w 0x19c01681e503d6 0x11667983ee805b 0x2f144c882751725 0x12c4e183ee8097)) (q (w 0xbc359864700ce 0x11601680450b12 0x1140f28d5510c9 0x182c01685c300ce) (w 0xb24476404587de 0x12e1f7804501fa 0x36fc3ec82a51e99 0x9d449380fb1ede))) (q (q (w 0x191c2e1806705ea 0xb245e285b30c16 0xb402584f901fa 0x6142c4802f0d66) (w 0x36fa025c3ef008a 0x204c6bc8293008e 0x12c0ed81ed1116 0x182c02280fd0592)) (q (w 0x3b6c2e1806707de 0xb41f780b3005a 0x170c6aa88ec808b 0x11e1f7860b005a) (w 0x261c4c8847b0965 0x35544ab883d10ca 0x19c0238f150b86 0x1acc3238045005a)))) (q (q (q (w 0xfbc3058589005e 0x2f142988162808f 0x182c0238d550a16 0xb42e183ef0b12) (w 0x31ec3664045808a 0xbc02280479e52 0xb403384010b12 0x182c6aa8990808b)) (q (w 0x155c02385c30d66 0x19c200802d008a 0xb62c4802f07de 0x16442668fa10ce5) (w 0xdfc29d40458d82 0x2f22023c67b0d82 0x12e2c8858f0a82 0x2202033c1011d91))) (q (q (w 0x187c6f640b38efa 0x58e096801e823f 0x5c601689091761 0x22c1bc87b50841) (w 0x4047494259863a 0x2446b6888302da 0x21744938a61039e 0xda412c42758392)) (q (w 0x9de393858684b3 0x9f64408b831115 0x242c45d8efb19e1 0x17b472b8476851b) (w 0xa3429682ab8122 0x30cc3ec89f71976 0xb433d827704fa 0x133432381710fb2))))))) (q (q (w 0x1a443f087ad0b22 0xabe1b38f2484fb 0x9f613e86b31655 0x22040f28a9510a5) (w 0x321c48242b7910a 0x3f476a8dc285a3 0x7b444f8879104e 0x23844c8872703ca)) (w 0x191c34986b318ba 0x2f98392 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012062339038109700),(3,93702598165064096694992915),(4,1040433780048076967),(5,19949194611137382822494212),(7,348491185451032967698621113610765146767481),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(20,10330568516986596392967),(21,10920940892388331790341),(22,1139503072822435927),(23,9445872499601592754263),(27,108313439338637),(29,7342691439533838475398),(34,479159614348683243001780337460939856789536),(35,1139543209828925561),(36,59489890123399613155296603289306972200),(37,8276094662233603991441753449431069),(46,119989097627488584571437060),(47,9372085527155850346583),(49,42207857216469542926054811872546324615),(51,76772656299278158347255934),(55,131951663906844),(57,119861264629964),(61,572008835561480223),(74,125904551616540),(82,9961593115210722435078),(84,1139543211976687769),(89,5192923314532018416419396139778078),(91,4464580475937247166496),(95,479164099986032014745596246456036520828948),(104,28412155085388391460806675),(105,1441256888481579040),(106,1878015339741216787),(117,4464580457792821952520),(118,8191075032089131950227),(124,111225344837124888237309997),(125,1139511323186667673),(143,14093884491596093415511),(145,348491185450980966962936626138973025411234),(146,7748727313278246299640854676512823),(149,65289927187903518518485139),(160,68916188137913341705371796),(161,963870386419859607),(162,3449191),(171,1860043274644168726),(172,2029313002487754702868),(175,421971072472991200474520751224708365787158),(176,42540427911506070313681473324538732598),(177,48060557402966272989233180),(184,76472970675201755698700375),(191,986392784616775839),(193,8486204919017993150497),(195,8412530502476195242009),(196,14496997523),(197,9335092931777203462169),(198,11806335077677747380245),(204,14905541226988472623148),(205,12987016787980898795549),(219,348491185451032967698658056638506050986071),(247,725163654659670032),(253,29319919505384022590332953),(258,633902377437082317216204292249),(268,38552257027463477718431273704848826504),(269,76473081517817778801025186),(270,15369576596),(272,1139514621721690279),(274,126455917781094),(276,12986944727088997072925),(277,125356540370998),(278,10773348927599370608644),(283,127558718136453),(284,828761848849604741),(287,810742502202318980),(288,1026915284316102788),(289,69823878703367138647023751),(291,1860056472676524126),(292,549949476640233586785370303199881065635865),(293,125907571548313),(295,144296839149656700434263349706304727998468),(298,10846928735012546469894),(299,10847144907794660253702),(300,23204159841824259475334532553310488840102766362769),(307,69519064370981704043257911),(309,1035923583082487942),(310,1035927981128999046),(311,1035927981531652230),(314,455616946817514549365174616097),(315,8377269068079896185137696302620703),(318,2821372337701937012619971881263787087940214816),(326,77078356138413580726034484),(327,911200337936751537397774688273),(328,311992928758686608703401328670),(331,1697926886091186270),(332,1148557008502792313),(334,105563384447004),(336,4686017992406525075550),(337,102266259734690),(339,96725429056282854917668884),(341,6937180836837475848323544027742295),(343,76471236595699232925753492),(345,1026918033095172228),(347,633901771756466672419048005662),(348,101167217877140),(352,77078356079854138502127764),(356,125907571515540),(359,13490167961),(360,633902378470253107726705492020),(363,860289795288826018),(368,125908712882382),(374,348491185451032967698104604776149107548185),(378,572010484829118496),(380,562189176734801299969481206741771500314657),(384,221504550007048520715197433103699829863839708689563689),(386,1044941227764768792),(393,837766848812695697),(394,1085469776657326242),(396,1085473625552068770),(397,77380587593332631719485585),(402,9408979013654069641373),(415,725166955476254736),(416,255035295425001063863829135382),(424,17113743414),(425,12986944727638752878617),(439,15503179830),(444,345764107516461582118808967110381446242440),(447,9445881522748665634937),(448,89464680079540369936924708),(450,14905446628856040955950),(460,307041168638452088749129302044),(461,307041168527758110209454997532),(462,548888),(463,869298643609600157),(464,6937151123858090847943311164440592),(465,851279847053607069),(467,31435871731111196889522201),(468,869298644079460514),(472,2854839791214943215883217793529252466775588888),(477,194072325898302),(478,77078356066364232488550553),(479,315820256148460409418912161102249963167880),(482,14610298723676822274079),(487,6641395388265725198388),(491,1720444882952609823),(494,1148557009375207545),(496,869299743725289634),(498,1148524020670759074),(501,77380661164111953510400169),(505,860288145685758111),(506,633902378470253115977070035103),(510,13423247481),(511,9445876949320317779984),(514,11437373169105750794247),(515,15302156409),(516,126459139006566),(523,282128004514465004022591403315533585149146907189387286),(525,1013431975909335200),(526,1080974421756084252),(527,210023767433310),(532,139104396026057),(534,80273342496835),(537,887298196832829572),(538,896305396087570564),(539,1468220762757849094),(544,945862962411823154380201713688),(545,125908712800453),(547,9335097462318154711193),(551,9371927889075674161278),(552,125354929758238),(554,70126220906302428560302216),(559,1035941177416278159),(560,1148557008301465721),(561,1035945575865442438),(562,905332938656465030),(565,1139514621720789020),(574,15053020595190753755202),(576,923326993851793540),(578,89464347790445215033270289),(579,932334193106534532),(581,119687567144357779625852969),(582,986377388634980484),(583,626455997301522404234647830558),(584,119860593524899),(590,14497226957),(593,1080994217999245484),(594,4685909895569302077472),(595,1135026966690889852),(596,9335083938325132976273),(598,188022327484495),(602,108211847831768195266109472),(606,38387564236863727164506116),(608,42540184510209612712206304548660781252),(610,131956697145456),(611,77380144655278989490167977),(612,131957436235919),(622,348491518001453015613058151481879865598104),(626,23111343989204657725614952206841401729672812929049),(636,1144040209702174748),(642,125908578541716),(651,3579082729298489434143),(663,84122639736860),(666,1720444884026400827),(668,46527685886543914835876999038440308761),(671,8276094665860639745236720700375072),(676,623980117149097099099533393950),(677,307041169708493860410606764060),(681,125357211459648),(686,1144031963700273247),(687,1540300897656692758),(688,1540281106178498585),(689,1148557008301367453),(691,76473413554704755757129876),(705,1144037465621446814),(706,13208364209366676987945),(718,9445746397715132317841),(719,77379554490087314904653984),(720,84628386433217748785111057),(727,633901773564405263816883191967),(730,12618072903707244871767),(748,10367642179909596930073),(749,1085497268072390852),(761,89464975227449398050234376),(762,6004316231099598000573751083728900),(765,37729214876955908336548127140268671842114783649817),(766,57430876234641815261855886),(769,279807395833728110513388732462),(770,945879886450987568304639893526),(772,13429788191944442740780),(780,1080994217999302828),(781,623994324093810174514053849224),(784,13208377720715449393231),(787,111225861386506744799698991),(788,314470321470415540720478142508),(789,119688342114800850189107244),(790,13503521126143398363182),(792,869295344739147911),(795,98964503207990),(797,9445746397715736682697),(798,153825244086824920865227695141825403731972),(799,1144046262788341934),(800,12281954406),(801,127004868329512),(802,1144045712428351662),(804,14093884491596496093265),(806,127004063023132),(811,4685896380920115945497),(821,1013432525396369528),(823,15369576469),(826,8412620576118748487713),(845,348491518001453016519051382233783467515933),(850,21651046743203335942287104153362250587654959996953),(855,38387564200851427920691238),(869,10330361346455935025169),(871,846816274769106533709467336791),(872,38385424085766964454301704),(873,1769950938648330244),(874,1787965337157812228),(875,4503148070054836992469201363058833),(876,1751958533056086060),(877,1823994134176776196),(878,1842008532686258180),(879,3514711),(880,188574767759422),(881,31435871731111196889497625),(882,235851553103942),(883,1769972931565568044),(884,11843318661460032880688),(885,227052842434582),(888,98964502659124),(889,3350793),(891,9998612718994336612418),(892,3318031),(893,3481873),(894,106690655276233193636855816),(896,14430052500),(899,3449113),(901,3514649),(902,3547417),(903,3318043),(904,3350811),(905,3514653),(907,65289927277984856847450232),(908,2547999),(909,3547423),(910,1720444884228038718),(911,38387564205356124442271766),(913,3350821),(914,3186983),(915,1860034479222349855),(916,3252519),(918,3350823),(919,4685909891719199383574),(920,62871559003799854209179781),(921,3481897),(923,3547433),(924,14499618272979467206722),(926,1783483730447679532),(927,14942340130748496445506),(928,1819512527466643500),(929,1842030525603495980),(931,38386973832945537395114004),(932,11252991316006586122306),(934,18135842811238431282331656),(935,17113743462),(937,13577884568688433569833),(938,72845455238512379174199438),(939,1400689309610598431),(940,4685909891719199383577),(941,76473081297118850762317849),(942,3547447),(943,3252551),(944,13422805046),(946,4685909894469454659606),(948,17114398774),(954,3547457),(955,1139537711398584407),(956,8412562077158187901096),(957,122416357268346466149736473),(958,77380587377125211902304409),(960,756685010740740136),(961,1026900988382969956),(962,14610298737421724516418),(963,109960961769604),(964,864771401797632064),(965,1134987379439861884),(968,227055460081686),(969,3449175),(970,3383607),(971,188574767890526),(972,6641530511650326749316),(973,1143994578694602878),(974,846777347407683748),(975,2515281262251981717995589676318748),(976,7674552683927042113669),(977,1080944183911415920),(981,34156213156237184156049425),(982,3514721),(983,963850593599782998),(985,3383655),(986,1139516821281816738),(987,3481959),(989,197366028484630),(990,819735405523927094),(991,307042076661112988414421516332),(993,76169742915970285777748092),(994,348491518001453016519051382264570665689153),(995,1035908187637710950),(997,1724948482781536326),(999,140202765713462),(1000,3481969),(1001,684627416702812184),(1003,1008886589873487968),(1006,6937118935300231758651388607578199),(1010,810728206269186100),(1011,657604719426961424),(1013,3121473),(1014,9445872508950864920776),(1016,3137857),(1017,4422080338314117699579800034803847),(1025,62870599741582824055120008),(1026,11806208965891655467037),(1032,1085493419378811016),(1039,49187358565167906820731697376048496644),(1046,62870599741582824055185553),(1052,1013428127148531847),(1053,8412544059460069523593),(1060,98966315368500),(1066,348491185451032967698104604776149107007512),(1067,734172511369699361),(1073,119860593524856),(1080,13577348635934729969705),(1085,1153045214162182304),(1092,711649014467035166),(1099,140203839586358),(1104,8560226109437798195345),(1106,9408979014204631015586),(1108,1153054010859135136),(1110,1585381974309847072),(1112,188026622558295),(1113,7268841412844082880644),(1115,1396163717603188767),(1116,1616862092798517342),(1118,125907571515539),(1120,824258248953725061),(1121,238048428613654),(1122,6004187514351650867525729707696164),(1124,13208413752811003355174),(1126,9408924951217557463185),(1127,1013428127551529120),(1128,38387453493357689371549721),(1129,8892371076208741654664),(1131,1031423831812808851),(1133,15101141140),(1135,13208440776058034642985),(1141,69824827285535),(1146,1035953269896061033),(1148,123625283020393905364606980),(1155,991299),(1156,106115020169369),(1163,1720444882952626235),(1169,1491011),(1177,9334903781686459678748),(1183,1153060608935755980),(1190,14610330271413866733609),(1198,72846082639502610793832584),(1200,3894693116733389137702011645493312),(1202,13208440776058035019846),(1203,12281757763),(1204,8855464075059792781364),(1205,1085497267937943748),(1206,9372026978707803414633),(1208,8855464076159304409142),(1210,80273342496888),(1212,1080989268317249641),(1214,1080990369707925609),(1229,1157564208629153856),(1237,1157564200911634496),(1249,15369576601),(1255,16107044917),(1257,140200618278976),(1259,140198202359836),(1268,1139543211976958105),(1269,1540287703919812687),(1270,8855473083358559150134),(1271,98530332310453589293457414),(1272,2892057),(1273,6936804533563372576901),(1274,138553766936697),(1275,3383639),(1276,14430085321),(1277,154485544902678),(1278,2287643980713353723924),(1279,7969898764534845603987),(1280,3416445),(1281,16913301625),(1282,9445818456959444779215),(1283,837758051981418645),(1284,28412966809682178847457300),(1285,38386604645860834803892244),(1286,1139509669892325478),(1287,3383679),(1288,2854839791214862071382872922326213489034977305),(1289,1013428127551529110),(1290,118760745967749),(1291,869299742987010207),(1292,8744567407048492089396),(1293,76472970675218252400263336),(1294,833265441161150488),(1295,77378373727307818400473245),(1296,65289115531152180200521864),(1297,14563606552),(1298,86441664383096057816621070),(1299,119309092462644),(1300,140204712665276),(1301,14496997529),(1302,725145517147291678),(1303,42540468506036745180548264432834895937),(1304,140754468872421),(1305,125355600846888),(1306,9298240004618901356740),(1307,140204712665269),(1308,1139514621721690274),(1309,1139514613868953628),(1310,34155954870289456265691158),(1311,2398355975300804935697),(1312,38387564200849228897583136),(1313,111225640025578959729721392),(1314,1157494381789249600),(1315,9408668240539762811030),(1316,1139543212447015108),(1317,7084117246034754437184),(1318,119309897769024),(1319,833250047998476328),(1320,29319845686888028388589600),(1321,3122376585759262788945336081405470576755286036),(1322,140200617967670),(1323,105561572507702),(1324,12987070831177568067609),(1325,14497194185),(1326,1022607990111849779350733053977),(1327,8191327264457543114887),(1328,119309226680374),(1329,1720444882952658999),(1330,38386863053418398023548960),(1331,140204712927420),(1332,8486529217774857560160),(1333,13490135173),(1334,84122639171612),(1335,9408979020254294057176),(1336,118761014763668),(1337,58337349278957948676317332),(1338,9408979020801700700329),(1339,111230510303786040438685744),(1340,109961431654452),(1341,819739254820618292),(1342,1153060609002873020),(1343,1143998427991883828),(1344,1080948033208582196),(1346,103366442524819),(1347,896315842521899142),(1349,76473007523665454468161693),(1350,140754468479157),(1351,631425891714888518797667762206),(1352,855784545856987271),(1353,8523301086745796616327),(1354,140754468380829),(1355,833250047327371304),(1356,6825997952930667626524),(1357,3416373),(1358,8855464059666629992472),(1359,869296994543485073),(1360,139100570427549),(1361,7010591510958125162646),(1362,1031427680908943508),(1363,140197933531160),(1364,1044936279962443912),(1365,21542936680),(1366,76473450290566917828976800),(1367,846777347407683732),(1368,42374274379842584397282315899816312980),(1369,76773541869104381845233790),(1371,1445725306958438462),(1372,194070111248406),(1374,11437373174605322436639),(1375,72845197092194933510815880),(1376,4685765761687045324832),(1378,1441240395807162416),(1379,9445818456959042052255),(1380,5152286701149998147341654684778638),(1381,127558718398628),(1382,711652310518341665),(1383,1544804498760589406),(1384,4685981958111276752966),(1385,11806488217657465503775),(1386,11806488200064071442464),(1387,5132046386947922168615372374401169),(1388,5192861427202789045560569815621732),(1390,8702163913194689032935436039241760),(1392,122060488827037),(1393,1139538264443166921),(1394,11806488200064608370720),(1395,5152281742740121750094793346826382),(1397,846777897163399315),(1398,4685981958661636341798),(1399,29319919527907518889558048),(1400,1544788004811014176),(1402,1950076232515354632),(1403,828761848916754589),(1404,12987016787982039646225),(1405,1585381974309830688),(1406,10330613552982870114321),(1408,7121289990347640266801),(1409,6936818032816711508108),(1410,58337681405931763667304593),(1411,1031425481885720733),(1413,34156139369260889183625233),(1414,140202430685341),(1415,1265564827779727392),(1416,1139538264442904745),(1417,3210026233039891406868),(1418,864776896871931929),(1419,477901681466904744458668204177),(1420,1337586683192983560),(1421,7895855029175781105673),(1422,10330424401798990340103),(1423,58337681405931764137058449),(1424,76473450290564718738555040),(1425,19647258394216945212899348),(1426,77380661380295180246335647),(1427,4685909894469454970912),(1428,819741999438700567),(1429,139653278580857),(1430,106389641590200916993515552),(1431,14905446628856040898589),(1432,19647258394216945212899336),(1433,10330415389651463372805),(1434,846764701547470995),(1435,62870636653085369849487502),(1436,72845455256526777146785932),(1438,716158662482231443),(1440,39881383643390443131807643919503704200),(1441,11806208974137992675345),(1442,8080520668986331078804),(1443,11806479192864883712025),(1444,65894390187793823386845316),(1445,4219216619733235869011128433573952),(1446,62870636662092569238446216),(1447,1720444884228038750),(1448,8486511172590022500448),(1449,123709488136340),(1450,633902378470253128619976867892),(1451,477902286077402023408285507729),(1452,7969822201690503454853),(1454,9445746394416463552672),(1455,77380144799408473029337248),(1456,103366442524825),(1457,124826276852661674932969527),(1458,15302459513),(1459,3088727),(1460,544992735825420310),(1461,905298849701363728),(1462,855787295844065437),(1463,626450254497965287935378170004),(1464,1035937873579024425),(1465,8301863583471933505684),(1466,118760410620057),(1467,77380587521266241387331744),(1468,1067447680156934276),(1469,8302021240249378193558),(1470,1080989266169765993),(1471,69218124327748402090803216),(1472,6715317457702084681753),(1474,1031425481885515909),(1475,38387453479834795660148768),(1476,14905757399770586390557),(1477,111225861386506744800010288),(1478,1000352269719158940293994381341),(1479,67102172214685994126139542),(1480,1139540459775082653),(1481,15503786038),(1482,572004985794191385),(1484,8486529173794392449040),(1485,72846304040972138493051015),(1486,8855464055267173736489),(1487,1697892797807722528),(1488,15100977305),(1489,1013429776952729733),(1490,1080973873006977129),(1491,1139516820744904852),(1492,7416248718502241697832),(1493,118210654806169),(1495,125356406153316),(1496,15302295673),(1497,9334921796642577686697),(1499,125908511432852),(1500,12986944721041012031517),(1501,103366442524805),(1502,71939646596761015184359593),(1503,1860056469454905366),(1504,11806488200064943775769),(1505,14942159953224739758086),(1507,1720444883154198590),(1508,123314603042287727034376258),(1509,11437445244293988294681),(1510,981897982156111924),(1511,111225344864159682825683021),(1512,8456699990),(1513,9445881514501053358239),(1514,1396149973036556313),(1515,10330361346456203501573),(1517,7010591510957521100935),(1518,1153045213155164305),(1519,1540278906014343187),(1520,11806425149670160670752),(1521,1657386792460812336),(1522,10330568524683177787400),(1523,120410952949917),(1524,968373436358566035),(1525,869296994543140880),(1526,15238595941778422620192),(1527,1697926885017247776),(1528,14496997533),(1529,1396149973036507155),(1530,106115154485405),(1531,1144046262788169905),(1532,125351909728297),(1533,12987079838376621506589),(1534,869299739899117598),(1535,869298094457921700),(1537,9297974246605583335548),(1538,106389641581193717604556832),(1539,227057674731582),(1540,14497120277),(1541,15101255813),(1542,14430052373),(1543,9445872508951535820981),(1544,1540284404713381913),(1545,15301845112),(1546,15301812291),(1547,125358687854678),(1548,16912416869),(1549,14429388902),(1550,1004420928095117432),(1553,1720444882952527919),(1554,1261089811427696648),(1555,1000352269977598010409483690016),(1557,53199119357155448965939336),(1558,6383334645262242160775),(1559,1148543262258536569),(1560,77380661164111953040498845),(1561,139648245415988),(1562,1153054010859307209),(1563,277330608654923736974124138512),(1565,869298094457921684),(1566,4464580457792821968916),(1568,1612345848115896367),(1569,869298644079050780),(1570,1139516820879220884),(1571,1697874653382623240),(1572,1153060608667033781),(1573,1139516820879220900),(1574,9482446177196128600118),(1575,168797668150216573936684183442075429158916),(1577,14905446628856175190060),(1578,210015244607582),(1579,1720444882952659003),(1580,1139514617694257180),(1581,1157565308946219072),(1582,1157494381789184064),(1583,19932323944),(1584,4464580462741496823816),(1586,108312969494662),(1587,118210990350469),(1588,138550747054204),(1589,8412530531066719535204),(1590,257506036793989633953746812936),(1591,14905446628855839596585),(1592,139104395731125),(1593,1148557009375109293),(1594,13154820253),(1595,4464580475937112850464),(1596,972895730300346391),(1598,119688342092277903713206338),(1599,1153060609002479789),(1600,140204713058492),(1601,8194393093405153348616586969481245),(1602,981902380337037398),(1603,77380661434357068076097600),(1605,515043811359123902082040602744),(1606,138546921832502),(1607,4464621008333759127584),(1608,519972560299795235629690440237428496515116),(1609,12281905238),(1610,1085493417432490153),(1612,1589840494832894014),(1613,29319919527907518755242016),(1614,257506036793998641153001570312),(1615,77078355922229801415622816),(1616,12987070831177568362525),(1617,9445881516150320652447),(1618,1540282755445891091),(1620,1265564827913945120),(1621,29319919473846178935898120),(1622,99515802632220),(1623,72845455265533976401526924),(1624,1080983771162443888),(1625,2398355985748178763798),(1626,72846340893919642727358599),(1627,38386604798997517329235993),(1628,7564011834922329342097),(1629,140754468872397),(1630,72845455265533977341075596),(1631,72846230069326266552860836),(1632,3914970574576477838236887830208667),(1633,7895918079571503816727),(1634,1396163716931960851),(1635,8412548563055132721192),(1636,1396151622303997977),(1637,1067478469435760772),(1639,1396172513696210991),(1640,1396172513024851975),(1641,1612345848116158543),(1642,65288783476248604302254213),(1643,7084310912915574169664),(1644,7674638256168252850309),(1645,11806208974138261053457),(1646,3088737),(1647,828762947890700311),(1648,1035945575395221638),(1649,1035950524204638342),(1650,65289410679069454651039877),(1651,139104396083425),(1652,3579091739247999451158),(1654,7342659926432953843847),(1655,7010591510958125006983),(1656,77078356138423475055640735),(1658,7969822189595405721735),(1659,14093884491596093440062),(1660,7969822190145161560199),(1661,16913301628),(1662,8412544059460069523588),(1664,2064612),(1665,140204712665245),(1666,1540353673946128409),(1667,5172640919437026175437630963179668),(1668,53198824209243672341971077),(1669,15369699529),(1670,15369773257),(1671,15101255828),(1672,227054990180374),(1673,1035925232349929606),(1674,77380144848956865694474416),(1675,9297861653862831333392),(1676,72846340749790159054110855),(1677,1148522919883980959),(1678,1769605),(1679,10330415389651731947542),(1680,10330613566177009647636),(1681,38387195238940657437827097),(1682,77380587593308439107633182),(1683,14429888665),(1685,11806353092076257116189),(1686,544992736026746947),(1687,1031424932129874068),(1688,68009715161149554038136982),(1689,68915523942520203527618660),(1690,9335137994714465509540),(1692,1153060608667033757),(1693,140754468479133),(1694,15369142405),(1696,1697904892972556313),(1697,1540282755446136863),(1698,101167217795220),(1699,1139543212447015076),(1700,168797668150216573936684183444274720972806),(1701,55616823417926319323906193),(1702,1396185707164459033),(1703,5192928279893476526369305500295288),(1704,13490135188),(1705,1153045214161264721),(1706,129757943210185),(1708,14093884491596093464663),(1709,4058752127205888016406),(1710,125907571646628),(1711,125907571744937),(1712,14430052548),(1713,15369691337),(1714,12987016787982039588881),(1716,7121267464103368245278),(1717,27649843304),(1718,7416419872882147139732),(1719,179609784548849560122135236162977962310730160736018574),(1721,1153060608129572928),(1722,11806208975238779346969),(1723,125359358943328),(1724,76470978287233507569860753),(1725,11806208974138932191257),(1726,77380144848956864553558185),(1727,139103321989301),(1728,125906229469337),(1729,139104396026081),(1730,125907571744921),(1731,123709756727450),(1733,84628386433217747979804692),(1734,1153061706366836926),(1735,9445746394416463519904),(1736,8892235968219517862033),(1737,111225344864159681416273961),(1738,1720444884026400823),(1739,1040457421158785193),(1740,53199193144132843315757192),(1741,1044961022195302549),(1742,596747854320938922644857962632),(1743,77075699505508196780597405),(1745,70125667467947571225632921),(1746,1540300897387798553),(1747,65289410679057909309161607),(1748,65289410679070554162667655),(1749,1540300897387995167),(1750,1139543212245655740),(1751,10330568523584068886553),(1752,140204713058533),(1753,140204713017569),(1754,871582328814543361366133309464),(1755,15302656096),(1756,65289410679062857581273238),(1757,1144046262788145329),(1758,1031427681110368425),(1760,61149680729430334906673475171551551529),(1761,626450254129021398712042291345),(1763,5756068777312087449624),(1764,1396163717401862169),(1765,1860034479021023257),(1766,999917878961578119),(1767,123615875086324775648419849),(1768,1031427681043259561),(1769,1540300898059345942),(1770,138553498476640),(1771,1400689310684733502),(1773,15033409632),(1774,138552827387990),(1775,6789217065776767615112),(1776,1080973868241920017),(1777,101167217844357),(1778,1860034478551121945),(1779,9445417581059888676888),(1780,100617462030469),(1781,15101255876),(1782,1720444884026613847),(1783,8486529178192438960152),(1784,76471679394125893476884642),(1785,5608377720134768689176),(1786,68010268423848631332905102),(1788,59848285192545700758487175),(1789,544992733207773206),(1791,1139538264442970285),(1793,10330469432297236119560),(1794,1585320401457225760),(1795,8486529194685113376822),(1796,152464114477142015958780054190553332850734),(1797,19948751844240868136501252),(1798,1319590975911280644),(1799,1008926177124515936),(1800,77380587593335931865243849),(1801,262474421489161483201370275844),(1802,1000352269719158943043713048608),(1803,15302066200),(1804,4464607518978239553577),(1805,5829855727764107403288),(1806,9445746393866908999833),(1807,77078356138400933590827036),(1808,119687567288493311217205314),(1809,5131957245894737787974504175272081),(1810,1031424932129742981),(1811,71637415024765417651994760),(1813,633901771793504323591621427362),(1814,76471310414200724954185792),(1815,963883583378350217),(1816,1013429776952729720),(1817,32040297760945562395926534),(1818,824258248550875200),(1819,7969822190145161552008),(1820,77077249176143168443449368),(1822,34896919883389291963243666509662550370031545843744),(1823,7010591510957722427527),(1824,100615985537171),(1825,69218419633349396719222920),(1826,55616823422433217687486599),(1827,831924723608170158328480210953),(1828,453140764507470868012605882392),(1829,626455392838612595821153370271),(1830,1540282755446136851),(1831,6789226074075533926550),(1833,38386973832963681350451225),(1835,188029843783767),(1837,7379458821943284801668),(1839,68010047175525681025196180),(1840,824246153117728888),(1841,716156463525953656),(1842,72845197051657589062140040),(1843,8560104494653659881605),(1844,13909417045358889328681),(1845,10330568524683647590420),(1846,111225344864159680141066285),(1847,1540287703248461831),(1848,59485224703725318499778094362798866448),(1849,38387859353261304466300969),(1850,11806353092076257017881),(1851,77078356133923176915927199),(1852,1148540514217484408),(1853,8301863583471933489288),(1855,62870636594528677679530000),(1856,3300654586388159899674493626128887334977028100),(1857,752181411314696312),(1858,279808000370424893023302664236),(1859,15089828501747556081668),(1860,1139536611148849264),(1862,767607452374289978878517755911),(1863,76473118411300978417803400),(1864,626466878298031264889001279512),(1865,716156463525953590),(1866,68914417101837637952241694),(1867,1035937327917416615),(1868,13208377720715449131055),(1870,11806425149670294937632),(1871,594282856124284704547885072516),(1872,1139543212245295273),(1873,1148541615004549240),(1874,2854842515467903121233029404041251808250855560),(1875,8523301094991194112132),(1876,2150158273491163044391430960373764),(1878,5866771765802279403640),(1879,1035927981732978822),(1880,9297983259302731743356),(1881,12987016787981905371153),(1882,10330568530181138620436),(1883,8560226109437797523465),(1884,900820541056934020),(1885,1044936280432255139),(1886,111225344864159682556985361),(1888,111225344855152483302383633),(1889,12281954424),(1890,824224709016805463),(1891,626470506403660189539518193826),(1894,1153060604506030237),(1896,10330613552982870097937),(1897,62870046294216368882516103),(1898,72845197011121893276901521),(1899,1044961021121699973),(1901,1139503075641204841),(1902,1044936279962443929),(1905,119860593524936),(1906,127004867739688),(1909,8855464061865653248028),(1910,72846562344937562890952873),(1912,9445818463007429484711),(1914,62569327476838052316414088),(1916,9445746394416597770399),(1918,33615920458638984961565922998374854480223581601833),(1919,10330568516987066195975),(1920,125909182521492),(1921,1153060608935755985),(1923,55616380669045303128760456),(1924,1000352270494138392211066626080),(1926,111225861422538290866479152),(1927,70125372315538792245166215),(1928,10330469431197724491796),(1929,154485075001366),(1931,5679649156072255238051612384763926),(1933,9445746397715199418525),(1934,76472970819332339555082388),(1935,97019507005258390101475335),(1936,42041724001872240101597365494011297928),(1937,15089945617330784911409),(1938,9334881263145949872276),(1939,1026930677478531177),(1940,1080956277666685031),(1941,8855446054064213532768),(1942,9371981942711529709673),(1943,8486529193585601749044),(1944,76773541770015293968515198),(1945,42041723999401497994653455265624694932),(1946,1153060604975890594),(1947,1035953269560516713),(1948,1035953272043544681),(1949,15503483006),(1950,40047699464041621140919992578110488745),(1951,1080989265834221673),(1952,8855473082259047522356),(1953,1080956828496298008),(1954,1080990367828877417),(1955,15301804085),(1957,648584319790686217),(1959,3468379716618840866835),(1960,11807069267771303264288),(1961,3300654586388139597456640420081773209022947364),(1963,69822882498108619129757831),(1964,8523301086194899755143),(1965,1589788262325731348),(1966,29319919473846178935914516),(1967,77380144830941916288123055),(1968,36573843402994766265679897),(1969,17181941869),(1970,188022797295683),(1971,100067638714422),(1972,105565196853312),(1976,1026900988382969909),(1977,139104395690157),(1978,139650057355385),(1980,131953475919984),(1981,1860038328989442073),(1982,98966248038424),(1983,1157564208629399648),(1985,846764701413154949),(1986,67103020796430335752716433),(1987,68009715161141307633746065),(1988,127008962584740),(1990,123157382897760),(1992,15503179896),(1993,1000352270494138392211066683424),(1994,14905446626656480772125),(1995,1860056471602651158),(1996,127005807853622),(1998,59848063818106017361830023),(1999,1153060605781196962),(2001,8302039246400342188152),(2002,1080994217999040589),(2003,15237582615368918556697),(2006,1139543211976851577),(2007,1855597951952076832),(2008,12618144956902162227225),(2009,1697926882869567510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742549 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3442483671ad9 0x32ec16881e514da 0x30cc15b81c9005a 0x9f417c867b04ee) (w 0x5c434887d9005a 0x20b46e142778c8e 0x2934155427d81fa 0x16442668b631282)) (q (w 0x1f843d689f7005a 0x1f6413b864702e2 0x3c46a8428d8d22 0x11e4053843f0866) (w 0x78c40684f50eaa 0x2442f682cf10be 0x22bc4428941149a 0x1ec14681c916c6))) (q (q (w 0x1a443ec802d04ee 0x154a13bc64702e2 0x17b4493428d82e2 0x1acc31c86870ce6) (w 0x2acc0a042ab8612 0x3c94155893b1322 0x133437881031a8a 0x2a5c3f087ad0b22)) (q (w 0x35b43b0414184e2 0x5040e481e514da 0x9c452b867b152e 0x9dc0b88691005a) (w 0xaae0818f208283 0x248448280910bda 0x9c454b88af1282 0x2f1c6118e08856f)))) (q (q (q (w 0x31541eb83d315a6 0x244c224804885a3 0x2442f6868b08ee 0x9c44858a271206) (w 0x320a024c7b313ee 0x351479282c51c12 0x1cfc39480490206 0x5241ce8bfb0f0a)) (q (w 0x38145f78c550c8e 0x1f843d68591099a 0xadc62b8271152e 0xb40b882770cf6) (w 0x50434887d9141e 0x21740878aa28093 0x2a8479285110782 0x152c4248bc71a8a))) (q (q (w 0x19ec54b804914da 0x1a4c5f7858f1c0a 0x5241ce802d04e2 0x9dc3f087ad13ee) (w 0x1f64507814118aa 0x4043c440498d22 0x2446b68da91c6e 0x293c4a08a4d1242)) (q (w 0xb3c429414184e2 0xb3c49342b79116 0x3f46a542f990ba 0x36e21afc81310ca) (w 0xd84097835f0a5a 0x7940f682b705f2 0x7240a082f983b6 0x5c401682770092))))) (q (q (q (q (w 0x204c13e88648093 0x2e2461342779176 0xd9c39f827d9e4a 0x21f444084cf0206) (w 0x5241ce8899112a 0x262c5408d5086bf 0x22c40182ae86d7 0x354445d88131216)) (q (w 0x2cbc1e48e9c875f 0xf7e39f83d7984e 0x13541d78103122a 0x5241ce836b099e) (w 0x351413e43ef899a 0x207408183670e7e 0xdac26784d51012 0x8a41af83ef03ee))) (q (q (w 0x16440a4839d005a 0x7bc1d7427d9c0a 0x29b415b806f09aa 0xa34393867b04fa) (w 0x1f643f18775005a 0x1eb42c884cd0092 0x592037c6910fc2 0x22c40b5435f9162)) (q (w 0x2d941d7c52d0122 0x9c454b87d913ee 0x1a44016806f0cf6 0x10346208b2e87df) (w 0x90c1e08913016e 0x24543f2873f1522 0x4040788a7b14f2 0xdac26783ef0206)))) (q (q (q (w 0x9c4114867b152e 0x1f8c3ba8149073a 0x154c70287d90f66 0x1f843d6859100de) (w 0xb434881710092 0x1424459816a86d7 0xd842968a6b01fa 0x24d47a1898b10e6)) (q (w 0x3c1a1f7c14911aa 0x204c43283610116 0x80c40543fb924e 0x59c0b583611532) (w 0x43c1fd852d0122 0x14bc0b3c2710a22 0x1f644fb83ef09aa 0x1a443f087ad0b22))) (q (q (w 0xd840978d4a87df 0xebc49388131116 0x1bc1b583ee875f 0x2502024c049005a) (w 0x40c7b4406f8fba 0x2934442880d00de 0x27dc0f281cf03c6 0x1b3a037c6910fb2)) (q (w 0xb45b2852d0122 0x1f644fb806f0a5e 0x1240e481710d22 0x5c63608d7c8093) (w 0x3a84360867b0165 0xb402486471d12 0xa2412f87b48167 0x11c525436b8432)))))) (q (q (q (q (q (w 0x191c34981db00f6 0x98c06d8146808f 0x293421e8da281b7 0x17a430581711282) (w 0xfbe2f58478828f 0x3d0c4c5843d0a5a 0x24241fe44118292 0x13343ec89f70742)) (q (w 0x1a443f087ad0b22 0xfba1d0c02d0092 0xfbe21e852d0122 0x51c20884d50741) (w 0x1eb42c884cd07de 0xb402486910fc2 0x36c409289908743 0x19ec13e44118c8e))) (q (q (w 0xfbc1d087270822 0x1dd40168591099a 0x283c4fb87e30eba 0x1a443f087ad0fb2) (w 0x33d43f2427d8092 0x220440488bd14d6 0xe8633d890b144e 0x10be21083c1180d)) (q (w 0x1bc48483690741 0xb413e81cf03c6 0x10440a3406f8092 0x222a13ec02d07de) (w 0x204c10182771a86 0xfbc432827d1bc2 0x80e0168591099a 0xa740928db109f1)))) (q (q (q (w 0x168c32380470166 0x1eb4024806f0406 0x1f644fb8a0f0fc2 0x11e34887e30eba) (w 0x24453581631441 0xda4432852d117a 0x330404e87868167 0x6bc0d58b351176)) (q (w 0x3f41d982c91c8a 0x2761b482b70166 0x121c096825d1f39 0x12e425b809701da) (w 0x2b41838b410186 0x9dc409808b1af2 0x25407e82c91176 0xadc04e829d03da))) (q (q (w 0x80c0e480471a86 0x1d74016858900de 0x1f6450789f70fc6 0x12434887e10f5a) (w 0xa0411883e0808f 0x3c43c382611522 0x82c18e835f0202 0x25046f088130116)) (q (w 0x13341f788bb028e 0x34c548406f86c2 0x3c453c8787071e 0x34bc1fe40b38202) (w 0x1bc3f187750166 0x11c26683ef124e 0x1243f087ad0b22 0xb434887d913ee))))) (q (q (q (q (w 0x13e45f782d08167 0x5241ce86471b62 0x1f6450787e30eea 0x1f843d68e050b22) (w 0x3f46f0816681a7 0x3b626683ef10ca 0x222c0978e4f1515 0x2cc43280ed01a6)) (q (w 0x22ec493836100de 0xb42c884cd07de 0x1f843d687d913ee 0x1be02380490d22) (w 0x3c46b482590fcd 0xfa409786310202 0x5242858b7f075e 0x5043438271149e))) (q (q (w 0x6140e781e304ea 0x7241388a4f0b12 0x204c04b8eb88167 0xb241fd81af124e) (w 0x76404a80fd0766 0x7240a080b3013a 0x11c03781c905f2 0x1a443ec89f70092)) (q (w 0x1b043be4047805a 0x242444088a71232 0x1be48489468093 0x28c204ecbb10cf2) (w 0xc741b540b38d82 0x2502069c5df0116 0x249a076c90b1212 0x73c44441259a5e)))) (q (q (q (w 0x3a4c13a8da9003e 0x5b471b810101fa 0x72429680911ada 0x176090805c8283) (w 0x4864848a8f123d 0x220443e8103055d 0x58e5978c26828f 0x1adc5e941678e7e)) (q (w 0x76666e869082db 0x2a82101c6871105 0x137c22a423186ce 0x2414748809c84b3) (w 0x9c433d80ed0242 0x15642ab8149005a 0xe14613409d808e 0x40c75241218e7e))) (q (q (w 0x21f444080910bda 0x341a13ac6b31116 0x22ec4858a7906ce 0x11dc22485b884ef) (w 0xf04358861d0cba 0x320434c83830816 0x2442f6852d0d66 0x1a0c13a8b5504ee)) (q (w 0x66c0b342758d66 0x2a84162885302cf 0x22040a3889906ce 0x51e0a4839d112a) (w 0x3c9443282c502cd 0x242c53c83671542 0xe744c388bb1316 0x378c3d141678292))))))) (q (q (q (q (q (q (w 0xd9c0b58127025a 0x35b213bc9191502 0x2074081836703ee 0x66c1ef427d922a) (w 0xd9c167885a853b 0x29b40f782af9ada 0x9dc147827d053a 0x51c0b3852d0122)) (q (w 0x5241ce802d04ea 0x15642a785550a9a 0x1ecc3f18775008e 0x1f443f087ad0fb2) (w 0x19ec04e86910fbe 0x242c1188864828f 0x79453682af02cf 0x27433d81470392))) (q (q (w 0x19c6b6409d805a 0xda40fc8a211c6e 0x3992033c0910a5a 0xa743cd89e10466) (w 0x1dd43d68127025a 0x1f8c3f08f2502d6 0x247c53f869106ce 0xb3c43c81e50cf6)) (q (w 0x14b4048806712aa 0x15744ec899111c2 0xe74016850b013a 0x153c2aa85570292) (w 0xfe4548409d808e 0x4040788a7b0fca 0x2dd448141478206 0x5ac749812f087e)))) (q (q (q (w 0x1da42968091028e 0x9c433d8a970406 0x2740238559005a 0x2dc1e08a90828f) (w 0x3c453f838f0f36 0x5040b588790202 0xd8409782cf12aa 0x24ec296809100ce)) (q (w 0x2740a3855d1322 0xb428580470aae 0x77c6818852808f 0x347a04ec82b110a) (w 0x12642a54141823a 0x38c36e41478ca6 0x2e9c48a41ef81d2 0x150462742319296))) (q (q (w 0x163c70285150956 0x134c5dc42758b22 0x1bbc03882751c42 0x9407086d50da6) (w 0x194c2db89d284eb 0x32045148499129e 0x9de3498593189e 0x9f65d38d0310b5)) (q (w 0x316c2b38eb3067d 0x241454a8c81154a 0x162c13e888510be 0x15542a7855904ee) (w 0x2c7268cc50a26 0x101411882751476 0x53c0a980df004a 0xcf449182710d26))))) (q (q (q (q (w 0xc743ff4231823a 0xfc435b8d03084e 0x9f655282c084ef 0x9dc42f89050212) (w 0x7540f48a3b013a 0x1f4411881c903be 0x1d7438689f70f5a 0x1f8c3ec87e10fbe)) (q (w 0x1a4c33d8df30d22 0x2763518047005a 0x32ec67883f51c71 0xa72118c82f0d66) (w 0x9de19e89230452 0x4241dc81f104f9 0x1ff413b882904fb 0x212c26a84cf04ef))) (q (q (w 0x1dd401685910462 0x211c3f087ad0fc6 0x1a443ec87271056 0x19ec0238833013a) (w 0xabe4178cf08463 0xabc425828f04ed 0x20cc118854d0aaa 0x1dd401688471056)) (q (w 0x1eb43ec87270fc6 0x1a443ef87d10fc2 0x8c633d8047013a 0x382c0c980bb18ed) (w 0x39342c8858f0016 0x1f644fb833d1246 0x9434887e10f5a 0x36c433c89b684ef)))) (q (q (q (w 0x9c43498275139a 0x1eb43ec89f7005a 0x1f8c38681530fc2 0x1acc54a42af8d22) (w 0xade440889910a6 0xb064538ecd10b5 0x328c1608a951c3d 0x2a9426242c18d66)) (q (w 0xb0448c88730772 0x1c9c49182af056e 0x101413b854d01be 0x34840a987d90eba) (w 0x47434887e30e1a 0x27419e867b0462 0x382a157c02d04e2 0x29da160c02501c2))) (q (q (w 0x1bcc3738bc905ee 0x214c1dc80710dde 0xb3e1388881112a 0x7c420b8e231799) (w 0x216c485880915c2 0x16dc4eb42d1914e 0x1eb40a3859285f3 0x18f43ef87d10fc2)) (q (w 0x290a0a3c86f05f2 0x1b9c5e485b705ee 0x7c4392881d000e 0x159c37786ed0de6) (w 0x51c1dc8aa500e2 0xb341e182cf05a2 0x2c6628bf30a26 0xabc323828f0582)))))) (q (q (q (q (q (w 0x9dc2a685550a9e 0x54c06f8405004a 0x1a4c118811d1a42 0x1d74491802d04e2) (w 0x1c9c4fb87e30e1a 0x1a443ef87d10fb2 0x1e33d833d013a 0xc9408483b91549)) (q (w 0x7ac0f288331052 0x27433d80070392 0x16ba003c047005a 0xc7421740718d82) (w 0x1c46da81fd013b 0x19ec41983ad143a 0x1f643f0882b0f5a 0xb4138869100f6))) (q (q (w 0x21442ab882f106e 0x3dd20a3c047000e 0x255413a887914e6 0x155c2ae89d911c2) (w 0x54c06f84050a22 0x1c344fb87ad029e 0x1f8c3ec87e10eba 0x1a4c0a3811d0d22)) (q (w 0x248c01682710a16 0x2b5a0a3c007067a 0x34ec6e38ed50f6a 0x20bc0e486c10bda) (w 0x2a8404e8dc68463 0x19ec41983ad143a 0xb413886910fb2 0x155c41b81470392)))) (q (q (q (w 0x276023800710a2 0x9de3488f7b0fb1 0x12846b742af813a 0x32c06186c1089e) (w 0x30b405382450d3a 0x1e6c1a383c100ea 0x2b8418e8f831b92 0x21e441383b3166a)) (q (w 0x155c2ae88e112aa 0x1f8c3ae82af0a9a 0x4740ef81e90d22 0x142c0a381c9013a) (w 0x276003802d0b12 0x1f6450780070881 0x51e023809d0d22 0x247c1dc8aa51655))) (q (q (w 0x101413a88790cf6 0x3ec40a980df13b2 0x51c0f5811d1a42 0x1d7438689f70f5a) (w 0x1a443f187d90fc2 0xcf44918007013a 0x1e01682710d26 0x374404ec6791085)) (q (w 0xb441b8833075a 0x19ec0238007106a 0x17ac21e8472828f 0xabe2f58e8e84eb) (w 0xb060038047154d 0x20f2167c0f70fa5 0x210c11a8d35087a 0xb433d88330cf2))))) (q (q (q (q (w 0x2112168c0471096 0xabc04e42f98d16 0x20f43d587fd011e 0xb4417c83590c3e) (w 0x19ec41982c110a2 0x1c0238835005a 0x11c7be4147828e 0x392471f82ce8583)) (q (w 0xfe416083591bd2 0x155c2ac88511056 0x20d40168693028e 0x2a820a3c007008e) (w 0x1a8c31b42c186b2 0x2cc5d842cf800e 0x2b44224827485a3 0x13344048bb1011e))) (q (q (w 0x91c3d2859115f2 0x241416889191216 0xb4167867b123e 0xb460238777044a) (w 0xbe603e80890f45 0x2322192ce5704e9 0x193c177872d04aa 0x1f643d984e50096)) (q (w 0x1eb42c884cf0b1e 0x92219fc6910fc2 0x8a42fd873f1846 0x3d9450787e30eea) (w 0x1eb470287d913ee 0x92617a86910fc2 0x244450c8eed1515 0x19e448c88a70d26)))) (q (q (q (w 0x216c3cf8ded0c3a 0x133448c85ed0492 0xbd4481858f0b22 0x2e544408693141e) (w 0x1f843d68e051216 0x1a443ec89f71eca 0x107c33d891f052e 0x283c003802d059e)) (q (w 0x51c16886910fb2 0xb3e0238777044a 0xb3c2ab80070c6d 0x248453a8934859f) (w 0x19e434d42d18d0e 0x387c15b435f8d66 0x32ec6d88a9506be 0xb3c16883270d66))) (q (q (w 0x51c08b802d000e 0x1f644fb8511112e 0x154a15bc0070d22 0x390c49642d19ba2) (w 0x28dc167435f8cf2 0x95422485be86d7 0x24b432782ef04ea 0x12c19f84e50e5a)) (q (w 0x163c3ec87b304e2 0x23c2c884cf099a 0x1f7c3e8828f1016 0x249c34887e10f5a) (w 0x95413e885c84ab 0x1f441478b291016 0x144408d82b70fbe 0x295434887d913ee)))))))) (q (q (q (q (q (q (q (w 0xb4167800706d6 0x24c212ac687028e 0x95600382550d0e 0x1a4c4908c4d1519) (w 0x131a13ec2cf000e 0xa3e1d68df10d82 0x19e44a38235197d 0xe9451c831504b6)) (q (w 0x1a4c71a828f06b2 0x1a4c71a828f05a2 0x131215bc02d059e 0xadc4a783ad1ba2) (w 0x9f6167827d005a 0x2be4405808f06bd 0xade49389211156 0x24ec15b82470f49))) (q (q (w 0x9f41678007005a 0x2b3c4e042b784aa 0x3a7a168c6790a22 0x43c1aa869f04c2) (w 0x37c46e880f705a2 0x9541d68c451766 0xb3c6f483590c8e 0xabc2a942d1805a)) (q (w 0xb444a0880d011e 0xd6413e859109aa 0x1a4c15b8e35005a 0x37444e042d1859e) (w 0x91c4aa83ad0cf2 0x9f415b82d10f4a 0x9f612a82cf005a 0x4241dc8aa50455)))) (q (q (q (w 0x1c49d824910ba 0x1a443ec8a0f083e 0xb4167825504fa 0x8841aa42b7828e) (w 0xe0c7b083c11546 0x37443c1422186b2 0x199c33c828904c2 0x1a7c03286cd0cc6)) (q (w 0x37c07b81550d3a 0xd646f48221155e 0x1f8c38684010b12 0x2d3c15b42d18d22) (w 0x2da408782d11276 0x9f434887d9141e 0x51c003802d04aa 0x3dc4b04255859e))) (q (q (w 0xd646f48e2d07f2 0x80e1018a371242 0x38b431880f70f35 0x157449d89551bd2) (w 0x357449342038406 0xb3c33c892d046a 0x9f6343802d000e 0x38fa15bc1371e61)) (q (w 0xadc16842ef87e6 0x9f42ae893b1bd2 0x9542ab85590406 0x51c003802d0a16) (w 0x24ba101cd2d059e 0x95610180070d06 0xb3c016821b0455 0x80c003892f1156))))) (q (q (q (q (w 0x18b43bd87c884fb 0x1e7c5e38ded05a6 0x80c49886930492 0x1f6450789f705ea) (w 0x1eb4702858f0b22 0x9f449086910fc2 0x51c00382551276 0x21743138b2e856f)) (q (w 0x1b343bd8a950c92 0x381415b86471c7a 0x283c3d687d10b22 0x1f843ef877513ee) (w 0xbd434887e30fb2 0x95449d827d1242 0x80c16781470b12 0x24ba12ac0071262))) (q (q (w 0x9542ab82031f32 0x37442044255800e 0xb3c1018949075a 0x272a13ec68b005a) (w 0x107c345886d0492 0x1a443ec8a0f0d0e 0x43c110869c8493 0x191c34386cd16d2)) (q (w 0x162413e84010492 0x9541608203028e 0x1902110c02d059e 0x80c12a82210aae) (w 0x8844b389228443 0x91c49742038406 0x313434887770fb2 0x285c210869d06c6)))) (q (q (q (w 0x24ec3de8557185a 0x340c7c18b35063a 0x217449988831016 0xb434988ab1242) (w 0x7ac0e48007008e 0x80c0f481d503be 0x9263438221828e 0x72442b8b2110e5)) (q (w 0x226458b882084ab 0x9541d98aad06ba 0x250212ac1c906ba 0x2e4213ec1c91daa) (w 0x3d466b8b4b0cca 0xc8413e8dc31d9a 0x217c442880d129e 0x11c0168255115e))) (q (q (w 0x7540ef81eb0392 0x8840a3820303d2 0x209c5fe8b0484ab 0x220458b880884fb) (w 0xade1ae8c590cf6 0x95415b82a112a9 0x7ac0e4802d0492 0x80c0f481d503be)) (q (w 0x9f2124c221028e 0x21e44aa83b306ba 0x9560e485570d0e 0x224c1d9835d162d) (w 0x9240c189491036 0x11c016877704aa 0x77c0f581c9000e 0x51c10181e903aa)))))) (q (q (q (q (q (w 0x18c465640078442 0xb045578b1510a6 0x754110800708d6 0x51c10181eb03be) (w 0xdfc7bc4007805a 0x11e00385cb18b6 0x2afc23a82df1d2d 0x29840b0843d0122)) (q (w 0x16cc2e18e07124e 0x51e1b4831f0d82 0x1ed40488ef1157d 0x2244692888b0c16) (w 0xda43be814700f6 0x1c2e385c3005a 0x1a4c3608de70d82 0x170c18285c70b96))) (q (q (w 0x11c7ba802d000e 0x60e2e58f7882c3 0x29344a38d0b1281 0x171c0c18161106e) (w 0x11c7ba4161800e 0x11e0b085571ed2 0x14b424e8d8d09f9 0x25f47a283ef114a)) (q (w 0xda464f820b0d6e 0x1c01685890d06 0x1ddc422416187ba 0xb418281608307) (w 0x11c0c180070b86 0x224c03d89ca82c3 0x19ec0244203925e 0x3e7a024c02d1b56)))) (q (q (q (w 0x124493809111a6 0x1143d289f71eea 0x3aec3be855d0406 0x142c323831f0d82) (w 0x60c1b480070b86 0x5847bc8049805a 0x4b4231420b808e 0xfbc23a8a21096e)) (q (w 0x80c21e852d0122 0x170c285897d1e8a 0x40474a412d86d2 0x22440fc8a211ada) (w 0x90c296809100f6 0x11d2080c36912f2 0x24445e843d1d4e 0x3b20fcc2370a5a))) (q (q (w 0x170c08081f90cf6 0x40600385d1005a 0x4044b881f9124d 0x82c1828f75025a) (w 0x60c00385c3005a 0x12602381610092 0x155c2ae80671321 0xb428581610092)) (q (w 0x2502023c0470306 0x170c2e8894703f2 0x11c7b44049915e 0x19e33d8f40808f) (w 0x19ec3608a311e5d 0x19c00381490316 0x11c0a4818b000e 0x19ec1e740479ed2))))) (q (q (q (q (w 0x171c2e586a30d26 0x1a0c1124101800e 0x3e2410f81f8825b 0x25a40fc890a82c3) (w 0x7e6112867b114e 0xfba080c1010259 0x242c2ab8b631f5e 0x19ec4818f2f123e)) (q (w 0x172c2d98047005a 0x11e0808f7d000e 0x7e402386471419 0x170c01680470306) (w 0x35544854047800e 0x1a4c33d8f2f1432 0x11c0a4818b0b86 0x3de400385c70c8e))) (q (q (w 0x5240c582250b96 0x321a023c007008e 0x1bc42141018d66 0x1c2e387c51d42) (w 0x1acc65d8a95005a 0x155c03d8e9480df 0x399468c89c10466 0x244792806f02d6)) (q (w 0x3ce408183670a5a 0x3a8442188c7125a 0x171c2d985c3005a 0x1ec692406f800e) (w 0xeb403886c10aae 0x251c46389c100f7 0x250403d8990825b 0x8d47448d35087a)))) (q (q (q (w 0x1ee323802d025a 0x24847038c4d181d 0x191c349810100f6 0x4b600385c70b66) (w 0x3a843598cbb145d 0x4b400385c7005a 0x171c39789c08307 0x348c4c841f9823a)) (q (w 0x7e411a8d35087a 0x1bc0968007005a 0x34d2037c0470306 0x381c4938235087a) (w 0x1c01685b300de 0x24244a4406f808e 0x3b441e4183908a 0x40c76e8f3281db))) (q (q (w 0x27dc6d5883483f3 0x155c41580450f4a 0x20dc6f98071063e 0x60c07681f9105e) (w 0xb41388693143a 0x11c19380070b86 0x1c4133420380de 0x82e4a488cb1396)) (q (w 0x11203dc67900f5 0xc7c2ab8b291572 0x248449d892f00e2 0x404101807b1156) (w 0x11c00385c3005a 0xd9c0fc404580de 0x7e6750840880f7 0xb45b2807b0139))))))) (q (q (q (q (q (q (w 0x7e475080070b86 0x80e0378047005a 0x27020fcc1f90059 0x1a0c3ac86791d42) (w 0x24b20fcc02d03f2 0x80c0fc86791d42 0x11c016806f008a 0x25f46af8f44808b)) (q (w 0x253a0fcc5b300df 0x80e48480498092 0x20bc41b821b1539 0x60e0fc81830406) (w 0x7e633c8a37128d 0x26ec288864b0f2d 0x3e9c3d285910cf2 0x4740fc896d0aae))) (q (q (w 0x60e01680070306 0x3e244a088bb0435 0x25c20fcc06f046a 0x1c01681f90306) (w 0x10d20c1c045008e 0x170410a845b024e 0x399c14482d9060e 0x2a84792816b04be)) (q (w 0xd9c29680911ada 0x1a0c4b642038206 0x3cfc1018a9d0eb2 0xb42c4897d12f2) (w 0x80e20080070b86 0x86e42285cb1095 0x8d40038d5d1e89 0x3a3a110c02d0406)))) (q (q (q (w 0x20f41b388d71cb6 0x1a0c4c842258b86 0x3e2411287590487 0x80c11a8221046e) (w 0x80e00385c3005a 0x25c46cb843d124d 0x1140c1820313da 0x116003802d008e)) (q (w 0x11e4a485c7128d 0x60e003867b1e5d 0x1c2e18d5507f9 0x82a0c1c1830c16) (w 0xb40c18101025a 0x20d469c8b808203 0x24bc70381470c16 0x1a4c0808921189a))) (q (q (w 0x191c0228007005a 0x8c470d88288203 0x2a84076807b106e 0x170c1388327143a) (w 0xda41d8842a81db 0x168c7b4831f0d82 0x170c2858bb102c2 0x11407687770392)) (q (w 0x3b6080802d000e 0x22444a388c700e1 0x62c0ea8ea10cf2 0xb408080ed0292) (w 0x16c6704071808a 0x24427a875508ee 0x3ce46f78b990a5a 0x92c1fe40ed8b86))))) (q (q (q (q (w 0x3b40f28f7d012a 0x1140e481eb03da 0x1c4285802d000e 0xb428580ed1d42) (w 0x7b40f581c9000e 0x298a04ac04500e2 0x18d45de84490f96 0x216c2ab8b910536)) (q (w 0x3a24588867b123e 0xb45d886830c16 0x79432380070b86 0x25402280711ece) (w 0x170c03d816681db 0x3b4750809d064e 0x1c40f581e5012a 0x1c60228007005a))) (q (q (w 0x1c016806f00cd 0x2a82037c07100cf 0x19e44a3886b06c6 0xa343bb8a9d03be) (w 0x1c40228007005a 0x34c445407b80de 0x73c0f188bb1026 0x36c144409586d2)) (q (w 0xc7455481650432 0x1a7c30a809f0116 0x3f41d981af0356 0x1241b4809510ca) (w 0x8dc3bb8b1102c2 0x142c037807b03f2 0x72400385c3005a 0x86a024c071008a)))) (q (q (q (w 0x1be4be8f451386 0x25e433a85d10839 0x19ec424407b83ca 0x584112886501fa) (w 0x7942e1807b046e 0x11402481eb00de 0x1ee016800700e2 0x8d411b8f890449)) (q (w 0x1bc03d8777153a 0x114038804903d6 0x11600385c3005a 0x3b1c09186450cd9) (w 0x1b041ee825b0f6a 0x11c0488abf063e 0x1c2e18f391e6e 0x126022802d06c2))) (q (q (w 0x1244e180b31281 0x11c1478bb08093 0x114003802d1e6e 0x12ec22185a8808f) (w 0x1b040b8866d0fda 0x14c44a0860b063e 0x11c3058d550b86 0xb42c4850b0092)) (q (w 0x3d7a023c0070b86 0x11a024cf350612 0x2ec2023c0450d16 0xb41b080910556) (w 0x3cdc79c80450b86 0x38fc699406f800e 0x3cd41f98aa300e3 0x2e3a03dc35918fe)))))) (q (q (q (q (q (w 0x3747928aa30376 0x22e1ac80f7026e 0x38fc03e8ddf07e5 0x364410b808b0f06) (w 0x22e1608de906b2 0x96c1308c6b1e49 0x22c04acde906b2 0x3cb45ca86791122)) (q (w 0x1bc6f78bb10d0e 0xb42c48f391e6e 0x11c2008045000e 0xc5412d8282808f) (w 0x8d46e883a51472 0x11c744818306b2 0x11400385c3005a 0x19c022868b0c8e))) (q (q (w 0x253c2e88946800f 0x1c3458044805b 0x58411a8776800f 0x27a42a940459f12) (w 0x2ec45468940808f 0x3dfa033c0071336 0x23c4495806f9ce6 0x22e00389a7005e)) (q (w 0xf3443681dd016d 0x23b411586911cd2 0x1a7441e838305da 0x1afc54a84011742) (w 0x19c5d888f50116 0x1c4cd8d7280cf 0x27e0038d768117 0x1afc33986390d1d)))) (q (q (q (w 0x2b1c56c40b389e2 0x84470880d38cf2 0x2e84059830f05b2 0x13c44548a951e6a) (w 0x2ec404f85290d7e 0x142c033808b0802 0x11c04f4067880e 0x1afc6828c34808f)) (q (w 0x274115869116ce 0x19c2f888f5008e 0x2b0442a4047813e 0x211412684010d7e) (w 0xf3405b408b9062 0x1afc47a808b1422 0x1a741c1822b0802 0x2ec445481c91742))) (q (q (w 0x1afc03385f1008e 0x1bc4cd4047813e 0xbc4788b511256 0x182c6738007134e) (w 0x1c4c04047808e 0x1c2148d7680cf 0x1b6c089814e80df 0x103c1e38c6f1786)) (q (w 0x1c343ba81dd016e 0x19a045c6910fc6 0x2ce7d6806f80de 0x31fc06dca1b0aa5) (w 0x1bc02380b30d7e 0x2d92023c06f1b06 0x1302059c06f1b06 0x376305843d0bce))))) (q (q (q (q (w 0x1142076c52914b5 0x27417680d3172a 0x10045d88ba101da 0x14a427880dd008e) (w 0x142c03786bf0166 0xff46bf8066808f 0xe0c562406f9282 0x2ce17d8a671b82)) (q (w 0x299c2ff8f0d1321 0x1f4420783830d42 0x7743f187df0eea 0xbec5d0883d0d22) (w 0x2a54476898b10ca 0x19c0238ba507fa 0x2e413f40d380de 0xac415684d7081e))) (q (q (w 0x12b439c87bf0f1e 0x37b47868d93092e 0x1cdc4fb8a0f0fa2 0x1f8c3ec87df0eea) (w 0x2e630f82fb0d22 0x255c4c589871322 0x1ad45b285a311da 0x2e94003869301a6)) (q (w 0x34e0378067008e 0x261206ecbc3165d 0x343451940d381a6 0x406069800711e2) (w 0x27c0038d851f19 0x48e00380d31082 0xab43c78e4704fd 0x125c25687bf0e72)))) (q (q (q (w 0x1f8c39b8f0d0cb2 0x37b43ef87d113ee 0x1a443ec8a0f0c3e 0x24ac08e871e825b) (w 0x7f433d890f091e 0x4b417382fd102e 0x25144d58da5111e 0x1c4d4895f0d26)) (q (w 0x168c34887d913ee 0x195418087ce828f 0xe1c1c8869f0bfe 0x26a40ee840f0706) (w 0x1f443f187370eea 0xbec2d186910fbe 0x21a4084821c82c3 0x1b3433d890f02c2))) (q (q (w 0x26b401781470802 0x48c04f8f29000e 0x48e080804701a6 0x24420a3c6c30aa5) (w 0x19e4421867b1742 0x19620b3c12302c3 0x1f7c3e882971aa6 0x8045ee41718c3e)) (q (w 0x36940968891173a 0x26dc4a382991382 0x1a4c262867912c6 0x27dc08080d3000e) (w 0x48c0b386910fb2 0x48c0a380471e52 0x11e402a846e825b 0x139c21c848100ab))))))))) (q (q (q (q (q (q (q (q (w 0x246449f80f70216 0x140c46a89bb0d02 0x72436541478a52 0x2cc0b88dc107fe) (w 0x37c75a814705f6 0x1dd429480070a06 0x1f7c3e887e30e1a 0x11c26240b38d22)) (q (w 0x258c05c89c0828f 0x2cc35a81470cf2 0x1f7c3e8812d0ea6 0x1a4c2f781670d22) (w 0x11c79480d3000e 0x48c68681230202 0x3434204804781a6 0x1c0698047134e))) (q (q (w 0x2ce5d08bb0808f 0x2ec205cc161013d 0x34e2a9809f1afe 0x1cf436d805d19a1) (w 0x3a02ec3c318a6 0x2ec4007c6bf036e 0xf343028d408203 0x283c3f1875d023a)) (q (w 0xfdc72541238fb2 0x19e44638100825b 0x11c069809f0802 0x2a8c09b87868203) (w 0xd646f48f351c7e 0xfcc49388bb1116 0x4de49388bb1116 0x3b42788ef915b1)))) (q (q (q (w 0x1ea0a3c6bf0a52 0x24b45d788c71bd2 0x2e5409186791122 0x1a4404f86bf0202) (w 0x1ee06980b9008e 0x3cb40db800f09b9 0x22a40a38891172a 0x3cdc35f8529186a)) (q (w 0x1ec53485c71e72 0x34c2008047000e 0x145203dc0b90292 0x58a080c11b089a) (w 0x51e0ee8f111786 0x24b40b0c11d1cde 0x3cd4343886b058a 0x1ad433d8911152a))) (q (q (w 0x231c4db89bb1382 0x1c33c89a512c6 0x27dc3f1870d0eea 0x1ec4be86910fb2) (w 0x1e8a0b1c0d30172 0x1e7407b822f05de 0x77405b8383155e 0xd646f482c110e6)) (q (w 0x235449a89191132 0x4b4038835482cf 0x24446638de9012a 0x231c448892d0cf6) (w 0x58c5ca81230cf2 0x2e403d897d0d22 0x1c6023827101a6 0x14ac10283bd05c1))))) (q (q (q (q (w 0x36cc30b8a670d6a 0x21046c0890e80f7 0x1c02380710cf6 0x4b66bf8940812b) (w 0x19ec4e18ba11215 0x20f20b1c071012a 0x1c404a81631a1a 0x8d46ae8980812b)) (q (w 0x58e003867b121e 0x242a0b8cd0d1281 0x19ec0b88d7f1a1a 0x60e023807102c6) (w 0x262a0dbcd0d1e89 0xbfc70541bb9a1a 0x3940a98be301c2 0x4740ee81611e22))) (q (q (w 0x73e19e89231cde 0x242c4c8856310c9 0x9440e781e39a1a 0x1c343ba82711ab6) (w 0x1f7c3e887d913ee 0x1f8c08e8d830376 0x78a0e7c1630d22 0x73c2fc862302c2)) (q (w 0x1c343ba833d1246 0x1a443ec89f70fc6 0x5860b18d830376 0x49678081251215) (w 0x58c0b08d0d0ec1 0x3dc71f87a282c3 0xf046f483591a5e 0x59c49a88991232)))) (q (q (q (w 0x2024279827482cf 0x343443241bb9216 0x1940f381bb0212 0x3c440a8814f0892) (w 0x91a0ddc0df1a22 0x4940dd85b90a1a 0x2e5409181670c3e 0x1c343d9867b02c2)) (q (w 0x360c34887e30fb2 0x60c023807102c6 0x58c6c181b7012a 0x1024023c04700e2) (w 0x3c4406f88da80e3 0x48e7468146812b 0x269c0388d0d1309 0x1212038c007008e))) (q (q (w 0xf346e5416185fa 0x17c341807082c7 0x2ce059809e82cf 0x4b65d8812d013d) (w 0x214206dc0db0455 0x60e04f86bf1422 0x60c1e68dcb0139 0x1a443ec833d1562)) (q (w 0x10045d8809f0166 0x1a2c0384183825a 0x1c20c1c183124e 0x294c47941b78486) (w 0x191c34983ad0cf2 0x36c0db8dab1282 0x27dc3f1870d013a 0x31fc05986910fb2)))))) (q (q (q (q (q (w 0x36e04f8bb10d7e 0x27c35f82ed10a9 0x6ee0ee8864836f 0x6dc1e680b7013a) (w 0x2a54059869d0706 0x10045d8809f0d7e 0x2e4c0c180df01b6 0x1b6c70a40db80e2)) (q (w 0x3c4407080e5163a 0x190c3a9864d03ba 0xe0c53389908307 0x1f8c38687750306) (w 0x2a8434887df0fa2 0xdc405c811d02c6 0x1f645d88071067a 0x36c04f80b30d22))) (q (q (w 0x60e0968401120e 0x6de47286871201 0x24d40ee82fb1ea1 0x2a5434581cf90ba) (w 0x36c34887e30eea 0x60c0db80b9025a 0x26420dbc0711762 0x6de04f81b70d6a)) (q (w 0x21944c581dd17c1 0x1dd41c183b903c7 0x9e20fcc6910fc6 0xe441c38ad51ea6) (w 0x262c0f181dd05f6 0x1f8c39b877510ca 0x1a443ef87d10ea6 0x80c1048f1c8407)))) (q (q (q (w 0x7e419c8223118a 0x60c05c81b711da 0x1cdc5d880710b66 0x27c05986910fc6) (w 0x39aa06dc12d01b6 0x42441e8b930376 0x1c409680db01be 0x1a443f1870d1762)) (q (w 0x19e43c140db8166 0x5540328b9b025b 0x236c06f80f70216 0x2e434887e30e1a) (w 0x1c435f88a90392 0x27c06d85291762 0x3c445df864c8307 0x1ad40e741b7823a))) (q (q (w 0x1c4321868b1276 0x6ee04f81090eea 0x1ffa045cb2f0115 0x32b442e88531eae) (w 0x43c08986db0116 0x5540a7806d00d6 0x3ad4084877515aa 0x1f8c38680df0052)) (q (w 0x3d643ff40298d22 0x79c656885d10a6 0x3b943a9802903ba 0x42475a81b70376) (w 0x1c343e888db01be 0x1a443f187d90fbe 0x2ec40388183013a 0x34c04f80db0166))))) (q (q (q (q (w 0xa6c79a4029982a 0x2a34007408b853e 0x2ec403880291e76 0x122007c09f0d7e) (w 0x2762f286bf09e2 0x3cf4717832b0509 0xc5431a84e10b82 0x20bc024cf350092)) (q (w 0x242f1869d1742 0x2ce35f8c7f0116 0x22c00485e30091 0x22aa004c6bf18fe) (w 0x2434e40498d16 0x1f640b180490013 0x1afc00780b30d22 0x2ec404f80710a16))) (q (q (w 0x1314007c0d30052 0x36e341889e8117 0x276443c81dd0245 0x1a0c19e8923023a) (w 0x39dc43c41838792 0x60c05b81c903ba 0xe0c1dc8d7b01b6 0x1f8c386875d0eea)) (q (w 0x299c59540b78d22 0x27c038808b016e 0x2e4069800f1762 0x34c34887d902c6) (w 0x3e0388b930172 0x36ec549832f0509 0x11dc2e084db14de 0x27422d826300fa)))) (q (q (q (w 0x3dc085882f0fa6 0x14a42f288db0206 0x126024809c8117 0x25403e810f00c5) (w 0x14a444187bd10ba 0x1c446d80df1d6a 0xdbc024868b0d46 0x3dc0858109036e)) (q (w 0x1f6438688db01be 0x3c04586910fc6 0x1c45d8802901a6 0x1c0b3400f813e) (w 0x142c059802980e2 0x3c9c4bc809f00e2 0x22ec0044049801e 0x3c9c02481490316))) (q (q (w 0x1c428589790d7e 0x2a1a004c00f013e 0x19cc16a85c108b6 0x13c479a863511b6) (w 0x170c76d8b7d0d7e 0x124203809c8093 0x27c004800f1762 0x29bc4b6406380e2)) (q (w 0x14a4735870302c6 0x35fc01681dd01be 0x236c08480631dd6 0x2400780490116) (w 0x26038809f1762 0x18c004868b12e1 0xce2004c071001e 0x17a007c69f0b4e))))))) (q (q (q (q (q (q (w 0x1c4003877700f6 0x2aac0f1402d8012 0x23b41c18d83174a 0xbec1e68b9e8093) (w 0x2e944c589910d22 0x7740248dad14ce 0xcf41b88aa110ca 0x2e8441e88ed0802)) (q (w 0x1bc200802d1726 0x126033800900e2 0x1c02f84610059 0x2192016c06700e2) (w 0xe0c1dc876b1aea 0x49400783cd02c6 0xc9c0b88ba1107a 0x19c34189911afe))) (q (q (w 0x24024802d1b2e 0xb9c591400f80e2 0xcb409b8283023a 0x77406f83830d2e) (w 0x39aa02fc10910ca 0x374449381630e06 0x219413181dd00be 0x37c07b81090f0e)) (q (w 0x1a0c4c88b95001e 0x16ac5d0883d02e2 0x2c4401682351afe 0x19c02485df046e) (w 0x111a007c0710012 0x2403885dd008a 0x2c046e5402d801e 0x26b44a289ab0d4a)))) (q (q (q (w 0x1a443ec86970c16 0x24ac73581c903ba 0x424197868b10d2 0x1f8c386821d01be) (w 0x23c479588410d22 0x182c0228007005e 0xa42ee843d0b52 0x24038800f1f12)) (q (w 0x240078d0d005a 0x2648d8f47000f 0xf7a007c03d0a0d 0x1c4c640298ee6) (w 0x7940f687fe805b 0xf636e804a805f 0x1aaa022cec3126d 0x42c5c2404987aa))) (q (q (w 0x18e3f886a880bf 0x26c44df8811131d 0x18042e9865480cf 0x12243f684fa80df) (w 0x343478140718906 0x7fc2cb807109e2 0xa7c0c040718b36 0x22e003894280f7)) (q (w 0x140c29e837d140d 0x1c6038859b0d3a 0x1ea04ac67b1219 0x19ec4cf407b8036) (w 0x27e08b8a0a813b 0x240038d0d1319 0x18ea004cd7f000e 0x25464940b38ade))))) (q (q (q (q (w 0x260048d7f0d1a 0xd742098aa30f69 0x148c2b7859e812b 0x12442198dea816f) (w 0x13bc5d18019003a 0x2a424e84fa8173 0x166c43d85690172 0x149410686c31c3a)) (q (w 0x1c62b480708153 0x14940388b5d00e5 0x1b0c10680a9016e 0x2a6291850080e7) (w 0x2cc00c40b98866 0x1b0c29180710172 0x284c100813e8173 0x2e400b8491016e))) (q (q (w 0x148c03880730012 0x1ab2004c9f90d86 0x53a039c55b0c4a 0x1b8a012c153004a) (w 0x32ca05cc253089a 0x1c6455e40d3879a 0x1060208043144a 0x34401281530016)) (q (w 0x15643938b130e06 0x4246874043823a 0x496163834281b7 0x1e2a09bc6850f35) (w 0x1f0430441638cee 0x13445e741678e86 0x60e0f38b4282e3 0x62e1b183a90669)))) (q (q (q (w 0x24320dbc18711dd 0x19dc46e41bb800e 0x78e46c8007039f 0x1ebc33d8d27114d) (w 0x78c00b80110036 0x2b2a0f1c82f11b2 0x32b419b41f98bce 0x2362101c21f002e)) (q (w 0x358c0964205839e 0x5c008801b1176 0x444ba80070f5e 0x25d40e780170036) (w 0x4600b80110036 0x5e0f582fb18d9 0x103a096c5690b35 0x1b2a0e7c2ff03ce))) (q (q (w 0x1a243e3420b83ce 0x85e5d587e4841b 0x866344871d0f8d 0x10cc4ba867b042d) (w 0x147c3c342178022 0x259425886028437 0x17ac26687830ca6 0x10cc216847508e2)) (q (w 0x187c2e58011086a 0x1946048150843f 0x1c343d987d1043e 0x1f8c3ec87df0f02) (w 0x4421986910e3e 0x10d428d810f0b96 0x383a0a8c54d0022 0x3b8c0a885510152)))))) (q (q (q (q (q (w 0x123424384330436 0xf641ea80110902 0x85c3e9868d0f7a 0x2a634487c712ea) (w 0x2a434482470f8d 0x1f1c2e586910fb2 0x2d3a054c9750d12 0x8620a8c75d0ff6)) (q (w 0x172c10640a98152 0x283c054420d92ea 0x8344ba86910fb2 0x44c70540a9826e) (w 0x25d40038162826f 0x133c2a78ea882c7 0x85e2958508841b 0x120405481631909))) (q (q (w 0x2a6008848d090e 0x1c0b1c677109d 0x86e08a8afc8433 0x2f8210fc0771da5) (w 0xe540ee86950fd6 0x8962e484b48443 0x164a118cb1904fd 0xbec1c042378a86)) (q (w 0x2fc63c814e8487 0x1dc23940bf83be 0xda124c4f508b6 0x18423b40378576) (w 0x3f607e821680c3 0x85e5a484530025 0x92e12687bb11bd 0x9566e587a506a5)))) (q (q (q (w 0x99e3af8c7d169d 0x74c1e980630819 0x5441a3406385f6 0x340864151849a) (w 0x2bf426a8ca884fb 0x155c32b428d83d2 0xc343da8a7c851f 0xa7e0c28a6c8533)) (q (w 0x164a150cf5b0b25 0x183c2ed41d983b2 0xab633b891a8557 0x6ea14cc6c10531) (w 0x246c5d8891b1ac6 0xade3598cba8377 0x141a15dc2bf0141 0x247215fc43d01ea))) (q (q (w 0x6ee48581bb055a 0x9f2156cccb19cd 0xec29e427d802a 0xf347b0403b8a02) (w 0xb1e7d986908583 0xc2c54f839f1605 0x1a4446187e2859f 0xb7e1e68aec85a3)) (q (w 0xad61bd82b505ad 0x17f210fc4eb043d 0xb5e0f88a9f07c6 0x277a176c2191099) (w 0x8245ee406780ce 0xbd607b833885df 0x37d217ec0a90f45 0x277a180c17d0ada))))) (q (q (q (q (w 0xc2e00383058cee 0xc36003867711fd 0xc3e11d83b70671 0x23ba18ac219107d) (w 0x8ec5ff430d861a 0x214a190c3e10752 0x41417e432b83a6 0x19fc4f1433f81e6)) (q (w 0xaae21e82aa8687 0xd4e5eb8eff0da9 0x11a0bdc17b0385 0x7fc7c340478b66) (w 0x2ce29180b286bf 0xc82124c5e10491 0x1b0469d432187ce 0x59e2fb816686c3))) (q (q (w 0xb3a1b4c1f10dad 0x4740ac42cf840e 0xdae24a879e82b3 0xa72092c3d90249) (w 0x171c4df429d83ca 0x175c4ef436f9392 0x172c4e4437b91fe 0x15b478d437f93be)) (q (w 0xe162da86a68703 0xe764df85d511fd 0xbf21d0c4e10995 0x5f40bc83a58026) (w 0x7ac08e8ce8875f 0xef61dc81ae8763 0x87a1e7c3750689 0x13dc657421f8136)))) (q (q (q (w 0x11e023887687a7 0xf563db87f71b29 0xf660f382ff15c9 0x2e2a16fc24d05bd) (w 0x11145a943dd8b9a 0x9346af88fe87df 0x19ec501891d1bf6 0x280c11a891c87eb)) (q (w 0x36744ef43f98cf6 0x263c47f8655046a 0x19e412685b7137e 0x144c3ef87d111ba) (w 0x91408e87d913ee 0x1a443f1875d198a 0xff634189c887f7 0x2c6cf829b07f6))) (q (q (w 0xe44158891d10ee 0x23744bb82a5071a 0x38c1cd429b92a6 0xa6c3a086db1786) (w 0xf244bb89d50806 0x254c1e5889d0786 0x95c1fa898e8537 0x1b6c3948cc504e6)) (q (w 0xf0c1e487410e7a 0x1d74202829b081e 0x1c34012815300ca 0xb4461e82c713ce) (w 0x1dd44ea8977023a 0x254c0f586910fc6 0x7c476a898e84af 0x38c43b891d1b3e)))))))) (q (q (q (q (q (w 0x277c70588dd01c2 0x336c17b88ff104a 0x103c12b82a505e2 0x9403284050536) (w 0x1d74386889d02a6 0x279c3f183cb0eea 0xb1c34882d1187a 0x4744bb895303d6)) (q (w 0x1c343d88bec84af 0xb8c06342738e06 0x176667805c8537 0x54608e855702a1) (w 0x263a043c0870f85 0x23ac4f342e38a5a 0x8fc07b821c85ef 0xaac7c480830f16))) (q (q (w 0x263c1ce843d0492 0x23fc2e789c906f6 0x2374543850687f7 0xe410e43ff887a) (w 0xfec23983ff047e 0x3e2421e82ab0492 0x173c4e4839d0b86 0x23fc1bd898f09ea)) (q (w 0x1e2c01c85048493 0x22f4043847508b6 0xe621e8f890a5a 0x21e47f85cf07f9) (w 0x21c4f385d90b41 0xe44278249104a 0x173c4e4868b1272 0x170c1ce898f11fe)))) (q (q (q (w 0x21c68689b0810f 0x2682043c98f073a 0x173c4e480870d12 0x3e9c6b5408791fe) (w 0xe44278d0d1362 0x1a2c49c86891342 0xe6043868313ce 0x92621d8e270b51)) (q (w 0x1b74155ce210095 0x1a421bdc00b0daa 0x1a144d0439d810e 0xff634289e687f7) (w 0x369a171c2e31455 0x30f21ffc1330a4e 0x2e3436d8bc30222 0x1f8c3868bd70eea))) (q (q (w 0xa72202c1dd0d22 0x3ac034830300e6 0x1b6436d8bc30e8a 0x2b945e38125165e) (w 0x1dd43ae8a0f0f5a 0xe1c1c881190222 0xb1c3f187d90fc2 0xf340f586910582)) (q (w 0x4961fc8aca80e7 0x1ca160c6891391 0x248c1638119080a 0x236c3664073867a) (w 0x552163c109152a 0x8da1fcc14f1b9e 0x15542a7847d1792 0x1ae461a42378a7e))))) (q (q (q (w 0x101e08e8f1e880b 0x1dac3b987ad17d9 0xe542a38a508823 0x26459c441383ca) (w 0x107670685f4882f 0x9ba161c2c316f1 0x7d420d426f80a6 0x37943ec41f58aee)) (q (w 0x107e261845e8837 0xc620bfc17f16ad 0xc7c1d682990ef2 0xfc45ea888c8533) (w 0x2c6c2f943198782 0x6ea191c2e70646 0xeb40dd442d8752 0x15ac2b98c84885f))) (q (q (w 0x10d60038a028863 0x10d44c785eb0249 0x12c7384125800e 0x16445fd8e050f6e) (w 0x1b403587ad1d0e 0x30f407587e10fbe 0x26c42ab81df0d22 0x25dc4ea898f1a1a)) (q (w 0x23fc0438bf510ee 0x30ec06f82e3109e 0x9a44e4868713ce 0xea45428bbb0f16) (w 0x9a6501835711ba 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14647012062339038109700),(3,16979533911),(4,76472860093842898354847876),(5,19949194611137382822494212),(7,11074175109),(8,163),(9,119860593524869),(11,2292169806059659504054935750869000),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(18,1261025489527685125),(20,582582189664245382157008212443590100779037),(21,10920940892388331790341),(22,16980181079),(23,702640713217089569),(27,108312969576589),(28,623991906020796503921966153849),(29,67103463635403135771648134),(30,479136350120297425260026517543042636890116),(32,232759023920552554471440326663),(33,16118654181955354913900530910475026457),(34,8456699958),(35,5755942663878540451868),(36,1720444882952609847),(37,8276094662233603991441753449431069),(42,8560262142083443753095),(46,421967749342211455522532582621320298250244),(47,125906430894213),(48,70125667467947569279205511),(49,38387564232356830545960985),(51,9297771570876174336096),(55,111225787599531549271654441),(56,9445872500154771898583),(57,2576165633193640785307732891901977),(61,89620802142363),(67,1134999473396588649),(69,1139528366354800704),(74,626455997522892336470261244054),(78,14362001461),(79,4685864824934183936020),(82,9961593115210722435078),(84,80273342496881),(89,1153045214095073481),(91,9445746393866841956512),(92,3837386685925652897799),(95,479164099986066677973464834649012591337492),(104,28412155085388391460806675),(105,4685765761687045275670),(106,1878015339741216787),(109,123709488013469),(110,2150098845719558013830939430526982),(117,4464580457792821952520),(118,15101173961),(124,111225344837124888237309997),(125,1139511323186667673),(126,123708212748441),(128,12618036868861837647879),(143,14093884491596093415511),(144,3568273057008844520987282489614878585668354080),(145,239480747976776573400703100599740962307555846994993174),(146,92917055037527),(149,65289927187903518518485139),(150,9445746396066469306528),(155,1764733055693061634021262897496068),(160,84628017354219986402648089),(161,963870386419859607),(162,3449191),(163,3568500366793346693032449944603238202729480198),(168,314470925933356879279032705049),(171,1860043274644168726),(172,3209981187697835974676),(175,421971072472991200474520751224708365787158),(176,89464680084040120937947153),(177,138548666638360),(179,37480722248663321169739820),(182,9408979019154379514015),(184,111225344864159682825822285),(189,67102393593621030745907342),(191,542276074888402492169013944465),(193,11806208974137992618001),(195,8412530502476195242009),(196,14496997523),(197,7121258459653295325332),(198,11806335077677747380245),(204,14905541226988472623148),(205,12987016787980898795549),(219,68916667739741308687400985),(221,1474612),(231,11806425149670160539665),(236,4464580493531446640672),(241,1335320),(247,15089733919008555704326),(250,9408852901870729158813),(252,132506520723620),(253,29319919505384022590332953),(257,101167217795100),(258,2064547),(261,10330469437794794242065),(262,153825244086837302079562842845804893495300),(267,8043748802220925706402),(268,83571004596248),(269,84628386289094863456772113),(270,15369576596),(271,61964864567030738534408327),(272,309519165960660268822827343897),(274,886471457400942560273295024160),(276,12986944727088997072925),(277,125356540370998),(278,10773348927599370608644),(280,257506036793989633953746829320),(283,8276094665860639745236720230613024),(284,828761848849604741),(287,810742502202318980),(288,1026915284316102788),(289,89464680079549715785760804),(291,1860056472676524126),(292,8560320687229332144264),(293,4685981958108659130390),(295,144296839149656700434263349706304727998468),(298,29319845718411576177057817),(299,5111642626576471521407304114561049),(300,70126220906301878401376392),(307,7748690119768194955010960534372418),(308,41874596825419119460872121007429591127),(309,1035923583082487942),(310,1035927981128999046),(311,1035927981531652233),(313,1265581320789680160),(314,8449545644995675234440),(315,4464580491881843449881),(318,810733705035423879),(326,34155733495824480477560849),(327,4685909891718998056985),(328,311992928758686608703401328670),(331,1697926886091186270),(332,76473450290564718604460194),(333,72240992360238507778736264),(334,479170744036687511012086748975743252226077),(335,86321931657268),(336,29319845686869884097708052),(337,102266259734690),(339,96725429056282854917668884),(341,555406626740450912682315862942615488167965),(342,76473450448213246826029188),(343,76473007604735746594119816),(345,1026918033095172228),(346,105016045478050),(347,140204713058509),(348,101167217877140),(349,918838238302544004),(351,125907571548307),(352,138552894521446),(353,130302598029444),(355,76776124679004674000855197),(356,125907571515540),(359,58337201673478512206553228),(360,544992733677674518),(363,477898356109135971996419629198),(367,38387564205356125113475113),(368,125908712882382),(369,138550613057660),(374,10201260056),(375,1153045213155139729),(378,103366241058963),(379,9372080964726109429791),(380,8855342471824217809008),(382,131951194325124),(384,68010157743385838343037070),(386,138554572218480),(389,131949516423255),(390,117659019452456),(391,1139536611954237588),(393,837766848812695697),(394,117657945710616),(396,767599901274011966332247400473),(397,77380587593332631719485585),(400,8449478085502700003490),(401,402934369768677714867360483828950347620377),(402,846820205549123896657387962455),(405,5829873724570430832665),(415,1080963426908545158),(416,255035295425001063863829135382),(417,16912416821),(424,17113743414),(425,8052809885368284702762095335383058),(431,8301967182756440096913),(432,139104395731101),(436,549700692145365843257385468049),(437,307041169708493862060008423452),(439,9298194966416557285481),(444,345764107516461582118808967110381446242440),(445,32154296157679423409373186054131757113508085415940),(447,9298240003512342618217),(448,9445746396065931976861),(450,115465033918158387467239511),(460,307041168638452088749129302044),(461,307041168527758110209454997532),(462,1693492009631711353),(463,869298643609600157),(464,72846562295392469364818062),(465,851279847053607069),(466,8855419053362740609158),(467,31435871731111196889522201),(468,869298644079460514),(471,72543150154257864512987270),(472,29319919527919613718749209),(477,194072325898302),(478,9334867740801054703756),(479,315820256148460409418912161102249963167880),(482,14610298723676822274079),(487,1396149423549374486),(489,72846082454832482526281868),(490,1616862092596879415),(491,1000352269977598010409147957277),(492,96718751551107551914565649),(494,111225861386506744732450857),(495,435580207154399965940830382033066233430045),(496,869299743725289634),(498,1148524020670759074),(501,77380661164111953510400169),(503,1031448024155586693),(505,860288145685758111),(506,623982532897604816681585532950),(508,1012719580152844817852717539348),(509,140204644991062),(510,138552894537852),(511,7933005276386017091719),(514,1148550411231936713),(515,11843201538727830822919),(516,126459139006566),(520,1445725305884500000),(521,4612122911576070422557),(523,72845455256526777952116878),(525,1697904891965784089),(526,402911604426740728814884456432914455904260),(527,126457260597391),(532,139104396026057),(534,869298643609600052),(535,139101174472756),(536,9408852910117939150934),(537,887298196832829572),(538,15301812311),(539,1468220762757849094),(545,125908712800453),(552,125354929758238),(561,1035945575865442438),(562,905332938656465030),(574,15053020595190753755202),(576,923326993851793540),(579,932334193106534532),(581,119687567144357779625852969),(582,986377388634980484),(584,119860593524899),(593,1080994217999245484),(594,4685909895569302077472),(595,1135026966690889852),(596,9335083938325132976273),(602,108211847831768195266109472),(606,38387564236863727164506116),(610,131956697145456),(612,131957436235919),(651,3579082729298489434143),(666,1720444884026400827),(668,46527685886543914835876999038440308761),(676,623980117149097099099533393950),(677,307041169708493860410606764060),(686,1144031963700273247),(687,1540300897656692758),(688,1540281106178498585),(691,76473413554704755757129876),(705,1144037465621446814),(706,13208364209366676987945),(718,9445746397715132317841),(720,84628386433217748785111057),(749,1085497268072390852),(780,1080994217999302828),(781,623994324093810174514053849224),(784,13208377720715449393231),(788,314470321470415540720478142508),(789,119688342114800850189107244),(792,869295344739147911),(799,1144046262788341934),(821,1013432525396369528),(823,15369576469),(855,38387564200851427920691238),(872,38385424085766964454301704),(874,1787965337157812228),(877,1823994134176776196),(878,1842008532686258180),(879,3514711),(880,188574767759422),(882,235851553103942),(884,11843318661460032880688),(885,227052842434582),(891,9998612718994336612418),(892,3318031),(893,3481873),(894,106690655276233193636855816),(896,14430052500),(899,3449113),(901,3514649),(902,3547417),(903,3318043),(904,3350811),(905,3514653),(907,65289927277984856847450232),(909,3547423),(911,38387564205356124442271766),(913,3350821),(915,1860034479222349855),(920,62871559003799854209179781),(921,3481897),(923,3547433),(926,1783483730447679532),(927,14942340130748496445506),(929,1842030525603495980),(931,38386973832945537395114004),(932,11252991316006586122306),(934,18135842811238431282331656),(935,17113743462),(939,1400689309610598431),(940,4685909891719199383577),(941,76473081297118850762317849),(942,3547447),(943,3252551),(946,4685909894469454659606),(954,3547457),(962,14610298737421724516418),(965,1134987379439861884),(968,227055460081686),(969,3449175),(970,3383607),(972,6641530511650326749316),(976,7674552683927042113669),(982,3514721),(983,963850593599782998),(985,3383655),(1000,3481969),(1003,1008886589873487968),(1017,4422080338314117699579800034803847),(1026,11806208965891655467037),(1032,1085493419378811016),(1039,49187358565167906820731697376048496644),(1052,1013428127148531847),(1053,8412544059460069523593),(1073,119860593524856),(1080,13577348635934729969705),(1092,711649014467035166),(1104,8560226109437798195345),(1106,9408979014204631015586),(1108,1153054010859135136),(1110,1585381974309847072),(1113,7268841412844082880644),(1115,1396163717603188767),(1116,1616862092798517342),(1120,824258248953725061),(1126,9408924951217557463185),(1127,1013428127551529120),(1128,38387453493357689371549721),(1133,15101141140),(1141,69824827285535),(1148,123625283020393905364606980),(1156,106115020169369),(1163,1720444882952626235),(1169,1491011),(1183,1153060608935755980),(1190,14610330271413866733609),(1198,72846082639502610793832584),(1202,13208440776058035019846),(1205,1085497267937943748),(1210,80273342496888),(1212,1080989268317249641),(1249,15369576601),(1255,16107044917),(1269,1540287703919812687),(1271,98530332310453589293457414),(1272,2892057),(1273,6936804533563372576901),(1274,138553766936697),(1275,3383639),(1276,14430085321),(1277,154485544902678),(1278,2287643980713353723924),(1279,7969898764534845603987),(1280,3416445),(1281,16913301625),(1282,9445818456959444779215),(1284,28412966809682178847457300),(1287,3383679),(1289,1013428127551529110),(1290,118760745967749),(1291,869299742987010207),(1295,77378373727307818400473245),(1297,14563606552),(1301,14496997529),(1302,725145517147291678),(1305,125355600846888),(1306,9298240004618901356740),(1307,140204712665269),(1308,1139514621721690274),(1310,34155954870289456265691158),(1311,2398355975300804935697),(1312,38387564200849228897583136),(1314,1157494381789249600),(1315,9408668240539762811030),(1316,1139543212447015108),(1324,12987070831177568067609),(1326,1022607990111849779350733053977),(1327,8191327264457543114887),(1330,38386863053418398023548960),(1333,13490135173),(1335,9408979020254294057176),(1336,118761014763668),(1338,9408979020801700700329),(1344,1080948033208582196),(1346,103366442524819),(1350,140754468479157),(1354,140754468380829),(1357,3416373),(1359,869296994543485073),(1360,139100570427549),(1371,1445725306958438462),(1375,72845197092194933510815880),(1380,5152286701149998147341654684778638),(1381,127558718398628),(1382,711652310518341665),(1383,1544804498760589406),(1386,11806488200064071442464),(1387,5132046386947922168615372374401169),(1390,8702163913194689032935436039241760),(1392,122060488827037),(1393,1139538264443166921),(1395,5152281742740121750094793346826382),(1397,846777897163399315),(1399,29319919527907518889558048),(1400,1544788004811014176),(1402,1950076232515354632),(1403,828761848916754589),(1405,1585381974309830688),(1406,10330613552982870114321),(1411,1031425481885720733),(1413,34156139369260889183625233),(1414,140202430685341),(1415,1265564827779727392),(1417,3210026233039891406868),(1418,864776896871931929),(1422,10330424401798990340103),(1423,58337681405931764137058449),(1425,19647258394216945212899348),(1426,77380661380295180246335647),(1427,4685909894469454970912),(1429,139653278580857),(1430,106389641590200916993515552),(1431,14905446628856040898589),(1432,19647258394216945212899336),(1433,10330415389651463372805),(1434,846764701547470995),(1435,62870636653085369849487502),(1438,716158662482231443),(1442,8080520668986331078804),(1443,11806479192864883712025),(1446,62870636662092569238446216),(1447,1720444884228038750),(1452,7969822201690503454853),(1454,9445746394416463552672),(1455,77380144799408473029337248),(1456,103366442524825),(1460,544992735825420310),(1461,905298849701363728),(1462,855787295844065437),(1463,626450254497965287935378170004),(1464,1035937873579024425),(1465,8301863583471933505684),(1467,77380587521266241387331744),(1469,8302021240249378193558),(1474,1031425481885515909),(1475,38387453479834795660148768),(1478,1000352269719158940293994381341),(1482,572004985794191385),(1485,72846304040972138493051015),(1488,15100977305),(1492,7416248718502241697832),(1499,125908511432852),(1501,103366442524805),(1503,1860056469454905366),(1504,11806488200064943775769),(1505,14942159953224739758086),(1508,123314603042287727034376258),(1509,11437445244293988294681),(1512,8456699990),(1515,10330361346456203501573),(1517,7010591510957521100935),(1519,1540278906014343187),(1520,11806425149670160670752),(1522,10330568524683177787400),(1523,120410952949917),(1524,968373436358566035),(1525,869296994543140880),(1528,14496997533),(1529,1396149973036507155),(1530,106115154485405),(1531,1144046262788169905),(1532,125351909728297),(1533,12987079838376621506589),(1537,9297974246605583335548),(1538,106389641581193717604556832),(1541,15101255813),(1542,14430052373),(1544,1540284404713381913),(1545,15301845112),(1547,125358687854678),(1548,16912416869),(1549,14429388902),(1550,1004420928095117432),(1554,1261089811427696648),(1557,53199119357155448965939336),(1558,6383334645262242160775),(1559,1148543262258536569),(1560,77380661164111953040498845),(1562,1153054010859307209),(1563,277330608654923736974124138512),(1565,869298094457921684),(1566,4464580457792821968916),(1569,869298644079050780),(1570,1139516820879220884),(1571,1697874653382623240),(1572,1153060608667033781),(1573,1139516820879220900),(1575,168797668150216573936684183442075429158916),(1577,14905446628856175190060),(1582,1157494381789184064),(1583,19932323944),(1584,4464580462741496823816),(1586,108312969494662),(1587,118210990350469),(1588,138550747054204),(1590,257506036793989633953746812936),(1592,139104395731125),(1593,1148557009375109293),(1594,13154820253),(1595,4464580475937112850464),(1598,119688342092277903713206338),(1600,140204713058492),(1602,981902380337037398),(1605,515043811359123902082040602744),(1606,138546921832502),(1607,4464621008333759127584),(1608,519972560299795235629690440237428496515116),(1610,1085493417432490153),(1612,1589840494832894014),(1613,29319919527907518755242016),(1614,257506036793998641153001570312),(1616,12987070831177568362525),(1617,9445881516150320652447),(1618,1540282755445891091),(1621,29319919473846178935898120),(1624,1080983771162443888),(1625,2398355985748178763798),(1626,72846340893919642727358599),(1627,38386604798997517329235993),(1628,7564011834922329342097),(1630,72845455265533977341075596),(1633,7895918079571503816727),(1634,1396163716931960851),(1636,1396151622303997977),(1637,1067478469435760772),(1641,1612345848116158543),(1642,65288783476248604302254213),(1644,7674638256168252850309),(1647,828762947890700311),(1649,1035950524204638342),(1650,65289410679069454651039877),(1652,3579091739247999451158),(1654,7342659926432953843847),(1655,7010591510958125006983),(1656,77078356138423475055640735),(1658,7969822189595405721735),(1659,14093884491596093440062),(1660,7969822190145161560199),(1661,16913301628),(1662,8412544059460069523588),(1664,2064612),(1665,140204712665245),(1668,53198824209243672341971077),(1669,15369699529),(1670,15369773257),(1673,1035925232349929606),(1674,77380144848956865694474416),(1675,9297861653862831333392),(1677,1148522919883980959),(1678,1769605),(1680,10330613566177009647636),(1681,38387195238940657437827097),(1683,14429888665),(1685,11806353092076257116189),(1687,1031424932129874068),(1688,68009715161149554038136982),(1694,15369142405),(1696,1697904892972556313),(1699,1139543212447015076),(1700,168797668150216573936684183444274720972806),(1702,1396185707164459033),(1703,5192928279893476526369305500295288),(1708,14093884491596093464663),(1709,4058752127205888016406),(1712,14430052548),(1713,15369691337),(1714,12987016787982039588881),(1722,11806208975238779346969),(1723,125359358943328),(1724,76470978287233507569860753),(1731,123709756727450),(1733,84628386433217747979804692),(1734,1153061706366836926),(1735,9445746394416463519904),(1737,111225344864159681416273961),(1738,1720444884026400823),(1739,1040457421158785193),(1740,53199193144132843315757192),(1741,1044961022195302549),(1743,77075699505508196780597405),(1751,10330568523584068886553),(1752,140204713058533),(1755,15302656096),(1757,1144046262788145329),(1758,1031427681110368425),(1763,5756068777312087449624),(1765,1860034479021023257),(1766,999917878961578119),(1768,1031427681043259561),(1769,1540300898059345942),(1770,138553498476640),(1771,1400689310684733502),(1773,15033409632),(1774,138552827387990),(1778,1860034478551121945),(1780,100617462030469),(1781,15101255876),(1782,1720444884026613847),(1788,59848285192545700758487175),(1791,1139538264442970285),(1793,10330469432297236119560),(1794,1585320401457225760),(1799,1008926177124515936),(1801,262474421489161483201370275844),(1803,15302066200),(1804,4464607518978239553577),(1810,1031424932129742981),(1813,633901771793504323591621427362),(1816,1013429776952729720),(1817,32040297760945562395926534),(1823,7010591510957722427527),(1824,100615985537171),(1825,69218419633349396719222920),(1831,6789226074075533926550),(1833,38386973832963681350451225),(1839,68010047175525681025196180),(1840,824246153117728888),(1841,716156463525953656),(1846,111225344864159680141066285),(1847,1540287703248461831),(1850,11806353092076257017881),(1852,1148540514217484408),(1853,8301863583471933489288),(1855,62870636594528677679530000),(1856,3300654586388159899674493626128887334977028100),(1857,752181411314696312),(1858,279808000370424893023302664236),(1859,15089828501747556081668),(1868,13208377720715449131055),(1873,1148541615004549240),(1878,5866771765802279403640),(1879,1035927981732978822),(1880,9297983259302731743356),(1881,12987016787981905371153),(1882,10330568530181138620436),(1883,8560226109437797523465),(1886,111225344864159682556985361),(1888,111225344855152483302383633),(1889,12281954424),(1890,824224709016805463),(1894,1153060604506030237),(1896,10330613552982870097937),(1897,62870046294216368882516103),(1899,1044961021121699973),(1905,119860593524936),(1914,62569327476838052316414088),(1916,9445746394416597770399),(1918,33615920458638984961565922998374854480223581601833),(1919,10330568516987066195975),(1924,1000352270494138392211066626080),(1927,70125372315538792245166215),(1928,10330469431197724491796),(1929,154485075001366),(1931,5679649156072255238051612384763926),(1937,15089945617330784911409),(1946,1153060604975890594),(1954,1080990367828877417),(1955,15301804085),(1957,648584319790686217),(1959,3468379716618840866835),(1966,29319919473846178935914516),(1969,17181941869),(1976,1026900988382969909),(1977,139104395690157),(1985,846764701413154949),(1986,67103020796430335752716433),(1988,127008962584740),(1992,15503179896),(1993,1000352270494138392211066683424),(1994,14905446626656480772125),(1995,1860056471602651158),(2001,8302039246400342188152),(2002,1080994217999040589),(2003,15237582615368918556697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742549 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24e444e8eb10a91 0x279c134809f087f 0x30ec5dd80df0d0e 0x21dc1ab88dd0752) (w 0xb8c427893917ea 0x10fc2b28b6884d3 0x279c0878a0300be 0x24e41ab868706aa)) (q (w 0x19430f80668753 0x1ecc13d8dd30b76 0x1f8c3ec873713ee 0x3182033c6790d22) (w 0x323411180670296 0xb8c42783a9048a 0x24e41ab80df066e 0x52e0fe8d0880cf))) (q (q (w 0xf9c34580671391 0x9a447f80871272 0x7f4294837880cf 0x1b44c7882513fe) (w 0xde6171884f11fe 0xde221fc24518c1 0xf9c1ab878b1d62 0x52c412437980ca)) (q (w 0x10fc032806d06f2 0xb8c42788ff0446 0xb5416e8265010e 0xde607b8c028297) (w 0xde419b86870295 0x32320a5c35704ca 0x19c0a5889d013e 0x21c13483e70752)))) (q (q (q (w 0x2fd443b82e3109e 0x19e4f1850b1272 0x24e4033868d1341 0x26c441c889c80cf) (w 0x53c0ef81cb131e 0x177401c409f93f6 0xe41fa89c88073 0x213c5db89a1023a)) (q (w 0x19c4c7808705c6 0x33f20a5ca0306f2 0x277c03280df1022 0xf6c12586d1013e) (w 0x20e444e81150396 0x21dc00682e3109e 0x93434289e701b6 0x263c47f86891392))) (q (q (w 0x2fa04fc14b00ce 0x147c21e870d0f5a 0x263c3f187e108b2 0x37c08488770d22) (w 0x213c28589b1030e 0x2edc4c740bf85c6 0x27c4d88187017e 0xb8c42788ff0a16)) (q (w 0xfd204fc14b010e 0x280a0a5c98f023a 0x52c4e482658072 0xb8c4278087131e) (w 0x27e033809f1342 0x2724134c24d1bc9 0x263c5db80391342 0x263a1d4c7d911fe))))) (q (q (q (q (w 0x1a4201cc9c90072 0x21dc08480870752 0x280c171884f00ce 0x4b628e812c8753) (w 0x27221f3cd8f0a01 0x2d7c34489df0496 0x147409683e7094e 0x142c5db8186825b)) (q (w 0x15640258c5c87cf 0x263c1f389a111d6 0x1c343d68b1d0dba 0x1f8406f80e101ca) (w 0x27543488c3d0fc6 0x213c0e5811512ee 0x45438f41cb85c6 0xbdc4ef89a10582))) (q (q (w 0x26c435e86c513ce 0x213c44e84010396 0x9944c741cb85c6 0x52e0a589a084cb) (w 0x227408a812d07f9 0xde2096c2e3109e 0x263c05fc3e7017e 0x52c09682f79362)) (q (w 0xb8c42782651392 0x19c04383a90396 0x37c1f3412d91fe 0xea62ba859c8397) (w 0x21c0a582651391 0x996171884f00ce 0xb8c42780bf1361 0xde45db40bf931e)))) (q (q (q (w 0x166a02dc05b083e 0x1a2402d81c5082a 0x16e2b8851d0a36 0x4f43c5837907dd) (w 0x2fc4fa805b0272 0x21c47f812d04ca 0x311c1ce405b813e 0x724171884f00da)) (q (w 0xbda096c8ff00b6 0x213c0968825041e 0x23fc043805b05c6 0x227410080be825b) (w 0xb8c427812d022a 0x23fc033808700b6 0x16c0a5803880b7 0x213c03380871406))) (q (q (w 0xcea01cc9e305c6 0x68c65e405b9b36 0x19e05681f10386 0x366205fc6bf0b2d) (w 0x32ca096c39f059e 0x285c0bd413983d6 0x25fa0a5ca9f062e 0x56c5ac417b800e)) (q (w 0x49c17e415b82ba 0xeb414c842a824f 0x41c07a82fc82bb 0x9960028c7c820f) (w 0x35320a6c1d10299 0x1b407541d18eae 0x27e40598cb08533 0x2b82059c6c300e2)))))) (q (q (q (q (q (w 0x1c4ee42cf8ada 0x2dc5bb8cb085ef 0xbf205bc52300e2 0x4ae672812b07fe) (w 0xc141d686c3016d 0xc2c4ce40b78376 0x262c4e780b70617 0x343461740b793ba)) (q (w 0x26740598304862f 0x226418b89e111d6 0x273c05b81bb0402 0x262c29489dd1316) (w 0x2de18589dc8167 0x15f42bc89f91961 0x6ec63382fd14be 0x273c05b81bb0312))) (q (q (w 0x2dc4c5851f1316 0xd94293812a8403 0xf6c34289e08257 0x2eda182c11513f6) (w 0x75408a814f01be 0x262c05b812b1096 0x2cc4d682011132 0x212c18289cf0376)) (q (w 0x22644c580b70256 0x13144e781bb0402 0x390c262412b93ba 0x27744c58011011e) (w 0x62a18bc9cf0376 0xbf4144825d0212 0xeac4f98aeb05f2 0xd8c00881490426)))) (q (q (q (w 0x62c484884a8317 0x4ac10080b31316 0x62e18b89cf0376 0x262c0c585eb0989) (w 0x36f4262418b93ba 0x27741b1818b0832 0x62e09589cf0376 0x45418281cb029d)) (q (w 0x2eda0e5c1c911f6 0x26b40e5884b1502 0x4ac0c584c50376 0x2cc05b82011132) (w 0x2ce4c589dd139e 0x2de4ee868d0615 0x24d2095cde90375 0x277a059c0b3016e))) (q (q (w 0x25c09640b7800e 0xd5c0dd412d8106 0x114c2b784ca8317 0x14c02883548397) (w 0xbe62948a708403 0x6ea182c677131d 0x49404f430b97ea 0xd5c346809f9342)) (q (w 0x213a092c1bb0cee 0x31c4092431785c6 0x265a092c0b30376 0x1c4c94357800e) (w 0xe7e0038994873b 0x14521d6c67b0249 0x2cd405443e795e2 0x32941a940a99f06))))) (q (q (q (q (w 0xfd61c9874287df 0x6ea1fec3f9046d 0xfa45ed4187830e 0x8862a3822087ff) (w 0x1442037c2fb00dd 0x49c0b444158a9e 0x10665078d94824f 0x6ea20fc1fd0389)) (q (w 0x33540934335866a 0x6ea093c1f719ea 0xbec53241038206 0xeec59641f7879a) (w 0x10fe08e8cc28857 0x264a1d2c0190749 0x7ac3b241b7836e 0x741d24441823a))) (q (q (w 0x6a404b84fa874b 0x380a0d4c00d075e 0x4240dd43af822a 0x153c2a08ce88213) (w 0x111e0c6814e888b 0x163a226c76b0e06 0x31f4024444f9932 0x114e27383a48093)) (q (w 0x115676889f11d65 0xf6e6a683db1bad 0xe164fb8a0f0709 0x140a121c24d0485) (w 0xeac0dd445d8076 0x1186241893e88bf 0xeae1d583e316d9 0x6ea1f1cb610375)))) (q (q (q (w 0x358c519446b9776 0x23f4186c30d11fa 0x106620c87d888e3 0x2fa06dc0db0375) (w 0x301434a40bf89da 0x1c143868a010f62 0x275223ccb23029e 0xd940dd447b800e)) (q (w 0xed61da81ba86cb 0x6ea117c22f0375 0xcdc0dd43338666 0x8e611c81ba866f) (w 0x6ea19cc3390375 0xc9c086433b8676 0x41608281ba821b 0x6ea079c0f30375))) (q (q (w 0x3dc0dd40ef81de 0x3fe07f81ba81ef 0x6ea196c32d0375 0xcbc0dd410b8216) (w 0xd8e1b181ba865f 0x6ea1b3c3670375 0xd640dd42338466 0xd6e1ad81ba86b3)) (q (w 0x6ea11ac2350375 0x8f40dd423b8476 0xdb6193836c847b 0x6ea11fc327047d) (w 0xee40dd43318662 0xede1db81ba8773 0x6ea241ca2b0375 0xae40dd43a38746))))))) (q (q (q (q (q (q (w 0x121651c81ba8573 0x6ea244cb850375 0x2fa40dd448f97e2 0x125e46081ba892b) (w 0x6ea24cc83b0375 0x312c0dd449d988a 0x129e63981ba8943 0x6ea256cc750375)) (q (w 0x28dc0dd41898312 0x12de62181ba8967 0x6ea260caf70375 0x2c1c0dd44c3952a) (w 0x134e54681ba898f 0x6ea26bcba10375 0x319c0dd44d99a4e 0x138669781ba89bb))) (q (q (w 0x6ea232c4650375 0x3ec0dd44e59c4a 0x139e67881ba81f7 0x6ea27cce430375) (w 0x32540dd44fb9b2e 0x14166cf81ba89fb 0x6ea284caeb0375 0x29d40dd450d9ba2)) (q (w 0x145655081ba8a1f 0x6ea292cdff0375 0x3b5c0dd45279a9e 0x14c6193875a8a5f) (w 0x6ea29dcf350375 0x80c0dd42af855e 0x14fe19387988407 0x6ea2a1ca850375)))) (q (q (q (w 0xc3c0dd43218642 0xcfe19f81ba861f 0x6ea13ec32704f9 0xef40dd405f80be) (w 0xb8e17181ba864f 0x6ea163c2c70375 0x5740dd4317862e 0x27e04f81ba82bb)) (q (w 0x6ea02dc05b0375 0x56c0dd42f585ea 0xde61bc81ba82b7 0x6ea1decc710375) (w 0xe40dd45499892 0x49e09381ba8073 0x6ea0dbc1b70375 0x1a0c4cb41bb8756))) (q (q (w 0x114e26d84528757 0x82416a82dd0195 0x147417042098746 0xb7675a895085ab) (w 0xb8626684d51cfd 0x135417082d71045 0x2792170c1f311b2 0xe241fa44db87e2)) (q (w 0x38fc15a82828713 0xd6411a82610a1a 0x1c1c1f742b58bd2 0xfbe3b5876f13ee) (w 0xfbc69588050331 0x155c0f2873f0f0a 0x3d3a1fac5450a82 0x1cf477f86d51786))))) (q (q (q (q (w 0x2b545eb83c70332 0x10441398d2b100a 0xfd62ab81e507ea 0x1ec45fd8e051921) (w 0x1c0c3868273141e 0x3d3a139cad5100a 0x8943a7441181c2 0x26f41c18183186e)) (q (w 0x27444ee8db11902 0x1a2c4e3418392e6 0xb4c32a85cd044b 0x24dc34f87430bfe) (w 0xf7c73a8383070e 0xbec5f0804b099e 0x164470285410306 0x32844f188050b1e))) (q (q (w 0x1ecc3e887b113ca 0x1c0c384870d04e6 0x25cc4e883ef06a6 0xf241a842738822) (w 0x2f8473a83870e7a 0xfbe40289d105f6 0x1e143dc84ab0dc9 0x38144f185410306)) (q (w 0x2744650858f0b22 0x60e13983ef12e6 0x10221d8c3b106a1 0xfbe34489c71ac6) (w 0x146c00d803b0039 0x347429f810d1426 0xcca00dc0ed0a46 0x19a406382bb006e)))) (q (q (q (w 0x257465a805706e2 0x148c22c8dcd0a36 0x106201bc6c509e2 0x361c248403b8c3e) (w 0x4fc2198a1300f6 0x284c5bd801880f7 0x842063c4590a46 0x30d42cc86c5006e)) (q (w 0x3474076868d09e2 0x340201bc5230a02 0xa541be84a30d3e 0x24680413f8302) (w 0xa4c16c87f30422 0x114c46781cb0c7e 0xdc09f853d074a 0x31c28c805100ae))) (q (q (w 0x3474280810d00f6 0x1a346b185230d0a 0x2607683ef0b66 0x284c00e85690035) (w 0x148c00a818901ae 0x19dc1bc403781da 0x25d417e8c350d7e 0x20e4291801b1a3a)) (q (w 0x2601b80090ae2 0x14042198133018d 0x52453580f103c6 0x226a00dc0ed0a46) (w 0x24dc4ee89e507b6 0x1a1441c8e170cf6 0xfbc00d800901b6 0x6201bcd630d1a)))))) (q (q (q (q (q (w 0x67c330853d0742 0x13c461a859908ee 0x14640288057006e 0x3b42918459018e) (w 0x358c7b8801b0012 0x3d406d8523142a 0x148c281801b0012 0x6e059894e8013)) (q (w 0x24e201bc17905f9 0x19ec01c40518d1a 0x15e33d809e8073 0xa544118beb1855) (w 0x10ec306896a80f7 0xee40848566818f 0x17ac11a85b081af 0x268433b899e81e3))) (q (q (w 0xd940818335085e 0x4ce0f2886681eb 0x4fe47785cf0755 0x25fa04ec09d01e9) (w 0x250a07ac1030592 0x143c6ee409d813a 0x6064a1867b133a 0x16240db85e712fd)) (q (w 0x1aec339883f0cf6 0x18343088a02833f 0x1aec33886b10862 0x1d7418c819f1326) (w 0x20fc49486910fc6 0x67e35d86730b86 0x22343d8870d0435 0x32140f4857b0b22)))) (q (q (q (w 0x133427a84e9102a 0x6de6c6897f0a9a 0x6dc4c984ed0861 0x4fc16841b78d62) (w 0x6dc1e083f1087e 0x23bc41f89290d76 0x265c62f8322836f 0x23bc4948683027e)) (q (w 0x72c0db819e8397 0x1b420e419f907e 0x724433881517ae 0x10b42138c31119a) (w 0x1ecc1f885850cf6 0x464088870d0e6e 0x356c3f187d9087e 0x265c09f824d0d22))) (q (q (w 0x67c30e86330c72 0x24a40c088ef0396 0x250c35d895b117e 0x1a1c04e883f133a) (w 0x305c4cf409d933e 0x46633b80868223 0x19dc49c413f83b2 0x67e2ab8caa8303)) (q (w 0x3b42075c11901d5 0x23f40ef884d161e 0x21d442689af1046 0x6de084821c8233) (w 0x20920e5c9c31b8e 0x72c0f481d98cee 0x1ffa09fc13f0cf6 0x72c0ef81e9095a))))) (q (q (q (q (w 0x72e27a867b087a 0x20a442c806d01d5 0x21c14c88fe8437 0x345c10d8547062e) (w 0x19ec28380df0212 0x270c21e813f0396 0x10f452484f5099a 0x19ec078413f8bce)) (q (w 0x6960d2821c8397 0x86e21e867b09f9 0xe746ea413f827e 0x4fc14cc51f052b) (w 0xa6209fcd0b0a52 0x3c3a14ccd0b0a52 0x16c215dc48700fa 0x9da164c60f0476))) (q (q (w 0x155c3058677010e 0x270c305829902c6 0x147c3058ddc84ef 0x9dc6ee42d19a16) (w 0x9de3058d0b0a3e 0x348c4a98363013d 0x213c33d84fb1392 0x182c13b82d10cee)) (q (w 0x342c28f89c3087a 0x10f40e582778532 0x9ec75b85bc8397 0x1f8c3ec87370f66) (w 0x265c2e7824d0d22 0x106c348427b91de 0x2722168c5cf049a 0x1c23882d10cee)))) (q (q (q (w 0x72c13d800702c6 0x9dc2ed85b10446 0x147c2f389c3087a 0x95a0e5c13f1a16) (w 0x58c33b80870072 0xe600382991386 0x342c28f84291bb9 0x60201cc21b0072)) (q (w 0xe428f8929000e 0x197c21140399a16 0x33b42394087865e 0x3ac2d68065065e) (w 0x441f9813b056a 0x10f42f382c9027e 0x49414c8b1501be 0x87408480390c8e))) (q (q (w 0x2e5463440eb8cf6 0xde44a980eb113a 0x147c4e1884f1342 0x19ec32381251a16) (w 0x10a433b821d0072 0x3ae5ca889a8073 0x25d2021c5470085 0x496270812b01ee)) (q (w 0x42443a85470231 0x13d410e89af01be 0xe429489c3099a 0x4660fc82351a16) (w 0x1b6c035838504fd 0x12940cc8ca50806 0x1e944fb87370aae 0x7ac3d8870d1dfe)))))))) (q (q (q (q (q (q (q (w 0x1e9c50086950726 0x267c4e889731d86 0x3b142c7412b8446 0x288c0f5851f133e) (w 0x342c2948039135e 0x16a42ff8a230256 0x23f434589c70a3e 0x10f42f381f9046a)) (q (w 0x342c2948039135e 0x4fe0db88748257 0x26bc09581638a8e 0x4ae68580390a52) (w 0xd5423985431d05 0x1a5408784490706 0x1e9c5008ce9164e 0x151c0ef855714b2))) (q (q (w 0xc840c588751d86 0x17fc09589510616 0x179c21e80110b52 0x8f429489af1446) (w 0x147c01c899f03f2 0x145a08cc1191a16 0x226c56680438086 0x27941f28d1b12a2)) (q (w 0x25cc51183c1051e 0x10e0f580428257 0x342c2948163135d 0x115c13641818072) (w 0x2d433382e50996 0x39e443185270d06 0x2c3409585a9018e 0x226c00885050c72)))) (q (q (q (w 0x7e411a89c30086 0x10f42f382c912e6 0x46449b875913ca 0x26bc511851f133e) (w 0x10e01c8d0b0a52 0x9429c8bdf0db5 0x1c344fb8b8d163a 0x1a543f787e90eea)) (q (w 0xec41ca85a90bfe 0x27940c0804310ea 0x27444b981eb0eb2 0x8d447e8a23023a) (w 0x179c08c893703f2 0x26bc28f899f087a 0x10e68580390a52 0x16a410e842d010d))) (q (q (w 0x279435d8ca30d62 0x15342ac85571136 0x46449b81f90256 0x267c21e85e70592) (w 0xe429489af0a3e 0x21e00889c31a16 0x1ec4224870d1e2d 0x77c2a3858f07ce)) (q (w 0x4fc4cf811d0bce 0x10f40218951010e 0x26bc28f8119126e 0x342c01c8a230a52) (w 0x1ec40f48afa8087 0x13d44118afd0e1a 0x7e411a88fd0086 0x267c08c8937023a))))) (q (q (q (q (w 0x288c29489af0a3e 0x26bc0b18d0b0072 0x10e68585290072 0x10f40218a4913c5) (w 0xd0a021c0390bce 0xe602180390852 0x7ac021cd0d135d 0x21e4e1884d12a2)) (q (w 0x8fc0a88f89138d 0x213401c89dd11fa 0x147c4cf80431386 0x14c434740b59a16) (w 0x30c0d384270d8e 0x4ec49b80b5063a 0x285c4f281bd0212 0x1ec586817d043a))) (q (q (w 0x29c10f8077074a 0x72401c8011001a 0x7a44118589010e 0x77c43a81d51136) (w 0x267c4e1884d0086 0x2a203dcd0b0a3e 0x24da054c2fd025a 0x4ec4e389e502a2)) (q (w 0xb5c2ee88fd1cf2 0x322c23982750296 0x1dc03d84df08ae 0x4405480a7043e) (w 0x72401c89dd087a 0x226c0f48823010e 0x10c0ef887503aa 0x147c4cf89c3109a)))) (q (q (q (w 0x77c43a82bf1a16 0x1ee4e1884d0086 0x8fc13882bf1751 0x2b2c2d48033057a) (w 0x6dc21e8d0b08da 0x155c26d81c0810f 0xbac7ca40a98a9a 0x1cfc1138c6d0652)) (q (w 0x40426785410dba 0x2a4655858f0096 0x9c42e6809303fa 0x27dc54d89d112e6) (w 0x1c343d8819b0e06 0x19fc4f18531138e 0x39c03281550e0a 0x13240e34093909a))) (q (q (w 0x15344f2816d114a 0x2dac26a8d65033e 0x364608889b0126 0x9f4086853f019e) (w 0x1c0c4fb80110062 0x278c298870d0f62 0x19403d81550cfe 0x2774043887501ce)) (q (w 0x8744e1884d0072 0x2f840e78b6a8063 0x1dcc0188951071e 0x1ec07381550e16) (w 0x2134043887500ca 0xc601c89dd1386 0x24dc1c1811d1661 0x49417f8ba905ea)))))) (q (q (q (q (q (w 0x2dac03e8089046a 0x213401c89dd11fa 0x24e032807b1386 0x82c06081911d65) (w 0x1dcc38386fb0f5a 0x135417d876f0ee2 0x63c37e8eb28153 0x30205ac4d50326)) (q (w 0x115438481950df6 0x2a40e780b502aa 0xdea054c2fb09aa 0x46c3d680b58336) (w 0x9fc11880e50e6a 0x1a2c4e385cd002e 0x150c17a83710446 0x9c442689d112e6))) (q (q (w 0x306067895105f6 0x2f5c0aa8eff0169 0x1dbc3b987070f5a 0x33c060838317c2) (w 0x208c041807712ea 0x25cc4a880930152 0x21d4032807b13a2 0x27744e1884d010e)) (q (w 0x2792041c0310072 0x194413f40939ab2 0x173411185930d2a 0x278c4e383370a8e) (w 0x2a624e868b0316 0x2f2c4e38fa71f21 0x5543818795126e 0x270c42680650cde)))) (q (q (q (w 0xe0c05440b580f6 0x8044ba80f70a86 0x2d4190818b00be 0x1c3450087330f62) (w 0x19bc0aa87050e12 0x21d4032807b0022 0x27744e1884d010e 0x17e04180310072)) (q (w 0x11c42f582350b59 0xc621e803100be 0xc402fcd63133d 0xc840c583548063) (w 0xc601880428107 0x1e940808bd70079 0x91c56784110e06 0x10c4e889730aae))) (q (q (w 0x21d447e868713ca 0x267c34589c70616 0x1ec01884f90d1a 0xe44ee89c3109a) (w 0x3841bd40878022 0x1e946c58bd70336 0x2d637580a98e06 0x117c19a40c1849a)) (q (w 0x3dc17e40c38212 0x31e01c8bb709ba 0x3062e680b90181 0x2a2067c0f70439) (w 0x14544f288751f4e 0x116c1248a350d06 0x14bc0678975007e 0x21344b9843d0bba))))) (q (q (q (q (w 0x21c49b807b13a2 0x4427c88fd1386 0x2a601c89dd0062 0x271c06180c110e9) (w 0xe44ee811d0152 0x1ec4e8884d12e6 0x23f44e18087126e 0x17c018801109f2)) (q (w 0x1ec414e40878086 0x1c342a780a98ee6 0x53c50488750e16 0x28f410e80df0212) (w 0x1ec4e88973023a 0x21c4a8803913ba 0x34344d78d63133e 0x278a060c9c3109a))) (q (q (w 0x23f434e88750442 0x8d419881090bfe 0x16b410e85a90d9a 0x119c06089370d0e) (w 0x10f422d89c70a02 0x21c4a8803913ba 0x270c4268d0d135e 0x30600884650892)) (q (w 0x11e464d86070419 0x151c1ca82210826 0x5c34f806b13c6 0x27444b982230b4a) (w 0x254417d85c3135e 0xaaa061c33313ba 0xd4c1fc80cf8336 0x1dcc08987070f5a)))) (q (q (q (w 0xe0c5f08b230ede 0x17ac47e82fb0186 0x277403d89d112e6 0x267c04389510072) (w 0x213468689af1ac6 0x42443a80df1386 0xcc42d640c3843a 0x9e41c3824e81b3)) (q (w 0x1cdc4028be1029e 0x1ac3ea87750e1a 0x88c2ff80170cb6 0x278c06c805b0d3e) (w 0x25cc17d85cd0826 0x26bc4a889dd13a2 0x16e084887501be 0x3c4157849f0c35))) (q (q (w 0x3e4206cc039087a 0x271c34589371ca6 0x36447e82fb00b6 0x8740618473099a) (w 0x213401c89dd087a 0x2544018807b1386 0x267c68689af010e 0x10f428080c11ac6)) (q (w 0x21e7c889c680b7 0x93405c811d0169 0x23f44e88973126e 0xd8c47e85cd109a) (w 0x1dcc3d8829d12a2 0x28f4222870b0e1a 0x25cc49b811d1b16 0xa4205ac84d13a2))))))) (q (q (q (q (q (q (w 0xf743118e850ac2 0xe1c34f85ff0caa 0x20145f0819b13c6 0x1dcc3d88b47081a) (w 0x1c2c38689f70fa2 0x27444b987030e12 0x27744a882fb0b9a 0x8b41c38e808183)) (q (w 0x1dcc39a880517c2 0x33a061c2fb0b9a 0x1b6c39080c30f5a 0x53c1fc811306a6) (w 0x23f44a880c117ae 0x2d419e83590316 0x25d47c4803f138e 0x3dc197832d10ea))) (q (q (w 0x168c06f81090216 0x16c03d89d112e6 0x358c4cf89c3109a 0x10c10e803913ba) (w 0xfe477f81ee80b7 0x3061a1805a816b 0x3d72061c0e91411 0x30c2248275099a)) (q (w 0x10c074803100f6 0x30e4e1884d00b6 0x18c452386cd1d99 0x24dc44d82611c9e) (w 0x30c087811d022e 0x270c42680390022 0xafc4ba80430b12 0x1a72061c0210182)))) (q (q (q (w 0x2c41fb8ac9034a 0x443668ecd1bf2 0x10c2c480310072 0x226c1ae86870182) (w 0x43c08e8117126e 0x2c628589c3109a 0x11243d888ad04e9 0x2c40128a090e1a)) (q (w 0x3a4018807b0186 0x10c4e1884d00b6 0x2c601082bf12ea 0xe64681891713c9) (w 0xbac1798951141e 0x2ccc63680170e06 0x173403582270e9a 0x27440c280b111fa))) (q (q (w 0x10c074869300f6 0x14c44e3803913ba 0x270c42680c100b6 0x1ec43a1804a802f) (w 0x1c341cb838b05d6 0x89c5eb874d18da 0x25cc47e85cd00d6 0x2c642680e913a2)) (q (w 0x1ec42c884cd0649 0x1ec381870d13ee 0x2c7a061c0430062 0x25441ae831d07d2) (w 0xfaa067c383071e 0x29141df8951012a 0x2d3c1898d2b13ca 0x13340bb837306ee))))) (q (q (q (q (w 0x12c2c885370e22 0x1eb43b68197033a 0x1d4454d8a0f0e26 0x208c06783290e96) (w 0x24dc013802300d2 0x5040aa889b021e 0x440618daf029e 0xc44e88973087a)) (q (w 0x142c07480030d26 0x5c43a80b10bd6 0x21340608531138e 0x277403d805b0086) (w 0xca2001c9c30072 0x88c54d879502be 0x27f42d687050e06 0x1a1c49b811d1b16))) (q (q (w 0x5e4f289d10802 0x362c385870d0151 0x25cc4a883510047 0x9e4ee80e913a2) (w 0x362c47e81570e05 0x5c49b85eb023a 0xe421e80270d0e 0x14c44e380e900f6)) (q (w 0x15544e1884d00b6 0x155c4f285590a9e 0x9e06080430006 0xb9c26f80bd1045) (w 0x17ac14482bb0936 0x23f405283a50b26 0x93437c849309a2 0xd1c6298121048a)))) (q (q (q (w 0xdb408e89fd0792 0x25cc21e8011126e 0x4010803113a2 0x153c2aa8531138e) (w 0x226c2a68ae1057e 0x1bec38187950ab2 0xa9c38687b10e12 0x1dcc03d87051536)) (q (w 0x21d468189510e16 0xc2ab89e5004e 0xe44ee80430182 0x16c4e1884d01d2) (w 0x408e8d208003 0x340c4a88687126e 0x155c4f2802710ea 0x3a406080430006))) (q (q (w 0x17c02d89c3109a 0x5c2f588fc8003 0xd1c0d88003849a 0x340c49b814310ea) (w 0x14c44e3843d0d0e 0x1c0c3ca80c100b6 0x10c6b1899f029e 0x1ec08789c3109a)) (q (w 0x1c3c0ba401793ca 0xf0c02e8c5301aa 0x28f44fe8023116e 0x1c0c4fb84150f2a) (w 0x2a6c3858773054e 0x114010c14f0e0a 0x271c087801712a2 0x358c4cf80c10a62)))))) (q (q (q (q (q (w 0x1ec02d80430002 0x25cc4e1884d13a2 0x27dc6e9803913ba 0x10c03d814f0e06) (w 0x270c4268d63133e 0x37b42a54017821e 0x1e9436f8e050ff2 0x187c3c8851119d2)) (q (w 0x5a011ca3d0aae 0x19bc0a740178cde 0x270c426870300f6 0x11608e8350804f) (w 0x21346b1899f004e 0xda441140279386 0x3b346b289370526 0x279436685571a46))) (q (q (w 0x10c2c48011004e 0x14c44e3803913ba 0x213402d8d63133e 0x25443d280171386) (w 0x19bc16e40278182 0x358c4cf80271136 0x9e4e1884d0e06 0x2f840e7811b026d)) (q (w 0x39c1c7814f02aa 0x25cc4a8802710ea 0x2134000805b00f6 0x27746b1899f1386) (w 0x9e381876b0072 0x1760258e87029d 0x24dc34389e50aae 0x27444b980e70282)))) (q (q (q (w 0x2134000805b00f6 0x10c6b1899f1386 0x1e94381803913ba 0x2ac170889a80bf) (w 0x3e0c01182fd022e 0x12a41038533074a 0x164441184cf06d6 0x27942ab858f1aca)) (q (w 0x21d415f8d030766 0x25cc3d2802700be 0x1a4c018807b13a2 0x271c01c89dd0086) (w 0x2134060805b0a62 0x5c6b1899f1386 0x27746818092802f 0x1a1c0494027941e))) (q (q (w 0xa02fc11d126e 0x24dc0fd83470ab2 0x17c7cb89e50d0e 0x10f4013887501ce) (w 0xe44ee804300f6 0x30402d8531138e 0x358c4cf89c3109a 0xe00b8a0f0f2a)) (q (w 0x267c00b8f971d85 0x82013c0431ac6 0x9c49b40218cde 0x1ec4e889730042) (w 0xe44ee80430002 0x267c0608531138e 0x16c00189511ac6 0x114010c9c3109a))))) (q (q (q (q (w 0x270c4268d63133e 0x37b456e8772804f 0x155c02fc61f1e12 0x3a1c36d802713ca) (w 0x2544010811b0226 0x25cc00b8a0f0006 0x10c000807b13a2 0x14c44e3803913ba)) (q (w 0x30402d8d63133e 0x11f2001c9c3109a 0x226c73c849313d6 0x465286dd022e) (w 0x16c29889c70202 0x21344e889730182 0x10c6b1899f1386 0x153428880030a9a))) (q (q (w 0x5e6b1899f0006 0x279400b80450829 0x1ec4e8895100be 0x1b74507803913ba) (w 0x25cc0008ca50db6 0x14c44e389f70202 0xc2a680c100b6 0x21340218d63133e)) (q (w 0x2d3c4f240179386 0x86507854d13ba 0x1ec4386814106a1 0x8468188750096) (w 0x40465286dd002e 0x1ec4e8897313ee 0xe44ee80430002 0x30402d8531138e)))) (q (q (q (w 0x358c4cf89c3109a 0x17200bc0030a9a 0x25cc681887501ce 0x4060805b13a2) (w 0x277400b87a50e06 0x21346b1899f0072 0x10c001854d1386 0x38c36a402180f6)) (q (w 0x39e444d82dd078a 0x103443a838d0952 0x3bfc17d818317c2 0x359441189d112e6) (w 0xe92013c9510a9a 0x614254854b0a66 0x12a022c6930072 0x21d40738f111d0e))) (q (q (w 0x23f413a84bf008a 0x25cc0108951004e 0x16c000803113a2 0x163c381876b0182) (w 0x13346b288231c0a 0x5c3d28591099e 0x358c4cf89c3109a 0x2774001854d00f6)) (q (w 0x872000c0430072 0x540068045021a 0x564e18ce3097e 0xb841ee86cd1ec5) (w 0x8c05782e7021e 0x21d415f80451916 0x9d447e80b50096 0x44f28583002a))))))))) (q (q (q (q (q (q (q (q (w 0x164441184cd099e 0x1f342c78e051aca 0x153400b87030f4a 0x267c29889c70006) (w 0x162406086931ac6 0x1ec018805b0086 0x27744b9884d13a2 0x23b2000c0391386)) (q (w 0x10da001c8fd061a 0x4140d7401584ce 0xee43504017812e 0x1b0c26940218d7e) (w 0x8c33d8f468047 0x9e33d898d1a1a 0x8a018c67b1319 0x12e43d04023804e))) (q (q (w 0x5f40bc858112ea 0x2592013c1bd038a 0x11ac4ba40439172 0x236472783a30a12) (w 0x125a022c3591c7e 0x1160228e61020a 0x17610c868d107d 0xa02fc50d0005)) (q (w 0x117c19d40698516 0x24e11a800280f7 0x57204ac0ef066d 0x3044c640a58d82) (w 0x2a64f1867d137a 0xd9419a40af885e 0x2d633b82e28163 0x2ba05ec9c31319)))) (q (q (q (w 0x2c421782e30cee 0x24ac0e58980815f 0x44de40b19366 0x304c000898c8183) (w 0x1e603c80028187 0x19ec057c103015d 0x3561438002819f 0xa018c031015d)) (q (w 0x33c7a340d9957e 0xc605780311386 0x297c2be85791c1d 0x26944fc851f018e) (w 0x33e1ce867b0cf2 0x11644fc845d042d 0x7040538eac81c7 0x22cc07e40e7838a))) (q (q (w 0x56c0948131003e 0x3be33b831681d3 0x3c60ee81cd1055 0x3c6078832b1051) (w 0x2b3444781d31081 0x78403f880081fb 0x1ffa080c8531112 0x7340eb801f00fe)) (q (w 0x33e40b781290202 0x14ac08181c902d2 0x14ac72f401f86b6 0x7e1ad801f0206) (w 0x1fe10082b907e5 0xa7c1ad81c916e5 0x78c1ad80e9003e 0x39ec00f81850292))))) (q (q (q (q (w 0xd6c00f829f0392 0x7c0ed89ae803f 0x2222074c12f1136 0x2d2080c7d703b6) (w 0x3a409a81db073a 0x13940748451003e 0x4bc09881290202 0xcc19b40e9803e)) (q (w 0xd6c0e480ff02ca 0x2cf43eb403381d2 0xd6c14f816500fe 0x2602080c14903c6) (w 0x205c1ad8165011a 0xcc080886903c2 0x40c00f81c901d2 0x2192019c01f111e))) (q (q (w 0x5940f2802f011a 0x3a401981030392 0x3ec05a402f86b6 0x2b4013408d805e) (w 0x226c411807f07ee 0x78c29084c1011a 0x5940f6801f0292 0xcc08181c902d2)) (q (w 0xbc343835b01d2 0x3ec6ed82e2804f 0x9c0e681db10d2 0x36c41f401f803e) (w 0x6c40e980fd0432 0x145444e4027803e 0x33ba013c0270cee 0xcdc1fb8c650276)))) (q (q (q (w 0x80c2608e410a0e 0x3b4a017c1850212 0x6f400c81a109de 0xb3c1a7805306be) (w 0xbc0134033814e 0x26bc0f5884c804f 0x6a2017c01f004e 0xf4c27184ef09e6)) (q (w 0x2b4082809719b2 0x25c24c80c480a7 0x38c402281050912 0xfdc05682cf1cc2) (w 0x1fc46c84c080ff 0x226c0e9884c80ff 0x724017807f011b 0x213203fc01f004e))) (q (q (w 0x208a04bc027003e 0x1fc05ac09703ce 0x9c05a407f804e 0x19ac04d8ed2816b) (w 0x105c1f983690402 0x31627b88d9014e 0xb3c65e809b10c5 0xd541af804504d6)) (q (w 0x3a606284f70d16 0xe8c11c850912e9 0x3a407dc3f707e6 0x3ea062c8d9018a) (w 0x14c4ba40e991b2 0x1141358d13167a 0xcfc074868b06aa 0x82419a4045818a)))))) (q (q (q (q (q (w 0xce1aa82010066 0x30b459b82b30665 0xfdc1f983a3098e 0x29c1808e310066) (w 0x226c46c8045001a 0x1fc05a809703a6 0x9e0e48027005e 0xbe43a81dd1099)) (q (w 0x21b44338677008d 0x1a34017831503ba 0x9e00f80270d16 0x1a34019c00710cd) (w 0x19dc017404590ee 0xbc0ee8045003e 0x7c017805d003e 0x863098020808b))) (q (q (w 0x11e00f805d1099 0x84084830f01ad 0x1a7a010c0450392 0x2dbc69883a50c2a) (w 0x4ec1dc8109168a 0xda029c0d707e6 0xc9c19c81ab006a 0xd602983b9067e)) (q (w 0x8401a86bf0985 0x8600880450392 0x26420b81b90359 0x13dc1fb83f30746) (w 0x26c65e82a2806b 0x29c335841716da 0x5c4ba8e6101ce 0x19aa01bc03509ee)))) (q (q (q (w 0x19c05683d30136 0x6aa029c4f70746 0xdc02ec17901e6 0xd6411803500a6) (w 0x6201bc1090355 0x141a029c13b06be 0x6bc04d80530866 0x5c01b817d0212)) (q (w 0x4240d7401780ba 0x5e00b83f30132 0xf4c0d1834d0379 0xed41d183f3015a) (w 0x70c1a581be806f 0x11401b801680a7 0xd40ec81c9004e 0x11c0f380450392))) (q (q (w 0x5e01082050042 0xe0428384431a01 0x1140e483a90212 0x100434380210d92) (w 0x29c0294035802e 0xe9417e817d0ada 0xea401a84ef0352 0x7240848e4105de)) (q (w 0x9c00b86c9008a 0x5e20086870042 0x8400b81d91045 0x26c200bc04703ce) (w 0x8633b8981019e 0x26ba013c3b90d3d 0x11c0f580170042 0x5c33b808c802f))))) (q (q (q (q (w 0x36c4464021803e 0x74c010889d000e 0x3f4078808d008e 0x226a00bc01f002e) (w 0x2274346888d000e 0x26cc0048990803f 0xd600389288043 0x218a01bc0110865)) (q (w 0x1234240878b000e 0x3b8a022c011090e 0xdc02287af1ac2 0x44240848d090e) (w 0x1162f68002806f 0x1882023c4f108a5 0x14a45ae40538b8a 0x19e1e6813880bb))) (q (q (w 0xa031c61f00c5 0x8bc001407f8622 0x25e18f8002811b 0xa04cc5e90005) (w 0x178c00140ad8bd6 0x3162f28002816b 0xa067c35d0005 0xc2400140d786c6)) (q (w 0x39e183800281b7 0xa047c08f0005 0x21400140918122 0x2060408002810b) (w 0xa03ac0750005 0x8cc001407d80fa 0x3c61ac800281d3 0xa079c25b0005)))) (q (q (q (w 0x97c00140fb84ba 0x406131800281fb 0xa044c0890005 0xd9c001410584c2) (w 0x44e1418002821b 0xa08cc2810005 0xa14001411b8512 0x48613882408007)) (q (w 0x17ba092c27106e1 0x7ac139412984e2 0xde33b80368257 0x25d2096c0970235) (w 0x35c04f4037806e 0x4c60f58c76825f 0x4b209ace051c25 0x35c211412d819e))) (q (q (w 0x25fc0038304826f 0x33402780c88273 0x1ee084807a809f 0x1702064c007109d) (w 0xcea066c45b0202 0xcda07fc0ff01d2 0x3abc06a413f8126 0x142c14a414180d2)) (q (w 0x144c25885108287 0x54601c898e8297 0x35c199415586de 0x7401b4157885e) (w 0x2812009c0130032 0x14a42cd40198ade 0x15cc2b58012803b 0xcca00ec05d003a))))))) (q (q (q (q (q (q (w 0x17607883b7011a 0x3e20adcf2308f9 0x2ac1d240f98552 0x13e02780cb0136) (w 0x8a204dc2ff1d79 0xf241a240ab83ca 0x32e08e8e6f028e 0xa0aec1df0335)) (q (w 0x3f408d40038202 0x164205ac0b501b6 0x66c1ef84cf0aaa 0x51a055c1e50156) (w 0x2b8a0a3c73d000a 0x1bc40f415f8bba 0xe2401582d3059a 0x8dc1fe83930e46))) (q (q (w 0xbec73a81eb0262 0x1f8c39b870d0eea 0x1f7c3e887e10f5a 0x23e2037c5d70d22) (w 0x133c2688bc91c66 0x1ac0158be48263 0x251c05788428057 0x1d404082fc815f)) (q (w 0x20633d80ee80eb 0x64c680011e8d 0x347460e80e30e2d 0x2632071c51f13f2) (w 0x3064e385c50182 0x4a077c5790025 0x4a0b1c4e309de 0x1afc05f80710032)))) (q (q (q (w 0x41c69e80368033 0x2fe00880e280e3 0x38e2b4856f05a9 0x38aa05fc0bf1319) (w 0x4b418d80f307c2 0x25c02284f5011e 0x285a067c011019e 0x4450f41078022)) (q (w 0x5960088484825b 0x2b5a0b4c011153d 0x44273416d8022 0x5de00883f282eb) (w 0x35e20bcc0110a75 0x44190417d8022 0x29600880a48303 0x20a0bfc01102fd))) (q (q (w 0x4459240838022 0x536036814c8023 0x6628e80e30031 0x7cc03f81070849) (w 0xf344fe40e3825a 0x60e3468926825b 0x1a20c2c1d11109 0x3062034c11304de)) (q (w 0x112c02141138046 0x11c0fa418f8aae 0x64e374840e8323 0x46a0cac6bf1869) (w 0x25420cbc47717ee 0xf720ccc9e30046 0xbec30f811f1dfa 0x67626f8012823f))))) (q (q (q (q (w 0x226044807d006d 0x67e4c880391381 0x686237805508c5 0x27220d1c2a91cd9) (w 0xcc43b41a586ae 0x27604e89a28067 0x69e49486851275 0x37ac60580190559)) (q (w 0x6ae1fd89e68353 0x6b64c986851365 0x24e20d7c0071361 0x22c4a94035806a) (w 0x270434289948363 0x261400481a48373 0x6fe606814e837b 0x3e120c8cb0d0321))) (q (q (w 0x13ac0ce41c18afa 0x70e23d8998833b 0x5f40ce80e71699 0x39e0478b0d03e2) (w 0x5f64a080231301 0xdfa010c6850041 0x1dc027415582aa 0x6740b48731006e)) (q (w 0x3be2be80ee82d3 0x7164bf86851321 0x4a000c67b0001 0x351a0e3cb451972) (w 0x136204cc0930132 0x187c70c41c98002 0x73600084828397 0x724171800701e9)))) (q (q (q (w 0x130c09940f58002 0x1a8c1e686cd081a 0x9a099c0010b12 0x3d405e40278002) (w 0x24e41bf8072817b 0x42434688770d12 0x2f44278039176e 0x44d081ab13aa)) (q (w 0xa5c4ef40f5931e 0x263c0aa80390d22 0x1d6401a868b034a 0x142c05e884f0aae) (w 0x1a0c0d241cf81ea 0x756343803483a7 0x263c0ebc0ad1595 0x263a0ecc0010126))) (q (q (w 0x3e20edc1a51f12 0xf241cd82430262 0x2c7420a80ab0446 0xcec73a83cf004a) (w 0x1cdc4fb87ad0fa2 0x37c3ba875d0e1a 0x1f8c3ec87e10fbe 0x4941c18691187a)) (q (w 0x76464785d705f6 0x27544bb833d023a 0x2f442781eb0802 0x40a889df01ea) (w 0x142c0e789e703aa 0x244c740ab81ea 0x3d605589b11342 0x3e630f84190d21)))))) (q (q (q (q (q (w 0x5444ef81db0b96 0x404980f50a16 0xcc0c8898e8263 0x27dc66480cb113a) (w 0x1f643ba875d0e1a 0x25dc2e586910fc6 0x279c28589b113aa 0x5444ef803383a6)) (q (w 0x2f4427813113ce 0x32e07a850b0156 0x2fcc1a4804d0979 0x4741e684191a82) (w 0xbec39b802b0eba 0x175c34887e30e1a 0xac01989e68057 0x2ac065815113be))) (q (q (w 0x2f442780f50a16 0x30f40828cde8057 0xe0c06f83790816 0x5c078805f027e) (w 0x55434887e30eea 0x142c01580350d16 0x405e884f01ea 0x1964669811e8067)) (q (w 0xbec1ee861f0562 0xe44ef8be1191a 0x283c3e88033131e 0x1f643ef87750f66) (w 0x6940aa86910fc6 0xac01a868b002e 0x25dc2d180f50a16 0x42419c402b8002)))) (q (q (q (w 0x277c2eb81ca8067 0x26840d581510582 0x1364d0805103b2 0x27c0c582691271) (w 0x4bc2eb86910fb2 0x442789530a16 0x3e24197821c80a3 0x277c04f8051034a)) (q (w 0xac4a9850b02a2 0x263c00080bd009a 0x116403e84748057 0x10f4063851f015a) (w 0x264015404d8002 0x3e44c240518002 0x1c0e286891e8a 0x250202fc04d1316))) (q (q (w 0xac028805f02ae 0x146000804d0126 0x60a02fcb2f1f25 0x5ea026c04d00a2) (w 0xac026809303ae 0x4247404d8002 0x2f46b1883c80a3 0x49428a88648127)) (q (w 0x261c19e840100e6 0x1b042a440738002 0x1a245b880731282 0x182c01c819f0162) (w 0xcf434285a30032 0x1cc0e240198002 0x2712039c0071ac6 0x2662eb85cf0d12))))) (q (q (q (q (w 0x91a019c0010065 0xcf4491824b04ca 0x2ae0008338813f 0x27c056c6891309) (w 0x21940ef815d17ae 0x1eb43ec80330163 0x71421789870fc2 0x1f8c3868d63000e)) (q (w 0xce00080990d22 0x1c40e3813d0381 0x2c40008109092a 0x584083881303fa) (w 0x222c01982230476 0x261c4a081d1085e 0x1cdc3d68d63038a 0x1f643f0801b0e1a))) (q (q (w 0x1c34880730fc6 0xce00080190132 0x1a4401d86890379 0x358c4c5898102fa) (w 0x6404c80330042 0x13401580bd0126 0x646b181828033 0x13440d181668033)) (q (w 0x364c56a8c8f07ba 0x1dd400b82fb0a6a 0x1f443ec8a0f0fc6 0x430f86910fbe) (w 0xe40bd802a8043 0xbec09940338032 0xe6003899d0116 0x253201dc001036d)))) (q (q (q (w 0x54c13f80050092 0x141c197817e800b 0x140328ef50026 0x584050881503fa) (w 0x1494111823d020e 0x6947c485dd02be 0x77c0cd8bd7013e 0xe4217803b10ce)) (q (w 0x256c0e181d1111a 0x1f8c39b870d0eea 0x1f843d687d9141e 0xcc4ce85d70d22) (w 0x1c00c883f009a 0x421e80bd0056 0x153420f855c800b 0x43c0418b4f00b2))) (q (q (w 0xdc0ef8815029e 0x37c07b886702c2 0xc2c0c08223047a 0x8404584a1093a) (w 0x1c342d1868b034a 0x1f6450787e30e6e 0xcc4ce85d70d22 0x1c00c883f009a)) (q (w 0x435180bd0056 0xd4002817a8043 0x1601580190042 0xe441e48bd7028d) (w 0x2c7473a886706ea 0x7ac17d8515191e 0x1dd44ad808b024a 0x175c34887e30e1a)))))))) (q (q (q (q (q (q (w 0x419e8007107e 0x26740e184b30043 0x268c05e804d0066 0x640158007000a) (w 0x144d181d50002 0x1600c802b000e 0x144c98d0d02f5 0x1601580070032)) (q (w 0xcd200cc00102ad 0x16c4c6402b8002 0x1600080050067 0xa8438585450051) (w 0xa60f5811d1b16 0x135a002c6770009 0x35c03d40398002 0x14019403b8002))) (q (q (w 0x52c4f740058002 0x1d7c36a8cc517be 0xce08e833d1246 0x12601b80850281) (w 0x35407d81650665 0x592026c00100f2 0x21407f80d501fa 0x25402680370092)) (q (w 0x40dd40498002 0x1660008332809b 0x62a02dc001066d 0x419d40658002) (w 0x1ce000810880e3 0xcb203cc00101ed 0x4085407b8002 0x216000832e8107)))) (q (q (q (w 0xee2045c001085d 0x415c40938002 0x2660008164812b 0x127204fc0010929) (w 0x425340a18002 0x2f600081888163 0x12ca063c0010735 0x425b40cb8002)) (q (w 0x2e000800a81ab 0x11aa07ac001030d 0x426940f78002 0x3f600084dc81f3) (w 0x5d207fc0010985 0x40bc41098002 0x47e00083e28217 0xdea098c0010a85))) (q (q (w 0x416341338002 0x5060008316827f 0xef2052c0010149 0x418541478002) (w 0x53e00085148297 0x49a081c0010205 0x422f41278002 0x436000810c82a3)) (q (w 0x3a206bc00101ad 0x400b40e98002 0x3c600080f0802f 0x4ba046c0010119) (w 0x409b412f8002 0x176000805c826f 0x1ba057c001015d 0x54401540018002))))) (q (q (q (q (w 0x13c0538ae68057 0x58c7c18037027a 0x27c03a8be70126 0x82a027c1ff0ae2) (w 0x214001406f8e1a 0x2f428180370112 0x140e48e168007 0x304a03ac0050222)) (q (w 0x27e00280858cee 0x114400281d10455 0x263209ec005014f 0x4545df8703037e) (w 0x7ac09e89371136 0x4f60c28920822b 0x45449481d11119 0x146db8075027a))) (q (q (w 0x147c52f803680eb 0x1450140fd81fa 0x1e407780fc822b 0x260a077c70113f2) (w 0x2fc0778679000a 0x1d6002811100ea 0x2fe09880f7006d 0x1e603c8083006d)) (q (w 0x3de04180e900b5 0x2fa03ac68d00e9 0x3ce07981050132 0x3c402e817706aa) (w 0x1403a811080bb 0x103405d815280eb 0xeec3b587030b22 0x2ee0f583cd177e)))) (q (q (q (w 0x5440f981070841 0x1a7c360861881fb 0x416002808b01f2 0x35c0458059011a) (w 0x36606b80d880b3 0x35c03f808d0231 0x25c360813680ff 0x23408341198116)) (q (w 0x1c200cc0190232 0x19e4057407181d2 0x4de0028401015f 0x29e002868d014d) (w 0x234363809701f9 0x35c43b803b01c6 0x234034403b81aa 0x2192034c3ed020e))) (q (q (w 0xee06b803b029e 0x2b44b284b50029 0x260c4c58979007e 0x20c0384015800a) (w 0x57400a8037806e 0x283c3d689871316 0x1a443ec87e10f66 0x22c00c813112f2)) (q (w 0x3bc01d81df022a 0x1a3449180d70d46 0x1403a8137014e 0x1cc01540158cee) (w 0xde09880368057 0x5600280151aed 0x1d420080f5015d 0x146bb8005002a)))))) (q (q (q (q (q (w 0x1f408080d8802b 0x46402280688077 0x305a034c0d7012e 0xaa00ac005002a) (w 0x54054402b81ae 0x46c16d810a80e3 0x25c06b8045011e 0x162041c1190d82)) (q (w 0x1c44cf898d13f2 0x213407a801500ea 0x1d40188015135e 0x1c0404015800a) (w 0xbb202cc005137a 0x14b40e64071821a 0x5403ac007131a 0x540a08007109a))) (q (q (w 0x5402c867d0103 0x254433e81b0811b 0x142c0468d23128e 0x47a046c005002a) (w 0x2632047c0b50132 0x1c4e3808f0122 0x213400a8071011a 0xbdc00a8141000e)) (q (w 0x16433e80150282 0x1d640d8408d802a 0x12bc3a4408f8a16 0x16441818e050abe) (w 0xaa416583bb0dc2 0xf340f580670176 0x27444a88e5311a2 0x47419e89230aae)))) (q (q (q (w 0x19c33b808e80cf 0x10d2033c015011a 0x144fa408d800a 0x199c08d4097800e) (w 0x42c01b869f00fa 0x3ca053c0450132 0x11a428340a981e2 0x1f40448079017a)) (q (w 0x11405380db0236 0x2a4078898d0113 0x25c4ee89e3126e 0x19dc033c01500ce) (w 0x19e00280671826 0x1dac381844710e9 0x53c0f58441079a 0x4944a889e3177e))) (q (q (w 0x52419e808f023a 0x29e0028cfa811f 0x482056c613004d 0x14056800f801e) (w 0x122a049c0930156 0xb145778c9b078e 0x155c1c1809907ea 0x4ac7b9809983d6)) (q (w 0x1c4b989d10aae 0x326a007c005001e 0x155c178839107ea 0xe1c31540ad83d6) (w 0x1cf2057caef089e 0x2aa05ac3d1078e 0x21d40958099001e 0x27444b985570126))))) (q (q (w 0xba45c3400f800e 0x15041c386290e7a 0x7ac2ab854507ea 0x2b40f58557015e) (w 0x21d409580ad016a 0x25cc2ab800f00e6 0x1c112800713a2 0x29c0038937002a)) (w 0x1c4a9400f802a 0x3c17b409392a2 0x2040478093014e 0x3e04f8067002a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,20771641885507841358019212490098155545),(1,574474001664397957472298500136),(2,229),(3,16979533911),(4,15101255881),(5,2435096330065307287556),(7,1008911878171000929),(8,9445881516149313994911),(9,14631420108),(10,15033426006),(11,12281454625),(12,1139543209829195816),(13,16107044928),(14,1153061707440529568),(15,100615918157854),(16,42041176277768064669406035339274281001),(17,16980385985),(18,1261025489527685125),(19,16980476061),(20,10323037385189537927884459151956447897041645019156),(21,12953296936),(22,16980181079),(23,702645112807104545),(24,1581209),(25,8052963457331545359738197434744836),(26,963870384137904182),(27,103366442139688),(28,1843353),(29,8892371085555798171688),(30,479136350120297425260026517543042636890116),(32,232759023920552554471440326663),(33,4685981958111746572358),(34,132506789158952),(35,123709689569481),(36,76473118208637894533521448),(37,8276094662233603991441753449431069),(38,106115422740637),(39,345768926495375619724195680673179284676648),(40,1769629),(41,13208377720165559361615),(42,8560262142083443753095),(43,9298122889585092427897),(44,6711599128),(45,12349374612),(46,1139511321710215208),(47,8194885799887981708993057331085341),(48,70125667467947569279205511),(49,38387564200831633154367513),(50,12953526455),(52,626470506145441804053315313704),(55,15975173124349917036561),(56,101710664368152),(57,1286293),(58,16979796055),(60,1220742),(61,12685090965),(62,110510113611816),(63,869289846979493928),(65,9335137979321101197352),(66,1867901),(67,8456700006),(68,9335137979320497389608),(69,16980123837),(70,991319),(72,110511187370024),(73,105561438478400),(74,12349448340),(75,8322490455),(77,111225344864159682557124625),(78,963839597006733376),(79,125),(80,139101174423700),(82,1139543209829400736),(83,2064508),(84,139100503203880),(85,12617810068),(88,140204713058477),(89,16107708528),(91,1080932088410931287),(92,3837386685925652897799),(95,12617973894),(96,126451891183721),(97,1024120),(98,128108608430120),(99,37480611392548597035008028),(100,684615321202122776),(101,17114833089),(102,8781695141206379520040),(103,633901773564441299211911307304),(104,28412155085388391460806675),(105,4685765761687045275670),(107,12953526312),(109,132503030849576),(110,2150098845719558013830939430526982),(115,631425892009941841787441258536),(116,11074052136),(117,5829743150421431033881),(118,15101173961),(120,12416639016),(122,1026874047126118425),(123,12349120552),(124,17181941953),(125,96218475716648),(127,17181941917),(128,127004801294376),(129,1253525),(130,139101912703148),(132,1148557009375445151),(133,17181941934),(136,15302574166),(137,123708011118693),(141,8560118009300832550952),(144,1026915284114505769),(145,239480747976776573400703100599740962307555846994993174),(146,864792845495762985),(147,72543518999067345888116881),(148,1080992019110461481),(150,38385793097209631907954708),(151,9298122889581065871400),(153,3925084980185476490402000250658427466957242372),(154,479135186984953884648568406876631385391108),(156,14362935417),(159,9372085532105062744221),(160,16912449560),(161,123153423269975),(162,3449191),(163,16980517057),(165,12953510045),(166,84626320145663420233056273),(167,16980050077),(172,3209981187697835974676),(173,2292174755704676234238833057022001),(180,4868318107489173044152266401136785),(182,626470506219228780348556173457),(184,111225344864159682825822285),(189,139102583849081),(198,11806335077677747380245),(199,38387564200851428122222671),(201,279807093712908628154850344992),(202,1139543211977195721),(203,345766766479617391095364105254930268356648),(204,123703380607040),(205,12987016787980898795549),(206,119860794826897),(208,574473699433001613256558190788),(211,100064014549046),(212,1139543211977138376),(214,123153758814294),(215,1008874494372872279),(220,125352782102614),(228,1761433),(251,38387564160299237447639072),(256,855785096552194183),(274,12281905254),(291,1860056472676524126),(298,29319845718411576177057817),(300,70126220906301878401376392),(326,34155733495824480477560849),(333,72240992360238507778736264),(347,140204713058509),(353,130302598029444),(360,4464575984431777783833),(367,38387564205356125113475113),(380,123708817088660),(416,255035295425001063863829135382),(432,139104395731101),(463,1139536064412590180),(466,131956026753228),(467,31435871731111196889522201),(470,106115153993840),(471,10330469445491778330632),(487,1396149423549374486),(490,1616862092596879415),(491,1000352269977598010409147957277),(492,96718751551107551914565649),(494,111225861386506744732450857),(495,435580207154399965940830382033066233430045),(511,7121271975399778410631),(514,1148550411231936713),(515,11843201538727830822919),(520,3468379716619109343251),(522,1540284404982276118),(533,314470926228504788307146055712),(538,15301812311),(546,3579078225696647258134),(550,1020090702294815356998461366294),(560,1153060608935755995),(593,1080994217999245484),(610,131956697145456),(720,84628386433217748785111057),(821,1013432525396369528),(855,38387564200851427920691238),(891,9998612718994336612418),(899,3449113),(902,3547417),(909,3547423),(915,1860034479222349855),(927,14942340130748496445506),(929,1842030525603495980),(931,38386973832945537395114004),(935,17113743462),(942,3547447),(954,3547457),(962,14610298737421724516418),(968,227055460081686),(969,3449175),(970,3383607),(982,3514721),(985,3383655),(1000,3481969),(1080,13577348635934729969705),(1104,8560226109437798195345),(1108,1153054010859135136),(1128,38387453493357689371549721),(1133,15101141140),(1141,69824827285535),(1169,1491011),(1275,3383639),(1281,16913301625),(1297,14563606552),(1302,725145517147291678),(1310,34155954870289456265691158),(1311,2398355975300804935697),(1312,38387564200849228897583136),(1314,1157494381789249600),(1326,1022607990111849779350733053977),(1335,9408979020254294057176),(1371,1445725306958438462),(1402,1950076232515354632),(1413,34156139369260889183625233),(1417,3210026233039891406868),(1422,10330424401798990340103),(1425,19647258394216945212899348),(1429,139653278580857),(1434,846764701547470995),(1442,8080520668986331078804),(1447,1720444884228038750),(1482,572004985794191385),(1485,72846304040972138493051015),(1504,11806488200064943775769),(1505,14942159953224739758086),(1512,8456699990),(1532,125351909728297),(1533,12987079838376621506589),(1541,15101255813),(1545,15301845112),(1548,16912416869),(1549,14429388902),(1554,1261089811427696648),(1575,168797668150216573936684183442075429158916),(1614,257506036793998641153001570312),(1627,38386604798997517329235993),(1637,1067478469435760772),(1659,14093884491596093440062),(1674,77380144848956865694474416),(1680,10330613566177009647636),(1700,168797668150216573936684183444274720972806),(1714,12987016787982039588881),(1722,11806208975238779346969),(1723,125359358943328),(1737,111225344864159681416273961),(1757,1144046262788145329),(1765,1860034479021023257),(1769,1540300898059345942),(1781,15101255876),(1803,15302066200),(1833,38386973832963681350451225),(1840,824246153117728888),(1841,716156463525953656),(1868,13208377720715449131055),(1873,1148541615004549240),(1882,10330568530181138620436),(1888,111225344855152483302383633),(1889,12281954424),(1916,9445746394416597770399),(1928,10330469431197724491796),(1929,154485075001366),(1957,648584319790686217),(1995,1860056471602651158),(2001,8302039246400342188152),(2002,1080994217999040589),(2003,15237582615368918556697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2742549 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2132033c0950241 0x20c10940818192 0x35c0188069014a 0x20e09789e280d3) (w 0x84c01d80cf00d1 0x1b040528019006e 0x35c01580830116 0x6600a80310a16)) (q (w 0xae4f182d11391 0x11140ac80e50269 0x1e940ef811d0822 0x17241268f97074e) (w 0x27444de8875138e 0x155c015800706c2 0x140188081023a 0x226c0b688228057))) (q (q (w 0x1684053808b000e 0xac2f087910e06 0x2042ab811d11d6 0xd449b402b8062) (w 0xeb40a389e28077 0x2cc00c802b0076 0x3e00a800f0a16 0x277200cc02d014d)) (q (w 0x15c4f1402b816e 0x540078018805b 0x1bda007c005010a 0x6d40d980a302e6) (w 0x26c41181271136 0x5143e8805302e2 0x1fec3fa87f70e36 0x1abc67b825304a2)))) (q (q (q (w 0x191c2ab85c50c3e 0x27441e6833d1246 0x10e41d2401983ca 0x8540ce82591142) (w 0x31402480e91cc6 0x5ac0878019138e 0x2634511809102de 0x40c02c8093067a)) (q (w 0x191c36684610102 0x53c43a86a3001e 0x540a0800700e2 0x10ac4684019800a) (w 0x542ab81eb1ca6 0x7da024c3cd001e 0x1c07f887503ca 0x24c02481410032))) (q (q (w 0x191c36680150aae 0x26fa00cc6a3001e 0x12600289bd073e 0x1cfc08582c500bd) (w 0x13443b587a517f6 0x155c5208247031e 0x274443a8225002e 0x29c00380ff12e6)) (q (w 0x1a8c00786470d9a 0x6401d80930092 0x6604f80150a16 0x2d3c3fa87931ba5) (w 0x412029c11d0aae 0x46c03f8dbb08fe 0x1a8c062807d019a 0x271c4c6810101ae))))) (q (q (q (q (w 0x22c01b864700a6 0x1d1a029c00701ae 0xffc06f889b022e 0x14c01d80a90142) (w 0x53c01b887503be 0x204041808b000e 0xc400780150a16 0xf201bc01901ae)) (q (w 0x1c0c3d28b1d004a 0x4742ab84111f4e 0xf60ef833d1246 0x13459a8b4502d1) (w 0x191c01e887500e6 0x226c0fe89d10116 0xa34003882311d6 0x1c4c68557023a))) (q (q (w 0x20401b800f014e 0xf600a80190062 0x1dc23984ff08ed 0x35942c88823099a) (w 0x91c09484490f4a 0x191c2ab85b30086 0x1a2c4e3898d000a 0x28405f887503be)) (q (w 0x52c016808b000e 0x12401e803b00ca 0x3c00a850b0102 0x21401b80190062) (w 0x6bc4d74007800a 0x269433e8007002a 0x260a003c005000e 0x1400389950012)))) (q (q (q (w 0x3c2858048801f 0x24003400f8cee 0x1400789bc802b 0x3a00cc679001f) (w 0x1e446d402d8cfa 0x240d489e28063 0x644cf8019000e 0x277201bc00f0cfa)) (q (w 0xde01b803d8032 0x19ac10882c30535 0x3454339800d00fa 0x3b401881951152) (w 0x263406d84f1008a 0x35c35f810b01fe 0xb601689e28087 0x42c01880fb0111))) (q (q (w 0x398402e40458d7e 0xe601c8006809b 0x2542029c019109a 0x19c02d405781d6) (w 0x44c02b4059800a 0x6401b800f000e 0x19ac0ca403780a6 0xdc0078c1901da)) (q (w 0x644c68019000e 0x24088400f807a 0xf60028007006f 0x25fa02bc2df001d) (w 0xf40028e170392 0x1400a8982807b 0x332c34f405b8cf2 0xe0c0028c0b1bd6)))))) (q (q (q (q (q (w 0x1c4f18bc100bb 0x21d402e8d7480bf 0x208c02f889b009e 0x100432386a307b2) (w 0x3c1e6800713c6 0xf340078ab7126e 0xf400a8c1b126e 0x15c60d401580b6)) (q (w 0x16c49b801517f2 0x19dc00ac005001e 0x44434680150186 0x8c4a34015800a) (w 0x662011c005137e 0x8e00380230cf2 0x30c33b8015802a 0x19e40244015802a))) (q (q (w 0x3a6406e812c807b 0x2744491861f07aa 0x4fc0178875023a 0x1a8c00786470802) (w 0x2634018803f0292 0x1c00c8015126e 0x12ec6dd8002807f 0x31422d80cd08ee)) (q (w 0x14a400786470d46 0xe03e800d000e 0x30401fc03f01a5 0xc40178003138e) (w 0x24dc08e898d027e 0x6400a86470d46 0x524003800f0802 0x47401f400380a6)))) (q (q (q (w 0xfe00a8019126e 0x40422d81970199 0x3c32386a3018a 0x30401f404980fa) (w 0xc42948049138e 0xc0a7802f131a 0x3c00380530292 0xe00c802d0032)) (q (w 0x53c49b802f196d 0x100400c8015024a 0x524007800305f6 0xe00c802d00a6) (w 0x8c016c0191825 0x52001c0050006 0x3dc026889b172a 0x2040cc800301e2))) (q (q (w 0x6400389e30072 0x10e40d04023802a 0x118477c8047074a 0x54285800f0c8e) (w 0xbe00280070a52 0x1f54281870d1849 0xc00b84cd1b26 0x3c30f80070a52)) (q (w 0x16647d18054807f 0x191c09485290062 0x8c4e38063003e 0x2040cc8003001e) (w 0x5400c80070072 0x3d2c01f4047800a 0x2fe44e3804709e6 0x2040cc800f0046))))) (q (q (q (q (w 0x5400c80070072 0x1ec34f403f800a 0x12600385290a06 0x2ac3ea80df00dd) (w 0x1a5c25182bd07ba 0x3c17d86470bfe 0x208c02a8049000a 0x14a401f81ff0b2a)) (q (w 0x18c00f802f0062 0x2040cc8003138e 0x191c01181290072 0x644f18015001e) (w 0x2bd2017c005000e 0x364c41187d500da 0x187c00b84cd09e6 0x6640078bf9138e))) (q (q (w 0x16406f80390102 0xc40068003005e 0x8c0038019002a 0x8040304017800a) (w 0xf0451f403f86aa 0x11c0ff8823007e 0xbc02c80df002e 0x4a4031801f0276)) (q (w 0x2040018647138e 0x3c01181990072 0x54018800d0a52 0x1a2c00280070032) (w 0xb400c898d0006 0x10d40dc4003800a 0x1e0018005137a 0x1c33c800317a1)))) (q (q (q (w 0x3403a8080801b 0x19e4003400f8282 0x4c2bd8108802b 0xadc35980b10022) (w 0x2c4c3b5818c8023 0x4e1e582550e4e 0x4c4d780430089 0x4407f889b10ea)) (q (w 0xc4f281490d66 0x344012800a802f 0x4c3938b130e06 0x2e0f5811d0ab2) (w 0x31c62782a51f49 0x348401284151d32 0x1c344fb87b3079e 0x64c3ea87cd0eba))) (q (q (w 0xbfc26a8b0b1d82 0x39c01388230bfe 0x27944e8887500e6 0x226c08e81eb147a) (w 0xac2e280b90016 0x344f18007002e 0x54491800f126e 0xa2009c003000a)) (q (w 0xf5c1ef8bc309a2 0x384099401983d6 0x1eb478880250336 0x643b787730e0e) (w 0x28f405c8013088a 0x4744e8892303d6 0x278c00b802b0b8a 0x340078015126e))))))) (q (q (q (q (q (w 0x14a45374013800e 0x3c00b8013135e 0x278c006893713ca 0x26340018005002a) (w 0x1e003867d002a 0x19dc003868d0079 0x1e00180071d86 0xc0038015010d)) (q (w 0x226c0088c18800f 0x1c0c02083ae801b 0x2e2ac800b0e4e 0x4608e8dcb0899) (w 0x1dd43ae870d0245 0x3522009c11d0f62 0xe445918017880e 0x133c3a1815b07be))) (q (q (w 0xf0c00985910096 0x47422280110792 0xa2008c54503d6 0x162c2aa83df002e) (w 0x47422285450022 0xf246e5401183d6 0x7ac2c787a50026 0xc59589e4802f)) (q (w 0x3e44f1401f800a 0xc0038951148a 0x1400a89bd0cfa 0x8e0a181ac800f) (w 0x142007c09f001d 0x10d407a40258a52 0x35dc0028007001e 0x1407a4027800a)))) (q (q (q (w 0x2c0064029800e 0x7c01489bd1246 0x278a005c005001e 0x30c4a8800d8196) (w 0x277449b800b003e 0x1a1c01389af004e 0x1401b400b803e 0xae00284350053)) (q (w 0x1012016c5770809 0x2972017c2f91d46 0x3ad403b87031736 0xf2c01780df00f2) (w 0x24dc016889b0422 0x7401280290056 0x7c00781490d72 0x1c200800b0a52))) (q (q (w 0x277400284c4804b 0x3c4c0a64025804a 0x208c126802f01be 0x474341820f138e) (w 0x23449b8a2d12a2 0x6c04e86b9003a 0x162400f800f004a 0xc003800b0012)) (q (w 0x4e2005c01f0d0e 0x2c00f898d0d0a 0x1a140108a028017 0x1f4443884010292) (w 0x142eb86910fbe 0x6e0018023000e 0x24ac01a8001034d 0x1f7c3e888710036))))) (q (q (q (q (w 0x248c34285d70d22 0x1e12000c003000e 0x1e544fb819b0066 0xf24035876b0026) (w 0x2e41a08c9d0032 0x5c2aa874f049a 0x53c43a8011088a 0x10044e8812513c6)) (q (w 0x7ac0a4892305f6 0x1400380f5023a 0x2c0008c128023 0x7c0008011000a) (w 0x1a000c00f0016 0x6b2008c00517f2 0xc003800501ea 0x3d434289928027))) (q (q (w 0xea003c007000a 0x1c28580110002 0x26bc005800f003e 0x600f8687004e) (w 0x4003c0271825 0x2401e4001800a 0x279453789e28013 0x2400180050a52)) (q (w 0x1a140bd40098c8e 0x244c8898f131a 0x21400580010006 0x25c0094001800a) (w 0x344f24009801e 0x400980930012 0x140038003001e 0x460981988007)))) (w 0x280150006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h44 h58 h59 h64 h106 h110 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742549 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3897,(R u1 Z3 1),(R u1 Z3 1)⟩,Z813,Z1606,Z2764⟩,⟨⟨Z179,Z3964,Z179,Z179⟩,Z1036,(R u101 Z1890 101),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u106 Z500 106),Z4033,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1203,(R (R (R u106 (R Z2164 u105 105) 106) u110 110) u122 122),Z3417⟩,⟨⟨(R Z665 u69 69),(R Z4105 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1496 u89 89) u125 125),Z2429,Z3661⟩⟩,⟨⟨⟨Z35,Z3914,Z35,Z35⟩,(R u85 (R u65 Z868 65) 85),Z1653,Z2812⟩,⟨⟨(R Z298 u69 69),Z3981,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1073 85),(R u101 Z1935 101),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z528,Z4050,Z528,Z528⟩,Z1227,(R u106 Z2253 106),Z3495⟩,⟨⟨Z702,Z4131,Z702,Z702⟩,Z1530,(R Z2487 u110 110),Z3752⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3931,(R u1 Z89 1),(R u1 Z89 1)⟩,Z932,Z1754,Z2855⟩,⟨⟨Z379,Z3999,Z379,Z379⟩,(R u85 Z1111 85),(R u101 Z1996 101),Z3305⟩,⟨⟨Z560,(R Z4067 u36 36),Z560,Z560⟩,(R (R Z1362 u25 25) u28 28),Z2333,Z3524⟩,⟨⟨Z773,Z4147,Z773,Z773⟩,Z1553,(R Z2643 u113 113),Z3817⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3947,(R u65 Z130 65),(R u65 Z130 65)⟩,Z970,Z1815,Z2890⟩,⟨⟨Z460,Z4016,Z460,Z460⟩,(R u85 Z1169 85),Z2045,Z3333⟩,⟨⟨Z605,Z4086,Z605,Z605⟩,Z1428,Z2395,Z3602⟩,⟨⟨Z791,Z4164,Z791,Z791⟩,Z1580,Z2679,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3901,(R u1 Z10 1),(R u1 Z10 1)⟩,Z818,(R (R Z1628 u28 28) u64 64),Z2778⟩,⟨⟨Z183,Z3968,Z183,Z183⟩,Z1040,(R u101 Z1895 101),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u106 Z504 106),Z4037,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1215,(R (R (R u106 Z2169 106) u110 110) u122 122),Z3436⟩,⟨⟨Z681,(R Z4109 u36 36),Z681,Z681⟩,Z1504,Z2435,Z3668⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3918,(R u1 Z40 1),(R u1 Z40 1)⟩,Z899,Z1657,Z2823⟩,⟨⟨Z332,Z3985,Z332,Z332⟩,(R u21 Z1078 21),(R Z1957 u110 110),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z541,Z4055,Z541,Z541⟩,(R (R Z1309 u25 25) u28 28),(R u106 Z2260 106),Z3501⟩,⟨⟨(R Z719 u110 110),Z4135,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1537,(R (R Z2588 u113 113) u122 122),Z3760⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3935,(R u1 Z102 1),(R u1 Z102 1)⟩,Z943,Z1765,Z2862⟩,⟨⟨Z403,Z4003,Z403,Z403⟩,(R u21 Z1131 21),(R u101 Z2000 101),(R Z3312 u124 124)⟩,⟨⟨Z565,Z4072,Z565,Z565⟩,(R (R Z1366 u28 28) u59 59),(R Z2351 u42 42),Z3551⟩,⟨⟨Z777,Z4152,Z777,Z777⟩,Z1558,Z2651,Z3824⟩⟩,⟨⟨⟨Z152,Z3952,Z152,Z152⟩,Z982,Z1859,Z2903⟩,⟨⟨Z473,Z4020,Z473,Z473⟩,Z1187,Z2049,Z3339⟩,⟨⟨Z614,Z4090,Z614,Z614⟩,Z1437,Z2409,Z3613⟩,⟨Z795,Z1585,Z2686,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3905,(R u65 Z22 65),(R u65 Z22 65)⟩,Z824,Z1634,Z2793⟩,⟨⟨Z187,Z3973,Z187,Z187⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z515,Z4042,Z515,Z515⟩,Z1219,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3449⟩,⟨⟨Z689,(R Z4113 u36 36),Z689,Z689⟩,Z1514,(R (R Z2460 u44 44) u64 64),Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3922,(R u65 Z63 65),(R u65 Z63 65)⟩,Z922,(R u37 (R u1 Z1672 1) 37),Z2832⟩,⟨⟨Z343,Z3989,Z343,Z343⟩,(R u21 Z1085 21),(R u37 Z1969 37),(R Z3261 u125 125)⟩,⟨⟨Z546,Z4059,Z546,Z546⟩,Z1331,(R Z2274 u124 124),Z3510⟩,⟨⟨Z724,Z4139,Z724,Z724⟩,Z1541,(R Z2593 u122 122),Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3939,(R u65 Z116 65),(R u65 Z116 65)⟩,Z954,(R Z1788 u36 36),Z2875⟩,⟨⟨(R u1 Z411 1),Z4008,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1143 21),Z2025,Z3318⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4076 u124 124),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u123 Z1386 123),Z2385,Z3569⟩,⟨⟨Z782,(R Z4156 u124 124),Z782,Z782⟩,Z1562,Z2658,Z3829⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3956,(R Z164 u36 36),(R Z164 u36 36)⟩,Z989,Z1866,Z2909⟩,⟨⟨(R u106 Z489 106),Z4025,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1193,Z2054,Z3353⟩,⟨⟨Z618,Z4096,Z618,Z618⟩,(R Z1445 u124 124),Z2415,Z3617⟩,⟨Z805,Z1589,(R Z2697 u124 124),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3910,(R u65 Z27 65),(R u65 Z27 65)⟩,Z830,Z1646,Z2802⟩,⟨⟨Z287,Z3977,Z287,Z287⟩,(R u85 Z1065 85),(R u37 Z1913 37),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z520,Z4046,Z520,Z520⟩,Z1223,(R u123 Z2215 123),Z3465⟩,⟨⟨Z694,Z4127,Z694,Z694⟩,Z1524,(R Z2483 u110 110),Z3724⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3926,(R u65 Z69 65),(R u65 Z69 65)⟩,Z926,(R u106 Z1749 106),Z2841⟩,⟨⟨Z371,(R Z3993 u36 36),Z371,Z371⟩,(R u85 Z1107 85),(R u101 Z1986 101),Z3298⟩,⟨⟨Z551,Z4063,Z551,Z551⟩,(R (R Z1339 u89 89) u122 122),(R (R Z2299 u41 41) u61 61),Z3517⟩,⟨⟨Z764,Z4143,Z764,Z764⟩,Z1545,(R (R Z2615 u49 49) u59 59),Z3791⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3943,(R u65 Z126 65),(R u65 Z126 65)⟩,Z962,Z1800,(R Z2884 u64 64)⟩,⟨⟨(R u65 Z437 65),(R Z4012 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1159 85),(R Z2034 u36 36),Z3323⟩,⟨⟨Z594,(R Z4080 u36 36),Z594,Z594⟩,Z1422,Z2389,Z3577⟩,⟨⟨Z786,Z4160,Z786,Z786⟩,Z1571,(R Z2671 u36 36),Z3858⟩⟩,⟨⟨⟨Z175,Z3960,Z175,Z175⟩,(R Z1011 u28 28),Z1870,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z496,Z4029,Z496,Z496⟩,Z1199,Z2058,Z3388⟩,⟨⟨Z645,Z4100,Z645,Z645⟩,(R (R Z1470 u25 25) u61 61),Z2421,Z3633⟩,⟨Z809,Z1598,(R u37 (R u21 Z2716 21) 37),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3898,(R u1 Z5 1),(R u1 Z5 1)⟩,Z814,Z1608,Z2765⟩,⟨⟨Z180,Z3965,Z180,Z180⟩,Z1037,(R u101 Z1891 101),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u106 Z501 106),Z4034,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1205,(R (R (R u106 (R Z2166 u105 105) 106) u110 110) u122 122),Z3432⟩,⟨⟨(R Z669 u69 69),(R Z4106 u36 36),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1500,Z2431,Z3663⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3915 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,Z883,Z1654,Z2813⟩,⟨⟨(R Z323 u5 5),Z3982,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1937 101),Z3211⟩,⟨⟨Z531,Z4051,Z531,Z531⟩,Z1228,Z2254,Z3496⟩,⟨⟨Z705,Z4132,Z705,Z705⟩,Z1532,Z2541,Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3932,(R u1 Z91 1),(R u1 Z91 1)⟩,Z934,(R u106 Z1755 106),Z2856⟩,⟨⟨Z400,Z4000,Z400,Z400⟩,(R u85 Z1112 85),(R u101 Z1997 101),Z3306⟩,⟨⟨Z561,Z4069,Z561,Z561⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2343,Z3525⟩,⟨⟨Z774,Z4149,Z774,Z774⟩,Z1554,Z2647,Z3820⟩⟩,⟨⟨⟨Z139,Z3948,Z139,Z139⟩,Z972,Z1817,Z2896⟩,⟨⟨Z462,Z4017,Z462,Z462⟩,(R u85 Z1171 85),Z2046,Z3335⟩,⟨⟨Z611,Z4087,Z611,Z611⟩,Z1431,Z2399,Z3608⟩,⟨⟨Z792,(R Z4165 u124 124),Z792,Z792⟩,Z1582,Z2680,Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3902,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z820,(R (R Z1629 u28 28) u64 64),Z2790⟩,⟨⟨Z184,(R Z3969 u36 36),Z184,Z184⟩,Z1041,(R u101 Z1896 101),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u106 Z505 106),(R Z4038 u36 36),(R u106 Z505 106),(R u106 Z505 106)⟩,Z1216,Z2170,Z3437⟩,⟨⟨Z683,(R Z4110 u36 36),Z683,Z683⟩,Z1506,Z2437,Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3919,(R u1 Z43 1),(R u1 Z43 1)⟩,Z906,Z1658,Z2824⟩,⟨⟨Z333,Z3986,Z333,Z333⟩,(R u21 Z1081 21),(R u37 Z1959 37),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z542,Z4056,Z542,Z542⟩,Z1325,(R u106 Z2262 106),Z3505⟩,⟨⟨(R Z720 u110 110),Z4136,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1538,(R (R Z2589 u113 113) u122 122),Z3761⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3936,(R u1 Z103 1),(R u1 Z103 1)⟩,Z944,Z1782,Z2865⟩,⟨⟨Z404,Z4004,Z404,Z404⟩,(R u21 Z1133 21),Z2009,(R Z3313 u124 124)⟩,⟨⟨Z567,Z4073,Z567,Z567⟩,Z1373,(R Z2354 u42 42),Z3563⟩,⟨⟨Z778,Z4153,Z778,Z778⟩,Z1559,Z2652,Z3825⟩⟩,⟨⟨⟨Z155,Z3953,Z155,Z155⟩,Z985,Z1861,Z2906⟩,⟨⟨(R Z484 u42 42),Z4021,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1189,Z2050,Z3341⟩,⟨⟨Z615,Z4092,Z615,Z615⟩,(R Z1442 u124 124),Z2411,Z3614⟩,⟨Z796,Z1586,Z2689,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3906 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,Z825,Z1635,Z2794⟩,⟨⟨Z188,Z3974,Z188,Z188⟩,(R u85 Z1060 85),Z1905,Z3158⟩,⟨⟨Z516,Z4043,Z516,Z516⟩,Z1220,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3456⟩,⟨⟨Z690,Z4124,Z690,Z690⟩,Z1515,(R (R Z2461 u44 44) u64 64),Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3923,(R u65 Z64 65),(R u65 Z64 65)⟩,Z923,(R u101 (R u65 Z1692 65) 101),Z2837⟩,⟨⟨Z344,Z3990,Z344,Z344⟩,(R u85 Z1103 85),(R u37 Z1970 37),Z3292⟩,⟨⟨Z547,Z4060,Z547,Z547⟩,(R (R Z1336 u89 89) u122 122),Z2276,Z3512⟩,⟨⟨Z747,Z4140,Z747,Z747⟩,Z1542,Z2594,Z3784⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3940,(R u65 Z117 65),(R u65 Z117 65)⟩,Z956,Z1796,(R Z2880 u64 64)⟩,⟨⟨(R u1 Z417 1),Z4009,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1144 21),Z2026,Z3319⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4077,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u123 Z1387 123),Z2386,Z3570⟩,⟨⟨Z783,(R Z4157 u124 124),Z783,Z783⟩,Z1563,Z2660,Z3830⟩⟩,⟨⟨⟨Z172,Z3957,Z172,Z172⟩,Z995,Z1867,Z2910⟩,⟨⟨Z491,Z4026,Z491,Z491⟩,Z1195,Z2055,Z3359⟩,⟨⟨Z622,(R Z4097 u124 124),Z622,Z622⟩,Z1447,Z2416,Z3618⟩,⟨Z806,Z1591,(R Z2698 u124 124),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3911,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R u1 Z836 1) 21),Z1647,Z2803⟩,⟨⟨Z288,(R Z3978 u124 124),Z288,Z288⟩,(R u85 Z1066 85),(R u37 Z1914 37),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z521,(R Z4047 u124 124),Z521,Z521⟩,Z1224,(R Z2218 u105 105),Z3467⟩,⟨⟨Z695,Z4128,Z695,Z695⟩,Z1525,(R Z2484 u110 110),Z3737⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3927,(R u65 Z70 65),(R u65 Z70 65)⟩,Z927,Z1750,Z2842⟩,⟨⟨Z372,(R Z3994 u36 36),Z372,Z372⟩,(R u85 Z1108 85),(R u101 Z1987 101),Z3299⟩,⟨⟨Z555,Z4064,Z555,Z555⟩,(R Z1340 u122 122),(R u101 Z2317 101),Z3519⟩,⟨⟨Z766,Z4144,Z766,Z766⟩,Z1546,(R (R Z2616 u49 49) u59 59),Z3792⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3944,(R u65 Z127 65),(R u65 Z127 65)⟩,Z967,Z1801,(R Z2885 u64 64)⟩,⟨⟨(R u65 Z443 65),Z4013,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1166 85),Z2042,Z3325⟩,⟨⟨Z596,Z4083,Z596,Z596⟩,Z1423,Z2390,Z3578⟩,⟨⟨Z787,Z4161,Z787,Z787⟩,Z1572,Z2674,Z3860⟩⟩,⟨⟨⟨Z176,Z3961,Z176,Z176⟩,(R Z1013 u28 28),(R u37 Z1873 37),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z497,Z4030,Z497,Z497⟩,Z1200,Z2060,Z3395⟩,⟨⟨Z647,Z4101,Z647,Z647⟩,(R u85 Z1475 85),Z2424,Z3645⟩,⟨Z810,Z1599,(R u101 (R u85 Z2736 85) 101),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3899,(R u1 Z6 1),(R u1 Z6 1)⟩,Z816,Z1614,Z2766⟩,⟨⟨Z181,Z3966,Z181,Z181⟩,Z1038,(R u101 Z1892 101),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z502,Z4035,Z502,Z502⟩,Z1213,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3433⟩,⟨⟨Z671,(R Z4107 u36 36),Z671,Z671⟩,Z1501,Z2433,Z3665⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3916,(R u1 Z37 1),(R u1 Z37 1)⟩,Z896,Z1655,Z2814⟩,⟨⟨(R Z326 u5 5),Z3983,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1076,(R u101 Z1938 101),Z3231⟩,⟨⟨Z532,Z4052,Z532,Z532⟩,Z1230,Z2256,Z3498⟩,⟨⟨Z709,Z4133,Z709,Z709⟩,Z1533,Z2580,Z3758⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3933,(R u1 Z92 1),(R u1 Z92 1)⟩,Z936,(R u106 Z1758 106),Z2858⟩,⟨⟨Z401,Z4001,Z401,Z401⟩,Z1129,(R u101 Z1998 101),Z3310⟩,⟨⟨Z563,Z4070,Z563,Z563⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2344,Z3545⟩,⟨⟨Z775,Z4150,Z775,Z775⟩,Z1556,Z2648,Z3821⟩⟩,⟨⟨⟨Z141,(R Z3949 u36 36),Z141,Z141⟩,Z979,Z1846,Z2899⟩,⟨⟨Z470,Z4018,Z470,Z470⟩,Z1180,Z2047,Z3337⟩,⟨⟨Z612,Z4088,Z612,Z612⟩,Z1432,Z2401,Z3610⟩,⟨⟨Z793,(R Z4166 u124 124),Z793,Z793⟩,Z1583,Z2683,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3903,(R u65 Z19 65),(R u65 Z19 65)⟩,Z822,(R (R Z1631 u28 28) u64 64),Z2791⟩,⟨⟨Z185,Z3971,Z185,Z185⟩,(R u21 Z1044 21),(R u101 Z1898 101),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z506,Z4040,Z506,Z506⟩,Z1217,Z2188,Z3439⟩,⟨⟨Z684,(R (R Z4111 u36 36) u124 124),Z684,Z684⟩,Z1511,(R (R Z2456 u44 44) u64 64),Z3689⟩⟩,⟨⟨⟨Z61,Z3920,Z61,Z61⟩,Z908,Z1659,Z2829⟩,⟨⟨Z334,Z3987,Z334,Z334⟩,(R u21 Z1083 21),(R u37 Z1960 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z543,Z4057,Z543,Z543⟩,Z1326,(R u106 Z2264 106),Z3506⟩,⟨⟨(R Z721 u110 110),Z4137,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1539,(R (R Z2591 u113 113) u122 122),Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3937 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,Z945,Z1785,Z2866⟩,⟨⟨Z405,Z4005,Z405,Z405⟩,(R u21 Z1140 21),Z2011,(R Z3315 u124 124)⟩,⟨⟨(R Z586 u28 28),Z4074,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u123 Z1377 123),Z2382,Z3564⟩,⟨⟨Z780,Z4154,Z780,Z780⟩,Z1560,Z2654,Z3826⟩⟩,⟨⟨⟨Z158,Z3954,Z158,Z158⟩,Z986,Z1864,Z2907⟩,⟨⟨Z486,(R Z4022 u36 36),Z486,Z486⟩,Z1190,Z2051,Z3351⟩,⟨⟨Z616,Z4094,Z616,Z616⟩,(R Z1443 u124 124),Z2412,Z3615⟩,⟨Z797,Z1587,Z2692,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,Z827,Z1639,Z2796⟩,⟨⟨(R Z270 u5 5),Z3975,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1062 85),(R u37 Z1907 37),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z518,Z4044,Z518,Z518⟩,Z1221,(R (R Z2195 u44 44) u59 59),Z3458⟩,⟨⟨Z691,Z4125,Z691,Z691⟩,Z1516,Z2481,Z3721⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3924,(R u65 Z67 65),(R u65 Z67 65)⟩,Z924,(R u101 (R u65 Z1698 65) 101),Z2839⟩,⟨⟨Z346,Z3991,Z346,Z346⟩,(R u85 Z1104 85),(R u37 Z1972 37),Z3293⟩,⟨⟨Z548,Z4061,Z548,Z548⟩,(R (R Z1337 u89 89) u122 122),(R u37 Z2278 37),Z3514⟩,⟨⟨Z749,Z4141,Z749,Z749⟩,Z1543,Z2600,Z3787⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3941,(R u65 Z118 65),(R u65 Z118 65)⟩,Z957,Z1797,(R Z2881 u64 64)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4010,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u85 Z1156 85),Z2031,Z3321⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4078,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1388 u89 89),Z2387,Z3572⟩,⟨⟨Z784,Z4158,Z784,Z784⟩,Z1566,Z2662,Z3832⟩⟩,⟨⟨⟨Z173,(R Z3958 u124 124),Z173,Z173⟩,Z996,Z1868,Z2911⟩,⟨⟨(R u106 Z492 106),Z4027,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1196,Z2056,Z3372⟩,⟨⟨(R Z642 u5 5),(R Z4098 u124 124),(R Z642 u5 5),(R Z642 u5 5)⟩,(R u21 Z1449 21),Z2417,Z3619⟩,⟨Z807,Z1595,Z2700,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3912,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R u1 Z842 1) 21),Z1650,Z2806⟩,⟨⟨Z290,Z3979,Z290,Z290⟩,(R u85 Z1068 85),(R u101 Z1932 101),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z522,Z4048,Z522,Z522⟩,Z1225,(R u106 Z2250 106),Z3488⟩,⟨⟨Z697,Z4129,Z697,Z697⟩,Z1527,(R Z2485 u110 110),Z3742⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3928 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,Z929,(R u106 Z1752 106),Z2850⟩,⟨⟨Z377,Z3997,Z377,Z377⟩,(R u85 Z1109 85),(R u101 Z1988 101),Z3300⟩,⟨⟨Z556,Z4065,Z556,Z556⟩,Z1341,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3521⟩,⟨⟨Z771,(R Z4145 u124 124),Z771,Z771⟩,Z1547,(R (R Z2618 u49 49) u59 59),Z3795⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3945,(R u65 Z128 65),(R u65 Z128 65)⟩,Z968,Z1813,Z2888⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4014,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1167 85),Z2043,Z3327⟩,⟨⟨Z600,Z4084,Z600,Z600⟩,Z1425,Z2392,Z3579⟩,⟨⟨Z789,(R Z4162 u124 124),Z789,Z789⟩,Z1577,Z2676,Z3861⟩⟩,⟨⟨⟨Z177,Z3962,Z177,Z177⟩,(R Z1014 u28 28),(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u106 Z498 106),(R Z4031 u124 124),(R u106 Z498 106),(R u106 Z498 106)⟩,Z1201,Z2061,Z3399⟩,⟨⟨Z648,Z4102,Z648,Z648⟩,(R u85 Z1481 85),Z2426,Z3649⟩,⟨Z811,Z1600,(R u101 (R u85 Z2742 85) 101),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3900,(R u1 Z9 1),(R u1 Z9 1)⟩,Z817,(R Z1627 u28 28),Z2767⟩,⟨⟨Z182,Z3967,Z182,Z182⟩,Z1039,(R u101 Z1894 101),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u106 Z503 106),Z4036,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1214,(R (R (R u106 (R Z2168 u105 105) 106) u110 110) u122 122),Z3434⟩,⟨⟨Z678,(R Z4108 u36 36),Z678,Z678⟩,Z1503,Z2434,Z3666⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3917,(R u1 Z38 1),(R u1 Z38 1)⟩,Z897,Z1656,Z2815⟩,⟨⟨Z331,Z3984,Z331,Z331⟩,(R u21 Z1077 21),(R u101 Z1941 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z539,(R Z4053 u36 36),Z539,Z539⟩,Z1288,Z2258,Z3500⟩,⟨⟨Z714,Z4134,Z714,Z714⟩,Z1536,Z2586,Z3759⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3934,(R u1 Z100 1),(R u1 Z100 1)⟩,Z941,Z1761,Z2859⟩,⟨⟨Z402,Z4002,Z402,Z402⟩,(R u21 Z1130 21),(R u101 Z1999 101),(R Z3311 u124 124)⟩,⟨⟨Z564,Z4071,Z564,Z564⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2345,Z3547⟩,⟨⟨Z776,(R Z4151 u124 124),Z776,Z776⟩,Z1557,Z2649,Z3823⟩⟩,⟨⟨⟨Z149,Z3951,Z149,Z149⟩,Z981,Z1852,Z2900⟩,⟨⟨Z471,Z4019,Z471,Z471⟩,Z1182,Z2048,Z3338⟩,⟨⟨Z613,Z4089,Z613,Z613⟩,Z1434,Z2408,Z3612⟩,⟨⟨Z794,Z4167,Z794,Z794⟩,Z1584,Z2685,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3904,(R u65 Z21 65),(R u65 Z21 65)⟩,Z823,(R (R Z1632 u28 28) u64 64),Z2792⟩,⟨⟨Z186,Z3972,Z186,Z186⟩,(R u21 Z1049 21),(R u101 Z1901 101),(R (R u123 Z3050 123) u124 124)⟩,⟨⟨Z512,Z4041,Z512,Z512⟩,Z1218,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3447⟩,⟨⟨Z688,(R Z4112 u36 36),Z688,Z688⟩,Z1512,(R (R Z2458 u44 44) u64 64),Z3690⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3921,(R u65 Z62 65),(R u65 Z62 65)⟩,Z920,(R u37 (R u1 Z1666 1) 37),Z2830⟩,⟨⟨Z335,Z3988,Z335,Z335⟩,(R u21 Z1084 21),(R u37 Z1961 37),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z544,Z4058,Z544,Z544⟩,Z1328,Z2267,Z3508⟩,⟨⟨(R Z723 u110 110),(R Z4138 u124 124),(R Z723 u110 110),(R Z723 u110 110)⟩,Z1540,(R (R Z2592 u113 113) u122 122),Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3938,(R u65 Z115 65),(R u65 Z115 65)⟩,Z946,(R Z1787 u36 36),Z2869⟩,⟨⟨Z406,Z4006,Z406,Z406⟩,(R u21 Z1142 21),Z2019,Z3317⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4075,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u123 Z1385 123),Z2383,Z3566⟩,⟨⟨Z781,Z4155,Z781,Z781⟩,Z1561,Z2656,Z3828⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3955,(R Z163 u36 36),(R Z163 u36 36)⟩,Z988,Z1865,Z2908⟩,⟨⟨Z488,Z4024,Z488,Z488⟩,Z1191,Z2052,Z3352⟩,⟨⟨Z617,Z4095,Z617,Z617⟩,(R Z1444 u124 124),Z2413,Z3616⟩,⟨Z804,Z1588,(R Z2695 u124 124),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3909,(R u65 Z26 65),(R u65 Z26 65)⟩,Z829,Z1641,Z2797⟩,⟨⟨Z284,Z3976,Z284,Z284⟩,(R u85 Z1064 85),(R u37 Z1908 37),Z3199⟩,⟨⟨Z519,Z4045,Z519,Z519⟩,Z1222,(R (R Z2196 u41 41) u59 59),Z3460⟩,⟨⟨Z692,Z4126,Z692,Z692⟩,Z1517,(R Z2482 u110 110),Z3722⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3925,(R u65 Z68 65),(R u65 Z68 65)⟩,Z925,(R (R Z1733 u36 36) u42 42),Z2840⟩,⟨⟨(R Z349 u69 69),Z3992,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1106 85),(R u101 Z1985 101),Z3294⟩,⟨⟨Z550,(R Z4062 u124 124),Z550,Z550⟩,(R (R Z1338 u89 89) u122 122),(R u37 Z2285 37),Z3515⟩,⟨⟨Z758,Z4142,Z758,Z758⟩,Z1544,Z2613,Z3789⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3942,(R u65 Z125 65),(R u65 Z125 65)⟩,Z959,Z1798,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4011 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1157 85),(R Z2033 u36 36),Z3322⟩,⟨⟨Z593,(R Z4079 u36 36),Z593,Z593⟩,Z1421,Z2388,Z3575⟩,⟨⟨Z785,Z4159,Z785,Z785⟩,Z1569,Z2665,Z3854⟩⟩,⟨⟨⟨Z174,Z3959,Z174,Z174⟩,Z999,Z1869,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u106 Z495 106),Z4028,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1197,Z2057,Z3384⟩,⟨⟨(R Z644 u5 5),Z4099,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1461 21),Z2418,Z3620⟩,⟨Z808,Z1596,(R u37 (R u21 Z2710 21) 37),Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3913,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R u65 Z862 65) 85),Z1651,Z2811⟩,⟨⟨(R Z296 u69 69),Z3980,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1069 85),(R u101 Z1934 101),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z525,Z4049,Z525,Z525⟩,Z1226,(R u106 Z2251 106),Z3491⟩,⟨⟨Z698,(R Z4130 u124 124),Z698,Z698⟩,Z1529,Z2486,Z3746⟩⟩,⟨⟨⟨Z88,Z3930,Z88,Z88⟩,Z930,(R u106 Z1753 106),Z2854⟩,⟨⟨Z378,Z3998,Z378,Z378⟩,(R u85 Z1110 85),(R u101 Z1995 101),Z3304⟩,⟨⟨Z559,Z4066,Z559,Z559⟩,Z1358,Z2332,Z3522⟩,⟨⟨Z772,Z4146,Z772,Z772⟩,Z1550,(R Z2619 u59 59),Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3946,(R u65 Z129 65),(R u65 Z129 65)⟩,Z969,Z1814,Z2889⟩,⟨⟨Z459,Z4015,Z459,Z459⟩,(R u85 Z1168 85),Z2044,Z3328⟩,⟨⟨Z603,Z4085,Z603,Z603⟩,Z1426,Z2394,Z3593⟩,⟨⟨Z790,Z4163,Z790,Z790⟩,Z1579,Z2677,Z3862⟩⟩,⟨⟨⟨Z178,Z3963,Z178,Z178⟩,(R Z1015 u28 28),(R u101 Z1889 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z499,Z4032,Z499,Z499⟩,Z1202,(R u106 Z2158 106),Z3403⟩,⟨⟨Z660,(R Z4104 u36 36),Z660,Z660⟩,(R u85 Z1487 85),Z2428,Z3651⟩,⟨Z812,Z1601,Z2753,Z3896⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
