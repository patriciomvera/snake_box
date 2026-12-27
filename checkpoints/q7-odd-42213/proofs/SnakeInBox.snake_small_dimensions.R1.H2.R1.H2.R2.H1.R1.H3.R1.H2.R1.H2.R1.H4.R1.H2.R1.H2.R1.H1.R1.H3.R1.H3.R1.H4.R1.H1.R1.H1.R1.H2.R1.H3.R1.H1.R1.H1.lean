import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2743080 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 17046986878) (lf 1351717) (lf 1351717)) (lf 35738356146207) (lf 140752589668560)) (node (node (lf 11342520453) (lf 3408193) (lf 11342520453) (lf 11342520453)) (node (lf 483373) (lf 1597547) (lf 483373) (lf 483373)) (lf 15369609413) (lf 9150666052579048063144)) (node (node (lf 30238247673863) (lf 3252619) (lf 30238247673863) (lf 30238247673863)) (lf 132503030849681) (lf 7449862223) (lf 9445818464107210014896)) (node (node (lf 720662262378037388) (lf 10469269532) (lf 720662262378037388) (lf 720662262378037388)) (lf 136902151184567) (lf 999917328870719638) (lf 14020088509751603462204))) (node (node (node (lf 872488965) (lf 3473689) (lf 872488965) (lf 872488965)) (node (lf 8412526037914533249156) (lf 105565196386356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117047) (lf 1062975421309026468)) (node (node (lf 113810124972175) (lf 3293521) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685025453) (lf 138552827412566) (lf 12685025453) (lf 12685025453)) (lf 127007486173319) (lf 132507057823917)) (node (node (lf 118209782210711) (lf 3539325) (lf 118209782210711) (lf 118209782210711)) (lf 3557187603) (lf 62127843434513) (lf 679987)) (node (node (lf 105014032031887) (lf 139648446742556) (lf 105014032031887) (lf 105014032031887)) (lf 12685107355) (lf 68725987057693) (lf 141304358985951))) (node (node (node (lf 7231862348606289805445) (lf 3227943) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100616656707719) (lf 117659958689846) (lf 100616656707719) (lf 100616656707719)) (lf 1441187619047702560) (lf 1071984270166999206)) (node (node (lf 1543675923) (lf 3408225) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 17047519358) (lf 7449600047) (lf 7449600047)) (lf 127557309071496) (lf 69826572574767)) (node (node (lf 1269787) (lf 9664225296) (lf 1269787) (lf 1269787)) (lf 93091568025196665124454420) (lf 123709085556881) (lf 8523800679)) (node (node (lf 53330676293663) (lf 138549069316126) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311917) (lf 69825364418591) (lf 141304358969537))) (node (node (node (lf 11208417415) (lf 3375413) (lf 11208417415) (lf 11208417415)) (node (lf 10920940892388331929636) (lf 12885778496) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 9445602264933327044768) (lf 136905372803303)) (node (node (lf 29139004497941) (lf 3342701) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622097) (lf 138555109113976) (lf 35737416622097) (lf 35737416622097)) (lf 7315628109) (lf 8855513644349823500462)) (node (node (lf 1286173) (lf 12080021528) (lf 1286173) (lf 1286173)) (lf 11437512784544503480342) (lf 1720516) (lf 8389615707)) (node (node (lf 106113677893777) (lf 15033172003) (lf 106113677893777) (lf 106113677893777)) (lf 106115557073053) (lf 140202699579599) (lf 9482770506746634698944)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293449) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10773132750418740527108) (lf 11274838056) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 69823216705591) (lf 1153045214564843680)) (node (node (lf 86321394720901) (lf 3522881) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433763) (lf 16644595832) (lf 1433763) (lf 1433763)) (lf 56630687948871) (lf 1007723)) (node (node (lf 47832446984211) (lf 3449251) (lf 47832446984211) (lf 47832446984211)) (lf 106114751766673) (lf 14966989007) (lf 9445818463007429755056)) (node (node (lf 1302559) (lf 100066027552796) (lf 1302559) (lf 1302559)) (lf 136901614280873) (lf 8120967193) (lf 140754468946108))) (node (node (node (lf 2483200005) (lf 3293467) (lf 2483200005) (lf 2483200005)) (node (lf 56628003282983) (lf 123157382692916) (lf 56628003282983) (lf 56628003282983)) (lf 105015911309471) (lf 61029808136231)) (node (node (lf 927828394321764486) (lf 3424599) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11611185293) (lf 15033262176) (lf 11611185293) (lf 11611185293)) (lf 15637995717) (lf 139104127590605)) (node (node (lf 963870386419851410) (lf 3441023) (lf 963870386419851410) (lf 963870386419851410)) (lf 12550840499) (lf 62128917192721) (lf 2056371)) (node (node (lf 8191210140627843104918) (lf 98966650126366) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12550824091) (lf 69825498701915) (lf 140203773386943))) (node (node (node (lf 2617319431) (lf 3424553) (lf 2617319431) (lf 2617319431)) (node (lf 127005875364007) (lf 12214689846) (lf 127005875364007) (lf 127005875364007)) (lf 106115691421857) (lf 1908841)) (node (node (lf 10134659219) (lf 3195235) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 138553901154406) (lf 12819243183) (lf 12819243183)) (lf 1695949) (lf 140203907735783)) (node (node (lf 10404369013426366930962) (lf 15302000656) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 101716973625493) (lf 16174948497) (lf 7986798647)) (node (node (lf 35736342732817) (lf 12080021539) (lf 35736342732817) (lf 35736342732817)) (lf 68723570810909) (lf 123710025195735) (lf 141304224751857))) (node (node (node (lf 1122313) (lf 3506485) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 138551351017536) (lf 101716168335525) (lf 101716168335525)) (lf 680003) (lf 136904835915945)) (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446957) (lf 15906513101) (lf 62129856946225)) (node (node (lf 51131384602653) (lf 1597464) (lf 51131384602653) (lf 51131384602653)) (lf 105015777091751) (lf 1605780) (lf 17114833147)) (node (node (lf 864779649745649808) (lf 15435874339) (lf 864779649745649808) (lf 864779649745649808)) (lf 139100905971885) (lf 9371954918371161194702) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 3490067) (lf 1597573) (lf 1597573)) (node (lf 99517145063557) (lf 15302197288) (lf 99517145063557) (lf 99517145063557)) (lf 69823216607263) (lf 15504023779)) (node (node (lf 112711552868493) (lf 3342663) (lf 112711552868493) (lf 112711552868493)) (node (lf 1053944579064430754) (lf 17047249022) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 14430101703) (lf 2056427)) (node (node (lf 47832446984199) (lf 3187075) (lf 47832446984199) (lf 47832446984199)) (lf 132504104607913) (lf 16040714439) (lf 958515)) (node (node (lf 86441664369572614550798358) (lf 117658213859356) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1116998273120780456) (lf 14967070931) (lf 69826438225983))) (node (node (node (lf 9463472261) (lf 3490079) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 15772057652) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833775) (lf 108203214782563847118569510)) (node (node (lf 114908697043081) (lf 3178841) (lf 114908697043081) (lf 114908697043081)) (node (lf 15906218125) (lf 138553498501216) (lf 15906218125) (lf 15906218125)) (lf 14027366537) (lf 8855504637150434525356)) (node (node (lf 1677910037) (lf 9663873040) (lf 1677910037) (lf 1677910037)) (lf 12550824083) (lf 14027448465) (lf 137454121795762)) (node (node (lf 1318945) (lf 13087522846) (lf 1318945) (lf 1318945)) (lf 35738222026805) (lf 69825498701903) (lf 1153061708313116862))) (node (node (node (lf 4764917767) (lf 3195179) (lf 4764917767) (lf 4764917767)) (node (lf 8486322024707362447522) (lf 138550679928886) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 141300197728441) (lf 66528037642281)) (node (node (lf 10403111059) (lf 3408231) (lf 10403111059) (lf 10403111059)) (node (lf 11745419407) (lf 16643981419) (lf 11745419407) (lf 11745419407)) (lf 1794255) (lf 140203907735727)) (node (node (lf 120407194837147) (lf 136349106503696) (lf 120407194837147) (lf 120407194837147)) (lf 828761849185206420) (lf 12470404365078690807826) (lf 141303956185273)) (node (node (lf 53328528744465) (lf 12885426211) (lf 53328528744465) (lf 53328528744465)) (lf 106115557187741) (lf 140202833862871) (lf 141304224686273))) (node (node (node (lf 22541666164741) (lf 3424567) (lf 22541666164741) (lf 22541666164741)) (node (lf 128105521160357) (lf 15033172035) (lf 128105521160357) (lf 128105521160357)) (lf 1728707) (lf 132506789388457)) (node (node (lf 10537312389) (lf 3441009) (lf 10537312389) (lf 10537312389)) (lf 62126769446929) (lf 15906480269) (lf 13577312605488242360368)) (node (node (lf 85837127663781805736230924) (lf 15435874328) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 855785096552530070) (lf 6376054807) (lf 17114816699)) (node (node (lf 303139) (lf 1925283) (lf 303139) (lf 303139)) (lf 9298023808194401632412) (lf 1843297) (lf 3260675)))) (node (node (node (node (lf 1335443) (lf 3277079) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 136350717116456) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405471) (lf 130307497435301)) (node (node (lf 43432789811215) (lf 3293515) (lf 43432789811215) (lf 43432789811215)) (node (lf 7315267629) (lf 14362173526) (lf 7315267629) (lf 7315267629)) (lf 14430036103) (lf 13429734148749316948012)) (node (node (lf 118208171532435) (lf 3416479) (lf 118208171532435) (lf 118208171532435)) (lf 8855234388183685070992) (lf 16040714383) (lf 1007715)) (node (node (lf 88521357582479) (lf 10469859356) (lf 88521357582479) (lf 88521357582479)) (lf 4228341787) (lf 16846119067) (lf 14093884496544365527102))) (node (node (node (lf 11074117765) (lf 3227941) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 139650057355316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371810785588751548590) (lf 128108608413863)) (node (node (lf 7674638247921714299016) (lf 3178845) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4228243495) (lf 1925348) (lf 4228243495) (lf 4228243495)) (lf 114362498449544) (lf 69826572574823)) (node (node (lf 18143619751945) (lf 10939924496) (lf 18143619751945) (lf 18143619751945)) (lf 11363464594523139899412) (lf 15101206733) (lf 8523817079)) (node (node (lf 18144022437905) (lf 126454441230366) (lf 18144022437905) (lf 18144022437905)) (lf 68723570860061) (lf 52232909938719) (lf 141304359002337))) (node (node (node (lf 13355786375) (lf 3326251) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663461) (lf 117660629778496) (lf 26940786663461) (lf 26940786663461)) (lf 7121298999747529801888) (lf 132506789404901)) (node (node (lf 7748434236364146507923) (lf 3178857) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715618958) (lf 17047576702) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 5436448837) (lf 131407143362735)) (node (node (lf 837756402579759250) (lf 10603446296) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437260579116744491030) (lf 14698602707) (lf 16712007864)) (node (node (lf 123705863954589) (lf 1335363) (lf 123705863954589) (lf 123705863954589)) (lf 139100906021021) (lf 140202833862815) (lf 141303956119745))) (node (node (node (lf 92918464454791) (lf 3178813) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560118005452542083208) (lf 15435874371) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13758931077) (lf 16712081641)) (node (node (lf 1237015) (lf 3359091) (lf 1237015) (lf 1237015)) (lf 97318524493969) (lf 6376005711) (lf 132507192107217)) (node (node (lf 88521223348365) (lf 16643981336) (lf 88521223348365) (lf 88521223348365)) (lf 106115288719541) (lf 122060220809414) (lf 14020088513050675347548)) (node (node (lf 1351843) (lf 16644333688) (lf 1351843) (lf 1351843)) (lf 69823350956091) (lf 141302345490641) (lf 3350935))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 98967321215016) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956079) (lf 123709957996704)) (node (node (lf 11342585993) (lf 3440961) (lf 11342585993) (lf 11342585993)) (node (lf 10994736881380318609442) (lf 16107044931) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 13758931077) (lf 893035)) (node (node (lf 47832447000599) (lf 3375481) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766697) (lf 7449731087) (lf 8892402629997261095088)) (node (node (lf 846764701413228692) (lf 10940022812) (lf 846764701413228692) (lf 846764701413228692)) (lf 136901614297257) (lf 8120967255) (lf 141304224768237))) (node (node (node (lf 1409359877) (lf 3490073) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 12080144436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691307167) (lf 1062977070777794724)) (node (node (lf 96217938911367) (lf 3227987) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879686285) (lf 139652339056726) (lf 11879686285) (lf 11879686285)) (lf 127008023044231) (lf 139104396091597)) (node (node (lf 118209782145159) (lf 3359103) (lf 118209782145159) (lf 118209782145159)) (lf 3959873587) (lf 62128917192781) (lf 111830139851395718072385586)) (node (node (lf 122606218043535) (lf 10603487262) (lf 122606218043535) (lf 122606218043535)) (lf 16845873339) (lf 68725718491165) (lf 141304358985919))) (node (node (node (lf 1105927) (lf 3309863) (lf 1105927) (lf 1105927)) (node (lf 127005875314855) (lf 123157516910646) (lf 127005875314855) (lf 127005875314855)) (lf 11806208975238779502624) (lf 1044962122311188646)) (node (node (lf 1812111379) (lf 3490145) (lf 1812111379) (lf 1812111379)) (node (lf 7449468943) (lf 15435915366) (lf 7449468943) (lf 7449468943)) (lf 647235) (lf 69826438291503)) (node (node (lf 17044376608787) (lf 13087408144) (lf 17044376608787) (lf 17044376608787)) (lf 11363716799950764670996) (lf 132505178579089) (lf 8523800663)) (node (node (lf 18143888220177) (lf 139648580960286) (lf 18143888220177) (lf 18143888220177)) (lf 68723839311901) (lf 69825364353055) (lf 141304358904033))) (node (node (node (lf 13355901063) (lf 3391797) (lf 13355901063) (lf 13355901063)) (node (lf 10920940888539839889416) (lf 15772155968) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 9445602263833815416992) (lf 16175145191)) (node (node (lf 29138736029701) (lf 3162479) (lf 29138736029701) (lf 29138736029701)) (node (lf 62126769446959) (lf 139654620758136) (lf 62126769446959) (lf 62126769446959)) (lf 7315496973) (lf 9372026984762365821102)) (node (node (lf 51129237069845) (lf 12214255640) (lf 51129237069845) (lf 51129237069845)) (lf 93696104730988573316399126) (lf 1720468) (lf 8389615675)) (node (node (lf 123705863938193) (lf 15033720928) (lf 123705863938193) (lf 123705863938193)) (lf 139101174472877) (lf 122609976598687) (lf 9482770504547611443392)))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 13087604776) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705567) (lf 140752589553824)) (node (node (lf 95117487743109) (lf 3547567) (lf 95117487743109) (lf 95117487743109)) (node (lf 1532079) (lf 16912449603) (lf 1532079) (lf 1532079)) (lf 56630687883271) (lf 1941739)) (node (node (lf 30238650327047) (lf 3473785) (lf 30238650327047) (lf 30238650327047)) (lf 132504104607917) (lf 16040730831) (lf 974965)) (node (node (lf 34636831121431) (lf 105563585773596) (lf 34636831121431) (lf 34636831121431)) (lf 136902151184553) (lf 189124053827670) (lf 139105000063164))) (node (node (node (lf 4630683653) (lf 3440925) (lf 4630683653) (lf 4630683653)) (node (lf 30239321546759) (lf 15302295604) (lf 30239321546759) (lf 30239321546759)) (lf 140200551866551) (lf 108203214782563847118798918)) (node (node (lf 927837190414786694) (lf 3473751) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 15906218149) (lf 15772418144) (lf 15906218149) (lf 15906218149)) (lf 13356277897) (lf 139104127590573)) (node (node (lf 963870385950048390) (lf 3473791) (lf 963870385950048390) (lf 963870385950048390)) (lf 12148170899) (lf 12396644407632502292496) (lf 1859795)) (node (node (lf 8191210140627843104910) (lf 100066161770526) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 16845856923) (lf 53332690001999) (lf 1153061709118554334))) (node (node (node (lf 1543626759) (lf 3457321) (lf 1543626759) (lf 1543626759)) (node (lf 127005338427527) (lf 15772074038) (lf 127005338427527) (lf 127005338427527)) (lf 141300197744825) (lf 66528037642343)) (node (node (lf 10403094675) (lf 3228003) (lf 10403094675) (lf 10403094675)) (node (lf 11879702671) (lf 139653412798566) (lf 11879702671) (lf 11879702671)) (lf 1679555) (lf 132507192058063)) (node (node (lf 10404369013426501148690) (lf 126453501706256) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103915996881045) (lf 132506252353681) (lf 7986667575)) (node (node (lf 53328528777233) (lf 12080930868) (lf 53328528777233) (lf 53328528777233)) (lf 68723570745373) (lf 140202833862875) (lf 141304224751841))) (node (node (node (lf 13745036271623) (lf 3522869) (lf 13745036271623) (lf 13745036271623)) (node (lf 101716705222823) (lf 139650862661696) (lf 101716705222823) (lf 101716705222823)) (lf 811075) (lf 15638257833)) (node (node (lf 10537312403) (lf 3342703) (lf 10537312403) (lf 10537312403)) (lf 35737416572945) (lf 14027432077) (lf 62129722695729)) (node (node (lf 51131384569877) (lf 14362001432) (lf 51131384569877) (lf 51131384569877)) (lf 105015777091735) (lf 1761367) (lf 16980599003)) (node (node (lf 1008894837821505680) (lf 15436374118) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139100905971869) (lf 8265145767599913156766) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 126455112319016) (lf 125906229469349) (lf 125906229469349)) (lf 96111964126363120197550110) (lf 8634112179769926238370)) (node (node (lf 112710479093893) (lf 3162443) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 123159664394326) (lf 1417261) (lf 1417261)) (lf 15503843527) (lf 1941613)) (node (node (lf 84023517438318590189256710) (lf 3219847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030800529) (lf 13893165199) (lf 1007735)) (node (node (lf 86441664369572614550798350) (lf 123155772080156) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1116998273120764072) (lf 16846151899) (lf 14093884496544902529118))) (node (node (node (lf 10000343173) (lf 3522847) (lf 10000343173) (lf 10000343173)) (node (lf 56628540137479) (lf 131953475846196) (lf 56628540137479) (lf 56628540137479)) (lf 140200551833759) (lf 108203214782563297027211302)) (node (node (lf 114910844559501) (lf 3211609) (lf 114910844559501) (lf 114910844559501)) (node (lf 3288719399) (lf 139653010145376) (lf 3288719399) (lf 3288719399)) (lf 15637979273) (lf 9298240007368015970476)) (node (node (lf 18143619768329) (lf 85771570872336) (lf 18143619768329) (lf 18143619768329)) (lf 6863008549520194945170) (lf 132506252353743) (lf 8389599349)) (node (node (lf 18144022470681) (lf 117658348077086) (lf 18144022470681) (lf 18144022470681)) (lf 68723839311931) (lf 53332689936415) (lf 1148555359906676926))) (node (node (node (lf 4765048839) (lf 3244331) (lf 4765048839) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 139650191573046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115557105825) (lf 1621361844068098150)) (node (node (lf 14161207443) (lf 3424615) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 16644923512) (lf 16040452263) (lf 16040452263)) (lf 1925327) (lf 132507191861423)) (node (node (lf 102814874558611) (lf 138548129792016) (lf 102814874558611) (lf 102814874558611)) (lf 846776247694688404) (lf 1761491) (lf 17181909224)) (node (node (lf 53330676293657) (lf 12886237248) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472891) (lf 123710025162911) (lf 141304224555201))) (node (node (node (lf 22541666230281) (lf 3473719) (lf 22541666230281) (lf 22541666230281)) (node (lf 6789194545579406164104) (lf 15033983072) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1859779) (lf 16712016101)) (node (node (lf 12147990677) (lf 3457393) (lf 12147990677) (lf 12147990677)) (lf 91880723694654925561987088) (lf 1062963875027648652) (lf 13577312604388730732592)) (node (node (lf 88521223397525) (lf 876568) (lf 88521223397525) (lf 88521223397525)) (lf 828762948696850582) (lf 5839052823) (lf 16846119099)) (node (node (lf 319523) (lf 16107044899) (lf 319523) (lf 319523)) (lf 1564735) (lf 6510321745) (lf 3293443)))) (node (node (node (node (lf 1597587) (lf 3293463) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 138549740404776) (lf 125906229436549) (lf 125906229436549)) (lf 140200686117051) (lf 1062977070778040516)) (node (node (lf 9961593105863934074886) (lf 3342667) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 7315234853) (lf 15772336214) (lf 7315234853) (lf 7315234853)) (lf 15503777927) (lf 13429788191944845393964)) (node (node (lf 118209782145171) (lf 3441021) (lf 118209782145171) (lf 118209782145171)) (lf 1466419) (lf 8781650092566125265038) (lf 1007699)) (node (node (lf 122606352326807) (lf 131951865233436) (lf 122606352326807) (lf 122606352326807)) (lf 8254906427) (lf 1126021967331868826) (lf 14093884494345342271550))) (node (node (node (lf 11074183301) (lf 3309861) (lf 11074183301) (lf 11074183301)) (node (lf 100617059377319) (lf 105565330604086) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751483038) (lf 127008828350631)) (node (node (lf 7674638256168252850316) (lf 3211615) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3154436111) (lf 16107995248) (lf 3154436111) (lf 3154436111)) (lf 1044949476048404616) (lf 62129856897103)) (node (node (lf 2214797333) (lf 92368640737296) (lf 2214797333) (lf 2214797333)) (lf 11363716799950764785700) (lf 16174948557) (lf 8121147495)) (node (node (lf 35736342749209) (lf 10604077086) (lf 35736342749209) (lf 35736342749209)) (lf 35738221977645) (lf 69825364451359) (lf 141304359002305))) (node (node (node (lf 10134610055) (lf 3457327) (lf 10134610055) (lf 10134610055)) (node (lf 26940786663433) (lf 123158187999296) (lf 26940786663433) (lf 26940786663433)) (lf 9445602264933595545776) (lf 136904835916005)) (node (node (lf 1220629) (lf 3211625) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 136355548954736) (lf 1450033) (lf 1450033)) (lf 6241787981) (lf 140203773255855)) (node (node (lf 981871590655615122) (lf 286744) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437512784544503578662) (lf 14430134419) (lf 140754200363192)) (node (node (lf 106113677910161) (lf 1597603) (lf 106113677910161) (lf 106113677910161)) (lf 106115557138605) (lf 140202699612375) (lf 141303419248833))) (node (node (node (lf 9731907719) (lf 3211583) (lf 9731907719) (lf 9731907719)) (node (lf 8560118009301034123400) (lf 15436636262) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1876165) (lf 136905372803241)) (node (node (lf 30238247673875) (lf 3391859) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849705) (lf 7449747535) (lf 141303419363537)) (node (node (lf 103914654638229) (lf 16912449560) (lf 103914654638229) (lf 103914654638229)) (lf 101717107974313) (lf 122060220809366) (lf 14020088513050675347516)) (node (node (lf 1368227) (lf 16912449571) (lf 1368227) (lf 1368227)) (lf 35738356211759) (lf 123710025113761) (lf 3391749))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 29139809902597) (lf 100066832859176) (lf 29139809902597) (lf 29139809902597)) (lf 69823350956063) (lf 140752589668512)) (node (node (lf 756683911430455428) (lf 3473729) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1433773) (lf 16107724912) (lf 1433773) (lf 1433773)) (lf 15369543813) (lf 909419)) (node (node (lf 30238650327059) (lf 3408249) (lf 30238650327059) (lf 30238650327059)) (lf 97318390276241) (lf 100949364644900102929432590) (lf 9445818464107209818288)) (node (node (lf 846764701413228684) (lf 92369446043676) (lf 846764701413228684) (lf 846764701413228684)) (lf 106115288703145) (lf 6510272537) (lf 140754468946156))) (node (node (node (lf 2483101701) (lf 3522841) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 13087703092) (lf 1368103) (lf 1368103)) (lf 140200686117039) (lf 1892455)) (node (node (lf 113810124955783) (lf 3277139) (lf 113810124955783) (lf 113810124955783)) (node (lf 15906250925) (lf 15302656096) (lf 15906250925) (lf 15906250925)) (lf 8486466157489704943750) (lf 139104396091565)) (node (node (lf 819742003734659206) (lf 3383707) (lf 819742003734659206) (lf 819742003734659206)) (lf 3691405331) (lf 53331750395921) (lf 2056419)) (node (node (lf 7010483411371519295630) (lf 10940039198) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 12819325083) (lf 12839366271999406604316) (lf 141304358887647))) (node (node (node (lf 1006706695) (lf 3375401) (lf 1006706695) (lf 1006706695)) (node (lf 127004935774343) (lf 15302311990) (lf 127004935774343) (lf 127004935774343)) (lf 1441187619047604256) (lf 1071984270166769830)) (node (node (lf 3422773267) (lf 3514795) (lf 3422773267) (lf 3422773267)) (node (lf 91277957943850287122137102) (lf 131956831289446) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 745539) (lf 110620845065368920025317422)) (node (node (lf 32437673631771) (lf 117657408552976) (lf 32437673631771) (lf 32437673631771)) (lf 101716973740181) (lf 16175079633) (lf 8523800631)) (node (node (lf 35736342732825) (lf 11274616867) (lf 35736342732825) (lf 35736342732825)) (lf 33538661785629) (lf 105784551419033653416149022) (lf 141304358904001))) (node (node (node (lf 13356032135) (lf 3424565) (lf 13356032135) (lf 13356032135)) (node (lf 10920940892388331929608) (lf 131954281152576) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1597507) (lf 132506789404841)) (node (node (lf 29139004465157) (lf 3211631) (lf 29139004465157) (lf 29139004465157)) (node (lf 26941055115281) (lf 139654889193596) (lf 26941055115281) (lf 26941055115281)) (lf 100344827939109294114897932) (lf 1974385)) (node (node (lf 51131384569883) (lf 12885426200) (lf 51131384569883) (lf 51131384569883)) (lf 105015777091763) (lf 14094467220) (lf 8523833435)) (node (node (lf 123708011454621) (lf 1867811) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472861) (lf 140202699579551) (lf 9482761497348356702400)))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 117659019165736) (lf 95119098552453) (lf 95119098552453)) (lf 69823216672815) (lf 1859683)) (node (node (lf 95118293082253) (lf 3211591) (lf 95118293082253) (lf 95118293082253)) (node (lf 1925295) (lf 16913031292) (lf 1925295) (lf 1925295)) (lf 12027664488512300269574) (lf 1958123)) (node (node (lf 47830836371463) (lf 3506553) (lf 47830836371463) (lf 47830836371463)) (lf 132503030833297) (lf 14027448463) (lf 1007733)) (node (node (lf 52231030448159) (lf 10469531676) (lf 52231030448159) (lf 52231030448159)) (lf 864792845495992488) (lf 189124053745688) (lf 140754468831420))) (node (node (node (lf 4630814725) (lf 3490077) (lf 4630814725) (lf 4630814725)) (node (lf 56628540153895) (lf 126455917625396) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866527) (lf 108203214782563847118798886)) (node (node (lf 26939175854089) (lf 3490135) (lf 26939175854089) (lf 26939175854089)) (node (lf 12684992653) (lf 131956428636256) (lf 12684992653) (lf 12684992653)) (lf 15638077639) (lf 130307497500845)) (node (node (lf 963870386419851398) (lf 3506559) (lf 963870386419851398) (lf 963870386419851398)) (lf 12550856883) (lf 15101206735) (lf 1859763)) (node (node (lf 8191210140627843072142) (lf 105563719991326) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9224227824150620029082) (lf 69825498701911) (lf 1153061709118554302))) (node (node (node (lf 4764852231) (lf 3522857) (lf 4764852231) (lf 4764852231)) (node (lf 127005875298439) (lf 131953610063926) (lf 127005875298439) (lf 127005875298439)) (lf 141300197744801) (lf 62129454243881)) (node (node (lf 12013707411) (lf 3342691) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 16107044971) (lf 16040468655) (lf 16040468655)) (lf 1794253) (lf 132507192058031)) (node (node (lf 87421711769747) (lf 9664552976) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163571364) (lf 1728595) (lf 2039929)) (node (node (lf 53330676293661) (lf 12214255651) (lf 53330676293661) (lf 53330676293661)) (lf 95507501207548606221221916) (lf 123710025195679) (lf 141304224751809))) (node (node (node (lf 22541666164743) (lf 3359031) (lf 22541666164743) (lf 22541666164743)) (node (lf 101716168335497) (lf 14362001475) (lf 101716168335497) (lf 101716168335497)) (lf 1614019) (lf 136905372803301)) (node (node (lf 12147925139) (lf 3375473) (lf 12147925139) (lf 12147925139)) (lf 62126769446953) (lf 15906480325) (lf 13577312605488510992464)) (node (node (lf 85835946946058649289785356) (lf 15033171992) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 101717107859607) (lf 6376054867) (lf 16980598971)) (node (node (lf 1008911880453062800) (lf 1925155) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 139100905906333) (lf 9371954918371161129118) (lf 3227907)))) (node (node (node (node (lf 1335431) (lf 3293461) (lf 1335431) (lf 1335431)) (node (lf 125905424130181) (lf 11275165736) (lf 125905424130181) (lf 125905424130181)) (lf 96114251522628260181950494) (lf 130307766132933)) (node (node (lf 918828892453707908) (lf 3195211) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288703013) (lf 15302574166) (lf 3288703013) (lf 3288703013)) (lf 13893165191) (lf 68727060930637)) (node (node (lf 84023517546408279781031942) (lf 3375485) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132504104607889) (lf 16040845519) (lf 974931)) (node (node (lf 86441664369572614550765582) (lf 15302098972) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1531963) (lf 14967070875) (lf 14093884496544902529086))) (node (node (node (lf 11074084997) (lf 3178789) (lf 11074084997) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 136351522422836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551768223) (lf 128108608643271)) (node (node (lf 6493974569610265067656) (lf 3227993) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4228259887) (lf 15436906598) (lf 4228259887) (lf 4228259887)) (lf 15638077577) (lf 9298226494919463764140)) (node (node (lf 2214797335) (lf 86871082516496) (lf 2214797335) (lf 2214797335)) (lf 1482805) (lf 123709085573265) (lf 8121131061)) (node (node (lf 35736342749213) (lf 123155906297886) (lf 35736342749213) (lf 35736342749213)) (lf 33539064504349) (lf 69825498701855) (lf 141304359002361))) (node (node (node (lf 10134560903) (lf 3260715) (lf 10134560903) (lf 10134560903)) (node (lf 8486322021408760414342) (lf 12885450816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 141300197695665) (lf 1621357445551800360)) (node (node (lf 12013756563) (lf 3457383) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 16912449643) (lf 16040583343) (lf 16040583343)) (lf 1794243) (lf 140203773452495)) (node (node (lf 120407060603027) (lf 139647641436176) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163456660) (lf 1794259) (lf 140754200363192)) (node (node (lf 53330676293649) (lf 548899) (lf 53330676293649) (lf 53330676293649)) (lf 103916399665309) (lf 140202833862863) (lf 141303956250849))) (node (node (node (lf 9739988966106397196292) (lf 3506487) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8560118009301034123428) (lf 1867843) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1679557) (lf 136904835899561)) (node (node (lf 12147925125) (lf 3482023) (lf 12147925125) (lf 12147925125)) (lf 91882494582086001678942224) (lf 1695823) (lf 132507192107241)) (node (node (lf 86322065875085) (lf 1925144) (lf 86322065875085) (lf 86322065875085)) (lf 855785096552431766) (lf 103367511432038389123694614) (lf 9372081034554964132026)) (node (node (lf 417827) (lf 16107462768) (lf 417827) (lf 417827)) (lf 35738356244535) (lf 6510321697) (lf 3318163)))) (node (node (node (node (lf 873787397950718084) (lf 3375385) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 139649252048936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691372719) (lf 1062977070778040484)) (node (node (lf 87420906365063) (lf 3391821) (lf 87420906365063) (lf 87420906365063)) (node (lf 7315234829) (lf 131955757547606) (lf 7315234829) (lf 7315234829)) (lf 127008023109831) (lf 139104396091621)) (node (node (lf 100615985488007) (lf 3473789) (lf 100615985488007) (lf 100615985488007)) (lf 3691421747) (lf 1712209) (lf 1007667)) (node (node (lf 122608365609119) (lf 136349911810076) (lf 122608365609119) (lf 122608365609119)) (lf 12819341499) (lf 68725718605853) (lf 115457101795695841518534718))) (node (node (node (lf 13221666949) (lf 3162407) (lf 13221666949) (lf 13221666949)) (node (lf 96218610196615) (lf 12214362166) (lf 96218610196615) (lf 96218610196615)) (lf 1581121) (lf 131407143297191)) (node (node (lf 7674638256168252850312) (lf 3318163) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 7449468967) (lf 16644866168) (lf 7449468967) (lf 7449468967)) (lf 127556637982856) (lf 62129856897071)) (node (node (lf 2214797321) (lf 98965710602256) (lf 2214797321) (lf 2214797321)) (lf 11363716799950764785684) (lf 14027432081) (lf 8121147479)) (node (node (lf 53328528793625) (lf 131951999451166) (lf 53328528793625) (lf 53328528793625)) (lf 35738221977629) (lf 69825364418639) (lf 141304358969585))) (node (node (node (lf 11208351879) (lf 3178801) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128487) (lf 15302393920) (lf 57727649128487) (lf 57727649128487)) (lf 9445602264933595545760) (lf 15638257893)) (node (node (lf 29138736029715) (lf 3260777) (lf 29138736029715) (lf 29138736029715)) (node (lf 26941189333009) (lf 138554572243056) (lf 26941189333009) (lf 26941189333009)) (lf 7315529805) (lf 9372026984762366017742)) (node (node (lf 981886983818403986) (lf 1335320) (lf 981886983818403986) (lf 981886983818403986)) (lf 11437512784544503578646) (lf 14698569875) (lf 2056315)) (node (node (lf 123705863954577) (lf 14362001443) (lf 123705863954577) (lf 123705863954577)) (lf 106115557138589) (lf 122610245099679) (lf 9482770506747171700960))) (node (node (node (lf 11342520455) (lf 3277119) (lf 11342520455) (lf 11342520455)) (node (lf 8560118009301034107016) (lf 876611) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1613957) (lf 16175145129)) (node (node (lf 30238650343447) (lf 3506547) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783057) (lf 6375989319) (lf 141303419347153)) (node (node (lf 103914386137229) (lf 17046683672) (lf 103914386137229) (lf 103914386137229)) (lf 136901614297269) (lf 118211594469526) (lf 14020088513050675216444)) (node (node (lf 1466531) (lf 16912769148) (lf 1466531) (lf 1466531)) (lf 35738356211743) (lf 141302345490593) (lf 3416479))))) (node (node (node (node (node (lf 548883) (lf 3178761) (lf 548883) (lf 548883)) (node (lf 10773096719422698307588) (lf 105564391079976) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 34638576148511) (lf 1153045214564843680)) (node (node (lf 9887797121270329483268) (lf 3506497) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1532077) (lf 16643981379) (lf 1532077) (lf 1532077)) (lf 1630279) (lf 876643)) (node (node (lf 47830836371475) (lf 3424633) (lf 47830836371475) (lf 47830836371475)) (lf 132503030833321) (lf 14027448519) (lf 9445818464106941382832)) (node (node (lf 846764701413179532) (lf 98966515908636) (lf 846764701413179532) (lf 846764701413179532)) (lf 136902151184565) (lf 8120885273) (lf 1153060609606910140))) (node (node (node (lf 2483134469) (lf 3162395) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 117659824472116) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117023) (lf 56631493189671)) (node (node (lf 113811198828687) (lf 3359063) (lf 113811198828687) (lf 113811198828687)) (node (lf 12684992677) (lf 126458870415456) (lf 12684992677) (lf 12684992677)) (lf 14027382981) (lf 132507057627309)) (node (node (lf 963857191810515078) (lf 3408255) (lf 963857191810515078) (lf 963857191810515078)) (lf 12282405043) (lf 62127843418129) (lf 2056403)) (node (node (lf 8191075032088930599054) (lf 92369580261406) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 16845889723) (lf 1826911) (lf 140204578824383))) (node (node (node (lf 1543577607) (lf 3408169) (lf 1543577607) (lf 1543577607)) (node (lf 100617059360903) (lf 126456051843126) (lf 100617059360903) (lf 100617059360903)) (lf 1441187618913386528) (lf 1071983720075411622)) (node (node (lf 82814444134824463330082835) (lf 3539297) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702695) (lf 136354877866086) (lf 11879702695) (lf 11879702695)) (lf 12175328519692063703106) (lf 110621361574202983892762670)) (node (node (lf 50029859676187) (lf 123154966773776) (lf 50029859676187) (lf 50029859676187)) (lf 103916265447573) (lf 15101206673) (lf 7986798679)) (node (node (lf 53328528777241) (lf 11275624488) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810925) (lf 105785658228184424664121374) (lf 141304358772929))) (node (node (node (lf 7305658333200028598407) (lf 3473717) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10920940892388331913224) (lf 136352327729216) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 581699) (lf 16712016103)) (node (node (lf 10182728842672787832836) (lf 3244399) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 62125695672361) (lf 14027432133) (lf 62129856946281)) (node (node (lf 51129505521685) (lf 548888) (lf 51129505521685) (lf 51129505521685)) (lf 101717107957927) (lf 14094467220) (lf 8523833403)) (node (node (lf 123708011454609) (lf 1867939) (lf 123708011454609) (lf 123708011454609)) (lf 103915996946589) (lf 140202699514015) (lf 3162371)))) (node (node (node (node (lf 1335429) (lf 3293455) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 123156577386536) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672799) (lf 13060772241828601151522)) (node (node (lf 112710479126669) (lf 3293511) (lf 112710479126669) (lf 112710479126669)) (node (lf 1532067) (lf 17046683715) (lf 1532067) (lf 1532067)) (lf 12027736546106338197510) (lf 1925347)) (node (node (lf 47832447049751) (lf 3539321) (lf 47832447049751) (lf 47832447049751)) (lf 106114751733905) (lf 14966972615) (lf 958563)) (node (node (lf 52231030431771) (lf 13087506460) (lf 52231030431771) (lf 52231030431771)) (lf 1116998273120780468) (lf 6376104027) (lf 2089087))) (node (node (node (lf 78582687194285503361908741) (lf 3359007) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 56627600613383) (lf 12080472116) (lf 56627600613383) (lf 56627600613383)) (lf 105015642808479) (lf 108203214755541699262988326)) (node (node (lf 26939175837705) (lf 3539287) (lf 26939175837705) (lf 26939175837705)) (node (lf 15906349229) (lf 136354475212896) (lf 15906349229) (lf 15906349229)) (lf 15638077637) (lf 139104127393965)) (node (node (lf 18143619768341) (lf 3539327) (lf 18143619768341) (lf 18143619768341)) (lf 12282388627) (lf 16174948559) (lf 1728691)) (node (node (lf 8191210140077751713934) (lf 10603749406) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1548349) (lf 53332690001951) (lf 1153061709118423230))) (node (node (node (lf 2617434119) (lf 3162411) (lf 2617434119) (lf 2617434119)) (node (lf 6715398561535624495238) (lf 136351656640566) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115557171361) (lf 66527500754985)) (node (node (lf 14161191059) (lf 3359079) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 16108052592) (lf 12819226791) (lf 12819226791)) (lf 1695939) (lf 140203907735759)) (node (node (lf 102815008792731) (lf 131951059927056) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163571348) (lf 5839151123) (lf 1693419988264583272)) (node (node (lf 35736342700049) (lf 12215148598) (lf 35736342700049) (lf 35736342700049)) (lf 106115557187765) (lf 123710025162959) (lf 141304224686305))) (node (node (node (lf 13745036271621) (lf 3408183) (lf 13745036271621) (lf 13745036271621)) (node (lf 101716168319113) (lf 14362894422) (lf 101716168319113) (lf 101716168319113)) (lf 1630403) (lf 16175145189)) (node (node (lf 99516339626117) (lf 3408241) (lf 99516339626117) (lf 99516339626117)) (lf 62125695639569) (lf 13758931085) (lf 13577312605488510992432)) (node (node (lf 85837127663781805736280084) (lf 1867800) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855785096552530086) (lf 6376054855) (lf 17114816731)) (node (node (lf 1335331) (lf 1335403) (lf 1335331) (lf 1335331)) (lf 7084401006900703232156) (lf 9371950412022486253726) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 3211543) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 131952670539816) (lf 99517413499013) (lf 99517413499013)) (lf 106115691405495) (lf 130307766132901)) (node (node (lf 1171471) (lf 3244363) (lf 1171471) (lf 1171471)) (node (lf 4094042157) (lf 126458199326806) (lf 4094042157) (lf 4094042157)) (lf 15503909063) (lf 68727060930605)) (node (node (lf 100615985488019) (lf 3391869) (lf 100615985488019) (lf 100615985488019)) (lf 8855301943827497320616) (lf 14966972559) (lf 974899)) (node (node (lf 105014166282395) (lf 126454307012636) (lf 105014166282395) (lf 105014166282395)) (lf 4228358203) (lf 14698569883) (lf 14093884496544902398014))) (node (node (node (lf 13221568645) (lf 3195173) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 138550545711156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7084410014100092207262) (lf 131407277777095)) (node (node (lf 7674566190327676371080) (lf 3277145) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7449485359) (lf 1867883) (lf 7449485359) (lf 7449485359)) (lf 127557309087940) (lf 1957999)) (node (node (lf 1677910025) (lf 9663963152) (lf 1677910025) (lf 1677910025)) (lf 33538661720085) (lf 132505178595473) (lf 8389566517)) (node (node (lf 53328528793629) (lf 15302115358) (lf 53328528793629) (lf 53328528793629)) (lf 68723570860085) (lf 69825364451415) (lf 141304359002353))) (node (node (node (lf 11208302727) (lf 3309867) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 13087801408) (lf 1384489) (lf 1384489)) (lf 141300197695649) (lf 1621361844068098088)) (node (node (lf 14161240211) (lf 3539303) (lf 14161240211) (lf 14161240211)) (node (lf 16040452239) (lf 17046683755) (lf 16040452239) (lf 16040452239)) (lf 1053962173398220994) (lf 140203773452463)) (node (node (lf 120409073885339) (lf 10469212184) (lf 120409073885339) (lf 120409073885339)) (lf 1499191) (lf 1728659) (lf 17181909176)) (node (node (lf 88521357631633) (lf 1597475) (lf 88521357631633) (lf 88521357631633)) (lf 139100906021045) (lf 123710025097375) (lf 141303956250817))) (node (node (node (lf 9740061023700435124228) (lf 3522871) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8560081976655523119240) (lf 1867971) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15369609413) (lf 15638241449)) (node (node (lf 810733704834072708) (lf 3539313) (lf 810733704834072708) (lf 810733704834072708)) (lf 106114751783081) (lf 5436465223) (lf 141303419363565)) (node (node (lf 103914386186381) (lf 16107044888) (lf 103914386186381) (lf 103914386186381)) (lf 855784546461073558) (lf 122609976631447) (lf 2072701)) (node (node (lf 811043) (lf 16643981347) (lf 811043) (lf 811043)) (lf 35738356244511) (lf 12986944728738600452128) (lf 3326211)))) (node (node (node (node (lf 1089541) (lf 3424537) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 100067638165556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691372703) (lf 1044961022799544484)) (node (node (lf 96217938927759) (lf 3457359) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879686309) (lf 136353804124246) (lf 11879686309) (lf 11879686309)) (lf 118211393151111) (lf 132507057823949)) (node (node (lf 118208171532423) (lf 3506557) (lf 118208171532423) (lf 118208171532423)) (lf 3959857203) (lf 62128917192783) (lf 811059)) (node (node (lf 122606218076311) (lf 138548935098396) (lf 122606218076311) (lf 122606218076311)) (lf 12685107379) (lf 53332555702301) (lf 141304358985967))) (node (node (node (lf 13221798021) (lf 3211559) (lf 13221798021) (lf 13221798021)) (node (lf 127005338443943) (lf 13087719478) (lf 127005338443943) (lf 127005338443943)) (lf 1441187619047702576) (lf 1071984270166999238)) (node (node (lf 7674638256168252833928) (lf 3375457) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243471) (lf 16913301628) (lf 4228243471) (lf 4228243471)) (lf 127557309087880) (lf 69826572574799)) (node (node (lf 10330320810210796666888) (lf 105562780467216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363716796102272647188) (lf 132506252353741) (lf 8121147447)) (node (node (lf 35736342749201) (lf 136350046027806) (lf 35736342749201) (lf 35736342749201)) (lf 68723839311925) (lf 52232641437727) (lf 141304358969569))) (node (node (node (lf 13355835527) (lf 3211569) (lf 13355835527) (lf 13355835527)) (node (lf 10920688686960707141640) (lf 126456722931776) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 9445602264933595480224) (lf 128108608659625)) (node (node (lf 29139004465171) (lf 3309933) (lf 29139004465171) (lf 29139004465171)) (node (lf 62125695688745) (lf 139654083887216) (lf 62125695688745) (lf 62125695688745)) (lf 5436448781) (lf 9372026984762366017710)) (node (node (lf 981886983952621714) (lf 11274616856) (lf 981886983952621714) (lf 981886983952621714)) (lf 11437512780695877238806) (lf 14161584277) (lf 8523849851)) (node (node (lf 123708011454623) (lf 14362632278) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472885) (lf 140202699612319) (lf 9482770506747171700928))) (node (node (node (lf 9731907717) (lf 3375425) (lf 9731907717) (lf 9731907717)) (node (lf 385069) (lf 1925187) (lf 385069) (lf 385069)) (lf 15369543813) (lf 16712016041)) (node (node (lf 47830836387863) (lf 3539315) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607919) (lf 7449731143) (lf 9445818464107210014928)) (node (node (lf 6936696433977169445004) (lf 86871887822876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115288719529) (lf 122060220711062) (lf 14020088513050138345532)) (node (node (lf 1859747) (lf 17046683683) (lf 1859747) (lf 1859747)) (lf 69823350956087) (lf 141302345375905) (lf 3449251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2b9e0da83fd0881 0x17aa574c3af0f15 0x1cbc2c883770aee 0x85c1f383548aef) (w 0xc9c1b84aeb81de 0x3bc108835495db 0x2bc63af879695df 0xa42579c745081e)) (q (w 0x1e5a20dc41b084a 0x146a38ac7150e36 0x57c2eb81ad00c6 0x1c6e14582c9059a) (w 0x15e257ac7c70c15 0x24944534af78bc2 0x18bc38f835e914f 0x2bee492886c95f3))) (q (q (w 0x16d45794afd903a 0x2c0648c891695ff 0x1eaa581c6b90f29 0xe840af4b058e4e) (w 0xd72583c181030e 0x2c2e3cb8b098e3a 0x1ffc400892910ea 0x135a586c8a9115a)) (q (w 0x72587c5d70b9a 0x15842b1803d01d6 0x2c4e39385629623 0xc741ae4b158f0a) (w 0x1e1258cc10f162f 0x24944914b1b8ed2 0x5fa58fc915163b 0x15fa0bfc14d01d2)))) (q (q (q (w 0x1592590c5cf0922 0x2c9607a8b2388fa 0x2c044774b278e4e 0xcf2477c6ed0ef2) (w 0x1ed458d4b2981c2 0x28d451b8a391657 0x1f343e58a5a965b 0x2ac43ec8a68965f)) (q (w 0x108c1484b2f965e 0x249448144198832 0x1eec3c444239246 0x77c5334b318ed2) (w 0x20aa599caaf137e 0x2202415c8651212 0x1ed45344b359232 0x244c44a4b378f82))) (q (q (w 0x2cee2a286009673 0x2cc259ec7690f11 0x23e43914b3f87be 0x199c3ac48f9900a) (w 0x1da41f487889683 0x1ed43a94b438f72 0x2abc5a3c667168b 0x2d265538ab31562)) (q (w 0x1bc25a5c90910c9 0x2bec4304b4d8c96 0x2d4633f875a969f 0x25e25a9c43306e1) (w 0x186a5aac96f0ce6 0xdfc4b24b578cee 0xd025acc96312be 0x190a1a0c1711056))))) (q (q (q (q (w 0x125c3214b5b8486 0x230e46288c296bb 0x15f25afcb3510c5 0xe2c4bc4b61892e) (w 0x15ea5b1c95f12ca 0x11d42b04b658ba6 0x2da63b4878696cf 0x17945b5c4990afd)) (q (w 0x2dbe1ff879696db 0x2daa5b8c38916a1 0x249443f4b738ba2 0x2dde3dc8b3c96eb) (w 0x1d6a5bccafb10fd 0x205c0894b7b8cf2 0x2df61818290902f 0xafe15f82bb06b5))) (q (q (w 0x182a5bfc4750ad1 0xc7419f4b818a8a 0xd0c38883389707 0xd0e49288ec8673) (w 0x19fc3ac4b85919e 0x2e2634e878c970f 0x11123fac7f51035 0x2004416481b96f2)) (q (w 0x215c45e8898905b 0x725c5c283098e 0x126400e4b8d81da 0x2e461058354971f) (w 0x21625c9c3df0f11 0x241242cc2830ff2 0x158a5cac8631232 0x109c0d64b978aa6)))) (q (q (q (w 0x2e6e1f587889733 0x12fa5cec74315c5 0xa425cfc4bd09ce 0x24644314ba1853e) (w 0x27e4544801c9747 0x2e9646288689513 0x15a25d3c4990af9 0x2eae23a8ba981d6)) (q (w 0xdd25d6c3eb069d 0x10ac1484baf8476 0x2dd65ba89229763 0x2d7c2234bb3888a) (w 0x2e3e2378b8e976b 0x2ede0fc81fb04f1 0x220c5dcc909120d 0x11145dec74f1777))) (q (q (w 0x2f062e48b6a977f 0x233a5e1c5d90359 0x1d943cb4bc5924a 0x2f263978372978f) (w 0xa0a5e5c76b0b35 0xd0c491485790ae 0x19ac122827a8687 0x2f363ed87069247)) (q (w 0x5562ae81550b35 0x2e660ef85d91731 0x2f3e3a08b751605 0x26c64d289b10039) (w 0x2eb20b8c5a102e1 0x2de42204bad864e 0x2d2e5a5891a97a3 0x16841e4877d067a)))))) (q (q (q (q (q (w 0x246a5e9c73701c2 0x2d2c3be4bd59212 0x2e3607a8b8c97af 0x15a25ecc5a10ef9) (w 0xaac10e8bdb8076 0x11ec30d861f04d2 0x2f763ac81fb152a 0x158c2aa8b7f09ad)) (q (w 0x7ec5ee8bdf971a 0x3c42b44bdd9536 0x135c00e847517c3 0x2f8e58885550aae) (w 0x11bc249849717b9 0x2f7631d863900ca 0x15ea5f2cb5f0679 0x1e843ba4be78aa6))) (q (q (w 0xa36146828b0b26 0x1df25f4cafb1229 0x21fc48a84410bea 0x1d141ad886d124a) (w 0xd6a5f5c75f07fe 0xffc3a2877d17d2 0xdf44b14be98ebe 0xffc1ad4bed92c2)) (q (w 0x2fc643f844097df 0x1d141ff8bd106b5 0x1a4c30e896e97e7 0x2cd659a891697eb) (w 0x24644234bf78882 0x24244414bf990c6 0x16542f44bfb9092 0x17a60d681a50a1e)))) (q (q (q (w 0x21dc2ba8803115d 0xefc39b8bea97fb 0x204c488884e97d7 0xba401480e70506) (w 0x10fc19e833b039a 0x2ffe1ff831d17e6 0x2c440a7872f0759 0x2ffc1d783bd12ae)) (q (w 0x1b04084810f12b2 0x1c543cd870d0aea 0x21fc49488ad0f2e 0x20143ff880110c2) (w 0xd6c436887110ea 0x1f841ff85ad0eda 0x17c4243846f12fa 0x256c032822503f6))) (q (q (w 0xc743a5843d12e6 0x1e021cac6e5072a 0x21fc48a84410bea 0x20061ad886d100a) (w 0x75406d8be5088d 0x14f4498856905e2 0x177c26b84750982 0x2fd440083fd12b2)) (q (w 0x25ec3d983bf0e6e 0x11bc1ca87b50ee2 0x16144ba8753044a 0x25ea1cac31d0e96) (w 0x1ef43e4897d17d6 0x9a4148839512ee 0xe3418e826d047e 0x18f411281fb12c6))))) (q (q (q (q (w 0x18e43a987590c76 0x2f742c2849312ea 0x187a1cac335087a 0x14f426b480188f6) (w 0xbac2aa87031262 0x255c2238b1105b6 0x1df434985a10bea 0x1ffc440891b0ef6)) (q (w 0x25d443188650ffa 0x1ffe400896e8e07 0x1d7c38148658402 0x1ef43e4897d12f6) (w 0x1aa42aa84d68e07 0x1db423d861b0e62 0x25d439b897b12de 0x742768be09237))) (q (q (w 0x15542ab878b09ae 0x25ec4ab876d1622 0x25d41d783bf077a 0x15a401d87fe97c3) (w 0x155c00e847517d7 0x1c0e381833897eb 0x1dc43b680db0fc2 0x11d45fa87310aca)) (q (w 0x219421e87530be2 0x1cc248dcbe11236 0x135c2aa8be18ee6 0xd9c4af82911236) (w 0x11bc1ca83830492 0x18ec31e806503f6 0x124c4ba86390eb2 0x1c0a1cacbdd0b0a)))) (q (q (q (w 0x158c3f0873701b6 0x1cc43b5876f12f6 0x10f43a985f10aaa 0x2fac00e470390ca) (w 0x135c23a85610aae 0x95c12783670e06 0xa144ba875903f6 0x1ffe13487fe8e07)) (q (w 0x1c0e3ac870312be 0x15543c586af09ad 0x25ec4ab8b110e4e 0x1c0c1d783bf077a) (w 0x1940fd846f072a 0x25d431d863d0c72 0xe565ee85850926 0xe541b487ff0719))) (q (q (w 0x18e43ac863b066a 0xe5621e8bdd0b0a 0x11bc1ca8bdf12c1 0x124c4ba806503f6) (w 0xcea1cacbdd0b0a 0x1cdc1e485a117ae 0x1abc5f189568d5f 0x25ec432831d0ebe)) (q (w 0x1f344b0896312fa 0x25941c383810f82 0x1d4c4ba8493072a 0x11bc5ee85850eb2) (w 0x18ec31c806503f6 0x1abe0fd8bde872b 0x2392381c1c112b1 0x1ffe36284c71672))))))) (q (q (q (q (q (q (w 0x22a2432c20104c1 0x1da43d548a99212 0x24a4484887091cb 0x246e3cb835b10e3) (w 0x2442989010fd9 0x187c15586b29623 0xfa41484bdd8c36 0x2126484884897bf)) (q (w 0x1df21ebc3d717bd 0xd7a5efc7fd122e 0xcea402c80510da 0xc9c1a84beb863a) (w 0x2ffe0a8859a97eb 0x1112600c6a90c35 0xc741ad4c0387fe 0x301e04780b6980b))) (q (q (w 0xa42604c7451809 0x10e21ecc3d907da 0x302e0d681a7074a 0x3623fbc7f90fed) (w 0xa9c14847f98656 0x2bb41a8834f0852 0xcb43984c0d864e 0x22b646288ac981f)) (q (w 0xa42608c07f0981 0xffc6044c13865a 0x25845f68aec9813 0xffc48d4bed92c6) (w 0x305e3b58730982b 0xcfa60cc75f0ef9 0x2fdc3be4c1b8402 0x307e5af8440983b)))) (q (q (q (w 0xa9437f4c21867a 0x1d2c58c4c238e0e 0x1bfc61186b49633 0xb1c135824e9847) (w 0x30963b8829084d7 0x111c613cb350ef5 0x1dea614c3bf0e6e 0x1ba43bd4c2b8d2e)) (q (w 0x20964018824985b 0x1fb63f787ed0011 0x1fbe16782c708b5 0xdc2617c14f0351) (w 0x304e0fd82491826 0x2132618c3270699 0x200c43b484d9006 0xa4261ac35b1867))) (q (q (w 0x200c4354c37847e 0x2c46588828290d7 0x2fd261cc2191861 0x214c1414c3b86fa) (w 0x30f638f835a90a7 0x131a61fc3f30f65 0xf3c1484897912e 0xf9c1ea82909883)) (q (w 0x310e59a878087ab 0x2b72479c8f511e5 0x2b7a622c7b50f7a 0x311e6228ae50f92) (w 0x31263b785df17fd 0x2224379880311ed 0x312e01d834e9007 0x2fba626c2a7069d))))) (q (q (q (q (w 0x206c5f74c4f8e8a 0xcca40dc74507fe 0xdf461840d581aa 0x314e1be8aec98a3) (w 0xd8262ac6ab0c39 0x262a62bc74501fa 0x1e5a62cc1d3038e 0x2fbe5f78c5b8e3a)) (q (w 0x1f9e3f487e70011 0x212a3f4c40f18ad 0x1a44612484b91ea 0x315e0398944984b) (w 0x207a62ec15109ad 0xff41b0481f9212 0x1da43d64c5f8e96 0x9ae0fd826a98c3))) (q (q (w 0xd661b0871706b1 0x158a1b0c31d06bd 0x124c3574c6381b6 0x1d62357c06508de) (w 0x319e31c8c658712 0x30a2634c4850c3d 0x11bc5f14c6b85da 0x60a636c06503f6)) (q (w 0x1c743be4c6f829a 0x218c48b8c71867a 0x244441347fd8ffa 0x208c5d2833c904f) (w 0x245e18680ba90c7 0x1cc25d2c4850ad1 0x362639c557065e 0x31c263ac0eb029a)))) (q (q (q (w 0x247e39b891f10d2 0x211260ac7451829 0x31de4368c71924a 0xcea63cc1510305) (w 0xea43984c1f983e 0xf1c3bd4c7b8756 0x2ce445d4c7d8d2e 0x10ac3d94b39898e)) (q (w 0x7ec1458771049e 0x2ae16880aa8857 0x310263fc2eb088d 0xa9c1f84c4187b6) (w 0x1e4c1a186ee9903 0x32165a7833c9907 0x321e2228b7906b1 0x3172644c6390ea5))) (q (q (w 0x2c3c0d681a90a26 0x1ab410e451388de 0x130430d861f006a 0x2f7262ec53908ee) (w 0x2b0462e8c8b88f6 0x2b6431d863903f6 0x2acc3e583350faa 0x268262ecc89072a)) (q (w 0x218419e80e117c6 0x40c1af886d124a 0x125c2498aa30e96 0x19423781fb044a) (w 0x29ac1df873715b2 0x2acc3e58ae50fb2 0x294c18e8c89072a 0x2f9a436cc5d0486)))))) (q (q (q (q (q (w 0x13b430e4be38ba6 0x21b44be4c5d8c3e 0x28e456c86ae90db 0xefc223486d90da) (w 0x323e23b861a991b 0xa443b784d70d5a 0x11bc0fd842b0f66 0x18f431d863900ca)) (q (w 0x322443687bf1556 0x9242498257072a 0x18f601a84c08857 0x2aac0708c6d1325) (w 0x18f400e4c6d872a 0x187c30d8c7309d2 0x1cc42c884d708ee 0xda4552842b0f42))) (q (q (w 0x11bc0fd875906ce 0x2aac31d863900ca 0xe54644886d0f7e 0xe343ac43678926) (w 0xd9c31c833506d3 0x95c644886d0f82 0x10ae2a9856486cf 0x18e61e181c5088d)) (q (w 0x2aac1b386af1451 0x322443687bf072a 0x31b4642835e86cf 0x89439b83bf063a) (w 0x1f0452d87b51562 0xd9c50782431486 0x322443687bf072a 0x18ec6338a288c77)))) (q (q (q (w 0x90c521874b0206 0x1efc1ca8367141e 0x124c4b68c8910da 0x322443687bf072a) (w 0x322443687bf1526 0x1e5a1b3c497072a 0x1e4a31dc5c1080a 0x51c5c546af8d72)) (q (w 0xd0c3784145828a 0x12f42a28680828f 0x2424494486d8972 0x31b63ec875698cf) (w 0x322614282870875 0x196c648c6110c85 0x3400581269927 0x325e0468186992b))) (q (q (w 0xc6264cc6d70521 0x118422e82cd0542 0x32762e785789937 0x312e1938c4b18a1) (w 0x327e2ac85c90af1 0x46c650c55b0af9 0x32962a9857c9947 0x329e21085d10f5d)) (q (w 0x32a61e883e10521 0x1d62655c5d90f5d 0x87c1a64cad8ce6 0xdca657c2870652) (w 0x1b8a658c06300ca 0x11bc5c64cb38a22 0x1bbc5c2862a971b 0x32d63088640970b))))) (q (q (q (q (w 0x234c377890911e1 0xdc41678252996f 0x2e2a65cc72f1792 0x1a5c204840d0b6e) (w 0x1e543c984f909ba 0x23b449486f10dde 0x233c46989251212 0x1d043af822d0c62)) (q (w 0x32dc3164cbb8d72 0x32f62e08af2996f 0xd8a65fc7210ae9 0x24a4439879d0e3a) (w 0x234c46a890911ea 0x330617f84608f3b 0x1184231841d1951 0x331638c862a9987))) (q (q (w 0x222c38f887706c5 0x32f43ce892f0c5a 0xd8e207810f0b82 0x234a3cec5390c15) (w 0x2c3c4d4487798ce 0x1882518ca251462 0x23d446a434b8696 0x2c3e2e4860491ab)) (q (w 0x1d62467cc71119d 0xe746404c678cb6 0x1182638c351069e 0x27c16c4c81858e) (w 0x3326124836e998f 0x18c2483cbd5120d 0xa425eac7930ade 0x53c1d64ccb882e)))) (q (q (q (w 0x333e210836e999b 0x329a668c0c9069d 0x53c0c14ca78f8e 0x335634e878699a7) (w 0x190a5d0c2c91741 0x1cb41a64cd780b2 0x1fdc0044cd98c3a 0x336e2e8857e8fef)) (q (w 0x320620e8c8106dd 0xdca66ec6511575 0x1ae41b14cdf849a 0x33862a380bc86c7) (w 0x2f2671c09f0359 0x1d0c31d4ce5813a 0x33a61ce843a99cf 0xfc25d8c4311761))) (q (q (w 0x86c1a84ceb8516 0x33be28e860899db 0x1eb4678c2d306dd 0xdca679c7690862) (w 0x33d61938aed059e 0x1ae42218b750f35 0x2bb467a8ce88887 0x33de24d84be99d3)) (q (w 0x15ea626cc4d06a1 0x22b42ba4cf98ba2 0xfcc1ba4cfb925a 0x1ae43774cfd844a) (w 0xbb4175894e99ff 0x222644588889a03 0x33a2681cbb115d9 0xc9c1a78cf5181a)))))))) (q (q (q (q (q (q (q (w 0x24c4177897699d3 0x341e2108aec9a0b 0x33ce1938cf307ad 0x87a684cc250f59) (w 0x342e1a8856508f6 0x343602b805d0169 0x4a609680130251 0xdba096c74b06c5)) (q (w 0x2424469436380c2 0x242634f8c8e91a7 0xa42647c2cd1849 0x1eb2687c3e307a6) (w 0x184431f4d118e52 0x34561778a649a27 0x1e12419c88b1065 0x1d7c3ca488b8c2a))) (q (q (w 0x2e7639e8b9c9a2f 0x309231dc75f0c75 0x1b463d887af0da2 0x346631d84051765) (w 0x346e1ed830b08c5 0x3094148842d0f5d 0xe4154821e9a3b 0x2ae02e80aa9a3f)) (q (w 0x95268fc1f91a3d 0x7ec128425583f6 0xcce0fe833284a3 0x1b723bac6910ee9) (w 0x11bc25246dd8d1a 0x1b8634686e0894b 0x184a36fc68d0dbd 0x7ec127461388e6)))) (q (q (q (w 0x94e0fd8252849f 0x1ac2371c68d0dc5 0x1a2c35946b18d16 0x1ad634586b48d67) (w 0x87210fc1f9043d 0x7e4110421d83f2 0x88e0fc82228443 0x341a06ac3a901a9)) (q (w 0x7e45d043a986f2 0x32ce3468cb29743 0x1a6a5bdc7d516f5 0x1a0c34c469b8d06) (w 0x8d60f982348d33 0x8da11cc1f30471 0x11a42a8423783e6 0x1236233848c8aa3))) (q (q (w 0x1b1a247c467091d 0x1a1436246c78d0a 0x183e343860e8d8b 0x822103c1f1040d) (w 0x1cd45c1420983e2 0x2db608f8b6c9707 0x312a491c07d1245 0x1d045814c4b86fa)) (q (w 0x348639c87969a0f 0x2e1a5b7c74516dd 0x43c62f4d238706 0x18ee3a1863a98bf) (w 0x144a586c7451619 0xa3c657451383b2 0x246e3a2891a995f 0x3462221c7410885))))) (q (q (q (q (w 0xb2c38d4d198e86 0x1c6e67a8c0c8597 0x32ea5eac74717a9 0x1fcc0044c0d8c9a) (w 0x1fae3f580088fe7 0xba004c7f10011 0x2044063402f8ff6 0x1fc64278282818f)) (q (w 0xa0a3fdc8510505 0x216c162428390aa 0x204644984c6858b 0x131a427c895098d) (w 0x226c26348519132 0x139644e84e4898f 0x1542282c89f0a09 0x22942a848559146))) (q (q (w 0x216e465860e8aa3 0x183a449c8cd0c1d 0x23ec391460f9192 0x226647f8722912b) (w 0x20ba391c8fd0e45 0x2464017482f924a 0x139648c84e4805f 0xb1244ac9191129)) (q (w 0x23d428242c591ea 0x208e46288228a0b 0x31a418c8c51061 0x244441e40c7918a) (w 0x226e48888e2907b 0x20423f8c9110fe1 0x244c41b48119222 0x1fae48987ea906f)))) (q (q (q (w 0x213a3fdc9130ff5 0x244c307484f9226 0x20e648088388c1f 0x22d2420c9011081) (w 0x240442a489d9202 0x216e480885a90ab 0x2244fc8e911b9 0x23a4141400991d2)) (q (w 0x202645e88088507 0x2052407c8bd101d 0x22f44144815917a 0x223e45e888e9053) (w 0x1fca450c8bd1141 0x22f442847f3917a 0x133e267801c90a3 0x72238c4710039))) (q (q (w 0x275c00e446d88da 0x2296540801c9147 0x72232c4650039 0x11cc00e446f88de) (w 0x132e265801c88e7 0x7226ac4d50039 0x29dc00e48b59416 0x231652b801c917b)) (q (w 0x72464ca8d0039 0x2a1400e48cb9522 0x2376537801c919b 0x72471ca3f0039) (w 0x25a400e48e994f6 0x23ee539801c91eb 0x7247eca250039 0x263c00e48ff9286)))))) (q (q (q (q (q (w 0x6e00d84d6803b 0x135a480c9db09ad 0x5c26b40118022 0x135e4f88900802f) (w 0x352309c1ff0c25 0x7bc45140d583fa 0x22964f788a49147 0x11ca232c9d908c9)) (q (w 0x7dc449447383fe 0x183e0fb860e9127 0x22d242dc1f710b5 0x279c45e48b5938e) (w 0x23164e988c4917b 0x232a464c9fd1191 0x27d446648cb9402 0x23764ef88dc919b))) (q (q (w 0x23a2471c9cf11c5 0x257447a48e993d6 0x23ee4f188fa91eb 0x23fa47ec9cb11f9) (w 0x260c00e48ff9272 0x24066098374803b 0x11c2165c0130595 0x1b3c488c0170022)) (q (w 0x1882489c557160a 0x2ef422349198d26 0x244c2ea8910924b 0x155c2aa868b0d46) (w 0x2efa488c563162a 0x11f42384913880a 0x24e62b185690aae 0x250e1de83bf133d)))) (q (q (q (w 0x814190831f1621 0x13024b4c339067a 0x1514337898f88f6 0x313401a821e93af) (w 0x6c54449db86a2 0x27c65698011002e 0x28061fe810f06b9 0x5a505cc3306b9)) (q (w 0x1e22512c5cb0baa 0x295e3588a3f855e 0x158c2b484ed0e4e 0xa7c1114a6f962a) (w 0x914335892304f2 0x29de2078b1894e7 0x1dc462683f1069d 0x2e5419e43f18e52))) (q (q (w 0x110253dc31d0e9e 0xef44924a819776 0x2a06540874e950b 0x16e44284a8d880a) (w 0x1ae451645b98b7e 0xff45294a919466 0x8441a84b95880a 0xefc1e189868423)) (q (w 0x295e52b87849777 0x1da45dec56109da 0x321458c4bbf9636 0x32ee1fe8c13863a) (w 0x349636482430c81 0xcea647c2a1191d 0xc246654bb5976a 0x332e231845d05fa))))) (q (q (q (q (w 0xbf4693c41d08c1 0xdca694cccb1a1e 0xc6c1ae4d2b9a1a 0x34be07c857c9a5b) (w 0xd32698c6930f09 0x32bc1948d338076 0xd5468f8186995f 0x34d615586b09a3f)) (q (w 0x2c46114822f1621 0x87a69bc7690f5d 0xd341a7803b0556 0x34e63c687890e52) (w 0x32be1948caf069d 0x34ee18482fd0521 0x2f1a69ec0fb0fd9 0x148c2634bc78b52))) (q (q (w 0xca46664d3f8a3e 0x35063ae8788999b 0x1bba6a1c2ed088d 0x9826a2c6830d0a) (w 0x2ffa6a3c1f303e2 0x35263b585dd0ab2 0x352e2ad811901b1 0x3536074814d0656)) (q (w 0xdc26a7c32506b9 0xde40908d51883e 0x194455e4d53864e 0x355e1bc8c309aab) (w 0x87a6acc5db13e1 0x8b43174d5b853e 0x103c2da879a9abb 0x3b407a84649abf)))) (q (q (q (w 0x358e24a84b89ac3 0x2bda6b2c0f30ac5 0x17744f84d678922 0x178c2bc4d698bc6) (w 0x162455e4d6b8922 0x5c00d88c49adb 0x8ac1af48c58022 0x4400b88ca9adf)) (q (w 0x1fc05f4d7195b2 0x1ec6724d738112 0x35d634986ec99cb 0x2d26bbc6b90c55) (w 0xdc26bcc09d011a 0x40469e4d7b86f2 0x35f607e835c9a7b 0x6425b5c11f16d5))) (q (q (w 0x2c745854d7f9066 0x231e46388bf1866 0x1a0c344877b15a9 0xf3643c83cc9617) (w 0x118c22c84210fb9 0x21e6344877888b3 0x2e9a6c0c5531ac9 0x1d8c3be4ba7823e)) (q (w 0x2a221dcc3b91b07 0x2a7a672cd7319ca 0x47c5444d85972e 0xadc3ca4d878232) (w 0xadc3cd4d89856a 0xc9c1c84d8b856a 0x5a6c6c35506a6 0x125c2bc4d8f893e))))))) (q (q (q (q (q (q (w 0x331e2178cc69b23 0x108422d83db0da1 0x21e26c9c7c506f2 0xa5c3c048798d06) (w 0x13c028862e9b2b 0x365e1f9835a80a3 0x36661bc83df1861 0x366e34486850f25)) (q (w 0x36761fc87671a41 0x35ea6cfc4970c7d 0xfc2364d7b864e 0xecc1fb84409b43) (w 0x6c00b88bc9b47 0xa646ca4da58022 0x208442582648533 0x365636486449043))) (q (q (w 0x15fa6d0c1f91b41 0x298c4624da78b4e 0x3e42438da6918b 0x369e200844494c7) (w 0x2ea6d4c7670f29 0x12e229bc0a10a6e 0x6c2374dab80f6 0x214446f86989b5b)) (q (w 0x237e47586c48d33 0x36be36682490c81 0x10846c9830b0da1 0x5c46e46d18f8a) (w 0x364e54d801b0022 0x1052672c1d719c9 0x2fec132441590fa 0x31346854bfb888a)))) (q (q (q (w 0x342e592832b01da 0x15f26d8c4990af1 0x158a6d9c4990246 0x22242204db581da) (w 0x1e6c38987989b6f 0x11143cdcb750f33 0x36ee3b6878a9b73 0x15fa6dec8770f31)) (q (w 0x2dba6c3cd871ad2 0x2bec58e835d0e3a 0xbfc20d8d089b7f 0x1582684c7c50616) (w 0x2c743cb4dc18e4e 0x371623a85649b87 0x1e4a6e3c5531b21 0x121c2bf4dc98d6e))) (q (q (w 0x125c25f4dcb81f2 0x2bfe4388afe9b9b 0x2fdc60c47e98fd2 0x1e1a6e7c3ff17ef) (w 0x10ec1b747878eda 0xa260fd8289051e 0x307221dc0171b41 0x110260ec5a10786)) (q (w 0x16a44284c27984e 0x124c3224da18b62 0x6c6b84dd18d96 0x1d143ca4ad995b2) (w 0x2bec58e8bee9ae3 0x36c5cb4bef8e8a 0x2b042f289b69ba7 0x1d4a6eac3ff07fa))))) (q (q (q (q (w 0x1adc3cc4dd78f7a 0x376e58e8af09bb3 0x377654785e5135d 0x377e2ee85e31189) (w 0xa426f0c823027d 0x1d5a185c30b05fe 0x7842314de38fae 0x160439586429bcb)) (q (w 0x3cc07a801c9bcf 0x124424c8dac9bd3 0x37ae2f685789b5b 0x2ea6f6c7491ab9) (w 0x5c4664def8602 0x2652466cacf0036 0x2bec1ae4df19b02 0x1ef45604df390fe))) (q (q (w 0x36fe3a28dbe9beb 0x21fc57383c3157d 0x103c07e85b51b7e 0x1f246fa8a4514ba) (w 0x371c3d286449beb 0x8b455a8df7892e 0x21fc57d8359044a 0xff455d82ed088a)) (q (w 0x1d445228a5d01fa 0x36fa6fcc37d1bea 0x2b046fdc3fd0b6a 0x2aec176844510fe) (w 0x231a6fec0fd07fa 0xa1435848c78e8a 0x29146fe8a5c9bff 0x26dc1be8df51bf2)))) (q (q (q (w 0x2c926facd6d1be2 0x11e42604df98aa6 0x46445e4dfd8a7a 0x380e5f38df91c03) (w 0xf0434b8c43088d 0x17945b68e029887 0x165423a8dac9c07 0x3642b28be70afa)) (q (w 0x154c19580ed0232 0x2e9c4714e059bf2 0x292c2a98df91c0a 0x1ec25f4a4b939e) (w 0x37a60768de89c0b 0x3b45cb4e07972e 0x154c5d38df9117a 0x7f460b84d69c13))) (q (q (w 0x36fa705c47308de 0xb4c1274dbf87fe 0x37f2706c6430c7e 0x152425f4dfd80fe) (w 0x37d67048df49c1f 0x12da708c68f0c25 0x1fa2709c4bf006e 0x29ac52f8e15845a)) (q (w 0x111270bc9ad14d2 0x38661ff8dbf10fe 0x2fbc578822d1591 0xffc222887f163a) (w 0xbac68a4bef8e8a 0x11cc3d087309a2b 0x22f23d0cca30af2 0x386e254856501da)))))) (q (q (q (q (q (w 0x154c1938db30f42 0x37d43ac8a451bf2 0x133c6f547a19ada 0xa2468584d508de) (w 0x37e42a983271b66 0x2e542da8db88513 0x294c17686b909ab 0x28ec5268a471356)) (q (w 0x95c2f887a10512 0x37d43ac86670cf2 0x321a144ce091ada 0x37ae1fe87a1845a) (w 0xd6270ec9c11592 0x375443f822d15f6 0x38741e18447156a 0x37563da8abb05da))) (q (q (w 0x14f423a8dab0995 0x274c49f88c51a16 0x15f42ed80f91baa 0x199c33c82570af2) (w 0x154c6b38df90eb2 0x36ae24c8e1a9a17 0x154c3ac8df11a16 0x2b2a685ce091bf2)) (q (w 0xbb470c89c31bd6 0x3e452e8e1b9576 0x154c2bc857d0b4e 0x387e07685649c3b) (w 0x124424c84a91c16 0x1f845b38e1d1c43 0x199c33c85f11a16 0x38246fc85530eb2)))) (q (q (q (w 0x3e46ea8a5c9a17 0x37c46d585790afa 0x38246fc85530cce 0x8b45fd4dab8cf2) (w 0x270c56583fd17f7 0x169c07c8a5d1c32 0x2d9c71085790afa 0x1cc68a8dab0fc2)) (q (w 0x37e41448e091a16 0x19e432485f10aa6 0x35b46fa87590cce 0x219642488648513) (w 0x295a685cd33069d 0x3f46f54d1596ce 0x2aec17689b7156a 0x11ba699c6670cf2))) (q (q (w 0x154c24c84a91c3e 0x34cc52e4dab9bf2 0x1d5c1be8a451c06 0xb543704d338ea6) (w 0x11e429e84b89bab 0xa24699447980fe 0x38544de4d339ada 0x37ae56f8ac515ba)) (q (w 0x18c6d580190249 0x37c62a98be70af2 0x37ac1768bef1581 0x38246f885a71c2e) (w 0x2fbe33c8667148a 0x2f3e3af8bcf0889 0x1d4c3ab837d17dd 0x2fbe6998d6d0512))))) (q (q (q (q (w 0x1ae426a8a4b1355 0x29345238a5305da 0x19e43ab837d1476 0x35b414487530cce) (w 0x3f470d44d59a66 0x1ae44dc4a4b9386 0xffc70c8db901fa 0xbb46f885a71496)) (q (w 0x4647054a4b9576 0x35ac5b38be70af2 0x34ba6f5c553174e 0x2b6426b8e191b56) (w 0x35ac6f585a70bba 0x37e455d82ed1496 0x135452e855316ce 0x19e43338d3317de))) (q (q (w 0xa243ab875306fa 0x12a42b042899ada 0xa3c26744d58aa6 0x15e42c985ed0eea) (w 0x36cc39884d51946 0x37e42a983271aa6 0xa3e70885f1148a 0x133e24c81230afd)) (q (w 0x1dd2525c55b08e1 0xa342c98c41195e 0x1f3414746918d22 0x1d6433387570f82) (w 0xa3e6b68289070e 0x24bc3988c331a59 0x3f4579840f0d22 0x38444dc8ac913d6)))) (q (q (q (w 0x1e4a348c5a70e8a 0x1fa455f4bef8ebe 0x37c4348822d136e 0x1a462a9835704ae) (w 0x2e9c26a8e010af9 0x154c6fc8ac10d22 0x199c3ab87c10f9a 0xa2414783870eb2)) (q (w 0x2e9c70342899ada 0x71c0de89b70aa6 0x1b3c61142898512 0x13560478186851f) (w 0x2ea348c6a31635 0xd3a657c301013e 0x36e2696c0f307aa 0x2a52697c5b5080a))) (q (q (w 0x1f243a942898512 0x354e1c3875a9a67 0x1d626b6c0fd1365 0x1f343ab4dab870e) (w 0x37c628586e29bd7 0xd726d3c2e11b4d 0x12326fac0fd07fa 0xff40ca4e0380a6)) (q (w 0x8c41ad4e0781fa 0xd7a704c74907f6 0x1fcc69e8e0b8466 0x18aa70ac85710a6) (w 0x2ea70bc4fb09ee 0xdba018c0bd0062 0x176c2bc4e1b8476 0x34963328d249c3b))))))))) (q (q (q (q (q (q (q (q (w 0x388607e83fd06b1 0x190270ac7491c29 0xd9e3c7863f06ce 0x1dd2711c3bf0ef5) (w 0x87a1d3c7a3074e 0x44411b47a388f6 0x175c29686089c4b 0x1ae43af88ee9c4f)) (q (w 0x38a644a892691df 0x1d0435c875f1905 0x38ae3e587569907 0x1292716c7bf0ead) (w 0x1f3c3c24e2f8a1e 0x38ce34e87849c63 0x335a684c6c91a11 0x1a7c3844cd780ae))) (q (q (w 0x38de01a8c689c6b 0x36ca71cc7c10ead 0x2f7c4934e3b8aa6 0x16841e48af10ebe) (w 0x38f63dd8c6097bf 0x1e6271fc0591169 0x10142da8e418d72 0x346c20d845c9c87)) (q (w 0x1e8e23e87a29c8b 0x87e1a88c4d043d 0x1902723c70d0f2d 0x18721cac63f072a) (w 0x19b43aa4e498c22 0x196c308861a9c97 0x27c16380b49c9b 0x39463a18af09c9f)))) (q (q (q (w 0x15a2678c2d519e1 0x3b445a47a38f46 0xd8c6294e5381ea 0x21dc3164363864e) (w 0x1b5c6888cce9cab 0x1841294d118492 0x39661f28b309caf 0x396e32d86110729)) (q (w 0x116a72ec6b91426 0x1d0435742a5854a 0x397635b8e5c8d5f 0x1ae435783430dd9) (w 0x39862a985609cbf 0x1582731c7c10f5d 0x1e8c1a84e6588f6 0x39a616382529ccf))) (q (q (w 0x642735c5450e11 0x79c694416582ca 0x30e61f38c389a53 0x3292736c0ef19d9) (w 0x67c0c04e6f8246 0x7d41ad4e718336 0x20a40a44e7383e6 0x18443984e7590ae)) (q (w 0x39e623e85609cef 0x181273dc3ff151d 0x35842b14e7d8fb2 0x1efc73d8a549cff) (w 0x15d273dc6051cfa 0x119273ec5c1161a 0x165c73c85630196 0x10fc61687949d03))))) (q (q (q (q (w 0x23e44408927122a 0x11a418e83bf112a 0x30b61ff875f08d6 0x33ea741c6b71cb5) (w 0x119c087863b0b82 0x15a267dc74b08d2 0x259a742c0f108fa 0x151c3014e878b12)) (q (w 0x29d2745c1e31d13 0x152c3034e8d9cca 0xffc47c8bf09d1f 0x6c43e18a8f0ebe) (w 0x11ac23486030c02 0x18fa5f8c3bf063a 0x3a4e36a8e918926 0x22ba053c0a70359))) (q (q (w 0x24c5834d7f9afe 0x173c29686028127 0x11a42338e7c9d2b 0x35fc2ba4e7d821e) (w 0x1ec26bfc46908ce 0x1b3e3678e978baa 0x3a6600d801108c9 0x11ec2b24e9b8a66)) (q (w 0x3a7e155821c9d3b 0x3572750c3e50f19 0x1e226aec46b08ce 0x14fc74d4ea387ca) (w 0x29e2eb80a69d37 0x12f2752c0d70ac5 0x3c42324ea7892e 0x1da45cd4ea98196)))) (q (q (q (w 0x282e50588ae9d57 0x2002756c58714d9 0x3ac61098eaf8c22 0x3a92759c47b0c45) (w 0x154c73c4ea58196 0x11942c38a6d1d6b 0x56a75bcea512ce 0x2d9c07880111ad6)) (q (w 0x29b423e85530aca 0x3ae62328a7f0b0a 0xe840ae8ea91271 0x1f2c73c87270f12) (w 0x259a4ecc46513b2 0x3a044ec8a711d72 0x29b24ecceb7150e 0x12442be4eb98b0a))) (q (q (w 0x3af62c28a6d1d77 0x5ba75fc6791bad 0x259a415c33d1056 0xc746be4ec18b0a) (w 0x3b163da8d369d87 0x29c2763c6670ea5 0x3a944ec4ec98b0a 0xf24070882a93b3)) (q (w 0x3ae2415c31d0e6e 0x20ac5118d61172e 0x263453885a1038e 0x20ae4b381411516) (w 0x20ac2328ea91645 0x3ae2752ca3d13b2 0x29c44b38ea50aa6 0x34475e89669d4b)))))) (q (q (q (q (q (w 0x35c6e2801b01ae 0x29fc4158ea91d4a 0x29c44ec8e81147a 0x20ae6f9844081af) (w 0x2e7a752c2eb0889 0x18aa754c4970cce 0x29fc74d4eb98d6e 0xeac1d287ae9d37)) (q (w 0x3b2e3af8b6e9d7b 0x30b45418e9b17e1 0x1d4a5f8c7450e6e 0x3b3e5478ecd8f7e) (w 0x43c58c874b17f9 0x17444d78a6d07fa 0x169c23484670bb2 0x1d7c7148eca9da3))) (q (q (w 0x3b4454787451c53 0xc7423584690b4e 0x19cc3a94ed18e6e 0x18aa76aca751da7) (w 0x1ae46838ed790ee 0x1aba76cc46b08ce 0x11ac23386b91dae 0x1cdc44a4ed78ebe)) (q (w 0x29541c38a23063a 0x234446a892b1d96 0x1d7c3a2846b08d2 0x288c7688a549db7) (w 0x357450483890716 0x1d6c2d387451db6 0x1d4a76dc7d50cf2 0x3b6c53c8edd8cc2)))) (q (q (q (w 0x1f543004edb8faa 0x29d274dce9b1db6 0x1f643ad8edb8ce6 0x24ac3ca83ff14aa) (w 0x29e435c862b11aa 0x1d7c23584671682 0x1d4a76fc7451516 0x29d453c8ee18cb6)) (q (w 0x1cdc44a88d11aba 0xe1c5048a23063a 0x11ac234838b0fb2 0x3b8e3a28a8b0ebe) (w 0x31a2677c1b119dd 0x5342328ee58436 0xf0c0dd898d135e 0xffc444843f088a))) (q (q (w 0x17142b5812a88cb 0x26bc0a688bb035a 0x6c40dd898d0ff6 0x11141e183c10766) (w 0x29f44ea84c3087e 0x17c44ec8a8b098a 0x29b2095c96701ae 0x2bec1ac8103092e)) (q (w 0xb44167812b10fe 0x1b043208225049e 0x24bc5b787950d6e 0x29d43088e0d08ca) (w 0x28241768ec70ea2 0x3b645118a790712 0x3b8c52a83ff17e2 0x259c74d8a831dbe))))) (q (q (q (q (w 0x2a2c3af8e8101ae 0x3adc54389d90e8a 0x40c2ba412b947a 0x26bc2e98a6d0987) (w 0x282417684450376 0x24a41c488891152 0x3b447658a23125e 0x119c7718a5507fe)) (q (w 0x169c545874508d2 0x3a6c541812b1dbe 0x35c75b8a871d02 0x27645458a3d12ce) (w 0x3a6e32487588257 0x29e453a861108c9 0xe2450482ed0c9a 0x3b447658a23125e))) (q (q (w 0x119674d85a70c92 0x3a6e52a87d90ea5 0x130a232c64908ca 0x3b0a261c46908ce) (w 0x174c4d78edf881e 0x22b461984c314da 0xc7439b87231132 0x1d7c3a2846b08d2)) (q (w 0x1f543a94ee38b4e 0x19242328a831dcf 0xc7439b872288cb 0x1d7c3a2846b08d2) (w 0x3ba623d85688e47 0x3a6a6b0ca751ac2 0x11946b08a2317e2 0x3a0451e812b0c92)))) (q (q (q (w 0x27645458eb7150e 0x35c767896701ae 0x2a1c76d8eb7150e 0x77430440d79d6e) (w 0x11962a985788257 0x2e9c3098c7b02bd 0x165400986730cce 0x35c53f85531b62)) (q (w 0x276627686b08c27 0x3b625f8c5531b61 0x20c443a4d618c9a 0x6ec740c3fd0322) (w 0x26ba74dc0fd1c42 0x154c4b38e9b174e 0x37d274dc5a7045a 0x3772740c0fd1d02))) (q (q (w 0x29c40e98e811c52 0x11a418e87371da2 0x288a6eec5a708d6 0x28244b38ddd18ca) (w 0x37765f881411d36 0x2a0c547864d1dad 0x28243a987d70f82 0x377452a87590716)) (q (w 0x18aa6eecbf10b4e 0x2a3c35c83ff1b7a 0x1f343da8a8314aa 0x11ac23387530f92) (w 0x11ec03e84bc9c53 0x1f341c68a750932 0x282274dc7530eb2 0x1f241c48a830c9a))))))) (q (q (q (q (q (q (w 0x3a6c71487530eb2 0x377454585a7147a 0x184c06b8a3d17e2 0x92c28a86e29bbb) (w 0x29d2714c6430c7e 0x38a62518e290c22 0x1d4a74dc72b1b61 0x191474d8e290f4a)) (q (w 0x37c2714c4a30c86 0x18fc3a9857f0f4a 0x15c53a8611097e 0x128c71480610496) (w 0x14242ac80169c53 0x12fc5cf857d0afe 0x29fc74dc05700c2 0x67c2f64eb78946))) (q (q (w 0x3b9c5f8857d0b2a 0x19146ca872b0d96 0x128c7148eb70c86 0x35c3098ddd14f2) (w 0x184e6eb8e288bdb 0x184a6cac0610af9 0x1d1453c8a8f0cce 0x35c51e85ed0e92)) (q (w 0x184e0ec86048bdb 0x1efc75e801302ba 0x1ebc0cb86049bbb 0x65e3df8ddd0b32) (w 0x181436b81e5086d 0x5642cc87ab0f5e 0x4c75e819702be 0x29520cbc7bf01ae)))) (q (q (q (w 0x6c40f28d7f07fa 0x64221bc10f0e96 0xc626bfc3fd037e 0x295422e845f0716) (w 0x182c2a089411afe 0x22bc3648833086e 0xeac1d285750f5a 0x43c143828b0742)) (q (w 0x28944d7815f02b6 0x119c2d385950bb2 0x4c0a0846914fe 0x28f40cb87bf0e96) (w 0x65e2f68a6d01ae 0x29b21d5c6ad0439 0x29c421bc5ed1d82 0x1c8c5114197832e))) (q (q (w 0x1c8e3e683871516 0xffc586810312cd 0x1d64456872314aa 0x259a391c5ad0cce) (w 0x1d2c2d687230986 0x2c3639b8c2c8e47 0x18fc1258df1097d 0x29d43088c9319ae)) (q (w 0x1f54616c6670936 0x3b1c547872314e2 0x29b406b8a3d032e 0x1ae454741978bda) (w 0x14742d386008e47 0x15a430a87529aff 0x37543d74b15962a 0x19246324dd58f56))))) (q (q (q (q (w 0x37766b08ed91412 0x1d7c58683ff1446 0x2a3c5458a8314aa 0x1efc3e587d50fb2) (w 0x3ade1c387569c53 0x3af646b8c33189d 0x1ae46b086330e3a 0xffc116846b08ce)) (q (w 0x29c47148ed49ac3 0x28f42f68a6d0e96 0x186a0cbc19714f2 0x10dc0cb45ed88f6) (w 0x10de2d68eca832f 0x38a618e87370679 0xcf4760c0db0ad1 0x3b461de833c9d9f))) (q (q (w 0x2d9a76bc47b0855 0x16640ae4ed98aa6 0x14bc2604eeb8eda 0x3bbe39387889ddb) (w 0x2a1a778c5970ac5 0x259a743c1971d0e 0x77c3024ef38b0e 0x65c7798a869deb)) (q (w 0x16042748d8e9de7 0x57c2e9811f0c0e 0x4c393876d0b32 0x7941f2878d0f12) (w 0x56a0afc7d314fe 0x3bd22c0c5950ba6 0xe843c44d8f8fa6 0x3bac3e98d8f02b2)))) (q (q (q (w 0x57e0af80130b02 0x35c7798bf114d9 0x1c744968b6e8743 0xff40c88e811062) (w 0x26bc54780fd0376 0xe842d385d30ba2 0x5044b3815f14aa 0x65c543873f01ae)) (q (w 0x29b47438a71147a 0x1c343a741419de6 0x57e39f83ff1a0e 0x29b21d0c1c50881) (w 0x16544b385871b62 0x3b0a2caca870b2e 0x360451183bf17a2 0x26bc0ad83fd0376))) (q (q (w 0x363e2e98b6a925b 0x29b439f8013125a 0x2a1c54589670b0e 0x3a1c53881410b2a) (w 0x165651e80d7032e 0x2892496c31d0679 0x1f1c57a86050a72 0x3bae2a98e8c9d03)) (q (w 0x2dac7564ef38252 0x2a1c4b38ef3033e 0x3ab20cfc0d7032e 0x16045b54bc19782) (w 0x2f040ad858714da 0x29c44b38013033e 0x35c0cb8a871d0e 0x67e6c78eac82b7)))))) (q (q (q (q (q (w 0x2a3c7718d811445 0x29b424c8b730afe 0x180a2c0c9670b0e 0x5c5478ee30a72) (w 0x360474a8e811446 0x2dce54581e514fe 0x4a45b985971d19 0x29540ad858112ce)) (q (w 0x29c40a08a8b0b2a 0x28f40cb8a871d0e 0x29c44b3819f01ae 0x35c0cb8a871d0e) (w 0x5060dd844081af 0x154c732415b87fa 0x259c2c38a6d032f 0x1606481874e833f))) (q (q (w 0x158a0cfc19f14e9 0x154c5b045958aae 0x2dce00b8e988b2f 0x2dca3c3c69d0f0d) (w 0xac43594b7394fe 0x3a062ab8e9c9783 0x180a743c6110c3d 0x1f4c5c94e8d8bae)) (q (w 0x17242e78b729d2b 0x172c3b7859a9d33 0x3b8e5d1833c9d5b 0x3bce284850b0f61) (w 0x2dca77bcdb108dd 0x2ff453b4ef98a5a 0x1c9c3c24bfd821e 0x139c2748efb8ac2)))) (q (q (q (w 0x2dcc2aa8bca9dfb 0x3b645364bcb9dfa 0x2c363a28b0c9dff 0x2a3c5458a8314aa) (w 0x1efc3e587d50fb2 0x1d4c33a8a749e03 0x130c0818a0a9e07 0x2a1c7808ed49417)) (q (w 0x3862782ca3d033e 0x29e43308a8305da 0x282443988d51aba 0xe2432480fd1bea) (w 0x174c3ab8753135e 0x1d141ff8a0b14da 0xff45054f078b4e 0x176453689af0e96))) (q (q (w 0x29547838a8f0ba2 0x182c2d381b11d6e 0x357453c4a0b92ce 0x28243a98ec70c92) (w 0x130c45588d516e2 0x282c38b8eff12ce 0xaec73a4a0b8b4e 0x381c0c883c30782)) (q (w 0x6ec0ad8da31c42 0x29b42e989af01fa 0x30cc41988a90986 0x3b2c49789291112) (w 0x2a2c52a874507fe 0x1efc3e587d9151e 0x29f44ea85a71416 0x1e4b384c5000e))))) (q (q (q (q (w 0x78c15dc08f0309 0xf0c178898d1282 0x35c0ad8445075e 0x1f5454187cb1516) (w 0x28f43df8a8f07fe 0x2a1c3ec8a550376 0x22742c544c3833e 0x131653e89d510a6)) (q (w 0x13142c5c3c11855 0x1e543888323057a 0x2c745808df51c42 0x130c43f888115f6) (w 0x1f5454185f119f6 0x2a2c3af83ff0e8a 0x29543df8a8f0f96 0x28f40cf8a870fb2))) (q (q (w 0x13160ec86028987 0x22a65f885531cfd 0xd64454810314d9 0x184432d8641044a) (w 0x1e5453c86b714ea 0x21fc58e8afb1a0e 0x26341e181c50882 0x1d7c26189af098a)) (q (w 0x2a0c52a874507fe 0x1f543ec8a8f1516 0x1c4b387bf0f96 0x67c5438f051446) (w 0x288c0038601147a 0x67c5438a3d1e0a 0xc741ff835c800f 0x4ae2ec812a8987)))) (q (q (q (w 0x22a60cf8ed5150d 0x17345478bfd135d 0x169c23484670b96 0x250633c875288d3) (w 0x2a2c3af8ddd1505 0x275632d8a74931b 0x29d453f86111915 0xffc4c68a7913aa)) (q (w 0x29547808a230e8a 0x1f543df8a8f0fb2 0x22a43e58a3d000e 0x3642003c19f150e) (w 0x1d2c53c8a6d0ab2 0x129c70648a98e92 0x29d453c8bdd185a 0x1f645478a551ac2))) (q (q (w 0x22a476d87530f7e 0x28f453f85451506 0x95c003819f150e 0x22a60038ef90eee) (w 0x22a4392872b0b35 0x22a60038ef901ae 0x35c77c84d11795 0x22a454587cb000e)) (q (w 0x39f206bc19f150e 0x173454789af081e 0x29b45b9874b0b96 0x28f406b8e990a12) (w 0x11a451140d7800e 0x29b43ab874b0712 0x1d4a234ce990bf2 0x26be3ea88a98cf6)))))))) (q (q (q (q (q (q (q (w 0x2a1a4eac19f150e 0x35c504819f1e06 0x295633487589417 0x1d144c6838914f2) (w 0x3c045478e7b1446 0x282c3df87cb0bfe 0x2a1c51e846913aa 0x35c5048007033e)) (q (w 0x1c29c80071df2 0x35e2c28288800f 0x1e4b380071d91 0xcea0cfc2ed0de1) (w 0x3a6c3214469877e 0x263633384971c1a 0x1e0038eeb14d9 0x31924eac6111319))) (q (q (w 0x23c05f4a0b8cfe 0x1c242858700947b 0x29fe23d84b694fb 0x12fa369c6d30e01) (w 0x7342204b738926 0x2ff62a98d669797 0xdda615c24504f1 0x15642bd4c2d87e6)) (q (w 0x33ee395861a9917 0x1cac30f8e9f0c35 0x35862a284c09abb 0x2e2260dc0db1835) (w 0x1ed43ab4d918f9e 0x37763dc8b1a9b47 0x2492152c2a516d1 0x119c6bb4e078786)))) (q (q (q (w 0xaa410e4d7788d6 0x39d621983769c43 0x39ee1bd821317e9 0xa3a73ec07f0971) (w 0xa3e3e184c90a66 0xf54299c42d1999 0xc341808291184a 0x15ec2518a4a999b)) (q (w 0x23c0c04a4b8afe 0x3a6616686e29cff 0x3a6e10983290699 0x1c025bec2f716f9) (w 0x1e341ec86cd05f6 0x144402c84a49d3f 0x2e2a764c4b70982 0x87276ac409081a))) (q (q (w 0x186c1538edb807e 0x3be61f5898a9dd7 0x18ac31782bd0469 0x3c063088b5a9dff) (w 0xc9c1be80f306a1 0x1c0e0e987029e07 0x3c16388870b06b9 0x36ee14883d91b75)) (q (w 0x4400b801b11e9 0xe940ae4f0792ea 0x14b429c801682bb 0x1c9c1a5878a874b) (w 0x2ec4630434b8e56 0xabc1ce82909e13 0x2332785c7890f0a 0xcca466cacf0022))))) (q (q (q (q (w 0x9ca1a2c0cd068a 0x3872567c03b0066 0xf245ec4e1d8ab2 0xf1c3be4bd98ebe) (w 0x2b1424b8c909e1b 0x33763248cdd0c9e 0x3c02787c6ad0c41 0x1cac5b34f018cbe)) (q (w 0x4446b782069e23 0x215c42987f31072 0xb5c28c86e09e27 0x32063948c809e2b) (w 0x351a27bc4f7091d 0x11a278bcc4f18ee 0x3c5a234c1f103ea 0x1cdc2344f1785da))) (q (q (w 0x21fc58e8ce688d3 0x19cc4f24f198e1a 0x18b278ec7591e37 0xdf478e48cf919e) (w 0x3c861be87569e3f 0x27ca791c65b13c9 0x3d41084f258cf2 0x3c9e2c3895a8423)) (q (w 0x3ca61e181b51501 0x1d3a795c58912b5 0x27da796c84b1216 0x161c4fb4f2f9e4e) (w 0xdec19382109e63 0x3cce79389dc8423 0x32d279ac5490981 0x3cac4f04cb58492)))) (q (q (q (w 0x130423d89e49e6f 0x3cee0cb89e49e73 0x3c7c4fb8f339e66 0x31de63b8c4e9e3f) (w 0x194479ec2ed1a8d 0x21cc46a862c9e7f 0x18b435c8f249e83 0x3d0e32481f703e6)) (q (w 0x3cfa7a2c72f06a1 0x1ee44f989ff18ee 0x31de0fa81f30f9e 0x277479fc5a71b8d) (w 0x1c342c389e916de 0x240c39f874f02be 0x313c619892f15f6 0x27927a3c1f303ea))) (q (q (w 0x192432589e91d62 0x27fc63b89c51e8e 0x1ee44fb89f313a2 0x27343e587cf0fa6) (w 0x277263bc95b1e3e 0x8fc13a4eb19e76 0x84c74d829116fa 0x192c4e289e9070a)) (q (w 0x1a7435589f30ca2 0x19241ef89ed03de 0x27dc63b875283df 0x3c6c4fb4c779e66) (w 0xd7a63bcc771e66 0x16144ad4f338206 0x3d1e63b8f3b93c2 0xa22792c2ed1e49)))))) (q (q (q (q (q (w 0x1d4c7a3895b0ce6 0x31dc4f08b71138a 0x3d1e395880096e3 0x3cda7a4c6c918c1) (w 0x3d2e4fb8f3798ee 0x19dc66c4b7196e2 0x18446cf4cd98426 0x341c35c8e549b3f)) (q (w 0x39ca72ac1f703e6 0x3362739c44516f2 0x27144f2838503de 0x1f344f989f70ca2) (w 0x7be5b883df0fa2 0xe2466ccf2b13ed 0x3d343ac8f4a9e9b 0x3d2e3248c7713c2))) (q (q (w 0xbb44ad81d31ce5 0x1f244ff89f307fe 0x271479589f70f6a 0x27340f789d11e96) (w 0x2dc463b89e11e3e 0x27fc78b89f283df 0x1f343da87c913a2 0x273466c81f503e6)) (q (w 0x2dc463b89e11e3e 0x36f431641ef83de 0x3cdc50589f698ef 0x27fa0f7c1ef138a) (w 0x1cfc3a289f70f6a 0x3c7c4e68b7103de 0x2dc61c48a5483df 0x3c7c4e6874913d2)))) (q (q (q (w 0x27b44ea828899b3 0x1d244f4874b13ba 0x33644e287bf13c2 0x3c7c4e6874513fe) (w 0x3c8c3a94cd992b6 0x1d244f48cd91b7b 0x279266ccf1f139a 0xe2478f89ed13aa)) (q (w 0xffc3268e549e2f 0x1f544ff89f30ebe 0x27ec78f89cd0f7e 0xe244e28cd903de) (w 0x336a72ac38713a2 0x18bc07c89ff090e 0x2bec5e2835f189e 0x336e0fb81f503e6))) (q (q (w 0x2114792cf251a8d 0x39543a9864919b6 0x3c7c4e68f1713d2 0x27441c489c519b2) (w 0x17946e54cdb870e 0x2f144d1835f0c5e 0x39cc42283fd15f6 0x1b9417687e11a8e)) (q (w 0x27340fb81f503e6 0x372e0f789d11e3e 0x18bc03484871c1d 0x212c46a893704c6) (w 0x313c40d887305d6 0x372c4f987bd13fe 0x7c40fa81f30ea6 0x19cc0e98cd903ee))))) (q (q (q (q (w 0x336c4f0856b0512 0x27141c389d112b6 0x372e78f89cd0712 0x15246a68d731145) (w 0x24dc4c08b6b03ae 0xb6c17583c30b4e 0x206c5f989a31236 0x27fc3af87e907fe)) (q (w 0x192432689f31bae 0x27340fa81f31b96 0x27ec1c489c51e3e 0x336c4f081d303de) (w 0x228e4ad838713a2 0xffc48dc8710f29 0x7d40f9875f189e 0x7bc4fd8f1f139a))) (q (q (w 0x228c4ea89e89303 0x256c66d89e10512 0x3c7c4f68389138a 0x19d43ac48a38ad6) (w 0x228e4518f1c93db 0x7cc7168c4f13fd 0x274478f89cd03ea 0x38b44ff4c4f98da)) (q (w 0x1d6479189e91e86 0x3364627887311aa 0x9ac04f8ce0989f 0x6c40328937049e) (w 0x190431f806900e6 0x268c35b825f1036 0x184465e898105da 0x27944f489ff13e6)))) (q (q (q (w 0x7c472a87bf0faa 0xe244e281ef13f6 0x21cc425838713a2 0x40c1af8c33125e) (w 0x313c45189dd12b6 0x7cc78f89cd19b2 0x3c92135c75303ea 0x21cc425826b0c92)) (q (w 0x27444ad810306be 0x313c1c48387138a 0x3c7c4e681f503e6 0x9ae45189dd19b2) (w 0x3cca40dc3891e39 0x27424c0c1f503e6 0x24bc4268f3d1b56 0x268e40d89c51e36))) (q (q (w 0x313e3af85ad0f25 0x256a65ec7c11aa5 0x3cf44228afb1302 0x26064ff8cbd13a2) (w 0x336478f89cd189e 0x268c40d89c51e36 0x228c4ee826b13c2 0x26024d1c1ef13f6)) (q (w 0x336478f89cd0d72 0x277440d89c51e36 0x279240dc9a31146 0x1adc40d89e91cb6) (w 0x206e13589e11346 0x20044c0c3490ad1 0x193423d89e90c22 0x1d641c489c513ca))))))) (q (q (q (q (q (q (w 0x305240dc81b1e36 0x375c4ff875f0b5a 0x3c7c4e681f503e6 0x27cc78d88a313ba) (w 0x27ec13589e11036 0xe1c6f141ef83de 0x27cc0f789d104d7 0x3a6a0f7cf311036)) (q (w 0x277240dc385079e 0x27944ad81ef032e 0x310420d8cc083df 0x2722451ce451a36) (w 0x27924d1c1ef08d2 0xe0479849dd9d3a 0x30563eb875293cb 0x277265ec38b0eb1))) (q (q (w 0x22542a6833f01b6 0x1cdc0fb81f103ea 0x27765d181ef1392 0x3306122849b0c85) (w 0x268a66cc7c10ea5 0x3c6c66c49a39746 0x1d7c4ff89a313a2 0x27824d1c9dd1e5e)) (q (w 0x111c0e987530f7e 0x27ca4eec64905da 0x277632489dd1bae 0x351c1768ebf13e5) (w 0x19e479c49dd93ba 0x1a449b89f30a92 0x351c13182eb05da 0x27dc42381f103e6)))) (q (q (q (w 0x1b9c4f941f18b0e 0x1d4c4f087930faa 0x7c432485850ada 0x27fc3af88f90ef6) (w 0x1cdc0fb81f513ba 0xefc49388471102 0x11a4435892110c2 0x27244d1858713ee)) (q (w 0x27dc1c189c503de 0x7c64f289d10b0e 0x7cc0f88f331399 0x7c64d1886f03ea) (w 0x256a0f9c6510e9d 0x13a426041f183e2 0x7de274861a83eb 0x3c9c4fb81f10eb1))) (q (q (w 0x7c679389f71e36 0x1ac22b6c3830eb1 0x1d4a423c4f10562 0x7c44fd88f98f96) (w 0x1c9c2b341f19e76 0x268e1c08dea926f 0x182a0f8cf1b03e1 0x7c479749e18a12)) (q (w 0x27961c08e3883e3 0x1cf44fb874b139a 0x27ce0f8874313fe 0x27a439e8f2313ed) (w 0x27dc3ac81f10e8e 0x277266dc1f10e7a 0x219c5d1884b1102 0x7bc4e483bf08d2))))) (q (q (q (q (w 0x27144ad874313fe 0x1d2c4e68cdb0706 0x27440f8873d13ee 0x36f44f441ef93e6) (w 0x7bc4fd87b50e8e 0x1cf44fb874313fe 0x19846eb41ef83e2 0x11a63eb894083e3)) (q (w 0x2fc20f7c1ef1d61 0x174430048678b4e 0x2716248857892b7 0x27124e4c64b0e9d) (w 0x21dc35749c58b9e 0x27464028860939b 0x224a42dc46b10b5 0x11ac307489388d6))) (q (q (w 0x183e2788bc088d7 0x3d221b1c37d06c5 0x78c73f49dd8f6e 0x27ce3a08d7693d3) (w 0x28024fbc7451abd 0x1da41f849fb8e96 0x27fe0df8da687e3 0xa3a500c65119b9)) (q (w 0x1cdc5ec428f89a6 0xb2e26882ca89a7 0x29ca488c7c31221 0x1cfc53d4a738016) (w 0x2efe3dc8bbe94f7 0x34ba5e0c1cd1839 0x1f144514bd98382 0x57e325815e9147)))) (q (q (q (w 0x2a1260ec7d31a51 0x1ce45464a858e6a 0x244e39c8912951b 0x399a621c2e91885) (w 0x199474f4cdb989a 0x2cf63da8b3c99bb 0x29ca627c743189d 0x1cd453d4a7380fa)) (q (w 0x34462188d1094f7 0x2ad25efc73717bd 0x20c4a84d1b8c9e 0x1f45444d299432) (w 0x3246504d2f9432 0x351e1058d989943 0x10ea63bc74118ed 0x2c4c5cd443b8036))) (q (q (w 0x211c0c34b9b81e6 0x1ee447248478f1a 0x354e3e18e8e9a9b 0x1e326afc3830ea9) (w 0x161452c4d7789da 0x36ae3e489409b4f 0x9d26dec5470c15 0x30f43164dcb8cea)) (q (w 0x378e15b82b5187b 0x383e39e8747158d 0x1cc26d2cab91b49 0x7943054e458ed2) (w 0x171a72ac7db0a8a 0x158a2e3c84f1176 0xc941af484f971a 0x16bc55143258212)))))) (q (q (q (q (q (w 0x16b44e145af8b6a 0x1cc22d7c5af1366 0x1cfc52048bb8f3e 0x1d2c54f4e678e7a) (w 0x3262739ce67149e 0x1812346c6470d1a 0x14fc30349e193c2 0x32662138caa8c0f)) (q (w 0x1d1418e8df3087d 0x13c0894cab87fe 0x15fa089c35d06b6 0x1d3a1adc05500b2) (w 0x51c3cc44238846 0x327e24b8c9e828f 0x1e4a6f9c47d1cf9 0x2e2a73ec7650b6e))) (q (q (w 0x39fe0f785b70b7a 0x3a3e2a085350021 0x51274dc72b0acd 0x7bc606414583de) (w 0x25a60f78968981b 0x1f9a588c1ef1621 0x7bc00447e783de 0x1fae0f787ea8013)) (q (w 0x1fb23fbc1ef0fed 0x7bc3f947ed83de 0x215e0f788568fe7 0x214a42cc1ef10b1) (w 0x7bc3f8485383de 0x1fee0f787fa8fe3 0x2e2a141c1ef0505 0x7bc69e4b8b83de)))) (q (q (q (w 0x38560f78e149a7b 0x3c4a74fc1ef1da9 0x10140a041ef83de 0x36cc06488b48283) (w 0x16145064eb19cf2 0x3c4e0cb8a109dab 0x316a6a0cd410f2d 0x19d42b64c5b8e2e)) (q (w 0x293456d8abb1e2f 0x19a433a8ab49e37 0x3c7e23e84bc9e3b 0x1c3462d81c11841) (w 0x3c8e20285b50f2e 0x160c792cb9712d5 0x3c9e79180db12f2 0x3c9c2c485851b09))) (q (q (w 0x2a5a6c2cf2301b6 0x367a757ca951d5e 0x11ec54a4d9f8cba 0x16145cb85691e4f) (w 0x227c45b4f2b81b6 0x225a797c58d0cae 0x3cc6291858d113a 0x3c7678e856d12c5)) (q (w 0x390c78e8e5d1421 0x39762da84050f32 0x1f2433d8d5f12c5 0x1d3472e895f1e36) (w 0x30406181909cbb 0x52441388128187 0x80c72e414981ce 0x1e5c3b386850fe2))))) (q (q (q (q (w 0x1e640e081950586 0x1632413c5b5080a 0x149404d4e5d8e9a 0x1343f6880d112e) (w 0x209c4588e5d0aea 0x140c0a481630bee 0x37ec0c881950586 0x229c01486850e2a)) (q (w 0x3cac4bd81c10186 0x1d9c3cc8bc7105e 0x10142da8af10f2e 0x80c32b8efe809b) (w 0x239c34288530d8a 0x81c32982648323 0xaf446c88350587 0x64413f86c3056e))) (q (q (w 0x34fc44b852500ea 0x2364403868509f6 0x225c28181928323 0x6442fb859f02c6) (w 0x1fb43f987f71086 0x316c4fd8573021a 0x1c645e387990d0a 0x204c07387970ece)) (q (w 0x10142da81c10186 0x1d34458858d0052 0xadc16141919e56 0x142161c27f0d86) (w 0x214c36282031e5e 0x227441b889f0586 0x3cc42c688b3116e 0x5240b185f709f6)))) (q (q (q (w 0x13c023804b0326 0x64444d87e7021a 0x1d3438c8685009a 0x7040618bc50052) (w 0x2f1c4178afb1e56 0x16d43cb87670f32 0x230c7958967080a 0x21fc44188871092)) (q (w 0x3c8c20281c10882 0x316c0e08c1f1b0a 0x10142da87970e1a 0x12e334856c808f) (w 0x1844121865f0c81 0x2b1c6cf8abc809b 0x3b5c55a40c3953e 0xdb4322410d952e))) (q (q (w 0x199c5a08597092e 0x43472d8a95148a 0x1d140618c2101b6 0x1c2c3a187410e72) (w 0x1e6462d86b7008e 0x11e0e085b5080a 0x11c061cdb7125d 0x201a023c1c1080a)) (q (w 0x1fcc41d410d8fce 0x210411a4149840e 0x16b43cc416390a6 0x4400b88fa8323) (w 0x131a0c9caab0036 0x1c7c31642358fee 0x30cc5e2835f0587 0x103448d8c048a4b)))))))))) (q (q (q (q (w 0x15ea2c6c2310d86 0x9d2329c55b0236 0x1e1232bc27b006a 0x7ec61b46c58e52) (w 0x204445c85a48fef 0xcf40148148901b 0xcf451c41498676 0x209e3be871d0ebe)) (q (w 0x1afc3c984f90dd9 0x242c4798903163a 0xa1414583ee905f 0x210e1bd8c30906f) (w 0x221e12284a30c85 0x180a44dcbb10f65 0x2de4573489d89d2 0x12e2458c3fd06ba))) (q (q (w 0x22ce23e85690066 0xc743a5810306b9 0x1904032863e916f 0x239e1168c049187) (w 0x1d3a555c75f1605 0x1a2c2f64b039772 0x19cc3aa468b8d1e 0x2f1e79682668d1f)) (q (w 0x3c1a61bc66f0c35 0x1a5c5c54d858b0e 0x37ee3e087ac9b6f 0xdc272ec22d04c9) (w 0x2ae272bc36f1cae 0x1cc132468b8d16 0x3c6e3af87789dff 0x3b6e30e8edb0c35)))) (q (q (q (w 0x386278ec54f1129 0x38662d6810f0382 0x3c8e01e80cb08dd 0xdba489c1bb1225) (w 0x12645c64f2b864e 0x3cbe5af843e9e5b 0x3cc618f83211621 0x205a799cbb31ca1)) (q (w 0x43403a47eb8fd6 0x205e0328d94821b 0x2e2a475c85911d5 0x2f4445b4d958d7a) (w 0x3cde3af877a97a3 0xcf41ae80c10291 0x162c119831d11ce 0x1d7c39b83bf1812))) (q (q (w 0x2c04497886b1866 0x3ce61ff8aab124e 0x2ae279dc2590c59 0xffc5fd4f3d8ce6) (w 0x3ce63a08f3897f7 0x1d045558b75087d 0x1a2e79e868a9e87 0x87279ecd3d10a5)) (q (w 0x18842b28f498076 0xcbc08b8c749e97 0x16f444b4c758aae 0xfe46d445b78b6e) (w 0x2a6c0cb8ab89e9b 0x1a2c56989750b0e 0x25d615c82648d17 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1491011),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(23,126033025614159698469126149),(24,7674638256168252850309),(35,4685909879624235917343),(37,136904701305001),(38,1071983720276615337),(40,108203214755541699262603271),(73,539803820480350808250998997125),(83,68009715161149554038136982),(85,113260906021007),(97,1724914395572043808),(99,129660319644891343849947155),(106,100067639189659),(107,1026920227352682521),(134,19948161548430509430849540),(137,51513223638715148703515830934464299026),(148,117659959279767),(149,9445881507353287975057),(150,2576175538829575279709225532833823),(160,11806488200064943775769),(162,2150128559605231334346751075393563),(163,314470926191642825358326612016),(164,51177630760659505729110241412768743430),(170,1126021967331434643),(173,11806208974138932191257),(174,981889732597473426),(175,945899833727092297571810943031),(177,262460819745340580137078677510),(178,5801001907481576369783034735730710),(184,703187724824897537175839735820),(191,56826191963905616159858828),(200,14093884489946423287870),(201,1008926177124515936),(203,1876183),(207,111225344864159681416273961),(247,28317910111547137614676465219986985602716404957188),(248,140204444623079),(249,13872496543863466237993),(250,1067480668794552456),(251,8560320698774741164228),(259,1315075283132653572),(260,1315079681447600132),(264,100617462030469),(270,810742502202318980),(271,68915560935102388437680260),(272,1026919682362613892),(273,1026919682631049348),(282,262470492037476332790507159556),(283,10847144907794660253702),(284,10847144912193109417990),(295,819750800968704134),(296,1035927981531660455),(297,1035923583082487942),(298,1035927981128999046),(309,136905372475573),(321,1806001728584532012),(324,8412530502476195242009),(326,1157563659545469103),(327,77078319244940828349309135),(332,14020088509750529368109),(338,633902378470036933849577357485),(349,7564011834922329391249),(351,11437512780695877312527),(353,108203214782563847118413862),(354,128452426897000134244352014),(357,557135889458790364289495687303),(389,8892384591956164354210),(402,11437512798288398827539),(409,837769598330101906),(412,1387141674136010772),(416,19275672069133640936976286897315938316),(417,3137905),(418,837771247731761301),(421,76473265985268412507922581),(428,1396149973036613654),(429,122060220211335),(432,11437512780696078565398),(433,1121500773102297223),(435,9408961004756541432034),(436,9187523489386238214312),(458,9187550532977523703905),(464,11806208975238779346969),(466,1053966022494265479),(467,1157563659545428159),(468,1148524020133961878),(469,71637304344289428509073540),(476,14020088509750529450013),(486,117268165960611931365933084),(490,8633927506343123763357),(491,9335106447525834768546),(492,9335106447525364908189),(504,77078282130749907755303060),(522,120897230824728158263427102),(524,8633945526239057166495),(525,9408893426020367302818),(529,1724945185656176744),(533,14430011540),(539,115457101809195093984813111),(541,8634058124478226407589),(545,2576145825245948775514051426254880),(556,41875712499085481434906002851697655968),(562,14899929286),(564,16712081601),(565,26374619235),(566,887298196832829572),(567,896305396087570564),(568,950348591616016516),(569,124804368744580),(572,112713230590085),(582,1468220762757849094),(583,1468229558850871302),(594,1035945575865442438),(609,93696437024588977114882070),(610,1013431975908991133),(611,15053020595190753755202),(613,923326993851793540),(615,122060220588167),(617,14020097521897922011165),(618,7564011834922329342097),(619,119860593524899),(626,126034501605920164077404172),(635,1468229559052197894),(642,128452427041132916653998094),(649,579423947990079194407487381654),(658,8783305932520993448434993025302550),(665,77078245219249011094184093),(667,72845418376549429549342860),(680,1801489334743490578),(694,136904768413865),(699,554664542999747723825853546654),(704,1855549574849921128),(709,114852565098911132782436397),(710,38387896309799845997486127),(714,1212563),(715,15503909014),(727,1144031963700273247),(731,119688342092276803664707650),(732,122407650373614628820762655),(739,2555846082366163931527589801771038),(756,5152286701149998147341654684778638),(758,129757943210210),(771,9445818456959444689056),(775,138554573168781),(777,1153045214564442269),(796,11806479192864883712025),(797,14093884498192089227295),(798,1044949475913932933),(809,122060220588179),(811,8560118009301034123397),(837,235),(838,631419243840446821342454792354),(839,140754200338616),(840,1153061709319905485),(844,277331515939624790701357154348),(845,1639378441399271468),(855,14093884496544566927454),(856,1080994217999302828),(857,1135039063399170220),(858,1135037413527748780),(866,140754468831411),(867,13503584176538181550126),(871,9445881516150522241214),(872,77077913330981370322133154),(873,77380144848956864486310063),(878,1144046262788341966),(879,1144046262788341934),(880,1080995317645164718),(881,1144046262788145326),(897,86867928686625),(906,1720444882952806462),(909,579411555725583813176189960340),(913,1143976435209003075),(954,1144052860663316666),(963,9445872508951535780027),(972,1720444884026638398),(973,1445725306757038142),(974,140752589529248),(976,255035295425001063863829135382),(977,94569275629716),(1011,1751936540138848260),(1012,38388006895662306659917849),(1013,212945635140021792123253735428),(1014,1787965337157812228),(1015,9445602263833815408807),(1016,1751958533056086060),(1017,1823994134176776196),(1018,3318039),(1019,8634116660276118233255),(1020,7748447747163028619411),(1021,1769972931565568044),(1022,126035128903311657187844116),(1023,2271904730338006202848682145497134),(1024,127558718603428),(1025,11843318661460032880688),(1026,15237542059880044871702),(1028,3318025),(1030,262472305979671133941301526556),(1031,3318031),(1032,14352044320389790793794),(1034,3318037),(1035,118211594215559),(1037,1031430430090764457),(1039,3449113),(1040,10367538570177045381128),(1041,3514649),(1042,3547417),(1043,7708078297225265491758512651862036),(1044,3318043),(1045,292173496603584993957834391574),(1046,3514653),(1047,933445177517486532621052477519),(1048,3514655),(1049,3547423),(1051,864795044384989340),(1052,3252517),(1054,3186983),(1056,3252519),(1057,846777347407683748),(1059,633901773527669405504108732564),(1060,3449129),(1061,3481897),(1062,3547433),(1063,945865335302799494),(1064,14942340130748496445506),(1065,1783483730447679532),(1066,1787978535861379090),(1067,1819512527466643500),(1068,1842030525603495980),(1069,26643054691),(1073,10367592619970448998420),(1074,15532901661179784798246),(1075,14429511775),(1077,3547445),(1078,614087781132905173920030982280),(1080,3137847),(1083,3137895),(1084,1711436585663029340),(1091,8560329705974398263431),(1092,3547457),(1093,9445872513899606876357),(1095,3318087),(1097,27381252195),(1098,126035018231867610875183154),(1099,14610298737421724516418),(1100,130568490055422470280331314),(1101,631424986680973997978596769954),(1102,1067476821644779680),(1103,3285353),(1104,3318097),(1105,631422266450121243997699850400),(1106,80273342496875),(1107,3383639),(1108,140754200436905),(1110,3514711),(1112,292173496529775496914805170198),(1113,13960265861),(1114,756685010740740136),(1115,11437373172956055117849),(1117,9482775003198496850098),(1118,125354124558468),(1121,1071984270166999175),(1122,981897982156210240),(1123,13023973324872827199510),(1124,1134987379439861884),(1125,1143994578694602878),(1126,1080983771162443888),(1127,89767096033440752204529702),(1129,3449191),(1130,3481959),(1134,963850593599782998),(1135,15053047628335000698926),(1137,819735405523927094),(1138,1153061709319880926),(1139,93696104915640006664953897),(1140,1035908187637710950),(1141,1652879341253935148),(1143,2576175539736601708340871393149008),(1145,3481969),(1146,80273342496792),(1148,139104932921569),(1149,1008886589873487968),(1150,810728206269186100),(1151,657604719426961424),(1152,70730683699002957085638806),(1155,3121529),(1156,1085495068914893005),(1160,9408979020803848028308),(1161,314473344264642967556124303385),(1163,72845455256526777146785932),(1164,1031448572636463213),(1165,11474446838078146199614),(1167,15790975927630359339028),(1169,1040432680804884615),(1170,299617157098853693286259228704),(1174,11363716799950899027988),(1179,16845930644),(1180,10872848518),(1184,17181909233),(1185,1134992872366907445),(1197,1153061707440644304),(1204,419247152002633912475140212974033521770502),(1210,89464347858003058472853512),(1216,107764556144805),(1222,75264266387692935362035880),(1223,127558718455944),(1233,139104932602039),(1239,136905372737705),(1240,711649014467035166),(1250,123709488251087),(1252,13872496543863466238055),(1254,13245334269153927553118),(1256,11400619292548458135574),(1258,75264266387694584629477544),(1259,132506520920200),(1260,1080994217999245484),(1261,68915560935102388437680265),(1262,1148557009375518910),(1264,140752589545632),(1266,140204444229815),(1268,8301958157414907936913),(1270,136904567095465),(1272,1117012568181407864),(1273,13208440776058102145091),(1275,14093884489946423025695),(1277,11437373174605322534943),(1279,1441187618040832017),(1280,8855405520568055570473),(1285,16711590057),(1298,9408893443614701092999),(1304,8302039248048467902494),(1310,62871706577752443885592712),(1311,1153060609606918317),(1317,8523395679379461947524),(1322,136904701313193),(1323,9445872513900076630220),(1329,118203875909655),(1335,1153060608935755924),(1337,8523422683936004055175),(1339,11437553330685045284895),(1341,4464580473187998277652),(1342,9445818463007429746864),(1343,127558718456006),(1344,299617157098853693286393544736),(1346,299617156655956188533887336477),(1348,1116972980930379896),(1350,314473344264642967556929617951),(1352,8855473082259450224692),(1365,115457101809206640602046526),(1383,6789194545579406041221),(1388,1144034165945630846),(1395,11806208974138932191261),(1396,139105000063037),(1397,828761848849604741),(1398,855785096552554646),(1399,6936804533563372576901),(1400,14093884498194169839678),(1401,14093884498192558907423),(1402,1148541613997826208),(1403,1148536116574019782),(1404,7261870196598804012851693875413014),(1405,3383607),(1406,2547993),(1407,11474446839726003904543),(1408,3416445),(1409,1896081971496255592),(1410,1153061708313116883),(1411,65892360838755939798630540),(1412,11437535333329435811862),(1413,1711506404651393084),(1414,38388006967726499579748405),(1415,1153045214363574432),(1416,2150190453584585897409895756611588),(1417,2056340),(1418,1153060609539743892),(1419,11437512784544503603222),(1420,11437373172956055117855),(1421,140754603188460),(1422,3383679),(1423,3137917),(1424,123709488226454),(1425,14094073989),(1426,14094344325),(1427,16845807749),(1428,93091568025196665124397081),(1429,140204713124076),(1430,8707673920001390084148),(1431,1157562001754161216),(1432,140204712665276),(1433,9150310206077084893214),(1434,3121473),(1435,1157565308677881920),(1436,12950091770787864870978),(1437,140753663434974),(1438,140204713124028),(1439,140204712665269),(1440,16711999672),(1441,1148557008301367469),(1442,140204713124072),(1443,140204713124071),(1444,8264708866752702627936),(1445,3121461),(1446,111225640025578959729721392),(1447,2548021),(1448,140754199969961),(1449,9408668240540568117398),(1450,15637348376),(1451,1062975421309026473),(1452,833201119059836952),(1453,8560329705973257527465),(1454,1044962122311327910),(1455,2629941),(1456,127008023134358),(1457,833231906056503320),(1458,1013428127752511638),(1459,1720525),(1460,1153061709319864508),(1461,122060220391559),(1462,140202162249863),(1463,14093884496543291547703),(1464,136904701288617),(1465,1044962121103302792),(1466,3137857),(1467,140204712927420),(1468,2629943),(1469,136905372737720),(1470,8633945523490613698722),(1471,1679508),(1472,140753663434912),(1473,11363739315200122454036),(1474,2393604140929220610521119093997616),(1475,16711614633),(1476,1153060609002873020),(1477,262470492037476332793191841836),(1478,896315842521899142),(1479,968383332164452484),(1480,6936804533563641110676),(1481,1153060609606557877),(1482,1144014365272825887),(1483,1761428),(1484,9408852893621573304462),(1485,140754468380829),(1486,139654620700759),(1487,127557107761288),(1488,1053947328648847525),(1489,3416373),(1490,15369142405),(1491,118211594150023),(1492,13154623635),(1493,13758603411),(1494,9334881264245931221140),(1495,7010591510958125162646),(1496,9408893424920318804130),(1497,1724914395571945504),(1498,287221736372624968617094840352),(1499,1044936279962443912),(1500,3449209),(1501,810733703222796349),(1502,77380587633869428358938834),(1503,9408979020254294057170),(1504,37783433390982034291671069),(1505,77077322891037679987900558),(1506,3383655),(1507,299617157098853683939135225864),(1508,950360688727212182),(1509,11806353092076257116189),(1510,72846562326919316090921136),(1511,314474553079777614144353992736),(1512,215421214167891416914290016281),(1513,37783433305389451108917273),(1514,7748766872050962707996279720042534),(1515,11400650854583918886972),(1516,4685968444011913281567),(1517,13154689157),(1518,623994323983129723818510745796),(1519,314474553264218049226603929629),(1520,1017933926403367090),(1521,123709487833238),(1522,11843332145867213127700),(1523,14899929238),(1524,2576175539735826751410799137669158),(1525,11363716799950899028004),(1526,9187334315103553486872),(1527,14093884498194169970782),(1528,14899929223),(1529,38385793119740276106379296),(1530,828762948898160788),(1531,314474553190408538990710325280),(1532,2531625),(1533,2576123542324171682469133957726216),(1534,17114521807),(1535,9224371956382669463709),(1536,9335097462319832735940),(1537,11806488200064608370720),(1538,11437512784544503603238),(1539,62871706505693199774892168),(1540,11437553318590417379366),(1541,5152281742740121736583994464714894),(1542,172884213875445638383925584918761343156265),(1543,1126024165750956215),(1544,1044949475913769093),(1545,287228385538451353318900097044),(1546,136905372795073),(1547,1139534965237235890),(1548,14020097521899197399100),(1549,11363937525265001259058),(1550,626468390340754003970409906321),(1551,287221736446443471758726299680),(1552,287221736446443471758726266900),(1553,5192920853161189796119410466488524),(1554,1148555905367113890),(1555,309521886338974364513270726688),(1556,37783433354935644281241632),(1557,70126220762165797121491079),(1558,824256599484973119),(1559,67102393593621030745907350),(1560,846777897297813668),(1561,3547447),(1562,15975411826677053276198),(1563,1085497267938148548),(1564,8449437548707872874653),(1565,1121496924677243028),(1566,7261870196599025378302320429162534),(1567,1148555359906676799),(1568,8633945525140149616802),(1569,37783212016539602115731488),(1570,1157565308677881968),(1571,1157562001888608368),(1572,1148538315596882077),(1573,1121499673590669445),(1574,828761849185280148),(1575,14093884498193632993367),(1576,1121499673590669476),(1577,1121500773102297238),(1578,9335097462319832473764),(1579,7895855029175781105673),(1580,864776896871931929),(1581,1720444882952634419),(1582,1044961022799618212),(1583,11437373174605322436639),(1584,1153061709319880894),(1585,1720341),(1586,136904768397481),(1587,136904701681848),(1588,1044961022799282309),(1589,309521886228293900070409281568),(1590,136904298733752),(1591,6936696435076882399379),(1592,623979815286658158755778363540),(1593,137454121574547),(1594,100615985537171),(1595,314470019275912684102266372134),(1596,8080520668986331078804),(1597,124258908332187),(1598,114852565098911132782338093),(1599,11806208974137992675345),(1600,77380513590157164810723488),(1601,314474553079800153585719427120),(1602,11474397264393022095380),(1603,19647332212727234408218646),(1604,1144019871287582878),(1605,122060489285782),(1606,11806479192865219412000),(1607,9408970012502665863330),(1608,1044962122512515238),(1609,1121523316177813670),(1610,117658348609669),(1611,6936754982421794029713),(1612,9445881521098324451487),(1613,5192891141994123632034088530215056),(1614,1013428127752904902),(1615,127008694296791),(1616,118210788761747),(1617,118210789040275),(1618,14430027926),(1619,9408965501208202059959),(1620,8633945525139679756445),(1621,38385793119740276307787798),(1622,16711983288),(1623,72845455265533977341075596),(1624,896317493198864519),(1625,1144046262788087982),(1626,8781695141208258961583),(1627,2393604140929220610521119093817382),(1628,569516195697485668369336287366),(1629,287228385649131817761157406740),(1630,136904768495785),(1631,103367511432038388318232598),(1632,1044962122310951047),(1633,5192876272810673208979631618916509),(1634,108203399286036679835312198),(1635,71937838568131166416920721),(1636,8523251547150365376687),(1637,5192876272810820787439669213397137),(1638,5172611206758950477435745191829649),(1639,9408708773487305965734),(1640,6936804533563976507539),(1641,6936818032816711508116),(1642,9445872513900143747260),(1643,1044962122310688903),(1644,140204444549313),(1645,828761849185239188),(1646,5192923329041194579903111710916765),(1647,8523224525002509566087),(1648,8301827554674377605256),(1649,67102393539577835217404049),(1650,614081130122138649675026276472),(1651,14093884496542821785631),(1652,5152311453301138413230828601655444),(1653,9298023808193663434908),(1654,8449437547608159715461),(1655,1153045214563803169),(1656,1076461478293684399),(1657,5192928284428055190603983178080418),(1658,828762948898250902),(1659,1044962121102721159),(1660,1148541614467727510),(1661,1062977070777917636),(1662,828762946816958503),(1663,111225861386506744800010288),(1664,1080943079768596521),(1665,631420148985217473379543826582),(1666,1080943078694789144),(1667,14093884496544566927422),(1668,77077913385045457242562722),(1669,846777897163571333),(1670,6494006103054195196039),(1671,9335106449725394895010),(1672,77380661335251488196714671),(1673,1071984270167023814),(1674,9445872513900076630226),(1675,14093884498194169970750),(1676,38388006850631808615448607),(1677,1035953266741813289),(1678,633902377769191254640641196191),(1679,564557484216872355952596328596),(1680,14093884496545103724606),(1681,16711606441),(1682,9408924972110828724393),(1683,77378373727311667630825632),(1684,1116968032187777040),(1685,3732416506929978754610264835981447),(1686,70728949664524332602507421),(1687,9150242661430939549736),(1688,140754468946029),(1689,139104932995304),(1690,1080994217999302821),(1691,1153061709319749822),(1692,77380587534761645697310888),(1693,8633945523490613641361),(1694,14647012062339038109700),(1695,123314603042287727034376258),(1696,945863570601385114143998853182),(1697,11806425149670160670752),(1698,1657386792460812336),(1699,9334921796642577686697),(1700,1139531116677685405),(1701,7932901679850289528979),(1702,1148557009174143198),(1703,11437512784544503349267),(1704,7121271975400583717014),(1705,9408924968812025217169),(1706,1117018059497611305),(1707,869298094457921700),(1708,77078171589914098054824056),(1709,1026918033095172228),(1710,70126147096801536703266948),(1711,1153058409375260841),(1712,1085495068646211720),(1713,936862535100989575),(1714,14094344349),(1715,140202162667727),(1716,9150589481488032718968),(1717,118211594543263),(1718,7895918079571503816727),(1719,93696104699460626541625351),(1720,14093884496544365264951),(1721,7674638256169058181253),(1722,13577871053491706593360),(1723,1153060606586691772),(1724,435807185773826451725500874887),(1725,869299193969549462),(1726,93696104730988573316341785),(1727,140752588628049),(1728,14429888669),(1729,14020088509750529458235),(1730,981897982155628631),(1731,74961333834901890245099640),(1732,14093884496544902029359),(1733,14093884494344268161071),(1734,74960485212607560323203220),(1735,123709487833223),(1736,1139543212245655740),(1737,981902380337037398),(1738,18777597050402363529304283675741339692),(1739,11437841578103627202598),(1740,1139516820879220900),(1741,1720444884563615838),(1742,14093884495993535733819),(1743,130857387729111),(1744,122408425186410819356295234),(1745,140204713124024),(1746,125358956986572),(1747,963875879883636761),(1748,14093884494345342009403),(1749,16980582641),(1750,70730204196258027511496836),(1751,8892375605650314944687),(1752,122060220809351),(1753,118211594346631),(1754,14094344339),(1755,20771479616327491572077834781940203566),(1756,38387453479834795660148768),(1757,76473266007766068068892829),(1758,140752589160593),(1759,15237582613718174720022),(1760,2056388),(1761,15237582629114894598206),(1762,14094540948),(1763,15503966423),(1764,14094388902452215595102),(1765,75264081708555524902273188),(1766,1044962121573073032),(1767,314474553190408538990576066592),(1768,1085495069048955046),(1769,1761301),(1770,77380661420845722727334094),(1771,140204444623080),(1772,1720506457818644542),(1773,15237582630764162039870),(1774,140204713017569),(1775,8228216242957416915008),(1776,15827450544176243048456),(1777,7261870196598804012843447135625254),(1778,77378373745326615895974033),(1779,70126220933327874010955926),(1780,99515802632220),(1781,139104932602040),(1782,108202698242201285109932073),(1783,72845455265533976401526924),(1784,1144046262788169902),(1785,114362498031749),(1786,93696104744499372198453273),(1787,9482774999350541738150),(1788,14429888645),(1789,9408965514403885097150),(1790,127557107327109),(1791,1080994217999302831),(1792,8412683658952749138052),(1793,1468220762757849127),(1794,1044949476047986823),(1795,2535600817613557656686691864543261),(1796,11437445232199360462895),(1797,93696104915636158038458375),(1798,70126220951332925597876358),(1799,136354877857879),(1800,15436906723),(1801,127557309087877),(1802,3456759802610970293228846808983953707041439748),(1803,108203214755541699263078479),(1804,38386973832963681350451231),(1805,7010591510958326538409),(1806,140202431144134),(1807,115461875736723),(1808,810740302977540228),(1809,114852565098911132446892085),(1810,727939573918184966781059522583),(1811,1153045213557817503),(1812,11363757332347545362452),(1813,139104932864184),(1814,140204444491960),(1815,1035950524204638342),(1816,1139548160853377249),(1817,1153060609606951141),(1818,77380144830940816776732848),(1819,1044961022799061125),(1820,140204444229816),(1821,14429905031),(1822,1148557009173881022),(1823,7342560826347343609896),(1824,14093884491596093440062),(1825,115457101755155197662339103),(1826,1148557008368713906),(1827,14093884494345812033598),(1828,1062977070912282788),(1829,1153058409979617464),(1830,1121526065091354820),(1831,52896666541324006669254792),(1832,14093884498192559169598),(1833,815243901531111464),(1834,132506252222621),(1835,69520245219352135872135336),(1836,140204712665245),(1837,1121527164602982497),(1838,89464348038150891925479432),(1839,314473646385435442613838397520),(1840,1761476),(1841,9408965514402811355326),(1842,1876178),(1843,117659958976631),(1844,1035925232349929606),(1845,9445818463007429894320),(1846,8449437547608159789189),(1847,118210789040263),(1848,8227964015537009361036),(1849,136353804632183),(1850,9408663734191356371094),(1851,1126026915805282482),(1852,1720453),(1853,1031424932129874068),(1854,14093884494345342246999),(1855,2576128491667288936085707345477676),(1856,15369142419),(1857,1121523316177100897),(1858,1286277),(1859,1044962122512498852),(1860,123709957603473),(1861,123709957578897),(1862,1013424279260496031),(1863,8634089656273022886021),(1864,1071984270166999247),(1865,1148545463832297679),(1866,1139548159779283125),(1867,9445881514501254799550),(1868,1144046262788145329),(1869,15235317908),(1870,15369650324),(1871,2576128490155799620174094440783916),(1872,1153060608667033757),(1873,1153060609606557853),(1874,11806208975237504303121),(1875,1044962121572974728),(1876,1121523315238346888),(1877,1153061709319413917),(1878,1148541614736162970),(1879,1044952772300816470),(1880,64987511261048377072328744),(1881,129757943210148),(1882,1761413),(1883,140754200043701),(1884,108207678930658481849253958),(1885,118211594543254),(1886,13245334237813953413158),(1887,17114800369),(1888,1605653),(1889,93696104730988573517668377),(1890,1148557009912316094),(1891,17181909223),(1892,8818588628804915822788),(1893,14093884498192558989367),(1894,140204444549345),(1895,11364077118707749789746),(1896,93091568047714663261249556),(1897,17181909221),(1898,963862685743906841),(1899,15369691284),(1900,1761485),(1901,71335183677961894102401192),(1902,140754200436967),(1903,93696437024583479422345241),(1904,140754200355045),(1905,15385107008019447037972),(1906,1044961022799421573),(1907,136905372795105),(1908,1876116),(1909,584377824689863841435209760933),(1910,1085495067438252168),(1911,140754468626620),(1912,14698111124),(1913,1153061706366836926),(1914,1153045214564720799),(1915,67103316034428948330987652),(1916,9334917296341484306460),(1917,140754468831428),(1918,140754468610253),(1919,89464347790445215167488017),(1920,1040457421293019305),(1921,1121496924677243037),(1922,1396180210076278806),(1923,119860593524760),(1924,633902378470239620021729198242),(1925,77380587633866126736605346),(1926,114852565098911131373051949),(1927,8449626711987856973988),(1928,1859789),(1929,14429782056),(1930,131957436235919),(1931,136904567087273),(1932,11843381716801477419039),(1933,14020097521899197530204),(1934,1032478869355459468289835941907),(1935,127556637491333),(1936,140754199961781),(1937,7342691439533838475398),(1938,9932816408),(1939,14362910806),(1940,2535600817613557656686692804059165),(1941,855785096552554662),(1942,968383333439651989),(1943,1391648023146627120),(1944,2150190453584401461496005454520324),(1945,314474552378729281749353103392),(1946,1085495066699636872),(1947,14020097521899197530172),(1948,314474553079777614694311190581),(1949,7261394825205866787612267022458917),(1950,2150098843603716468584700197396484),(1951,15503908959),(1952,93998336402091954316001318),(1953,314474553079777614144354091056),(1954,950360688592978068),(1955,127558718480548),(1956,810742502202318997),(1957,584376917884746612275324223656),(1958,14093884494345342033979)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743080,get4 s2743080 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743080 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de254dc2ed087d 0x1dea55cc7610b1e 0x2f8a569c763076e 0xdec5764be38242) (w 0xa5e14b8b8a9e9f 0x2bc27a8c75f0d5d 0x3d4e39987390846 0xf047aac2e9087d)) (q (w 0x20fe3fd883e9eaf 0x1a543bc84db0dd9 0x242c47989051602 0x20fe41f823689b7) (w 0xfe442b4f598d82 0x33146834f5b8806 0x3d667ac87989ebb 0x18b27afc0f11749))) (q (q (w 0x1ae43578f618e32 0x3d961fa88529ec7 0x1f9e3f3881301cd 0x3d9e15c82c10c59) (w 0x10fc60282590675 0x3da64448c3310d6 0x2608980091031 0x1bc2089c22304ed)) (q (w 0x94a27cc50109f2 0x20660d6805d05a2 0x3dae0ec8e750866 0x26244d08e7512fd) (w 0x3dae2ec8f6a9edb 0x99a77cc3df1df1 0x1f4c69c4f6f80e6 0xbb41324f7187be)))) (q (q (q (w 0x25ec3dc8eaa9ee7 0x25844b6897d12ae 0x198c2a284b69d57 0x3dde12688fa9eeb) (w 0x1c2634e866f0e11 0x19127bcc5cb1e0d 0x9343214dd99bb2 0x10740fd82909ef7)) (q (w 0x1a2c1b88373082e 0x8c01482669efb 0xb7616e88528047 0x3dfe10183bb0671) (w 0xb727c0c6c10f31 0x43413142dd85ca 0x1fb442982dd0566 0x100442942dd92ce))) (q (q (w 0xb7413042e587ee 0x2cc216ec9671622 0x1a2c4ae897b1a1e 0x3e1602e82529f07) (w 0x3e1e3e787d114b5 0x388631080391c41 0x2aca588cb110c59 0x7ec1b74f898fa6)) (q (w 0x1ee452d4f8b83fa 0x3e245354f8d8f76 0xf1419c4f899f1a 0x10843d74f8d8406) (w 0x3e4611686309f1f 0x31e0a18107018d 0x186a083c7250c35 0x4246a741438cb2))))) (q (q (q (q (w 0x353e355821c8213 0x59e0b581670881 0x106a0a1c6110285 0x1a2c148416b8d16) (w 0x106634584188523 0x1c6a20dc68b1201 0x1a2c1ec471b8d16 0xf5634583d487b3)) (q (w 0x3102480c68b17b9 0x1a2c6544bdd8d16 0x144e34585129883 0x330a611c68b1845) (w 0x1a2c5d04ca98d16 0x2ec63458bb09743 0xf5a661c68b1a1d 0x1a2c68e43d78d16))) (q (q (w 0x33a63458ce89a1f 0x340a679c68b19e5 0x1a2c0084d038d16 0x332e3458cca8023) (w 0x5a68ec68b1a75 0x1a2c00d40178d16 0x28963458a248037 0xc2a696c68b1a59)) (q (w 0x1a2c451430b8d16 0x34263458d089147 0x307269dc68b1b59 0x1a2c7854c1d8d16) (w 0x2636345898c9b5b 0x2df2784c68b1e11 0x1a2c66e4b7d8d16 0x275634589d499bb)))) (q (q (q (w 0xe92666c68b1999 0x1a2c6dd43a58d16 0x3a3e3458e8e9b77 0x226a21dc68b0875) (w 0x1a2c3fb489b8d16 0x1fde1bc89628d17 0x3c2e4b681df12b1 0xdd27c9c01111f9)) (q (w 0xbb43794f95823a 0x3e661fd88569f2f 0x171a1e6c7f10799 0x101e74f8b8b080e) (w 0x171e008801b11c5 0x44464c01b1191 0x3e6e29c852d074a 0x3e7629c852d15b1))) (q (q (w 0x4400d801711d1 0x6c00b8f9291d3 0x118c181816a9f27 0x1a8430e4f9f88ba) (w 0x1bba7d0c671041e 0x6c45a4fa391e6 0x2df423048b58022 0x105c5be4fa582d6)) (q (w 0x349a231c46308ba 0x118c1e98cc316fa 0x3e9e21a82909a4f 0xcea7d4c3bf0f01) (w 0x197c7434fab8e3a 0x4400b88c89d0f 0xec41dd88569193 0x3ebe1e189849f5b)))))) (q (q (q (q (q (w 0x36b27d5cfab0ef9 0x3ec66a68d370dae 0xd427d9c1cf1265 0x1ec27dac1fd03f2) (w 0x19f47354fb7886a 0x2ec41ea8b909cd7 0xf847d24b918862 0xf463e38f9f07a2)) (q (w 0xf8617d83070521 0x3e7e0ec81e51359 0x210a7d2ce891275 0x10a41484fb98426) (w 0x14443d54fbb885e 0x19a7dec4a50a1e 0x72051c23d0146 0x8f6008801b002e))) (q (q (w 0x255c07480ef11e9 0x151433e87069f7f 0x1b2418387009f83 0x5c45a47018cca) (w 0x171e00b85c6916b 0xa427e1c4170521 0x3f161ec8cd399a6 0x3f0211bc2b9046d)) (q (w 0x3f1e188867d1d92 0x3f260fc8d9913f9 0x206c33b8b7d04f9 0x10747e1481b8426) (w 0x45c08e88fa9f87 0x3f3636087949f97 0x35cc05f82a90445 0x32cc02642a984ee)))) (q (q (q (w 0x175c7c94fcf9e02 0x151c1544fd18b9a 0x30bc14842a98106 0x1b043774c2f9f76) (w 0x19c434e81069fa7 0x88c13a41079c66 0x17347834fd58cae 0x117e185845e9faf)) (q (w 0x118c65482f71881 0x47408b8a8888c7 0x3f6e65986409fb3 0x33a27eec1170039) (w 0x33a61938c4d1efa 0x3df61a783d718e1 0x1e227efcf150355 0x19a43aa4fe18f96))) (q (q (w 0x1e4c7418a2c8eab 0x83c62a4e838d5e 0x3f8e366864098ab 0x14ce1488c250a65) (w 0x35e27f2c5d713e1 0x1f3c7194d7980f2 0x331635c8cc49fcf 0x3fa634e86710c39)) (q (w 0x1d6a615c66b1855 0x1aca7f5c67b0faa 0x19027f6c61d09da 0xffc12287950d6e) (w 0x3fbe5598a5b11f6 0x1e527f8c86f06b9 0x1f46154ff38e3a 0x35e61828d789857))))) (q (q (q (q (w 0x28826dbc6951b6d 0x1e527fac98707ca 0x13ec37742bd857a 0x14e452b44fb8de6) (w 0x118e0f284629fef 0x3f8a7fcc6d51a99 0x3f4a345c2910d16 0x141c2524fd385c6)) (q (w 0x1aba7f1c4bd0982 0x5345444ffb8ade 0x14b429c89f09ffb 0x32c6658846e9fff) (w 0xdda800c32f1511 0x90c7e79003885e 0x401e29f860aa00b 0x3bd2231c37f08c5))) (q (q (w 0x172c4f84ef58bb2 0x1d1c3a58a46a013 0xf460f283d0a017 0x8d624584890469) (w 0x1112806c5290de1 0x36e2807c1d505e2 0xfd47cc42e185c2 0x40461ec8b769f33)) (q (w 0x132809c4051c81 0x5a40b250158daa 0x5a63558b6882cb 0x2da64ac83af1975) (w 0x27d60fc8fe913e9 0x302a65dcdc90729 0x372636c85150a32 0xb5416b85e91925)))) (q (q (q (w 0x29122f4c6e305a6 0x1c7c3154fe98ce6 0x1eb428a8d36a02f 0x37242f450198ed2) (w 0xdbc3f78e568bd3 0xe1c1c08a1e9b93 0xf5c0b48d0ea037 0x1c1a0b4cd37086a)) (q (w 0x353c30f44358d96 0x1843214d0f8c36 0x11dc53e843a9a9f 0x187430d876b0616) (w 0x2edc5be827a8877 0x1e1c392843a94fb 0x38f221dc69d19aa 0x19444bb4bb78dae))) (q (q (w 0x8547434cd592be 0x2c747b14e8788fe 0x3f6c321501d978a 0xf8c0b58bb6a03f) (w 0x19bc21d4bb79986 0x1c3c7a0835e8877 0x1a425c4f418e22 0x351e6a38fc2a043)) (q (w 0x3f52384c5450e11 0x2ad27eac37f0476 0xc2a811cabb0c96 0x1a9438047878f0e) (w 0x300623b8c008e03 0xa4221ac52f0869 0x36bc3c690258d4a 0x409e3c487250eda))))))) (q (q (q (q (q (q (w 0x316a748c6cb1d21 0x2c10e4c5b96ea 0x10b62168fa6a053 0x39227d3cb1d16dd) (w 0x1d7465d4e498cb2 0x1b5c7844cbb8e4a 0x40b63708c60a057 0x40be29685d70c01)) (q (w 0x3eb204cc0990a09 0x40c611385058fe6 0x25c2819c6a90f09 0x40d635b86b91cb6) (w 0x40de32686b91f45 0x40e647388711c81 0x3f422f4c5e91cb5 0x3b8a81dc6050f3a))) (q (q (w 0x13a452b503d8e2e 0x41060f180bca07f 0xfba816d0192059 0x40647bc5043873a) (w 0x40fe81f87849ef3 0x1882801c2492005 0xb8c7d65045854e 0x1aee35d8d94a08f)) (q (w 0x11dc29e808f09e5 0x18dc25c4d958d52 0x172c4f885390982 0x1ee469b901918c2) (w 0x34de101833a8c6f 0x402262dcc5b1841 0x1aa46d687af2032 0x27e45bb8785106e)))) (q (q (q (w 0xcf2804c7b90ed2 0x3cbe18e83ff1e5e 0x39f2824c6631ba1 0x1f1c64c4e7d8e86) (w 0xc963a583249933 0x3c6a825c73917dd 0x1d2c0844f1b8e66 0x130e3a284c28213)) (q (w 0x1c224fac1ff13e9 0x1cd449647098f9e 0x3a463318e90925b 0x7ca786c7371e19) (w 0x192c67f504d8e66 0x39763278e5ca09f 0x239a555c7411555 0x259c08648e78e92))) (q (q (w 0x3e463a48f90821b 0x31a63ec73718f9 0xe1440d40c78a9e 0x14ce1ea85329037) (w 0x3ea2711c7371c45 0xdfc6934fa98e6e 0x1c6e7da871a9a4f 0x2e422c6c7450b19)) (q (w 0x1a0c6db4b9186f6 0x8d623382349b6f 0x4072233c7c71de9 0x1d247a04ef58e82) (w 0x1aee34286ba9e83 0x3d8a6f1c2311bc5 0x3ed47be4f638e82 0xaa60f182a89efb))))) (q (q (q (q (w 0x7ba80ec7452071 0x1cbc2b141ef8e96 0x40e61f580f3069e 0x378a6bcc1d71af1) (w 0x1f2c7634de38e92 0x5a62ec8168a0a3 0x1802829c8d51f21 0x1c7c61a50558b9a)) (q (w 0x1ae47208c77125e 0x31de29a88b4986b 0x1e243c6876d2049 0x258a82bc3d9204b) (w 0x2d5476650598706 0x19cc560505b92fa 0x417e2e09012a0bb 0x184c4f0879d1fad))) (q (q (w 0x21c482f461383b2 0x15bc8294b199632 0x3f5e1c08e2a8adf 0xdda58cc3ff1631) (w 0x17347f250538e52 0x191428686e29fcb 0x91403380a3097e 0x338c61740a38936)) (q (w 0x1934130450d9f76 0x2016402881c99c7 0x6a2363c8eb0d8d 0x81419f48eb82a2) (w 0x316e62d8440a0c3 0x418e0e681d312ad 0x3b72832c4872041 0x1ac46dd50678f92)))) (q (q (q (w 0x257c3278970a0d3 0x192c3278a16a0d7 0x41be2e68604a0db 0x3922746c52d1d19) (w 0x11ba724c6111dd6 0x1c045d84eeb8936 0x3492380c7b713ba 0x3372380c70103fe)) (q (w 0x1f3c37289f50d3a 0x255c7df8bac9a4b 0x41c600d89b0975b 0x5c00d801108e5) (w 0x41d63928788a0e7 0x3f3a7fbcff70981 0x223c247507785aa 0x2b8c6238752a0f3))) (q (q (w 0x2af48288aa4988f 0x41f61d78b76a0f7 0x41fe56d88f91559 0x420655e88f91549) (w 0x295a024c0490471 0x161484050838ed6 0x42064b78abd0cce 0x343c155803b0f45)) (q (w 0x343e23d88010c36 0x343a842c55513e1 0x3642687c6110cba 0x364632c869d1c92) (w 0x4202724c5350c05 0x3ac2ca50819a1e 0x421e1c087568b2b 0x2592598cbb71661)))))) (q (q (q (q (q (w 0x1b343834bb79346 0x12145ed8c68a113 0x42362c28978a117 0x409c66184532111) (w 0x1f4c2a28b810cc6 0x1e747f28604a113 0x2abc3e98b33137e 0x79c6de508f94ce)) (q (w 0x4fc03989512123 0x1f4c50c908f01fe 0x2af2849ca67155e 0x151c4a850959a1e) (w 0x1f4c847860b0372 0x425e0d88a67155e 0x28fe3b48a3f1635 0x42660fe81fb06e5))) (q (q (w 0x426e3e787b71565 0x3d6c22090470889 0x2240788186a08f 0x427e05081aca13b) (w 0x197440050a18bae 0x3dc2b150a38c22 0x15546398e79214b 0x161c84050a78ed6)) (q (w 0x42a6687896ea103 0x19a46af5081a102 0x195c15582229abf 0xa0c20a50ab84ea) (w 0x42b61648290882b 0x42042c2804b155d 0x42bc2c28a42a15f 0x42c63e58d5ea15f)))) (q (q (q (w 0x1c9c3b58b6713e1 0x2d9c28983eea167 0x1cb4397832d16b6 0x1e141578fbb06ee) (w 0x90c81790b30f12 0x2cea1f7d0b113f2 0x3fda289cb810336 0x42cc23e8e870102)) (q (w 0x42c41f7902f1fb2 0xebc0a08ae29fef 0x42d64fc90270e02 0x19ac1f785131fed) (w 0x2c747238c5a87df 0x2e7443f85a7080a 0x42d459d8c47075e 0x1ddc37290270e02))) (q (q (w 0x6ec33590b113f2 0x42cc2498b5a8a27 0x1c06335878920ea 0x10140a08f1918b5) (w 0x311e0dd85c1173b 0x31cc31b803301ed 0x4024788847514de 0x1b5c2e5901113e2)) (q (w 0x2ec478490190f5e 0x311c5718769147e 0x26fc2898701075e 0x299c51a89f907de) (w 0x39e477543efa162 0x1cb4397832f16b6 0x3a6414281128a27 0x13042aa8ffe8227))))) (q (q (q (q (w 0x18de23e80811cf2 0x18dc7ec90051579 0x42c44fc866b0a26 0x2ba2289c7cf0f72) (w 0x12fc3928df11bfe 0x3c045ad8645173e 0x18dc5448d2f0936 0x26742ca824304ae)) (q (w 0x311c33590b1077a 0x1f3c5718513137e 0x28d453383ef0f72 0x19a447c43efa162) (w 0x42bc1f78a4f0a27 0x1f346af43efa102 0x2ba62c28aae8e03 0x33c46594d5f8e02))) (q (q (w 0x41d4394864116b6 0x4002678c2430f12 0x2ebc1b7865700aa 0x330c224845314fa) (w 0xdfc8448cf107a6 0x1f4c6938b310486 0x357c335870113f2 0xe2c3e687548e03)) (q (w 0xfbc3808a4f14fb 0xba47ad43efa102 0x184410a8c688e03 0x11cc2378b5a99e3) (w 0x37fe83b804c9abf 0x1ee48088a3f2055 0x1cbc5de86c49c8f 0x1c0422346c58e52)))) (q (q (q (w 0xf1442b47018882 0x1c9c7184bbd876a 0x3ec274cc6a316ce 0x3bae3b487b90bb2) (w 0x411c380827f1f59 0xfba78cc7f304ff 0x155c6af43ef8b0e 0x126c3358cf11cca)) (q (w 0x258c4ae896f1e02 0x316a1f7d08107de 0xc7c19e4cf1880a 0x3c062c1896c9abf) (w 0x11ec7d8c5470981 0x155c75180f69fef 0x1f4c73285690e4e 0x3ac47e4fff88f6))) (q (q (w 0x53c15d86b0a003 0xc1417c82911b76 0x31be0758c6e8577 0x197c55e4dbb9512) (w 0x3ac54450058cd2 0x18447ed8c92a013 0x19a413b82f90576 0x23ec12282770626)) (q (w 0xebc100909d18de 0x19a44f1833d067e 0x26fc7758ae28577 0x111a17cc51313f2) (w 0xa561dd8339052a 0x180c26084751fc9 0x26fc4a890050a8e 0xe2c3aa4313a0a2)))))))) (q (q (q (q (q (q (q (w 0x1d5657e88b68a27 0x6c40e78d290625 0xc4e5578a6704ae 0x267449181d91b75) (w 0x11141d783bd05b6 0xe3c4df831317a2 0x2abc335863706ae 0x2bec43f83ff0b0a)) (q (w 0x40c2c38a670986 0x41e47d6431387de 0x362c02285030aea 0x4fc22287990e2a) (w 0x6ec62385c1032a 0x22b443f892f0626 0x2bec61988231062 0x189426183ff10ea))) (q (q (w 0x2b441f781030e96 0x2f42189c58714ce 0x41f4491c3fd0376 0x2abc1898ae305f2) (w 0x16142c383ef14ce 0x18447438fee85f3 0xaec2ca870d20f6 0x7144a389930106)) (q (w 0x2d1418e81b1039e 0x19a43a98b2f0f96 0x184483d43138eee 0xaec84e870d1fde) (w 0x264c4a3859503ae 0xebc1de806905e2 0xc4c5e8813f088a 0x419c83f831d0e96)))) (q (q (q (w 0x208c4378ba307fe 0x24bc57d887f10ea 0x1f2c55984c31866 0x19a43a98b2f168a) (w 0x26a15dc1030eee 0x11428180ad101e 0x111413f87991b16 0x6ec2e08195027e)) (q (w 0x21fc49782bb136a 0x2bec61988231062 0x2aa426183ff10ea 0x41fc3e58b2f1566) (w 0x19a48338b450ea6 0x40c3a5877705f2 0x1162c283ef0b0e 0x304c49783af1a81))) (q (q (w 0x3ffc55e409b9866 0x29f4557866b0c6e 0x1162c38585008a 0x23e4056c5851451) (w 0x11451a86690577 0x2d0484a40458b0e 0x161c1f78357071a 0x103c3aa42f9808a)) (q (w 0x2b8c84b908f2126 0x27e421e85f11662 0xfbc022858715d2 0x1f34763404585f2) (w 0x11617c80450627 0x11451a831305f1 0x36f449840458b0e 0x316c0d881c905f3))))) (q (q (q (q (w 0x15c43098957077a 0xc744fd84c312b2 0xffc2c1896d0e6a 0x39e467389b08a07) (w 0x1c9c3ae85950c26 0x8043c489571856 0x24b45c183af077a 0x21bc6198ba3125e)) (q (w 0x140e2c1896d0a06 0x25747758b6916ed 0xeec1748f2e8c27 0x1d566ce8f588c6f) (w 0x203e10090a312dd 0x24bc43588319706 0x4442b8875494fb 0x15c61ff84c31812))) (q (q (w 0x15c44378ba31061 0x1f3c4bb863714fa 0x25cc31282570a06 0x160c4b6861312fa) (w 0x25941c790a90e6a 0x25841f7897906ae 0x1e747834503808a 0x25647858e2720de)) (q (w 0x1f4c309c5f10ae3 0x1704207809a8eab 0x2cc44be875514ee 0xfbc4ae874b0fa6) (w 0x1144b089790e6a 0x1144bc8f010a06 0x1f2c770896e8137 0x20c6763809a8a07)))) (q (q (q (w 0x11bc53bc5570ac1 0x25bc743847b1926 0x38946044a7d92ba 0x126c3224afd8986) (w 0x165473c8473048a 0x2e8c19e83bd12ae 0x21043958afd10de 0x1b0431b8853072a)) (q (w 0x1e6438687670d6e 0xc744b9862516de 0x19a412b83ff0b5a 0x20c0518a7c8c6f) (w 0x24c44ac80f9044a 0x403c4fd84c31812 0x18dc49788891866 0x1e3c4b6831d0cd2))) (q (q (w 0x28e4bb896507fe 0xffc3cc903512dd 0x3e42f4896e8c6f 0x30cc22284c30362) (w 0x256431b892f1112 0x28c4af82ed1c32 0xffc41887c912ee 0x25841ab856b12ca)) (q (w 0x140c4b685ad0f1e 0xc4c02283ef0136 0x2d1c4be40a38136 0x116022809b0146) (w 0x90c11f90571311 0x161c557409b83f6 0xfbe06d8a6e8147 0xfba281c7271cc9)))))) (q (q (q (q (q (w 0xfbe02280db1dd2 0x17ba2f4c5871339 0x41242b181d90aaa 0x15ac3c78b3b1702) (w 0x36c1f7809b0bd2 0x26e051804501c2 0xfbe06d8d0f14dd 0x135c00b801b08d9)) (q (w 0x415a31bc4850902 0x27e4331872b1b5e 0x17a42c38563149e 0x11407080db07de) (w 0x4e40368f1887df 0xfba036c0dd01c6 0xbec855409b8136 0x26e2c2809a8273))) (q (q (w 0x158c24d872b16b5 0x24e217dc66b1272 0xbea1f7cee914e6 0x36c2c38a4f13f2) (w 0x322483442fb808a 0x27c41b7811d0db2 0x1cac2aa8bc90c8e 0x93424d84750e5e)) (q (w 0x343c49c85690ac6 0x161c52789f9133a 0x1e3c06d82fb0726 0x28a17dc04501c2) (w 0x161404d82fb0f9e 0x1e2428188468147 0x2c4c3c442fb83ca 0x20c62c3899d07ca)))) (q (q (q (w 0x26c3e9858715d1 0x3e467e409b8146 0x211e2c38a348147 0x15545ff409b8136) (w 0x161c4fc83ee94e7 0x97c115903087df 0x212c43f833700da 0xbb44398afb1956)) (q (w 0x299c56d8a190986 0x36c1f7858715a2 0x38c1ab80070206 0x8fc09c406d81ba) (w 0x1f3c692905719ba 0x364455e41398cca 0x26742c28aaf0272 0x384036858713f2))) (q (q (w 0xd5c022838f108e 0x80c0f7406d8136 0xf943e982fa8137 0x36c2c3899d15d2) (w 0x4e602280e100da 0x38409c87d11061 0x211c036804501b6 0x1f2c7708a6e80db)) (q (w 0x155426b846e8273 0x126c23e84750aae 0x12fc26085630926 0x7ec23841ef8cce) (w 0x1cac2ab864319ae 0x158c2b480370956 0x190a01bc66703de 0x1cac253847d1eee))))) (q (q (q (q (w 0x158c3a880370ad2 0x290c4c98ec70b2a 0x419c2c281391682 0x114070806d01b6) (w 0x190c12288fa83df 0x1cac1c6847d094e 0x158c3e68569006e 0x264c76387510b2a)) (q (w 0x419c2c281391682 0x36c07081ef06ae 0x4e20f7c06d008a 0x1b40f780ad20ce) (w 0x26a036c04501b6 0x26e1ab8007063a 0x1ee44888ee914dd 0x16144fc8ae3155e))) (q (q (w 0x11403680db0b0e 0x132426685ea83df 0x419c09c8b4884bf 0x1ddc0f7874d0b0a) (w 0x1b402280db0c4a 0x7be4b387e68273 0x11406d8ee912dd 0x89c60240458272)) (q (w 0xbc449d42fb881a 0x340450b433785da 0x27405b438f866e 0x139c285801687df) (w 0x1d460888d6e8bd7 0x237a3f3c46d0ac1 0x3f0c20d483190b2 0x37c07287f28837)))) (q (q (q (w 0x99c5fc8338908f 0x211e4238bbc84cf 0x3a7246fc5550ac5 0x1a7423d866f19f6) (w 0x29f62aa85609223 0xdba013c027040d 0xe1422d4afd8e5e 0x82c1a64b478622)) (q (w 0x40c4ac4b49870a 0x3dc2b34b5b821e 0x6c008801708e2 0x2da6354863709ae) (w 0x38cc083876b0c6d 0x295c2768568820f 0x257a58dc7691636 0x161c4b64bbd8b0e))) (q (q (w 0x304e661902497f3 0xa42615c52f097d 0x1db462a83e10da6 0xf86338869d0e4a) (w 0x24b2212c4251d2d 0xe141a6467181c2 0xd360fc81fd07be 0x41a1c2c58711e9)) (q (w 0x1554732410787c2 0x2cfc369cb6907c3 0x1092496cddd1cb2 0x161c7c144258db6) (w 0x191a623c777084a 0x128636c824b0942 0x38f407b82d3159d 0x2efc57a8557089e))))))) (q (q (q (q (q (q (w 0x5ac6618b7d1636 0xf4c72c8a3f12ba 0x1da459f903f16ee 0x396459f86d30b0e) (w 0x77c2f743d39bba 0x14b430046478c02 0x2b3e06480f68da7 0x2efe73286d32109)) (q (w 0xf7c5a486b10f19 0x1802358ca570e52 0x321445b4b498a72 0x2d461c58b50916f) (w 0x1e2481f844f0c15 0x1dac4458a7c98b7 0x1e2430a8dc09117 0x2da477d4c858f1a))) (q (q (w 0x135c2384cab8c6e 0x1c9c819801719bb 0x32ac2b085951ebe 0x321447c4cab8c6e) (w 0x295c2578dc0990b 0x3fe2257c79d0c16 0x3cc4ab4a578baa 0x198c21a4ce792c2)) (q (w 0x33ee23a8192886b 0x3b6a67ec58317f1 0x2e2439283e307be 0x25b2687c69d1c66) (w 0x3f2c1bb4d25838a 0x34a61f983ff1486 0x24c2024c04904c1 0x3fd20e5c9570396)))) (q (q (q (w 0xe6c2094d419df2 0x34c21cdce410d5e 0x37043c44d318eba 0x362e1168ef49adf) (w 0x21f26c8c6db1f6d 0x34944c942838506 0x1abc698904e90fb 0x242c4798903163a)) (q (w 0x11041748f989a4b 0x366c56b4d31888e 0x390415c839a9b3b 0x15821cdcb1d1dea) (w 0x1cac3104dbb9aba 0x386635c8e7c9b83 0x2d1a5b9c53116e5 0x351e1ef8d470fa2))) (q (q (w 0x3662712c6771001 0x1144b84e338426 0x13a4273861a9c7b 0x25c432589769df3) (w 0x3c6600884709df7 0x3d6685182130089 0x38c27bbc58712dd 0x3ddc34e8cfd0a06)) (q (w 0x1a768228f4a8a07 0xa0a496cc471259 0xe6c114876705ce 0x2c7477a86af1a4a) (w 0x3fec31542839206 0x1c3435c8bc5163a 0x40c261439b8e1e 0x3bd638f8f669c63))))) (q (q (q (q (w 0x2592624c5551891 0x35fc3784f4b8fa6 0x1ae448588f31a4a 0x130402c84b69a4b) (w 0x24b649689649aff 0xcf438f8f3b1a49 0x240c4358bc50672 0x1ae439a874f121e)) (q (w 0x1d3c1cd88ec9e77 0x349639e8d25209e 0xb7426f84d9005d 0x1d9c0638e171716) (w 0x96412d871d0e32 0x3d8c3578283045e 0x18042d38d9d1b16 0x23cc73e86ed0a3a))) (q (q (w 0x242c4268bc5163a 0x243c4828903121a 0xb9c35c89670e7a 0x3ffa017cd2505be) (w 0x121c45989651d2a 0x1abc49488d30c56 0x1bb428e86010b4e 0x1c34387839b11da)) (q (w 0x3cec6a0802f0e9e 0x1a4c496897d0d72 0x1cf46b78785075e 0x3994393847b20da) (w 0x3d2c4bb8ee901b6 0x1754369402f8b0e 0x11ec53e8f07018f 0x399439387850d52)))) (q (q (q (w 0x25dc1768d2512fa 0x140c5de802f20da 0x399439387850d26 0x8be2c38f7719fa) (w 0x18843c582a71e91 0x23cc4be904f0d26 0xcd439a874f1216 0x966176847b20da)) (q (w 0x23b4478839b1605 0x25841a58693209e 0x25dc176825912fa 0x11ec774906d0e7a) (w 0xbc732872b0e4e 0x96608e8376805f 0x8bc3dc8587005d 0x140c5de8cfd1eee))) (q (q (w 0xbc2c38970805f 0x330c2248e1a805f 0x39e46b7822f8e5e 0x35ba01ecd27007a) (w 0x1f4c35883df08ea 0xa0e07a88f484b7 0x3f9a153c9f31505 0x41e37289f5020e)) (q (w 0xf4a16ed09b12da 0x33f44be8965188e 0xe6e2c18f8905ba 0x1ee43548f790f5d) (w 0xfcc4be87691bba 0xbe21e9cf011eee 0x6c44bb843f05e2 0x22245bb83af0882)))))) (q (q (q (q (q (w 0x1cd439e874f121e 0x3c041e9897d0f72 0xbc7bb82dd0736 0x160c16e8efb0b06) (w 0x41a16ecf77005e 0x1d544b242f99f0e 0xe6e78082dd081e 0x1f4c7ff803d1dd1)) (q (w 0x2d644ae896512c6 0x3c0419a82570736 0x184a01ec02f1eee 0x1f4c58e8e410b82) (w 0xf44b289770b02 0x160c39e8f0105f2 0xb7439a8f77005e 0x41e3e78106807b))) (q (q (w 0x3dc78381d91d19 0x1cac2ab8c012116 0x19dc7328ee914fa 0x25dc82f895908f6) (w 0x240c58e8f01020e 0xbc39e803d0e9e 0xb7439a83351eee 0x3bec083896c807b)) (q (w 0x39943958e24820f 0xf44b0821305bb 0x3ddc0178583020e 0x9bc260402f8b0e) (w 0x161c0178970807b 0x41e1778f6e805f 0xba17cc555160d 0x19ac660439b808a)))) (q (q (q (w 0x34d41a943d38e56 0x93412c44d98f16 0x137e1a689d284b3 0x140e121837b1e55) (w 0x12da060c0c103dd 0x3b423883a50936 0x33f43d18e6514fa 0x3d64355839b0436)) (q (w 0x11ec32e81f90c36 0xbc7bb86112146 0xef40e68c1e805f 0x2b605689608737) (w 0xbd617a87f110b9 0x160650e83ff1409 0x1cbc3c584ed09b1 0xfac6b285690e4e))) (q (q (w 0x19ac32144d981e6 0xefc61344ed892e 0x2b546358acc8c27 0x1a2434187b50f7a) (w 0x1d9e07a8cec8eab 0x1e8e1be8cad0511 0x1d543a98673156d 0x28540e987a3145e)) (q (w 0x2b444f28d2314c2 0x2b5c52489730b12 0x2176483874e8eab 0x133c476ce791149) (w 0x1744478c6530aa6 0x292454c87551552 0x6c452475595ae 0x2982483c0170022))))) (q (q (q (q (w 0x2852486ca2f1c46 0x2b346a282ed0cfe 0x1b2c689492d8c92 0x27d61c08c6c93a7) (w 0x23c652488f11531 0x184a483ced9120d 0x241a309c1bb080a 0x2a6447885cf0b92)) (q (w 0x46c09188a491e3 0x2a0e2c48ad0920f 0x2a0c3d18d231429 0x25ca3d1caa912e6) (w 0x2a0e4788aa90b12 0x35ca581c3811aa1 0x15f44528d1d095a 0xcbc19688170eb2))) (q (q (w 0x107c58183750e5e 0x266453081210702 0x71c0e989bb129a 0x27bc0d881bd03a2) (w 0x26666568ab6895b 0x26ee176864d1709 0xbac4a6807f1e69 0x2b343e48ad51852)) (q (w 0x19cc23f89bb0ea6 0xe0450a8a61156e 0x1a2434189990706 0x121c25686870d0a) (w 0x11fe24b8ac30e82 0x2854530825d1b71 0xddc1c1838107e6 0x18cc315822506e6)))) (q (q (q (w 0x169c6cd892911a6 0x241c452832f0ca6 0x1264561874108fe 0x1a1c3428487092e) (w 0x36cc476425d895a 0x2b442a9825d1946 0x2aa43d18a2f1506 0x2a643aa897311e2)) (q (w 0x199c31f425d9492 0x12b62d985f688ff 0x388a2d9c47b1c99 0x16740f746338d26) (w 0x1a1e4b387ed112e 0x1d5655887d515b9 0x24843ca86e91c45 0x3cbc430886b163a))) (q (q (w 0x1d7c39b831d067a 0x173430147a38e8a 0x22963958560912f 0x2c42476c5d71c91) (w 0x183430e48f18d76 0x2354130862d0402 0x138c04349079096 0x18fc032824e810f)) (q (w 0x1d1476f44e38c82 0x1514732903e929b 0x18044ccc5550ed6 0x27be1de8a8c9377) (w 0x24d2530c02f14b1 0x24fa49ac1cf0376 0x6e649a89ad0372 0x26ea541c06506ed))))))))) (q (q (q (q (q (q (q (q (w 0x2c463e98b038b92 0x9ec13986170445 0x185c03e81268c2f 0x2ebc1b78c95065e) (w 0x11242298cc30476 0x2e4c3c4878507c6 0x4fc18d886288a7 0x106c12480f906de)) (q (w 0x399470890a68837 0x106c4dd85910c2f 0x2834070873500e6 0x26444a2896b153e) (w 0x79c0d88b93144e 0x2c440ef84531fae 0x330c22483e3075e 0x106e3b587d30f12))) (q (q (w 0x106c02285550c2d 0x106e3e9876b1726 0x277a229c5cb1f1d 0x3f5c20d89f9005e) (w 0x113c3c4441b9622 0x106e3e9876b0836 0x106c3e989990c15 0x106e3e9876b1d46)) (q (w 0xf7c3c686191add 0x22ca30bc7d31b32 0x3ffc29688638a1e 0x13243e98bbf1333) (w 0x106c3e986171956 0xbc55e802f1fae 0x2df422d46179fae 0xc643f7836e9623)))) (q (q (q (w 0x8647e1845b0f0e 0x366419383df0fa6 0x1ddc7e48379183a 0x42923f7c3791ee2) (w 0x135a5acc5531d6a 0xf940f28d7713c2 0x644ef8e6116b2 0x328c2364b7d8fa6)) (q (w 0x3ad476c8db31a76 0x2a5420d85531cc2 0x106c30b87ef16fa 0x11943298ef6970b) (w 0x154c75a8cab0b9e 0x1f4c4cc86d2977f 0x1c94393869c9333 0x364c35487850f1a))) (q (q (w 0x2e145df89990c6e 0x106c3e987ef16fa 0x8bc732469d8c2e 0x8be3e98d2706fe) (w 0x1aac3b68fc31621 0x2df4117878d0f12 0x185c20d87d31c66 0x2a54117c69d06fe)) (q (w 0x35dc358476d8c2e 0x1ddc7e483df1a8e 0x35dc00d46b18fa6 0x194c1b885cf0892) (w 0x349c5ac832f0236 0x39843588b7d08c6 0x106c3e9822f0eda 0x8be34e837f0c2e))))) (q (q (q (q (w 0xdfc2248baf1985 0x112631a8e108837 0x11c2231cf610f29 0x271426786531c26) (w 0x133e2e7852d0922 0x398230bc4111f99 0x5c00d84d708da 0x49231ac5411d1e)) (q (w 0x1c343c0469d8016 0x19dc31146b18efe 0x46c236476d88f6 0xf24338477f8246) (w 0x1e1634b81488ce3 0x2fdc2208b791e09 0x1ea437147ef87fe 0x26660f380bc8f53))) (q (q (w 0x2c46308865b0c7d 0x37125acc3c71a6d 0x11c42bc4b7d8e5e 0x238434d4b8588de) (w 0x370c43f469b90b2 0x2ebe1de804691c3 0x11a5dfc65b0c3d 0xcb41854c1d877e)) (q (w 0x31ae3b08db6988f 0x33062d083b90efa 0x3d0a635c76318d5 0x3240934cfd85da) (w 0x31fe0e78c7e9a27 0x80438e86330c45 0x18ce1df8339067a 0x283245bc31d116d)))) (q (q (q (w 0x7fc3214d258512 0x34d64ef849703f6 0x3b7269bc02f144d 0xefc21f4d418faa) (w 0x1ce421187949a8b 0x20326a8c7330ebe 0x2ce42e24d7389c2 0x2ce63ed8b808b8b)) (q (w 0x31726ccc6731001 0xd4262ec1ff03f2 0x7e400a81fd1bd2 0x36762048da883fb) (w 0x2f626d4c58912b9 0x380c3154dc38d72 0x7e46cc4e038c5a 0x1f645a841f983fe))) (q (q (w 0x3c00c88bc83ff 0x40720fcc1f9002a 0x5ec3054b51881e 0x173c2324d779aee) (w 0x385e33f87529b33 0x65c4f34e1b8f7e 0xe145444e3391ba 0x5400c800f03f2)) (q (w 0x6400a800f1c66 0x38ce0cb88bc83f3 0x3a3e17881cf088d 0x143276fc58713bd) (w 0x1ae46a84ef78242 0x2d1279ac64b1e57 0xefc4154f3b8cfe 0x11c43f34f43863a)))))) (q (q (q (q (q (w 0x19cc48047e783f2 0x18fc16986e29e93 0x19346c54f4b8c86 0x3d661c58b869b17) (w 0x30cc46a892f1ec5 0x323c22e4f6390e6 0x3832647c7b108c2 0xc9c3984f6f8cce)) (q (w 0x19d633a89009ee3 0x36c27bcc5cf1b61 0x6ec68c4f838b92 0xdec12082729f0f) (w 0x3e3e3dc89ba9f13 0x12ea0fbc1f71201 0xaac274821d006a 0x1dea25dc9010c36))) (q (q (w 0x3e6642c8db70796 0xde41d48061199d 0x443f34fad864e 0x14e41d2801b1f6f) (w 0x278430585cb1f93 0x3f6e3df8fd78c0a 0x38ba7f7c07b07dd 0x11e623c8dfd0cce)) (q (w 0x2cd63588b351a85 0x37f65d18b011f55 0x2b02537cb1514dd 0x41743ac83491dd2) (w 0x88258acae31472 0x3eae2b48ee9007e 0x19cc6ddc47b1b75 0x8867d5803b0442)))) (q (q (q (w 0x40c7d5c22d06c1 0x2f6e01f8bda9feb 0x3fe657183350441 0x338a7fdc2fd1881) (w 0x17746454ce385da 0x1cdc1df8c1e9fff 0x40461768d44a00b 0x294c5ca831d2009)) (q (w 0x40962c28aa2972b 0x2b8c7fc8f5914d5 0x2acc7fb8222a04f 0x40ac1078ac0a057) (w 0x2e8c4408e8f12aa 0xe0c1378a5317d6 0x25f419a820104e2 0xefc39b87d515be))) (q (q (w 0x385c55987cb15ca 0x27b64f68ac084e3 0x9c64f68bdb04e1 0xfc01d842b2049) (w 0x3fe4813827112fa 0x25f2812cae3162a 0x4647ff502b8b0a 0x2d9c6b588cb15b2)) (q (w 0x40ac5518553174e 0x3fe48138271204a 0x1592138cae3162a 0xee2a9803f0076) (w 0xfe3e5902b1565 0x2a8c465c1971581 0x3fe45718e17007e 0x2e541c189ec807f))))) (q (q (q (q (w 0x2b947ac8a6b0376 0x3fe45718201007e 0x2c5413889c312fa 0x18fc28a8578807f) (w 0x27b66a78e0c84e3 0xce256cc49d1939 0x387a58ac0e10792 0x161c5514b958aae)) (q (w 0xfe4be803f1196 0x32761e181c9088d 0x322a6a7c7d51c95 0x18445df4e1f8b92) (w 0x21ac5808632977f 0x1d62725c90f120a 0x177431b4ff986fa 0x409e4528800a04b))) (q (q (w 0x40c623d803f0cde 0x2b0237ec6fd0981 0x1cac30f5031a062 0x40d623d86731d3a) (w 0x30826dac5571b69 0x411618e81c501c2 0x1a1c76585010f29 0xa406f804f163a)) (q (w 0x308441585a310fe 0x2fcc6e78441200a 0x41143a2875f063a 0x1a1e1e1873707fe) (w 0x258259acbbb1669 0x19cc53f50478b0e 0x413e2c28a2694ff 0x415e24b8045144d)))) (q (q (q (w 0x34ee69d84910021 0x417e730847b1455 0x24a836c4810ad1 0x10145fb4093899a) (w 0x326e64d87aca0eb 0x10f41ab8e170719 0x28dc6d18a370f6a 0x28dc3da8ed2a0ef)) (q (w 0x1d5c79d838ca0f3 0x15f279dca370f6a 0xd941b587310892 0x3cec51f816a86cb) (w 0x1d4c3b489cb06ca 0x154c51b87b50eae 0x3b647c94365a0f2 0xd9476290190bb6))) (q (q (w 0x27621b2ca370f6a 0x2cb451f85610dea 0x2d143da878f0e9a 0x316c056436b946e) (w 0x28dc6d187690f6a 0xddc08e8576815b 0x3c450f84af11fa 0x288441b907702f6)) (q (w 0x199c37082d3015a 0x1e247628365144e 0xdac2ab872f0ed2 0x1d3459686f51636) (w 0x40645a28c610f1e 0x2582056ca370f6a 0x5ac79d43658b0a 0x272c0568a3f1762))))))) (q (q (q (q (q (q (w 0x1ed47698a370f6a 0xdb450f40ad946e 0x1adc43f86451b7e 0x10142da8bd9088a) (w 0x19cc515436b81f2 0x1f34257c7530893 0x2c1294577946e 0x66c07b883706ee)) (q (w 0x2d242ab8d6f033a 0x429c7c98b6708ea 0x29bc81786c503b2 0x384451b87cb2076) (w 0x1b16090904e833b 0x28a437ad04f12c1 0x177469d857c9637 0x2cb62a98ed917ce))) (q (q (w 0x1b1651486c51636 0xe344b089cb033a 0x19cc47c86c4833b 0x258451b89cb033a) (w 0x484596419d871a 0x6740368a270d8b 0x36ac4b08a391396 0x1b60568a37071a)) (q (w 0x289c514836b0b2d 0x114828866720ae 0x6ec0568a39146e 0x1f2c769419d92c2) (w 0x390c5148a2b06d7 0x21fc58e819d145a 0x26a40dd8405088a 0x36ac51982ed00da)))) (q (q (q (w 0x2b451c8a3712c2 0x38ca036ca211406 0x15dc036419d9cf2 0xffc1168c3480db) (w 0x1d6258dc64d0e82 0x1b603684498892 0x2e9c08c8e7911f9 0x2cb62a989cb165a)) (q (w 0x11ec53e8d3b0979 0x403c49e80831456 0x3f42da8dbf10fe 0x25841ff8b2d1352) (w 0x23e45198a211452 0x272c6d58ed90aee 0x19fc0568a39146e 0x2b60368d23143e))) (q (q (w 0x1b433f82bb12c1 0x1b60568a27146e 0x292c08f81191709 0xaee00580f6815b) (w 0x30f22bbc3ff143d 0x4fa4e5cc3311a6 0x1f642574a4b904a 0x2c747418a2a965b)) (q (w 0x128c73748bf917e 0x1b43af88be970b 0x24842928914917f 0x2f66623845a8a4b) (w 0x30f651a87c1095d 0xf32623c2ef1dfd 0x1d4a1e6c409081a 0x23f2336c7d70cda))))) (q (q (q (q (w 0x47c0d181190062 0x3e423ebc57d0af2 0x28ac4698a7f090e 0x2a443268f511252) (w 0x316e516806d1466 0x147462d89d51455 0x406c1c08c3d1472 0x289c234838b1406)) (q (w 0x3e4a62dca3506ca 0x11542ee87d70a7a 0x35ac7638dc7092e 0xf343be44558aa6) (w 0x3d0461a85250d2e 0x2a44116864d1cbe 0x26a449e8455145a 0x4d40de81c703a2))) (q (q (w 0x22fc62d85f70362 0x10f451784691466 0xe2c501806d0ebe 0x28e480d874512c2) (w 0x28d41b28a27187a 0x1fa45d389a8879b 0x28aa22ac553045a 0x115451684a31926)) (q (w 0x39e407588fd102e 0x16844c38553172e 0x3cfc1e6445580da 0x25841b28a2708aa) (w 0x28d480d838b1406 0x24a2292cc3d1472 0x1d143ca892f1396 0x3d0407c8be68faf)))) (q (q (q (w 0x23cc17386ee917f 0x1de4291891d1d3e 0x10346db88bf11de 0x2a4432687d70812) (w 0x8b4515866d1466 0x16a42d88525145a 0x289c22a83cd0b4e 0x406c501896106ca)) (q (w 0x1d7c5178a230716 0x28d40368c3d1472 0xb9c2248a3485cf 0x32a47fd8cca85cf) (w 0xf363ec8ec686cb 0x28d41738b2d1451 0x115629d8e3485cf 0x149617f8cc30f0d))) (q (q (w 0x15ec2c9c5930e61 0x158c2d4c0c9019a 0x50a336c6110aa6 0x12c42b441438d3e) (w 0x11ec30889008963 0x22fe7ef87b28f0f 0x142c2838b0515ed 0x24061ff8d7091df)) (q (w 0x3a7423d872b1e91 0x2f1458e8f5c923b 0x108c72049cb8d72 0x2a460288e0a8847) (w 0x149257bc6111459 0x121c31545258fa2 0x19741698642960b 0x1b7437184970c22)))))) (q (q (q (q (q (w 0x28d40cb8d368dbb 0x2402596c77700da 0x2cb45154b099612 0x4ae2a3812a965b) (w 0x3bda348c7b70d21 0x197c4434c3583ae 0x128c2be4c3d8c22 0xcbc08d837298b7)) (q (w 0x304e3e88c1298c3 0x40025d4c47b1751 0x3242374ca981e2 0x332e2328bf117ce) (w 0x166a15dc0130575 0x3cda69bc5611e46 0x1dbc6ea4d718e66 0x109c21081249c17))) (q (q (w 0x36b416a88e49c6b 0x2e5a472c7690f5e 0x36b62a98e791996 0x2392721c1e30c05) (w 0x1c6465b47b78f6e 0x1d241ff86b90fae 0x3a0e16a86e2996f 0x3a7e23e877f0b2d)) (q (w 0x3156308865f18a9 0x9bc32184ab177d 0x12ae308867304da 0x16f47ad84e110a1) (w 0x2fbc3ca877b0efa 0x21ac58e89211cfa 0x39f63af874310c2 0x1e0438c8a910f09)))) (q (q (q (w 0x21ac5808bc50efa 0x241448180df1866 0x192c3a78a7b121e 0xf2418e873f0e66) (w 0xe7415090ac8f03 0x3fba139c2730f0b 0x2ac0d24a918a7a 0x2ae196814f06ee)) (q (w 0x2642710ce2109e5 0x1fc2762c96b01c2 0x36f277bc40107ee 0xbc5454dbd83c6) (w 0x3bfe24d8f7a9517 0x1fe25f0c55d17c1 0x1fe6193834f06da 0x92465a82d506ed))) (q (q (w 0x32cc484801a996b 0x1dcc32186410a22 0xc9c2ab8731184a 0xa1c14580190c22) (w 0x242407687f89213 0x155c3988c7b0746 0xd4a3fcc3270c22 0x86430e82af01da)) (q (w 0xc9c30882490522 0x3a0a484c7f90032 0xd243d3861d0d42 0xddc1b987310522) (w 0xc9c06480cf196a 0x190c28887f90032 0x1a8630889090c82 0x86430e82af06a5))))) (q (q (q (q (w 0x32d4069884e98f7 0x190c3508c7b0522 0x4c00c87f91212 0x11b2350c3270c22) (w 0x86c3fcc61f18d2 0x190431f824d08de 0x24260fc86a10c22 0x1fe63fc821b0fcd)) (q (w 0x86463d855f0c3d 0x32cc3d38bb10e62 0x190c0318cb506ee 0xc9c30887f9049a) (w 0x157e48481f90d42 0x11bc30d86f9096d 0x157c77f8ee508f6 0x1a8430881f91212))) (q (q (w 0x1a862ac8c168abf 0x157a37cc5412081 0xfa41a9455f8cba 0x31fc4a747a78432) (w 0x1a32484ca1714ca 0x161452d468d8ee2 0x3dcc54e477192ca 0x8647874c17941a)) (q (w 0x2f7410c8d5698f7 0x17046dc4cb59f86 0x3a0e0dd897e9b73 0x3882787c6370c35) (w 0x13ae27884ef09d6 0x18dc78783ab177d 0x3c821d5c65b0c22 0x163c3ff44ef8f7e)))) (q (q (q (w 0x1e5415b86e90a02 0x222439c843f1a42 0x2c2c4818b1d121e 0x1d7c71184e10eee) (w 0x2c0439983bf1832 0x3a6c1ca458f920a 0x152437d80850066 0x1ffe33184b7097a)) (q (w 0x3272141c0ed0505 0x14ec2604b0b85d6 0x2bda74dc4751a43 0x11ec3b68b570426) (w 0xd3c19587e695ef 0x278a790c3550436 0x25742c48e3519f2 0x33e600a80190aa6))) (q (q (w 0x5467c838513bd 0x3e0b58019001e 0x5ae2a287c30c01 0xd7a1c2c1e31aa5) (w 0x1eca11bc35d046e 0x33e63ae87191d72 0x10920a7c14f0355 0xa7404344258f8e)) (q (w 0xa7616a87a8810f 0x32a23d4c5cb1f1d 0x7748504ca981e6 0x32163e58c849aa7) (w 0x114a1a6c34d1a8d 0x1cdc56944538ede 0x274e32c89d295a7 0x11522acc5591f05)))))))) (q (q (q (q (q (q (q (w 0x1f2c53744558cde 0x36763a28d9c9a8f 0x32d2477c5e111dd 0x2c3479c4cb5883a) (w 0x10ee3e8843a961b 0x18d23a8c74b0ea1 0x1a0c34d46358a6a 0x2d6639b8b588d37)) (q (w 0x9c2049c00d0125 0x1c943464271893a 0x20c634288308d1b 0x1432674cfb519d1) (w 0xa147ea450d83ae 0x343e3e88d0e9c6b 0x272a6fec7371bf9 0x416c4bc49cb8e82))) (q (q (w 0x184e39b86129d73 0x50a486c6831219 0x7e45d8414388ee 0x35c414d8bea9e47) (w 0x243c4358733078e 0x3c6a79bc9051602 0x1ccc6db8f990b4a 0x204445c84c70ebe)) (q (w 0x20461428cea8b4b 0x22e631d8b750281 0xdba675c3eb030d 0x2ca278dc3791f86) (w 0x2d72594c7370792 0x2a425aec6110cba 0x30c4804a91811e 0x3a92061c1c507fe)))) (q (q (q (w 0x152c6f741c98392 0x182c58786349bdf 0x11d4474463583c6 0x3a960178a971cc2) (w 0x2a5c75285c91d11 0x180a752c1e3005e 0x2b1c75285350b9e 0x18d60f186350f96)) (q (w 0xbc56387cb1b79 0x2e7231ac635152e 0xebc0df897101b6 0x2b2c4dc856314be) (w 0x17342c88ea30f12 0x23a42d3876b0f52 0x18d44a589e10c0a 0x2b1c3e58b9b145a))) (q (q (w 0x23a22c8ca97005e 0x17ec4dd8b9d8a5a 0x2b1c3e58efd0b22 0x2ad22c8ca97005e) (w 0x1644305817b190a 0x2a5c0178ac70f96 0x16446d58d468b23 0x164654b802f158e)) (q (w 0x173c4748efd1aed 0x27ac7308dad172e 0x16443e589eb9606 0x27ae4f585909607) (w 0x164439a8d811459 0x408a6bbcb03158e 0x3a964b88913032e 0x35dc5818ac70b22))))) (q (q (q (q (w 0x2b1417887b91596 0x27ac3e98a5f0f9e 0x180a79cc6351296 0x26e40ec8d49173a) (w 0x23a25cec5911e72 0x16445ce85cf0b92 0x174c75289b891d3 0x35dc5818ac70b22)) (q (w 0x2b1417887b91596 0x27ac3e98a5f0f9e 0x398231ac6351296 0x3ce44dc84c509ce) (w 0x139e2c888e90c6a 0x164627e84ff2095 0x36e21ecc3d90f15 0xb043184635880a))) (q (q (w 0x2c6c56e42b98572 0xb066338d4f1592 0x253455085d31381 0x282c03648e99c62) (w 0x39044978c3311d2 0x2b741ff8a551592 0x12fa4f5c5a71fd6 0x385c32285f904da)) (q (w 0x1adc2ba8669090e 0x39043cc87151592 0x22b42d38c33125e 0x1d54454471590ea) (w 0xffc4f5871515ba 0x1c563a281030be2 0x286c1c682c1157d 0x10f42c38ae10e2a)))) (q (q (q (w 0x28dc47485a706ae 0x3b6446442c192f6 0x3b9a38ac5c90b9e 0x378443448758cf2) (w 0x22b64fe8dac9153 0x2c22464cb651381 0x235c46a8c331256 0x2e1c50d48d787fe)) (q (w 0x27ae18e8c2091d3 0x300a38ac7151159 0x250a456c1cf05e2 0xe2c534882b1d16) (w 0x40c1c48a37063a 0x1c54550874b12f6 0x286c474838314a2 0x2c0c0d88e889607))) (q (q (w 0x2bec43f88ad12a6 0xe241608a371c62 0x29441ff87151542 0xe2c534897b0706) (w 0x2b92160ca1b11d2 0xb0650d82c11c36 0x19ec2f887550ea5 0xb0650d82c115ba)) (q (w 0x196c308908b0755 0x32dc34989068e2b 0x1ae4116874505da 0x15547cd48e98c9a) (w 0x2afa483c0370ac6 0xe3448383492146 0xb0412b8357087a 0x21cc33988e8920f)))))) (q (q (q (q (q (w 0x2b241168359157e 0x25ec1608103120e 0x3f4464490787fe 0x36b2464c97b01f2) (w 0x21fc4648dbf0b4e 0x36044cf81c5088a 0xbb44838aa10aa6 0x10f41c6897b13fa)) (q (w 0xffc160825706ae 0x241e6568abe9193 0x1efc4feced3157d 0x232648388c915ca) (w 0x1d5656e87551281 0x1b2464c5f11192 0x2cbc4fe4b039d6e 0x421a464c5f11192))) (q (q (w 0x1d524feca69165e 0x1efc09547558be2 0x2c263268cfe8257 0x428c3118ac90d26) (w 0x2e8c47983390402 0x7146a18881110a 0x11ec176899f1286 0x15847428d5c96cb)) (q (w 0xb0412b847b16ca 0x27f419a875512f6 0x2b944648a510be2 0xb0655f86731d9a) (w 0xb04036837d120d 0x2afa160c8c914a2 0xb0616080db1dd2 0x10aa3aac37d1681)))) (q (q (q (w 0x2f1457c442b890a 0x232648789031866 0x22fe3b78151117d 0xa8464d8c810631) (w 0xc66210846108ba 0x11763b785df0f5d 0x428a483c58512f5 0xf8c15249fd8402)) (q (w 0xf8e82f8a26854b 0xac615884f10d69 0x3272278d047144d 0x36dc6134af985e2) (w 0x1afc2ce87110646 0x30c3f7882b0d82 0x1d0c3af83ff0206 0x3f323f7c1c50786))) (q (q (w 0x2c042c58f991eb6 0x1c0443f8881163a 0xf0c3af8851098e 0x3992263c59d0b46) (w 0x28ac380c6731e8e 0x1fbc50f8d230442 0x2cb451b89611446 0x28ac7428dba90a3)) (q (w 0x214451a8d23130e 0x28e4519905f144e 0x28843a98ecd0faa 0xe34428ca3505ce) (w 0x289e51a8b410cce 0x381237ad05f0de9 0x8a43164a378936 0x1bd451446bd8d7a))))) (q (q (q (q (w 0x95c1c684488deb 0x20aa224c74d05ce 0x28aa191c3b30646 0x2c743498aab15ee) (w 0x1104388887f184e 0x1d341738a211056 0x20fa388c06d0ebe 0x2c741ac8fcd1556)) (q (w 0xaa257bc75f15f6 0x151c7fb84bf00ca 0x111445682db127a 0x1c441e08af710fe) (w 0x3a143f3804300fa 0x28e43f789870b2a 0x28bc191867f1d9a 0x1d341738a211446))) (q (q (w 0x280c50f874b0206 0x1614514806d0892 0x2a4451886028553 0x23f2191c9a90a8e) (w 0x3a24518832308f2 0x71449e89870b2a 0xaa40d881cf0376 0xb9c51085851452)) (q (w 0x15a2154c56b0e9a 0x32a447e84498906 0x16540c48fd10646 0x17bc3df860a8647) (w 0x11e626484cd0a82 0x1ec05e82db1f0d 0x1d341738a2100da 0x20cc0ca80970a8e)))) (q (q (q (w 0x289451c8e51125e 0x6ec07f85a700da 0x1d341738a211352 0x25e2b5832308f2) (w 0x23f42b1808905f1 0x165419180971952 0x2ac1238290812f 0x17bc08e8fbb06ee)) (q (w 0x3f6c7998a388157 0x25c49e82f1039e 0x1b43a682e71442 0x289c51640978b4e) (w 0x348c50182ed179e 0x1b43a682e71442 0x3f6c51c406d8552 0x28844c381c500da))) (q (q (w 0x24f20cac74d05ce 0x28e403681cf1d12 0x65404b86050f7e 0x25e3a682e71442) (w 0x1b451c87bf095d 0x1b64b080970362 0x214476685771471 0x19cc3a682e71442)) (q (w 0x28ca036ca2b00da 0x1b61f1806d10ea 0x188a04bc0810981 0x2e7c25b826f09d2) (w 0x1f843a9419588ee 0x1b603686f48553 0x8862b082211e8d 0xb9e3958e371ab9))))))) (q (q (q (q (q (q (w 0x1eca17cc3ff1795 0x2e02191c6e1184a 0x245a1f1c7db03be 0x30946074479811a) (w 0x417c27844838522 0x117a036c06d146a 0x23c05d445f8fa2 0xf441b28318895f)) (q (w 0xfec3f843198f8e 0x1dcc7d0868a86cb 0x176426243d18c22 0x13c62688e0a898b) (w 0x34e22bbc4d71a75 0x141c6c946f59712 0x149438444e989d2 0x1c263b48fe68a4b))) (q (q (w 0x1b24308865909c5 0xc5462b8e5c8cb3 0x13f4315431585b6 0x1c462a28fc689fb) (w 0x364a3b9c3df00d9 0x5a3f7c5cb0baa 0x2ac2428c5591ef2 0x2a8247ec97b0b12)) (q (w 0x16244bd49178b0e 0x1ebe3b787ae927b 0x75c0d58177195d 0x42c0f74961813e) (w 0x30844158029020a 0x4161fe831d200a 0x39c08483fb1ec9 0x81c41d8839102a)))) (q (q (q (w 0xe7c06c41098052 0x369414888bd0aaa 0x694050809f013a 0xe8c14840d993ce) (w 0x68c04f8da514e6 0x23c04689e70142 0x68e2c2896e8217 0x7be2e685d71b49)) (q (w 0xe7e54a811f1c01 0x6ac0f78aa50346 0x2340eb80d90216 0x5dc0be8089011e) (w 0x178c2ee8da481b3 0x42c0d18a948217 0x2a920bec1ef154a 0x25bc1cf85851d12))) (q (q (w 0x10e404f817d034e 0x10647dd842d073a 0x75c4f3817701b2 0x366044808f011a) (w 0x19c058c0b10a35 0x6b424f82cf05aa 0x22f40a8811f002e 0x2240eb8c6f0306)) (q (w 0x23c085809f01b2 0x5f60d18aa482ef 0x68e29a82cb0179 0x68c0d5c5851549) (w 0x22f400b805512de 0x3640eb809f18de 0x68e0a8808f0112 0x2f2058c0590161))))) (q (q (q (q (w 0xb2405880670a0e 0x68c0d682cf05aa 0x60c45e8151002e 0x22404781d718de) (w 0x5dc54a809f01b2 0x2c40f7817c8163 0x334c0478177152a 0x75c06c808d13ce)) (q (w 0x2a540f781aa8163 0x161454a40d98216 0x16147458aa482ef 0x75c0d3811f152a) (w 0x22f404e896f02ea 0x36404480b101d6 0x1a62058c08f12de 0x1e542808b8b1f9a))) (q (q (w 0x10640a740d995e2 0x35620a7cd1d0612 0x3a7c25e41758bc2 0x68e66286ae82fb) (w 0x23120f7c3f100d9 0xb2e5bf85630aaa 0x161454e439d81e6 0x32b41448a16873f)) (q (w 0xe1c1cf856b1416 0xe7c6368aac873f 0x1b41c3826b12ee 0xe7e7698aba84d7) (w 0x176c27843f18fb2 0x39e463787e68833 0x2aea216c553174e 0x29341168ac513aa)))) (q (q (q (w 0x10b44de4439942e 0x2f4c4cd84390fd2 0x161454e875f063a 0x2b7c2288381149a) (w 0x10b63e68add0f82 0x10e607880eb0fcd 0xe7c2168cad1575 0x9ac4bb83f1155a)) (q (w 0xfc60788b2284d7 0x9ae2348f5904d5 0x10b65ac8b4b1e19 0x2ab2228caff1299) (w 0x115c769449f8b0a 0x9ac2348abb195a 0x141e2e68bfe84d7 0x1f9a34cc11917cd))) (q (q (w 0x154c5b5869907e2 0x8c46f182c48fd3 0x8c620682bf0d86 0x1dbc2ed8155171d) (w 0xafe0f2860482ab 0xb164a6887115e5 0x12da40ac5db1915 0x36d43f3483b892a)) (q (w 0x26a62c48976930f 0x2b6a4f3c0db1dad 0x26a6556826b1352 0x1f9a108c21100d9) (w 0xde40364a03865e 0x28861908f1c943f 0x19603280570971 0x2b6a511c0630971)))))) (q (q (q (q (w 0x65c55d4a278b0e 0xf845b388cc9453 0x28ae2a989c51576 0x28b6091811b0fcd) (w 0x289c515ca2b1539 0x26a613589a912ee 0x35c2513cbd91b91 0xf244ab485d90ba)) (q (w 0x1cd41e4885c945f 0x172476c80109463 0x3662519c7db1676 0x2a5a519ca330922) (w 0x358251ac73d0e76 0x15a425280330cc6 0x11f400585451166 0x29ce2498f749473))) (q (q (w 0x2c3ed8e2f1675 0x22cc23e8a3914e6 0x28ce4d48a330a8a 0x108422986cf1b09) (w 0x1541ba44538fb6 0x19bc4b74a3980ae 0x2c7482586b70dfe 0x21743a786931206)) (q (w 0x124c4e946ff8e66 0x289a4e9d06b12de 0x412c1bc88310c4a 0xf2c1e48b1d00da) (w 0x10441cb8903075e 0x3d4c3a786ff07e6 0x255c2e0873313a6 0x17c4785895d12f6)))) (q (q (q (w 0x39542a287db045e 0x25f45c084f50e7a 0x11ec4b743cb8fb6 0x3f0421a8ec909eb) (w 0x161c1e583110cfa 0x114c2a287db1b0a 0xf2c1f08f768797 0x114e1f08a948797)) (q (w 0x144404289d71845 0x12da37fc545092a 0x1f6c11786ff1e4e 0x145459d46ff8a8a) (w 0x1f6c37f83111f82 0x2a5237fcb3903ce 0x114c6c986ff0cde 0xf2e51989a90796))) (q (q (w 0x46c3bf846f096d 0x11b425b44538246 0x387c69d80170036 0x34ea229c4cf08a6) (w 0x133e08d8ca31c3e 0x48c2ac8b21002d 0x21b484880848ab3 0x19f4337866308de)) (q (w 0x1f6c22984cf08da 0x2cea042c5590a8a 0x154c4e284d70b92 0x1f6c13583cb010a) (w 0x42ca331352 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1491011),(4,3456776133339973017135667135255494038388785156),(7,1148524020670759033),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(17,10920940892388331790341),(19,1315075283132653581),(23,16979533911),(24,7674638256168252850309),(27,136904701509780),(29,14429757573),(30,8560226106688281059493),(31,17047003262),(34,139103724535895),(35,4685909879624235917343),(36,49187399129987718660769329979488239625),(37,136904701305001),(38,1071983720276615337),(40,108203214755541699262603271),(50,114362363994247),(54,1474612),(66,8301953673608435802224),(67,1207024624592855044),(73,7563885733033251340421),(75,1044949475913965701),(76,1052282282320960853229552525329),(77,421967749017621098016838501415330152333316),(81,828762940978290711),(83,68009715161149554038136982),(85,23203825322479504973538882801789166745922531623047),(86,8523395679379462021252),(88,1026908136752160909),(96,1033125767164584837124),(97,314473646274561299195126587417),(99,140754602959055),(106,100067639189659),(107,1026920227352682521),(108,34894767858756870447681650797276955995298635137068),(130,170160791926327523605430178259561464692760),(131,89464680084040120937947153),(132,421967749017638429177056428322054576734229),(133,1026943325017047199),(134,885524789128048197636),(137,2832521351001025697565294186248716243516326020),(148,117659959279767),(149,1148554809277931665),(150,2576175538829575279709225532833823),(156,1139537711398051865),(160,11806488200064943775769),(161,132506655170765),(162,2150128559605231334346751075393563),(163,314470926191642825358326612016),(164,51177630760659505729110241412768743430),(167,4503172830366779974592985813885070),(170,77077101642720226835669124),(173,11806208974138932191257),(174,981889732597473426),(175,945899833727092297571810943031),(177,262460819745340580137078677510),(178,708130115659372115451963482134),(179,11806335077677747380245),(180,633902378470199082677146239135),(181,140203907621086),(184,703187724824897537175839735820),(186,9408956492909435781240),(187,125358687658009),(190,70126220901793329763860616),(191,56826191963905616159858828),(200,14093884489946423287870),(201,1008926177124515936),(202,8560320687229130711209),(203,1876183),(206,118211594043526),(207,111225344864159681416273961),(209,7748766872050815147554488925798470),(213,125359358664729),(220,864777999537676313),(228,11806208975237504278545),(229,702640713216827416),(247,77078282130749906077515828),(248,140204444623079),(249,13872496543863466237993),(250,1067480668794552456),(251,76171182117838041390915780),(252,163),(254,101167217795100),(255,136904298733737),(259,1315075283132653572),(260,1315079681447600132),(264,100616656429108),(270,810742502202318980),(271,68915560935102388437680260),(272,9187523509728142852264),(273,1026919682631049348),(279,139103321989303),(280,70622499146272975151635090492348579887),(282,262474421489161483201370275844),(283,6288274921542192697173355966676998),(284,10847144912193109417990),(286,981897982155915292),(295,819750800968704134),(296,1035927981531660455),(297,1035923583082487942),(298,1035927981128999046),(300,8523251546600273862791),(301,76473413554725098937032873),(302,7181353014),(303,1008928926440464542),(307,257509664014224383754369138696),(309,16711688304),(312,8560329705974398599375),(313,472950223541155074972583215240),(319,1000352270494138392211066626080),(321,99515802632216),(324,8412530502476195242009),(326,1157563659545469103),(327,77078319244940828349309135),(328,102266259734690),(330,96725429056282854917668884),(331,2150158270771006118243477641109550),(332,14020088509750529368109),(334,1080995317175402687),(338,77380661434330680401526957),(339,13208949690512576405571),(340,76776087826070366389534912),(344,138554371768461),(348,108203214755541697383882799),(349,98966516703367),(350,115457101795695838296924199),(351,1153045214564720797),(352,138555177050236),(353,108203214782563847118413862),(354,38388006882151508784439321),(357,113262583775296),(366,15369314468),(368,314470018906806646047871598609),(370,14610298723676822274079),(371,70126147096801536703266953),(378,277330607474187983474303238160),(380,96718751479049958212427805),(381,93696437024583479422476329),(389,1085473625552068770),(393,139104932913345),(394,402934369768677714867360483828950347620377),(396,5172608728159231565936791244767389),(401,5172608729671458850694393765396642),(402,1396163716931960851),(409,837769598330101906),(411,756683909819277361),(412,1387141674136010772),(416,19275672069133640936976286897315938316),(417,3137905),(418,837771247731761301),(421,76473265985268412507922581),(422,9335137974922383892649),(428,1396149973036613654),(429,122060220211335),(432,11437512780696078565398),(433,1121500773102297223),(434,117571946960034927953240108),(435,9408961004756541432034),(436,9187523489386238214312),(437,139104932896993),(450,9408924968812025192593),(455,1080956279209861169),(458,9187550532977523703905),(461,287231407963689860433635999773),(462,927847088502579264),(463,140754200428656),(464,11806208975238779346969),(466,123709689569415),(467,1157563659545428159),(468,1148524020133961878),(469,5050891988826462662457761843183748),(476,14020088509750529450013),(486,136904701649089),(488,621518746062222387031070548130),(489,127007754363015),(490,851279847053607069),(491,1139514621721690274),(492,9335178530957926088861),(496,1876187),(497,132506252222623),(503,62870046294216368882516103),(504,14094147717),(515,144295676237479092629783422816950273032236),(522,311992928758686608703401328670),(524,9445881515601102069975),(525,626455997522892336470261244054),(529,2576165636820861038088427181686846),(530,1148541613930717359),(533,125908510998661),(534,37783433282871452972195881),(538,1153054011261837488),(539,115457101809195093984813111),(540,10537312390),(541,9335137994714264338594),(545,2576145825245948775514051426254880),(548,13758529669),(552,38388006895662307666550809),(554,1153054011127603376),(556,41875712499085481434906002851697655968),(558,1153061707037786271),(559,626470504780333200254396809376),(561,7748766872050815134043690043424806),(562,14899929286),(563,140202833617055),(564,16712081601),(565,26374619235),(566,887298196832829572),(567,896305396087570564),(568,950348591616016516),(569,124804368744580),(572,72845455256526777952116878),(575,1121527164602958022),(577,77077359874610465344946338),(582,1468220762757849094),(583,1468229558850871302),(591,1080987063388135449),(592,1040455772629491847),(594,1035945575865442438),(597,9187519006127777194121),(598,106389051208812818512216095),(599,62871706577752443885592718),(600,14026965129),(605,41875550220003123967781196619742249125),(609,11437553318590417379350),(610,1148541613997547677),(611,11602063203521503361984686988318010814540187697181),(613,923326993851793540),(615,8302003219251651166355),(617,14020097521897922011165),(618,7564011834922329342097),(620,1139542662422372509),(621,933444573054567718107344601165),(623,1139510222869782592),(625,71939646596776408078729384),(626,126034501605920164077404172),(627,1139537164662710374),(628,8744738593318865789014),(629,8449626711986783191181),(630,1040455773166313638),(631,1148554809278128309),(632,9445881515601102094555),(634,1613848),(635,1468229559052197894),(636,13577312602189103489072),(637,13577312604388730724400),(638,886400735498763035597200941135),(641,1040435979809628329),(642,2150098845719558045365482201071620),(643,9224385467181551575197),(646,549700692145365843257385468049),(649,1153058409308233897),(658,9335137994716411863202),(665,77075699505508196780597405),(667,72845418376549429549342860),(680,1801489334743490578),(687,127008962437301),(694,136904768413865),(695,1052282282689999326292407148585),(696,9445746381764763566104),(699,981902930092851399),(704,9371765736939972976680),(709,114852565098911132782436397),(710,4686022490505305563183),(711,7646782895130054670844387771531317),(712,14093884498194371043399),(713,1017936126030790834),(714,1286291),(715,15503909014),(722,34712080154090341327987238397894703216697601900590),(724,8338914727846705537171),(727,1144031963700273247),(729,136905037242597),(731,119688342092276803664707650),(732,122407650373614628820762655),(738,2150173131189928875084353894891550),(739,981897982156128310),(756,1116978475333550105),(757,1076480171736342663),(758,129757943210210),(771,9445818456959444689056),(775,138554573168781),(777,314474553411841525468658655257),(779,115457101795695841719476255),(793,63144577356414825140697486813760495636),(794,38387453448309597328900127),(795,125908712800453),(796,11806479192864883712025),(797,14093884498192089227295),(798,1044949475913932933),(803,5192925800084905699333856818634913),(809,122060220588179),(811,8560118009301034123397),(812,77077913371533558110601384),(822,1040457422702567571),(824,93091900341310668878880793),(826,623997044287571273169042440361),(835,314474552821352054828417941533),(837,596757225156504618829234905250),(838,77078282306397989200248994),(839,140754200338616),(840,140204713058509),(844,122060220391571),(845,4575283464424686731308),(846,819742003734659205),(848,1139534965237276850),(855,14093884496544566927454),(856,1711436585126035516),(857,1135039063399170220),(858,1135037413527748780),(861,279808000370424893023302664236),(862,886400735609443500039457857577),(866,118209782235295),(867,311994441502579288907440308268),(871,9445881516150522241214),(872,77077913330981370322133154),(873,140752589668559),(878,9372026984762030350542),(879,1144046262788341934),(880,1080995317645164718),(881,1144046262788145326),(890,77380587593308440853127336),(892,68009641311112967805321352),(894,9482711951704604573832),(896,16711983268),(897,86867928686625),(900,1148557009375502561),(904,633898146381262183639578845353),(906,616563963479792805475801006248),(909,6789226077373397647508),(913,1143976435209003075),(936,11437373169107428777991),(938,136904701305013),(947,1031425481885761669),(950,129757741392036),(952,123158187925568),(953,139101174472756),(954,1144052860663316666),(959,7932987261437885997188),(960,20771641885506934479092479140827562013),(962,105016045478050),(963,9298240004619035779276),(972,1720444884026638398),(973,1445725306757038142),(974,140752589529248),(976,255035295425001063863829135382),(977,2576175538828136249009048058765332),(979,9335083925129450070164),(980,140204712927451),(983,1153061707239350462),(987,1148557009375445154),(1003,314473646274736963220564008998),(1011,9798992004),(1012,122060220391581),(1013,212945635140021792123253735428),(1014,1787965337157812228),(1015,9408852910117939150934),(1016,1751958533056086060),(1017,1823994134176776196),(1018,3318039),(1019,869296445055221784),(1020,70126147164347283568476294),(1021,1769972931565568044),(1022,126035128903311657187844116),(1023,5213195835124347337695294567530593),(1024,127558718603428),(1025,11843318661460032880688),(1026,10367601624420723245078),(1028,3318025),(1030,262472305979671133941301526556),(1031,15502450712),(1032,1135012671898640540),(1034,140202431144086),(1035,118211594215559),(1036,569519520464782982939780833430),(1037,8449478080004202184840),(1039,3449113),(1040,10367538570177045381128),(1041,3514649),(1042,3547417),(1043,7708078297225265491758512651862036),(1044,3318043),(1045,292173496603584993957834391574),(1046,3514653),(1047,933445177517486532621052477519),(1049,3547423),(1051,864795044384989340),(1052,3252517),(1053,1044949476652384391),(1054,3186983),(1055,262474118076930293647676858374),(1056,3252519),(1057,846777347407683748),(1059,262463237855265752723526688774),(1060,3449129),(1061,3481897),(1062,3547433),(1063,945865335302799494),(1064,1013428127752880263),(1065,1783483730447679532),(1066,1787978535861379090),(1067,1819512527466643500),(1068,1842030525603495980),(1069,26643054691),(1070,314474553374993101358751350844),(1073,122609506836613),(1074,15532901661179784798246),(1075,14429511775),(1077,3547445),(1080,3137847),(1082,16712081633),(1083,3137895),(1084,1711436585663029340),(1086,1008892084880941089),(1091,8560329705974398263431),(1092,3547457),(1093,1153060608466002139),(1095,3318087),(1097,27381252195),(1098,126035018231867610875183154),(1099,1013430326641557663),(1100,130568490055422470280331314),(1101,77078245444448234050519202),(1102,1067476821644779680),(1103,3285353),(1104,3318097),(1105,77077913200372033191690400),(1106,1859780),(1107,3383639),(1108,11400231966485950660616),(1110,96718751551107551914565649),(1112,292173496529775496914805170198),(1113,13960265861),(1114,981897982156013608),(1115,287228385538451353318900047892),(1116,38388006850631809420746777),(1117,9482775003198496850098),(1118,125354124558468),(1119,5172608729671458909241187981582493),(1121,1071984270166999175),(1122,981897982156210240),(1123,13023973324872827199510),(1124,933442456770242035414397665302),(1125,17047412862),(1126,1080983771162443888),(1127,89767096033440752204529702),(1129,3449191),(1130,3481959),(1131,108505778314892924187762710),(1134,963850593599782998),(1135,1794196),(1136,11843381719552337100862),(1137,819735405523927094),(1138,1153061709319749794),(1139,11437445230550093045801),(1140,8620598554945877501520764572459049),(1141,67103463518288104782012566),(1142,1013423726350557329),(1143,1153061706769506511),(1144,2194621922925911223719463556997246591612496477750804234244),(1145,3481969),(1146,80273342496792),(1148,139104932921569),(1149,1008886589873487968),(1150,138553498501241),(1151,657604719426961424),(1152,14093884496544365289527),(1155,138546787393623),(1156,792354167776126661900141821977),(1158,14020390286112150470763),(1160,139104396026004),(1161,314473344264642967556124303385),(1163,1135024762164027417),(1164,1031448572636463213),(1165,11474446838078146199614),(1166,9298280541413594202260),(1167,15790975927630359339028),(1169,26296534923593984560586777),(1170,299617157098853693286259228704),(1174,13577925166514477817921),(1178,711647910324084761),(1179,16845930644),(1180,10872848518),(1182,138546787590241),(1184,17181909233),(1185,1134992872366907445),(1190,11437553313092724842521),(1197,1153061707440644304),(1200,4888610422728648514998616997470353),(1204,419247152002633912475140212974033521770502),(1210,89464347858003058472853512),(1216,107764556144805),(1219,12147802244),(1222,9187519004480523124904),(1223,127558718455944),(1228,68009752068149049088393352),(1233,139104932602039),(1236,16107708528),(1239,136905372737705),(1240,711649014467035166),(1245,1153060607929073883),(1250,123709488251087),(1252,13872496543863466238055),(1253,124826276857169123924820030),(1254,13245334269153927553118),(1256,11400619292548458135574),(1258,9187519006129790566568),(1260,1080994217999245484),(1261,68915560935102388437680265),(1262,1148557009375518910),(1264,140752589545632),(1266,140204444229815),(1267,15369691157),(1268,8301958157414907936913),(1269,287221736446443472858439221268),(1270,70126220951332925597876375),(1271,2576165636215955190222519139557405),(1272,1117012568181407864),(1273,13208440776058102145091),(1274,136904298733751),(1275,14093884489946423025695),(1277,11437373174605322534943),(1278,15504023589),(1279,1441187618040832017),(1280,8855405520568055570473),(1281,100617327526020),(1285,16711590057),(1295,106115288719412),(1296,1032478869355459468289835966483),(1297,936856484767137927),(1298,1148541615004549255),(1300,16107888752),(1301,131956495745110),(1302,118209782145156),(1303,702630265440608280),(1304,314474553374993096960435986461),(1305,123708011225200),(1306,126458199482487),(1307,1044962121102794887),(1308,855785096552194183),(1310,62871706577752443885592712),(1311,140754603188397),(1317,15975024496765919461384),(1322,136904701313193),(1323,1148557008704381135),(1328,1139528366354800704),(1329,118203875909655),(1335,1153060609539834004),(1339,1605779),(1341,4464580473187998277652),(1342,1794244),(1343,136904567292102),(1344,299617157098853693286393544736),(1345,7342659925882862485639),(1346,299617156655956188533887336477),(1348,1116972980930379896),(1349,68177841807427),(1350,314473344264642967556929617951),(1352,7563885733583007129735),(1357,11806425149670295044137),(1365,14093884498193834369086),(1372,14020088509751603486811),(1383,810733704968315012),(1385,1711436585125765173),(1388,1040455223410835663),(1395,11806208974138932191261),(1396,1117015860943970329),(1397,828761848849604741),(1398,855785096552554646),(1399,6936804533563372576901),(1400,14093884498194169839678),(1402,1148541613997826208),(1404,11806479219254303629329),(1405,3383607),(1406,950363987329343654),(1408,3416445),(1409,1153058406757531700),(1410,108206203191135883687157858),(1411,65892360838755939798630540),(1412,111225861386506744732450857),(1413,11806479192864413949969),(1414,38388006967746290789048373),(1415,1153045214363574432),(1416,1121527164602982598),(1417,2056340),(1418,11363757328497979400217),(1419,11437512784544503603222),(1420,314470925933311831188131192863),(1421,38387564200847577683779625),(1422,3383679),(1423,3137917),(1424,123709488226454),(1426,14094344325),(1427,16845807749),(1428,11363757328498918924313),(1429,140204713124076),(1431,1157562001754161216),(1432,1148557008704118946),(1433,9150310206077084893214),(1434,3651220003732659028513435479777312),(1435,1157565308677881920),(1437,140753663434974),(1438,140204713124028),(1439,140204712665269),(1440,16711999672),(1441,1148557008301367469),(1442,140204713124072),(1443,77380144655278989490167977),(1444,140752589668557),(1445,3121461),(1446,111225640025578959729721392),(1447,2548021),(1448,314470925933343350887830331423),(1449,9408668240540568117398),(1450,15637348376),(1451,1062975421309026473),(1452,11363757328498919055401),(1453,86867257516055),(1454,127008962699430),(1455,2629941),(1456,127008023134358),(1457,833231906056503320),(1459,1720525),(1460,76473302878760408888803484),(1461,122060220391559),(1462,140202162249863),(1463,14093884496543291547703),(1464,136904701288617),(1465,1044962121035686024),(1466,3137857),(1467,140204712927420),(1468,2629943),(1469,136905372737720),(1470,13758783636),(1471,1679508),(1472,140753663434912),(1473,11363739315200122454036),(1474,127008022913159),(1475,16711614633),(1477,262470492037476332793191841836),(1478,896315842521899142),(1479,968383332164452484),(1480,631407152995754114171500994708),(1481,1153060609606557877),(1482,13154820243),(1483,1761428),(1484,9408852893621573304462),(1485,140754468380829),(1487,127557107761288),(1488,105015844151461),(1489,3416373),(1490,15369142405),(1491,118211594150023),(1492,15369216147),(1493,13758603411),(1494,76471347316702667019091992),(1495,4685909879623765975069),(1496,1148522920622260386),(1497,1724914395571945504),(1498,287221736372624968617094840352),(1499,1139547607203840024),(1500,3449209),(1501,810733703222796349),(1502,92367097618472),(1503,1121523316177797284),(1504,37783433390982034291671069),(1505,77077322891037679987900558),(1506,3383655),(1507,299617157098853683939135225864),(1508,950360688727212182),(1509,11806353092076257116189),(1510,72846562326919316090921136),(1511,314474553079777614144353992736),(1512,215421214167891416914290016281),(1513,37783433305389451108917273),(1514,7748766872050962707996279720042534),(1515,11400650854583918886972),(1517,1351813),(1518,869298644079460514),(1519,314474553264218049226603929629),(1520,1017933924859789459),(1521,123709488029855),(1522,11843332145867213127700),(1523,14899929238),(1524,2576175539735826751410799137669158),(1525,11363716799950899028004),(1526,9187334315103553486872),(1527,14093884498194169970782),(1528,14899929223),(1529,38385793119740276106379296),(1530,828762948898160788),(1531,314474553190408538990710325280),(1532,123153423269975),(1533,2576123542324171682469133957726216),(1534,17114521807),(1536,1139538264443338957),(1537,11806488200064608370720),(1538,11437512784544503603238),(1539,62871706505693199774892168),(1540,11437553318590417379366),(1541,5152281742740121736583994464714894),(1542,172884213875445638383925584918761343156265),(1544,1044949475913769093),(1545,1139543209829318818),(1546,136905372795073),(1547,6004187518583481351833409825325064),(1548,14020097521899197399100),(1549,11363937525265001259058),(1550,4686035998006323879967),(1551,287221736446443471758726299680),(1552,287221736446443471758726266900),(1554,1148555905367113890),(1556,37783433354935644281241632),(1557,1085495067438268552),(1558,824256599484973119),(1559,4503148070659668846165739286274198),(1560,846777897297813668),(1561,3547447),(1562,549710363957796167558068674705),(1563,1085497267938148548),(1564,8449437548707872874653),(1565,1121496924677243028),(1566,1040457422433755271),(1567,1148555359906676799),(1568,869298643609600157),(1569,37783212016539602115731488),(1570,1157565308677881968),(1571,89464680084040121072164881),(1572,140202430685341),(1573,1121499673590669445),(1574,828761849185280148),(1575,14093884498193632993367),(1576,1121499673590669476),(1577,1121500773102297238),(1578,1139537714687090857),(1580,864776896871931929),(1581,1040449725516660871),(1582,127558718431395),(1583,11437373174605322436639),(1584,968375087236694163),(1585,1720341),(1586,136904768397481),(1587,136904701681848),(1588,1044961022799282309),(1589,37783470270965980770877486),(1590,136904298733752),(1592,623979815286658158755778363540),(1593,137454121574547),(1594,100615985537171),(1595,68010121075103512023670824),(1596,8080520668986331078804),(1597,8449626711987857039533),(1598,14020088513050473570349),(1599,11806208974137992618001),(1601,314474553079800153585719427120),(1602,1139547610292166844),(1603,19647332212727234408218646),(1604,1144019871287582878),(1606,11806479192865219412000),(1607,5192928283823149576956596672807072),(1608,1044962122512515238),(1609,1121523316177813670),(1610,117658348609669),(1611,6936754982421794029713),(1612,1148555359034024095),(1615,127008694296791),(1616,118210788761747),(1617,118210789040275),(1618,14430027926),(1619,9408965501208202059959),(1620,86321663098932),(1621,9445872502353727963316),(1622,16711983288),(1623,72845455265533977341075596),(1624,60150848751903525773131908),(1625,1144046262788087982),(1626,8449478085502700003490),(1628,569516195697485668369336287366),(1629,7748501989758851963508057539616862),(1630,136904768495785),(1631,103367511432038388318232598),(1632,517249969260299925194123394567616422330397),(1633,1139516821281816738),(1635,71937838568131166416920721),(1636,8523251547150365376687),(1637,999917325649092740),(1638,631422264494694302494345109649),(1639,9408708773487305965734),(1640,6936804533563976507539),(1642,1080956277666684952),(1643,1044962122310688903),(1644,140204444549313),(1645,828761849185239188),(1646,65894242622850078675615876),(1647,8523224525002509566087),(1648,8301827554674377605256),(1649,89464680079549715785760804),(1650,614081130122138649675026276472),(1651,81917106159640),(1652,9371774752393350267028),(1653,9334867740801054703756),(1654,8449437547608159715461),(1655,1153045214563803169),(1656,2576153250165031459983562205552660),(1657,633902378470018916152197423266),(1658,828762948898250902),(1659,1044962121102721159),(1660,7261734054629726861080875672330310),(1661,1008926177124458592),(1662,314474553079777614144354091049),(1664,1080943079768596521),(1665,77075810226509984157679766),(1666,1080943078694789144),(1667,14093884496544566927422),(1668,9408924972108614082722),(1669,846777897163571333),(1670,6494006103054195196039),(1671,9335137996365947740328),(1672,77380661335251488196714671),(1673,963857191810539654),(1674,9445872513900076630226),(1675,14093884498194169970750),(1676,38388006850631808615448607),(1677,1035953266741813289),(1678,869296994543485073),(1679,564557484216872355952596328596),(1680,1085495067304034440),(1681,16711606441),(1682,68916667739741308687400985),(1683,77380587377132908953485472),(1684,4543700508048247943509575008264255),(1685,3732416506929978754610264835981447),(1686,6789217068525882196125),(1687,9150242661430939549736),(1688,1000352269977598010409483690016),(1689,139104932995304),(1690,127558852304982),(1691,619037123106298518987569537158),(1693,981902929958592674),(1694,14647012062339038109700),(1695,123314603042287727034376258),(1696,136905372786913),(1697,11806425149670160670752),(1698,11806479192865823432752),(1699,1139547611030364308),(1701,7932901679850289528979),(1702,1148557009174143198),(1704,4686036011203483729982),(1705,8301967182756440096913),(1706,1117018059497611305),(1707,869298094457921700),(1709,1026918033095172228),(1710,70126147096801536703266948),(1711,11363716799951167463444),(1713,936862535100989575),(1714,14094344349),(1715,140202162667727),(1716,9150589481488032718968),(1717,118211594543263),(1718,7895918079571503816727),(1719,140754468503740),(1720,14020097521899533074492),(1721,269902968640626434001976442908),(1722,13577871053491706593360),(1724,6383334645262242160775),(1725,869299193969549462),(1726,93696104730988573316341785),(1727,127557309071495),(1728,14429888669),(1729,14020088509750529458235),(1731,74961333834901890245099640),(1732,14093884496544902029359),(1733,124826276857168573564903465),(1734,74960485212607560323203220),(1735,123709487833223),(1736,9445881505703953555615),(1737,981902380337037398),(1738,1139536613564719249),(1739,11437841578103627202598),(1741,1720444884563615838),(1742,1720444884026351671),(1743,130857387729111),(1744,122408425186410819356295234),(1745,140204713124024),(1747,963875879883636761),(1748,10939736161),(1749,16980582641),(1750,14899929250),(1751,8892375605650314944687),(1752,122060220809351),(1753,118211594346631),(1754,1482899),(1755,309519165997544756919495245870),(1758,140752589136017),(1759,15237582613718174720022),(1760,1062975420302393508),(1761,38387564200849226951163935),(1762,14094540948),(1763,15503966423),(1765,75264081708555524902273188),(1766,1044962121573073032),(1767,314474553190408538990576066592),(1768,1085495069048955046),(1769,1761301),(1770,77380661420845722727334094),(1771,140204444623080),(1772,945856316234855744563084771390),(1773,15237582630764162039870),(1774,140204713017569),(1775,8228216242957416915008),(1778,77378373745326615895974033),(1779,70126220933327874010955926),(1780,99515802632220),(1781,139104932602040),(1782,108202698242201285109932073),(1783,72846082454832482526281868),(1784,1144046262788169902),(1785,114362498031749),(1786,93696104744499372198453273),(1787,9482774999350541738150),(1788,14429888645),(1789,9408965514403885097150),(1790,15385147558008749203492),(1791,76775645023141754001875113),(1793,7261909810680282510471119617310798),(1795,2535600817613557656686691864543261),(1796,11437445232199360462895),(1798,70126220951332925597876358),(1799,136354877857879),(1800,15436906723),(1801,127557309087877),(1802,3456759802610970293228846808983953707041439748),(1803,17181909161),(1804,14093884491596093415511),(1805,140204444491945),(1806,140202431144134),(1807,123709756727446),(1808,584376917884737610024945615016),(1809,14020088513050138124341),(1810,125909249368228),(1811,1153045213557817503),(1812,11363757332347545362452),(1813,139104932864184),(1814,140204444491960),(1815,1035950524204638342),(1816,93696436884977388666396697),(1817,118207298977924),(1818,574473094121401951567706710185),(1820,140204444229816),(1821,14429905031),(1822,1139509668617052184),(1823,7342560826347343609896),(1824,14093884491596093440062),(1825,1013431975908974737),(1826,1148557008368713906),(1827,77078356093389128183595165),(1828,1013431975841890449),(1829,7647042893973143025903810782863380),(1830,1121526065091354820),(1831,52896666541324006669254792),(1833,815243901531111464),(1834,132506252222621),(1835,69520245219352135872135336),(1836,140204712665245),(1837,1121527164602982497),(1838,89464975227449398050234376),(1839,314473646385435442613838397520),(1840,1761476),(1841,9408965514402811355326),(1842,1876178),(1843,117659958976631),(1844,1035925232349929606),(1845,9445818463006959730857),(1846,8449437547608159789189),(1847,118210789040263),(1848,8227964015537009361036),(1849,136353804632183),(1850,9408663734191356371094),(1851,1126026915805282482),(1852,1720453),(1853,1031424932129874068),(1854,420610109544301462175157514935315024281644),(1855,2576128491667288936085707345477676),(1856,15369142419),(1857,5829873724570430832665),(1858,1286277),(1859,127008962322565),(1860,123709957603473),(1861,123709957578897),(1862,123708950970527),(1863,11806425149670160539665),(1864,132506655146191),(1865,1148545463832297679),(1866,1139548159779283125),(1867,9445881514501254799550),(1868,139104395993293),(1869,132506722082952),(1870,15369650324),(1871,1040449724644516002),(1872,1153060608667033757),(1873,1153060609606557853),(1875,1044962121572974728),(1876,1121523315238346888),(1877,4649138005708648972312),(1878,1148541614736162970),(1879,1044952772300816470),(1880,64987511261048377072328744),(1881,129757943210148),(1882,1761413),(1883,140754200043701),(1884,123703514824728),(1885,118211594543254),(1886,13245334237813953413158),(1887,17114800369),(1888,1605653),(1889,93696104730988573517668377),(1890,963856087936049173),(1891,17181909223),(1893,14093884498192558989367),(1894,140204444549345),(1895,11364077118707749789746),(1896,93091568047714663261249556),(1897,17181909221),(1898,963862685743906841),(1899,15369691284),(1900,1761485),(1901,71335183677961894102401192),(1902,140754200436967),(1903,117658683908121),(1904,140754200355045),(1905,15385107008019447037972),(1906,1044961022799421573),(1907,136905372795105),(1908,1876116),(1909,9408979015306289889439),(1910,1085495067438252168),(1911,140754468626620),(1912,14698111124),(1913,1153061706366836926),(1914,108203214755541696914022447),(1915,14352044306644888551455),(1916,1044961022799651021),(1917,1080990362527146008),(1918,140754468610253),(1919,1044962122311065735),(1920,123153423196184),(1921,1121496924677243037),(1922,1396180210076278806),(1923,119860593524760),(1924,77380661434355418943291554),(1925,869283245211238424),(1927,8707908163813708087502),(1928,1859789),(1929,14429782056),(1930,131957436235919),(1931,136904567087273),(1932,65894242622850079749456006),(1933,58337423119986236008480930),(1935,127556637491333),(1936,8449455563656137965702),(1937,140200551833772),(1938,9932816408),(1940,2535600817613557656686692804059165),(1941,38388007003780587983790142),(1942,968383333439651989),(1943,314471831225602389870454898708),(1944,2150190453584401461496005454520324),(1946,4686036011203685048382),(1947,113945944534689999508381741),(1950,2150098843603716468584700197396484),(1951,15503908959),(1952,35365138975855109248172054),(1953,309520675531379683284700364822),(1954,950360688592978068),(1957,76775645027646455489872070),(1958,14093884494345342033979),(1959,855784546662424726),(1960,14093884498193834369118),(1961,4686036011203080994878),(1962,11806425149670295044141),(1963,11806479219254303899693),(1965,14905541226988472623148),(1967,15369216133),(1968,108203399286036679835312166),(1969,93998668456996079970009126),(1971,108203214755541699262930991),(1972,71946858883413538964472055771764768809),(1973,5172583969358076896419974768468118),(1974,440756830163169145189180882972),(1975,75264155684695099590377606),(1976,1126024165750923445),(1982,475426708082689692630238068884),(1983,11363487112520941248532),(1984,14093884491595489198127),(1986,1035923583082487951),(1988,55315034761450421757214855),(1989,104465954168995),(1990,11363433064927097757716),(1992,108202919607636518030991401),(1994,7010591510957521100935),(1995,111225344855152482161532969),(1998,1144038015041675390),(1999,1013398437381013534),(2000,1085493419445690537),(2001,15680241429891399876656),(2002,8302034724656288956432),(2003,15237582629113283747895),(2004,14020088505352482988085),(2005,93696104915636158239940630),(2006,1148524020133961863),(2007,6198808639032118452264),(2008,1044958821762605192),(2009,5756032705080064180249),(2011,981897982155833478),(2012,1031427681043259561),(2013,860288145685758111),(2014,77380661420840224095264902),(2015,815233455163146264),(2016,9445818464106471358633),(2017,869299743725289634),(2018,626450254497965287935378170004),(2020,123709689569486),(2021,8264965591174996852832),(2022,115457101795695841719599151),(2023,76775645023141753464930473),(2025,111225861386506744799698991),(2027,140754602959008),(2028,9150409306713055330424),(2030,55314223014629288371585052),(2032,1139548161390158012),(2033,8560325195776425787526),(2034,9150598493085333971064),(2036,136904835514422),(2038,623994323909329235073576566948),(2040,15348222528170928521238),(2041,14093884494345342009395),(2042,767558491469035524589986586649),(2044,136904768413877),(2046,74959267587872811111186552),(2047,120410952949910),(2049,8523220018653901873302),(2051,1153054010859167904),(2052,9150292207624044707960),(2053,126456051982423),(2054,111225344864159682556985361),(2055,11806425167262682431505),(2056,96718677764131257546350633),(2057,115457101755155197461012511),(2058,9408879935013768323241),(2059,108203214782563847118569523),(2062,314470925933343354736255344681),(2063,76775645027646455489609894),(2064,114362498449417),(2066,8449613206687204286623),(2067,127558718357668),(2068,810742502202318983),(2069,139646433239127),(2070,77380661434356521609183406),(2071,140752589545631),(2072,17047625854),(2073,1153060609606852813),(2074,136904566931604),(2075,128453054316015210472013865),(2076,139100570427549),(2078,15385120549605124513812),(2079,9445872513900076630225),(2081,7084410015749225414812),(2082,287221736446443472858439196697),(2084,132506654990502),(2085,14093884498194371297374),(2086,13872514559911377379369),(2088,139104932913377),(2089,1130507972356915350),(2090,1153045214363517087),(2092,1121498023382663192),(2094,139654688743550),(2096,93091567993669817861308421),(2097,85768417058849),(2098,114362363207689),(2099,139104932995303),(2100,626470203840213424454034014365),(2101,1035920281392979992),(2102,15369609364),(2103,1153045214363123871),(2104,65894058146376852752597022),(2105,124809201172684),(2106,314474553190408538990575878175),(2113,9445872508401713111244),(2117,127558718603397),(2118,136347495702615),(2119,9335169459981761642526),(2123,76473708216170591375597593),(2124,101167352012950),(2126,846764701413154949),(2127,67103020796430335752716433),(2129,15504023716),(2131,9335070435221624488092),(2133,586853704731351957705168593062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743080 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132a1e5c6631a69 0x3eb409344538236 0xf8c0648acf0bde 0x1f6c72a8b4916fe) (w 0x2d9a26bc4cd0992 0x17bc1d480f70aae 0x39545a48b7f07c6 0x13242668ed909ae)) (q (w 0x26a43ed8a33010a 0xd341ef86f4810b 0xce21a6c7d106f2 0xf1c6b883df8536) (w 0x102c2088b8a89af 0x36cc6f485628ab3 0x2f6c23845c98aa6 0x33a237ac5631b6a))) (q (q (w 0x36cc47a82830236 0x160c4b585531bf2 0x16243c7806d06f2 0x46c6fc88fa8dff) (w 0x3c6c0308bf91526 0x3342418c9e3064e 0x2a4a436c32706f2 0x23ec09189d38b0e)) (q (w 0x20c41ed886d1a16 0x1b44b6832706f2 0x35ec65a8aa49063 0x21437f883113c6) (w 0x342473446ff80da 0x114a22dc45b168e 0x1ad405c825f00fe 0x1c1c382866f0562)))) (q (q (q (w 0xea40cd81eb0a92 0xde43e288a30da2 0xf3c18583db07ba 0x2f7416982d1048e) (w 0x40c205cd03103f6 0xc9c1bc80b9199e 0x2e401f8d568173 0x116a0cdc9a9010a)) (q (w 0x1f147d68ccf1f16 0x1bfc05c819b0842 0xc9c1bc80851352 0x26a4036834d00da) (w 0x66e2c4896a8173 0x1a943c641eb9526 0x97e4d487d11f86 0x97a158cda913c5))) (q (q (w 0x21420e82b11986 0xc2e60989a884bf 0x66a1a6c02f152d 0xbc5494379805e) (w 0x2a21bcc379079f 0xddc0cc805b0a92 0x10d439682d90e0e 0x198c6d786cd0492)) (q (w 0x34ec65088fa8153 0x429c5cb8e791b66 0x16240178a930aa6 0x384405c8335010a) (w 0xbfc145845f0152 0x1a8c21d825f0616 0x2a64d487d10f1a 0x39e42ca8db311f5))))) (q (q (q (q (w 0x2a41bc85890aa6 0x26a4042843b12de 0x6662c48aa48153 0x25ba12fc02f1529) (w 0x343a0ccc0850332 0x6664d481990cde 0x38d432b8acf1221 0x19f4693841b0476)) (q (w 0x330c17f819906fe 0x2e419a80a907ca 0x21415889a90fa2 0x1fec43d84128153) (w 0x6661078e248173 0x3fb45df42b18c22 0x1aca16cc65b0c22 0x9bc2f6861903ea))) (q (q (w 0x196c3088b4505b2 0x2902185c2b118ce 0x24846d6858b1cfa 0xce473b886b051a) (w 0x15542b180db068a 0x293452489cf000e 0x32cc14586b70402 0x324c308865b0c82)) (q (w 0xefc39b8ee104d2 0xe2c51d838900da 0x294c528875f18ce 0x2d2c19c43798616) (w 0x41b434980db1c46 0x1d7c1bc85c71e1e 0xe240368a51077e 0xc2c529838b1476)))) (q (q (q (w 0x190464985110402 0x184432d8c6704d2 0x16545b48f0e8617 0x290444387e70cda) (w 0x1904288830b008a 0x196c30882691926 0xc2e7438c670712 0x2e5c3f380cd0e61)) (q (w 0x11452088870aa6 0xc2c30e82d90f06 0x3b8432d86111d0e 0xb661588c670712) (w 0x128c58e8c4f1481 0xcc419d88e310c2 0x155464987310636 0x3a1c100826907a2))) (q (q (w 0x1bdc365861d1e1e 0x1cdc1df83950d6e 0x1a2c5298a511486 0xb643de87c90faa) (w 0xe2c0368a3b0562 0x273c32d86110712 0x1c5216ccc671dc2 0x3b6c35984c9099a)) (q (w 0x290c2c289628617 0x1f641c6431b9482 0xb646338ee10636 0x428c23d89808637) (w 0xc6e18d837998ce 0xf4625189ed18b5 0x171c31b8b950755 0xf4413888e30cda)))))) (q (q (q (q (q (w 0x184432d82d90aa6 0xb6401d8c6885b3 0xee18d865b0c22 0x422a16ccbe10035) (w 0x52218dc65b0c22 0x23aa0a4c33d01ba 0x121451643ab8bbe 0x220438e8ee287a3)) (q (w 0xbb46a183db9852 0xf961df83dd8e6e 0x872209c71d1c45 0xc6e72682ab0636) (w 0x2a4a20dcbbf0abe 0x106a21ac0450f96 0xb04558441b88f6 0x114e2e587ae8877))) (q (q (w 0xec78b841b0075 0x106e3e085128077 0x291222dc6691979 0x12e025845f8076) (w 0x3a14242c5950fcd 0x15fc39589ec8a27 0x152624e85cf15b2 0x25922e3c11f18b5)) (q (w 0xf0442c45cf8702 0x177e01d896e8783 0x28da209c4130679 0x5a2f6c5130a8e) (w 0x26dc0ec85071d1a 0x1cac7888a951172 0x3bfc5608e6f0e4a 0x199c2898ecd0936)))) (q (q (q (w 0x27d452e4619877e 0x79418c46198c32 0x117c30c85de8633 0x2f6c10f46198076) (w 0xc9c1be8f0301e6 0x117c01d861900da 0x1d5422f46198096 0x16f45f18a948c3b)) (q (w 0x1afc2028bef136e 0xc7c2ce84c701b2 0x2c0419e88270e2e 0x1a5c34a8b1d1746) (w 0x18e41f2887f1102 0x2b0417681c50ebe 0x199c4fa8ecd14ba 0x3841e48a75156e))) (q (q (w 0x28444ca806d0e6e 0x177c025845f0076 0xb02025c61d0c32 0xec55d804b20a2) (w 0xf962188cc88097 0x154c75a8a2d16c1 0x18662c28aa08bbf 0x5da30eced512bd)) (q (w 0x177c01d896f0076 0x108415245df88be 0x195e144806c854b 0x2d82331c41f1f29) (w 0x177c55246a38e56 0x3042025c03b0096 0x177e51b88fb08fa 0x33c2359c03b1549))))) (q (q (q (q (w 0xf540c346b58376 0x198477386b28d97 0x3b7402546b38096 0x1b467fc806c8d9b) (w 0x2e141e58e9f0ffd 0x1b34359856b092e 0x12c33087590706 0xec54a404b88be)) (q (w 0x1614359404b8096 0xee01d896f0096 0x15c25f86fb1be1 0xd5c6498f6f05a6) (w 0x158a025c6110076 0x3d41c643cb9942 0x428c560445f8ad2 0x198460a46b3807e))) (q (q (w 0x112622480108cc3 0x25da366c3bf1c51 0xba408446f783e2 0x203c19d41099866) (w 0xefc18e873710d6 0x1acc01d841b12ca 0x16cc4b746ff8b0a 0x412383c5850d26)) (q (w 0x1c0c5b8806d0e6e 0x41601d874b12b2 0x1c5632285eb097d 0x1f4122874b897a) (w 0x255c3aac5130936 0x1e0e33485850b42 0x1e0c4ab8c490209 0x24843838fa90b42)))) (q (q (q (w 0x2dc403683bf0dfe 0x4163c7841b12ca 0x2c0422085f51831 0x10dc49789271112) (w 0xec37b86b307fe 0xe2403683bf0e6e 0x106e12b874d16c6 0x39e421bc59511e9)) (q (w 0x2f044ac89570b8e 0x1acc3af83ff008e 0x106c4b5855303e2 0x2d8c01d8737077e) (w 0xe2403682570e9a 0x419c4bd441b8dca 0x10e45cb441b8836 0xa406f87ea8beb))) (q (q (w 0x2dba1cdc39b1842 0x2f9c1cd85a70e1a 0x21fc07c804f163a 0x418c5e58bf31056) (w 0x25642e385f512ae 0xc741ab8007008e 0xffc3a2896b0aa6 0x21c44fb40478076)) (q (w 0x19144ac835d0d6e 0x205c25185c701f2 0xef44ab85f518b6 0x1acc3a283ff008e) (w 0x1144b58553168a 0x11e01d806d063a 0xc740e08dd31841 0x2b20e0c3bf0e6e))))))) (q (q (q (q (q (q (w 0xff40e040ad8bca 0xec73c80ad12b2 0x25ac3a987e10aa6 0x11c4bd85f112ba) (w 0x1b4334841b0716 0x95c3a68b630712 0x2b408282a8815b 0x17c420d804712f6)) (q (w 0x1d345b1838b0cd2 0x2402023c38904ae 0x89458e86410d6e 0x1d7c60c8be9122a) (w 0x59c084833a815b 0xc74444886b087e 0x216c34a85b6820b 0x24bc44c877b1d96))) (q (q (w 0x1cac05681051242 0xd5c00386250a9a 0x1d7c3a28737063a 0x158c1df83ff0f46) (w 0xefc1ff87a301b6 0x1e8c06d8f2500da 0x10ec35983bf07fe 0x1d4c3e587bf12ee)) (q (w 0x1b4023896d1a82 0x1d345b1838912e6 0x295433482570076 0x2b61fe882a808f) (w 0x3e43cc88710985 0xffc2bc857d0b4e 0x125c32286b7020b 0x8946f341098076)))) (q (q (q (w 0x59e2618c0901f2 0xd5c2718cb30095 0x3b8432d86110076 0x70629a8f068097) (w 0x3da2154c6d51d2d 0xcdc21f435d863a 0x11ec18d90a28737 0x25945a0838712de)) (q (w 0xe34633431b808e 0xec1ab843d066a 0x1b2023c0470636 0x11e4b7804706f2) (w 0x263218dccd719ed 0x106e01d83570d46 0x2312251c7b511c9 0x492271c5390a5a))) (q (q (w 0x3c442e988510036 0x106c6e38c9f0a92 0xec1ab898d0aa6 0x40c6b645498cce) (w 0x24bc412813f0b6f 0x6e432286b717de 0x12fc44b806900ae 0x36c24d8a37002e)) (q (w 0x17f46da85630fce 0x2d9c3a285a70bf2 0xe3c64345c7964a 0x16dc52e838f87fe) (w 0x15c25f85470372 0xa2c3718645044a 0x56624d801302b2 0x17425f85ff1815))))) (q (q (q (q (w 0x126c03080570496 0x22b431c89328373 0xf0c484424b866e 0x24bc444824b1336) (w 0x1d7c2a38a5d1202 0x2c744808a5c8497 0x2a522dbc75f103a 0x16dc2fec13f0206)) (q (w 0x180c25f81b100d2 0x6e432286b70496 0x166c06d80f302b2 0x5c7a587250ac6) (w 0x2d9c1bc83570936 0x1acc5b885490b8e 0x350482882c11d9a 0x199c7638759070e))) (q (q (w 0x261c01d804700da 0x17f20acc06d164a 0x158c30180db0362 0x191435b85150b6e) (w 0x12fc034898700ae 0x2c940ac852d0926 0xb043ac8387008e 0x3b34359905106f2)) (q (w 0x2dc42a4803b0cce 0x3d4238415980da 0x1cac333831b006e 0xe9478c41b98aae) (w 0x6e4125c5390a5a 0x7e40ac85550aae 0x186421d415980da 0x126c66b84bc8373)))) (q (q (q (w 0x16de0088cdc8a93 0x171e47d858511b9 0x34942fec585008d 0x2a4a2ffc04716e2) (w 0x1a8e07c81030836 0x37da37bcfaf1435 0xde41448a0d102e 0x3b1c5b880470fce)) (q (w 0x1aca1bccb250cce 0x2a9237fcc87187e 0x1e0e53e870788f6 0x1a8e02386a30075) (w 0x205c73080550e29 0x1c5633385530836 0x18602a80610e95 0x302c35986351369))) (q (q (w 0x1b5428c81ed1a02 0x28dc28a90490db2 0x11d42f580f3002e 0x1cac35b85610ac6) (w 0xec1ab86430c8a 0x283c3ac838714b6 0x1845b887151526 0x1bfa0f6c6670f06)) (q (w 0x18fc1c78d010e4a 0x17ac297850916e6 0x12fc5cf84bd002e 0xec0f6822500ae) (w 0x199c3ac838714b6 0x1e0c5b886a3141e 0x23ec3958b2483db 0xec1ab81ed1ede)))))) (q (q (q (q (q (w 0x117a0f6cdb516e2 0x237c00b438f88fa 0x2dfc2ef853108bf 0x73c4c9894701e6) (w 0x23ec24d81ed038a 0xe3c6da804714b6 0x2dc43338759070e 0xda0f6c03b06ae)) (q (w 0x3cc1ce893f0a62 0x11c0e98c5903a2 0xde3338759070e 0x11c26887151b4d) (w 0xd2485180d6873b 0x11c503839d0596 0x199c3ac838716e2 0x15542f5863e81af))) (q (q (w 0xb2e2b185690e56 0xa2602385fd0511 0x2b9c497883302c9 0x231c43f87990bee) (w 0x1acc2c08dbf0d6e 0x3e42d389a70c8a 0x371c5d3881706f2 0x17f450685530836)) (q (w 0x3cc8518289130a 0x147406b82cb0692 0x1d645b8803b06ae 0xde33380371b6a) (w 0x12fc02a841b0bfd 0x199c5b8803714fe 0x11cc7b7403783da 0xe1c1c78db5006e)))) (q (q (q (w 0xd5c5b886670eb2 0x126c2e340378076 0x36d41c78037092e 0x199c3ac838702b2) (w 0x2dc4023803b06ae 0xe6c484403780da 0x24041ff892f1112 0x566176863881af)) (q (w 0x2c9407a8bdb1e89 0x7b637b8a0682cb 0x2f405b82a30129 0x6c00b8fb6812b) (w 0xa8e2a08e428513 0x1b2165c7650b89 0x5c2db437981e6 0xe6e35f8db6871f))) (q (q (w 0x93a1cec3bd2089 0x1b6464982692052 0xcd401d83570a22 0x19a41c64269806e) (w 0xec1ab87530eae 0x308220dc037066a 0x30cc4a644738762 0x19b431b4581925e)) (q (w 0x30f47438e6111f6 0x196c6338271071a 0x10d455285530c22 0xec1ab841b0f96) (w 0x9c61898037066a 0x20ac2fa83bd1329 0x4241c680f9048a 0xffc3338b410b2e))))) (q (q (q (q (w 0x2a5452e855303a6 0xcd409c831d06ae 0x1d141388047006e 0xc4c20d87b50d66) (w 0x3a9c6c941098076 0x3004255826914fa 0xcd409c90a308f6 0x196c3088047006e)) (q (w 0x396c1c68c5518ce 0x9c4189810918ce 0xdc19a803b06ae 0x37c470e82888213) (w 0x8fc25f86fb0a16 0x367c5ae81950956 0xec1ab849713aa 0x6567708c670cce))) (q (q (w 0x1844084847b0ce9 0xd5c77087c1071a 0x319c01b83350076 0x11dc0fa8e4c847f) (w 0x1f041c684ab047e 0xdc19a803b06ae 0x7d67708c670cce 0x116c02582850615)) (q (w 0xdc19a81f50fc2 0x3b8430886670212 0x199c37e8e4c8097 0x19841c684ab1dc2) (w 0xdc19a803b06ae 0x1bec58841f598ce 0xcc416c423f894e 0x171c00c868b04d3)))) (q (q (q (w 0x3e840fa823f0636 0x50c748838d1d0e 0x3b840ca804b0cc2 0xcd41ab861118ce) (w 0x199c023803b006e 0x264c0e286868097 0x5dc21d8aa914b6 0xdc24b856301d6)) (q (w 0x12c08480470076 0x7c435986610aba 0x9b437d84be8287 0xe340a1847f0c86) (w 0xcd401d83570cc2 0x199c3ac8ec7006e 0x22ec06688de8287 0x3b1c333847f1e96))) (q (q (w 0x166a0cac1430aba 0x1e7c45d87a501aa 0xcd41ab87e106ce 0x1574084803b006e) (w 0x25342c289b281ab 0x16bc65d892f1866 0xd1406581a50e62 0xdc02383570192)) (q (w 0x158c01d86b30e8a 0x2a941ca8cb305ae 0x3543e0844b08ae 0x12c0a18195092e) (w 0x9a476386670eb2 0x39e2065c01b0aba 0x126c23780d58aaa 0x1f040fc82891e96)))))))) (q (q (q (q (q (q (q (w 0x32c76386670cc2 0x171c06a80108287 0x11c06584970936 0x9b478f87e681ab) (w 0xe3406a8643048a 0xec1ab80cb0286 0x199c3ac8037066a 0x142c18d8e0c8197)) (q (w 0x124c3f0847f08b6 0x3b1c0658e911d26 0x199c084803b06ae 0x3560848abe8197) (w 0x35ac03083cb0249 0x199c01d835709a2 0x26da0a1c49716c2 0x38742ee86b3058a))) (q (q (w 0x169c06a814320e6 0xec01b84970af2 0x2a5206ac72b008e 0x11c02580d50356) (w 0x2f4c4ca40cb8196 0x11c01d8037063a 0x3b6430c40d58ebe 0x32c084843b008e)) (q (w 0x13b41368ea8832b 0x1cac5b380ca834b 0x7c40d2817683e3 0x32c02580471682) (w 0x6960258aa482ef 0x1cac2a4417782ee 0x7c623a85610a26 0x33640f880d50d65)))) (q (q (q (w 0x694065804b0cce 0xd5c0bb8369032a 0x199c01d8037066a 0x191408986e28097) (w 0x91403e84d107c2 0x3a1428987550936 0x297434985b28197 0xf2443589210ef6)) (q (w 0xc74065898b1652 0x2d041c68d410e6e 0xdc19a803b06ae 0x3b34359875f008e) (w 0x42402582c10cce 0x2dfc48e899481ab 0xcd406587a301b6 0xffc1ce83bf1a82))) (q (q (w 0x1cdc3338ecd0d66 0xdc084804b0582 0x1f9a065c03b008e 0x165406d856307a6) (w 0x2a744cd88b71d0a 0xefc1ff839d0196 0x3b341c686b301aa 0xec1ab8b411a82)) (q (w 0x1cdc3338335008e 0xdc084804b0582 0x154c0a18288806f 0xdc0258c9f1db2) (w 0x379201bc04b079a 0x2d2c714403b861e 0x3841e487370ef6 0x12e1c4806c808f))))) (q (q (q (q (w 0x11ec732872b16ad 0x249c5808e230d26 0x294c51d875f0d5e 0x3c5c0368a47149a) (w 0x32e0ff80371416 0x32c33f856d1489 0x32e70d85a70582 0x25c206ac56d1499)) (q (w 0xffc5dd8997208a 0x1b439b8037161a 0x2e1c271803c8213 0x29741f0847b05ba) (w 0xb040ff867f0212 0x3a3a01ec0cb1416 0x25f44aa8b2916be 0x3e72084c3c30106))) (q (q (w 0xc74084898f07c2 0x26845608a0b00da 0x19fc70d803d14d6 0xf606582c103fe) (w 0x24bc44483a112ed 0x266c1ff8ecb0786 0x32c01e8a6515be 0xb042d38e1b03fe)) (q (w 0x151c0418a3c807b 0x175c2e6894f119a 0x26f416d81b1039e 0x4260ad843f0882) (w 0xefc089ca0b00d9 0x3b2c49788890212 0x25dc06a85a707fe 0x9ac5328adf0cfe)))) (q (q (q (w 0xf601e82c11c36 0x3564b18f1712dd 0x1292084c1ff12c9 0x11dc25b84c100fa) (w 0x175c2e684e30512 0x4244a689ad0ba6 0x30cc33f80cb14ba 0x386c5358f51125e)) (q (w 0xb040ff803714be 0x1b2084c03d0b4e 0x42633f810918ca 0x386c560803f05b9) (w 0x5de06d8ee88287 0x2c341ff87a3156a 0x42408983bf0286 0x32c01e82c1006e))) (q (q (w 0x32e7328d14807b 0xf601e87cb1c2d 0xf2084c75f1851 0x2c3482c403d935e) (w 0x25bc505806d195a 0x3c1a089c03712e2 0x1f2c4dd8b490da6 0xf42f881130876)) (q (w 0x2cea089c1ff12ca 0x44c4bb81958faa 0x44e70d897d007a 0x2aaa0d2c7cb1375) (w 0x7c6202814116ea 0x2ad455d8b0d1489 0x30cc4978aaa83eb 0x3d0a11fc94d081e)))))) (q (q (q (q (q (w 0x7e46d6426987fe 0x9c60e28fb284db 0xb5e18e83ff1841 0x39940fac1f514b9) (w 0x1f9c6da855700da 0x92a16cc08100fa 0x3994260830b8aae 0x2aea187c47b07c2)) (q (w 0x110443f8b1d1a0e 0xc4e55a875f07fe 0xcc60d88e8904e1 0xcc418983c31329) (w 0xc3c52e8037148a 0x19fc691803705b2 0x22da16cc1ff03f2 0x7d403643138276))) (q (q (w 0x1f9c03e830f1416 0x7e416c8e850b2a 0x50c08981ff006e 0x3b9c01e867f1a46) (w 0x1b4c14441138cfe 0x1f2c0d281439692 0x17c4089843b034b 0x8b4671403d807a)) (q (w 0x7d61fa83648227 0x7fe3b58d370ac5 0x1dd216cc38700d9 0x1e7445a43318746) (w 0x1f640ef8e2720de 0xd967de88b2868b 0x1d5c1c380f70576 0x154c06785ef03ca)))) (q (q (q (w 0x2d243ce8b7f0e4e 0xdc45a853916ce 0x39021b3c3450fb2 0x103c75b806d0b02) (w 0x284c2d385d5143a 0x1f642348a17006e 0x27d45028345134e 0x14b43ec860112be)) (q (w 0xda62669082868b 0xe1e01b85cb09e1 0xd9c1c4c3e11421 0x3c4c5064345868a) (w 0xe56507858506cf 0x27da1a2c95f068a 0x16244af439d8b02 0xf2e1a28a190747))) (q (q (w 0x427a1e6cd0b00d9 0x14e445a43d38bce 0xf2c57a8a0e8837 0x23bc20d4435943a) (w 0x28642c38a0d161e 0x283c21a8a1d0f8e 0x106e4af83450796 0x106c2fd87c70da5)) (q (w 0x106e50e83cb141e 0x106c29c83891169 0x28321c4c3cb141e 0xd1450c858712b6) (w 0xf2c507895f0f8e 0x28321c4ca1d0712 0xe8c50743cb977a 0x399418586028747))))) (q (q (q (q (w 0x161c50c430b87c2 0xd9e4af8367068a 0x106e7618b4f0ce1 0x12dc260908b1c7d) (w 0x11ec2b085570e56 0x10fe46f8c76886b 0x154c6b38b671169 0x219c6df444b9c3a)) (q (w 0xe8445c887f141a 0x394c079898503da 0x1ddc07e826900da 0x257c21e840f0e8a) (w 0xe840dd895e8743 0x116e6c0806c8743 0xd9e1d08367140d 0x3b341d0c6731421))) (q (q (w 0x394a234c367143a 0x1b42a985d11b62 0x1cfc2c38f43141a 0x3f40dd84691432) (w 0xe2450383fd143a 0x1b2234c95f06ce 0x2e8c714844b1e5a 0x36c4e3815b1102)) (q (w 0xd9c1c48a07143a 0x7b41df837882b7 0x3b52225ca070eee 0x112c2348a0f02b6) (w 0x56e4af83670712 0xd9e40a8ebb1169 0x1f7c35c80371425 0x1ff21c4ca1d142e)))) (q (q (q (w 0x3b6476a44698e6e 0x376c43f447f92be 0x269c0a084050927 0x3aec2d388b50bba) (w 0x154c1a28a0717ce 0x129e01b8a130e82 0x50420285b50925 0x2814134806c8927)) (q (w 0x269c08f81211ca6 0x1d0425380f90926 0x281c0e980371426 0x36b2249c3450896) (w 0x3ac2253c9c70bca 0x269c0ad8a050aa6 0x257c2498a1d094e 0x28741b38a1b08fe))) (q (q (w 0x11fc50d85530926 0x314c036415b92be 0x6bc0b981ac86cf 0x257c0ad8ed482e7) (w 0xcac036415b972e 0x56e0ad861c835f 0xcae7a88b1f09a5 0x1b2a23fcc4b00d9)) (q (w 0x1c7461040f381e6 0x1cdc1de8bc1039a 0x129e0178ad48927 0x5260b182c30291) (w 0xa560e280e10529 0x1b21f3c3e700d9 0x82c0364217842e 0xcce19a83328417))))))) (q (q (q (q (q (q (w 0x1b21a8c35100d9 0x2bb403644ab95d6 0xd3e1a7806c89c7 0x1b21bec37d00d9) (w 0xd54036435386a6 0x5fe0bf806c86ab 0x3da276caef00d9 0x3bc03640f7866a)) (q (w 0x3a6074806c81df 0x1b2076c0ed00d9 0x3d40364347868e 0xd261a4806c81eb) (w 0x1b21bdc37b00d9 0xca40364327864e 0x84e109806c8653 0x1b210cc21900d9))) (q (q (w 0x2c9c036421b8436 0xe4e19a83928abb 0x8721c6c3350719 0xcd4111421d866a) (w 0xfae1f5806c8447 0x1b21f4c3e900d9 0x30c4036456d9686 0x166e628806c8b03)) (q (w 0x1b22d7c71b00d9 0x30ec03643d587aa 0xea61d4806c8b67 0x1b22dbcc4d00d9) (w 0xf5c03645c798e2 0x177e679806c87af 0x1b22f5cd0300d9 0x33b403645fb99ea)))) (q (q (q (w 0x17fe6b2806c8bfb 0x1b230cc9db00d9 0x3634036461d9af6 0x18fe592806c8c6f) (w 0x1b2321cb3f00d9 0x37a4036465b9a5a 0xd8e1b1806c8cc3 0x1b2333cd1f00d9)) (q (w 0x336c03646699872 0x19d65c9806c8cdb 0x1b2345ce9500d9 0xd2c03646a39cda) (w 0x1ace19a8d5c8697 0x1b235fcdf900d9 0x2fd403646cb9cf6 0x1bde666806c8dab))) (q (q (w 0x1b237dc84f00d9 0x2e3403646fd9736 0x1c56421806c8dff 0x1b238dc335106d) (w 0x33a4036474b9e9e 0x1d963fb806c8eab 0x1b23bac81b00d9 0x14cc03647839f7e)) (q (w 0x1e667be806c8a67 0x1b23cfcfb900d9 0x40e403647a39722 0x5a60b4806c8f4b) (w 0x1b23d7cee500d9 0xcd409c47bd9d6e 0x1f265d6806c8273 0x42aa3e8c3352085))))) (q (q (q (q (w 0x140c03647eb866a 0x1fde19a8e3c8a07 0x1b23fec3351955 0x96c03644df89be) (w 0x7f60fe806c84b7 0x2b3a022c3350089 0x136403647ff866a 0x203e6da806c89b3)) (q (w 0x1b225dc3350975 0x87c036481b9ee2 0x209e7c4806c843f 0x1b2418cb9500d9) (w 0xcd459a48339f5a 0x157e2af806c906f 0x1b2277c4ef00d9 0xcd44864843996a))) (q (q (w 0x1fe63fc806c909f 0x1b2275c33509d5 0xcd4710485b98f6 0x1e9e3d3806c90cf) (w 0xaea141c28300d9 0x3c8403642bb866a 0x1d9e3b3806c90db 0x1b243dcf1b00d9)) (q (w 0xcd4110488799d6 0xb9e19a82e68443 0x1b219ac5c900d9 0x59403645c98dea) (w 0x1b6079806c82cb 0x1562079c659152d 0x17122acc5c30b76 0x1d7c3ca8af10a02)))) (q (q (q (w 0x196610183388a03 0x1bd608e811711b9 0xc741af82fb1e79 0x1ae446782629147) (w 0x11ec11042638c9a 0xb6445bc673116b 0x306c74e48b98716 0x38c83048bb9002)) (q (w 0x22e645c8a94918b 0x80c60284091145 0x1a3c54a4203840a 0x228e3af8bd28d1f) (w 0x3852463c8b90ead 0x1e1c54a48cd9b3a 0x1b94324864b152e 0xe5c6c482968f0f))) (q (q (w 0x217441786ef1572 0x242c47989051602 0x240c58e8bef1aa2 0x1ccc39c874f09b6) (w 0x10442d242978ebe 0x16ec2e185c50816 0x102e39a89ee872f 0x169600b801120e1)) (q (w 0x2a22417ced312dd 0x286242ec07b1be6 0x3ba455e48cf9a86 0x350c234888091bb) (w 0xe1c063828891c7 0x31e5bf88dd0f7e 0x23763bb81ed08d1 0x14ca296c52d1f91)))))) (q (q (q (q (q (w 0x1112472c3d5192e 0x1e8c28148eb87fa 0xbc41ed8e8e91df 0x2f21edc3bf039e) (w 0xf540f182c705a2 0x12dc24d87f883c7 0x242641886110cba 0x1bfc3fc872b1d39)) (q (w 0x20c425b84c100b2 0x15943078dc08ff3 0x2a2410d80f50082 0x1c4c7b040419062) (w 0xf061d983c08437 0x65c2b2c585153d 0x243602a8ca48c1f 0x3bca488ce852011))) (q (q (w 0x28fc35489f10fa2 0x2ddc6ee87a90c02 0x2c04209493f8f72 0x11ba209c7371746) (w 0x92c25b82bb0066 0x11ec1878ee90aae 0x25a237c3e11cca 0x3ac265409788fa)) (q (w 0x3a144ce44cb9d0a 0x39e43f3495b9512 0x261e2a98db31303 0x261c00c8ed9099d) (w 0x261e73c87fe899f 0x49470f85770af9 0x133c2a989c510a2 0x387c00d44cf9db2)))) (q (q (q (w 0x15de76c80c91642 0x363c0cb86bf1179 0x22f473c80f6917b 0x133e2a98577099e) (w 0x3a1407588510fcd 0x158c76c8553099e 0x11a448244cf8aa6 0x3841e485778e9e)) (q (w 0x25345a78b2890a3 0xc4473548bd863a 0x26a4532498b8fb6 0x181e0ec8606931b) (w 0x37b24c7c14d0fcd 0x11343d949af8e3e 0xbc4bd444d8f56 0x2a845f18a509377))) (q (q (w 0x29824e2cab11382 0x273e11789ad17c6 0x273c4eac4cf1481 0x290c4f186c4939f) (w 0x27144e78a93136a 0x27142c389ba938b 0x10462018411081a 0x8da4e2c6dd1b3d)) (q (w 0x1ce47e6423781f6 0x185e39c8616939f 0x30da152c7bb0549 0x20aa34fc4770d3e) (w 0x238a4ebc31d077a 0xd2481349db81b6 0x11ec3398ee9195a 0x12f4274861a93db))))) (q (q (q (q (w 0x1584137872b0982 0x1d64380822114fa 0x88654a89ed08f6 0x1f5c38e8ebd0435) (w 0x235410d44e987fe 0x1ae4380c8730fae 0x1f5a4f6c3ff1812 0x51a3ebc22d07fe)) (q (w 0x193435c852905de 0x2a7c45c8e38828f 0x8b438088e693df 0x2a540798a9c8e03) (w 0x3ce50686510c9e 0x162423d87111525 0x1f143648a9512d6 0x2a4a388ca9d14b2))) (q (q (w 0x1c444b585891f82 0x2a7452c87c50622 0x16242a28a928e23 0x1c245494a0b92d6) (w 0x1ccc2c48a951542 0xc54425890b0e9e 0xbfc68480f3152e 0x28345208e6713be)) (q (w 0x2a5422a87ee81e7 0x1f142c48a9302d6 0x2964388896b01e6 0x2140f540f3953a) (w 0x29644f780f314b2 0x389c8038d9281e7 0x2a820f5c1df20de 0x103c20d8a950a4a)))) (q (q (q (w 0x39544c881eb1366 0x9ac54f85891526 0x29043a28a9d13be 0x2b841778c0c83d7) (w 0x2a7c5638a4f12a2 0xf7457042ff95a2 0x1dea18aca1915b6 0x168423443dd8e3a)) (q (w 0x43c64344558792 0x14c46b14525845a 0x155c84580f68e13 0x11ec2b085690e56) (w 0x3bb400b47118cde 0x1acc238869f00fa 0x3d7c2ca872b0aaa 0x19bc23d81f90ac2))) (q (q (w 0x14bc41d469f8e22 0x11c42b0452f802e 0x11ec34f883103f2 0x14bc29d8d7e8e23) (w 0x1ebc395863e8a5f 0x11ec29787108a77 0x14be337869f0a76 0x14ba29dcf0112d5)) (q (w 0x161c505452f87c2 0x12641ad84bc8c7f 0x155c2aa838e86b7 0x15560318a82871f) (w 0x1dd234fc1af0e61 0x2ec43d6471180fa 0xa246ca87de8f5f 0x14b46de88ed098a))))))))) (q (q (q (q (q (q (q (q (w 0x26744a889bf07c2 0x7140e781bb155e 0x25e42978a6703a6 0x2a442f747c58362) (w 0x20ee03d8709002e 0xbbc10089190ddd 0x23cc41d8951020e 0x1abc497892b109a)) (q (w 0x1d7c5638a190d72 0x2b8c324865d0cee 0x158457a8d7f0e56 0x3a142ca85a71512) (w 0x6c456d847b0c06 0x2abc1f0852d099e 0x10f484b8ae10a5e 0x3032083c9790f8a))) (q (q (w 0x12e452782db090e 0x2b1c50c887b1332 0x216c032809d00f6 0x3dc54489090e22) (w 0x2a1c56d847b03f2 0x2a7c1f0852d15a2 0x14bc2338ae3099e 0x22cc32e84a48e23)) (q (w 0x3f94388800b2116 0x23b4397872b0aae 0x11ec2b085690c06 0xf8429684cf0362) (w 0x10f484b8ae1155e 0x25440d989bf0f8a 0x25e4083899d0386 0x6ce03d8708820f)))) (q (q (q (w 0x53c287885d0971 0x28629880a119ca 0x15842898a91071d 0x11ec0fc8ba90142) (w 0x7444a887c50362 0x71c4ce81bd137e 0x1f9a050c979020e 0x1fc03d81079752)) (q (w 0x2b847a88ac6829f 0x169c3e98ae30cba 0x180c4f08af51afe 0x207458e8585155e) (w 0x36c0788a89027e 0x2842978adb08f6 0x2a7c07f8ba900d2 0x11ec2b48979032e))) (q (q (w 0xd6c2b241bd937e 0x2ea477480f11512 0x14b428484b5155e 0x13444bc847b037a) (w 0x12d43598560837b 0x70e078837908f6 0x5cc16a84270dbd 0x175c57441738a36)) (q (w 0x361c32e8a9f02e6 0x25e4297847b096e 0x2a2424a80a50992 0x1540e180eb01e2) (w 0x3c46978a8904ae 0x11ec2b481bd01d6 0x300425d880082e7 0x2b8a0dec52f08f6))))) (q (q (q (q (w 0x180c57a85a71906 0x1aa45708585155e 0x12d456388670d26 0x11ec0de86490cba) (w 0x1640cb8a9f12f2 0x2b6c1778a8900fa 0x3c4697814f12a2 0x3ba41bc852f1752)) (q (w 0x53c53e8288829f 0x11ec452817308f6 0x5ce1df88e2829f 0xc741168805027d) (w 0x39cc5278ac70206 0xe4c17383730cba 0x15403e80571a5e 0x3d7c54f872f01b6))) (q (q (w 0x65c2b085690a26 0x1a4050847b1752 0xde42b441bd92f2 0x2aba0dec47b037a) (w 0x6f40a781e50c1e 0x65c54f414f92f2 0x208409f41bda11a 0xdd20e1c103045a)) (q (w 0x26fa0e8c843143e 0x2c2407f8ae30866 0x221440f88f3027e 0x18840e486931106) (w 0x2f241bb834907e6 0x7445338e650e56 0xbbc0e18a4f064e 0x15c563864912a2)))) (q (q (q (w 0x24243fc807b00aa 0xcc07b8d2f0fce 0x2b6c23d81f901b6 0x267403480a112f2) (w 0x14bc1f0852d029e 0x6f455784cf153e 0x3fe23d8a771dd2 0x1020a7ca2d0c39)) (q (w 0xf842968065045e 0x11ec0e88585155e 0xc9c3b3814f153e 0x14bc4bc80ff1086) (w 0x288c02042d583f2 0x11ec1f0852d045e 0xb5457480ff0a5e 0x210c3b3814f153e))) (q (q (w 0x1060fc8979064e 0x3b5c35f80ed0fcd 0x79c17f8ae285ab 0x2a1c5a486030f8e) (w 0x26bc1af42e7899e 0x22bc4558c3311aa 0xb9c1adc5a70aea 0x11c43458495002e)) (q (w 0x39940b287270a9a 0x19242438ac7045a 0x1fe425c89090206 0x14b44188a9f1ce6) (w 0x6f455783e1099e 0x1dd450c8041149e 0x14bc56d847b03f2 0x2f0a020c0ff12f2)))))) (q (q (q (q (q (w 0xff457189bf03ba 0x321c4a883f307fe 0x70c081822d00e6 0x18c02f82ed149e) (w 0x11c406d8a191962 0x192433b8ac70e5e 0x24247328ee902ca 0x20c454f87f90972)) (q (w 0x7e41f084cf0a5a 0x25e42978adb08f6 0x10453380ff0142 0x1040de8aae8083) (w 0x21fc4e58ae28083 0xd6a0b2c3f31762 0x293c1738103045a 0x7767078ac7143e))) (q (q (w 0xbb431c81650aa9 0x2b840ee8a670722 0x28641c7885b0d52 0x1254563899d0c42) (w 0x192433b84870dfe 0x153439583790692 0xc3c25c89090e5e 0xf842968e651dd2)) (q (w 0x65c54f81bd155e 0x2b6c23d81f90082 0x10607f89790a5e 0x59657083bf0629) (w 0x2dc57180ab05fd 0x299c0f28af5113a 0x1a4c15d805f02ca 0x13ac35486ad094a)))) (q (q (q (w 0x2a1c56d84c910ce 0x17e06d8a19090e 0x2b8c570823f149d 0x1f4c5998c951972) (w 0x10f40ef8457089a 0x1c9c5638aaf12f2 0x221481b8ae28157 0xbb40b288cf127e)) (q (w 0x1a4c0558a67077a 0x180c3008bdb0c42 0x144448887e712b6 0x17c1c784950a1e) (w 0x1cbc395855701b6 0x2b6c0fc8e651dd2 0x12e426780410142 0x19dc50c865d158e))) (q (q (w 0x2abc1f0852d0982 0x183c23d80ff0a5e 0xe4c1bc405f92f2 0x1c9c3948dc516a6) (w 0x2ae26783ca8143 0xd4a07fc7c30d9d 0x22429b4165842e 0x2ac1d141bd8dee)) (q (w 0x77639a8ed08157 0x20a419e80c50295 0x39f41fc8e1902de 0x2fdc493882d1eb6) (w 0x285446e891f1886 0x28341a28a071412 0xdc50986b91e26 0x1cdc4c280ab1432))))) (q (q (q (q (w 0xcf43759016818b 0x21ac20988d3088e 0x24bc49389291112 0x1d1c2de84890d5e) (w 0x85e39b86b90ebe 0xa0418f8e7d1651 0x3840628217098e 0x30c50286d10e6e)) (q (w 0x282450a8985038a 0x28343a38345140e 0x284c35c875f1e26 0x30e0558a19006e) (w 0x18ac201848b0291 0x234c22084470dd6 0x249c49488890826 0x1c7c35c8747125e))) (q (q (w 0x31639b833d063e 0x281c6148e8b066d 0x1d7c0558a19068a 0x31470c880c8293) (w 0x28540a486970d2a 0x85c0b085f11412 0xd145038f13141a 0x2ac50c80371426)) (q (w 0x39f44908c7c818b 0xa0639b875f10d6 0x100c0a48e191b6d 0x11a45fb831f124e) (w 0x1cdc10b80c5067a 0xdc50986b90502 0xd145038f13141a 0x285450480ab1432)))) (q (q (q (w 0x158c46f824a818b 0x24ea0a4c595138e 0x36c06281cf1d16 0x281c1ab86d10292) (w 0x30c0ec8603068a 0x3160558a190312 0x17fc15188ed071d 0x314502838d01ae)) (q (w 0x281c3ac80c303b2 0x1b943af8189068a 0x286401b8a130d72 0x2862061c95f0156) (w 0x30e06180ab0742 0x31605581951431 0x285c05588751431 0x92c30140c38186))) (q (q (w 0x237c2ca81d90bfe 0x30c22581ed077e 0x28641a28a07138e 0x14b2061c7770156) (w 0x31406bc60109e2 0x30c50e87bf006e 0xb02061c0ab1432 0x2ac50c80c3034a)) (q (w 0x2ac0d28a188187 0x7c43df8a1c818b 0x3a2c2a381ed0c02 0xd1450380371426) (w 0x1efc06b41499436 0x52419b8d19143a 0xdc50b80c51436 0x3c4c5068345140e))))))) (q (q (q (q (q (q (w 0x30c4d380ab1432 0x2ac50c81950362 0x150421f40c592be 0x18d422083370896) (w 0x18ec4978889080a 0x281c50d8f13141a 0x35e0558a19068a 0x285c06b81bf1f49)) (q (w 0x1efc3ea8389143a 0x31430186050f96 0x2ac50c8345140e 0x257c1ca80c3134e) (w 0x257c47c83948187 0x28440558a190ce6 0x35e1898268818b 0x28440558ed31431))) (q (q (w 0x17e433984348293 0x3140ad8a0f0292 0x284406180ab1432 0xcec14d86ee8157) (w 0x58a061c3bb05d2 0x8642cd40c580a6 0x56e1d88d5e8293 0x61a0b1c4031f01)) (q (w 0x86a0cac08901de 0x6963a08d890566 0x13e602804f162d 0x1e32052c0a500cd) (w 0x50a0f6c7cf07d6 0x22d20a1c7bf070e 0xf43de8ac120ba 0x1f4c551802f15c6)))) (q (q (q (w 0x113c57a4217899e 0x38b43d4852d16ee 0x155c1b2847084d3 0x3bf45bf8b670576) (w 0x330c3d4842513e2 0x2ddc72c86431662 0x9a43b487d313f2 0xd343258a7a84d3)) (q (w 0x190c59883af1d8a 0x277c0798b771cb2 0x85c134802f087a 0x1e741444217899e) (w 0x15c2134d06f1c4e 0x193435c8701081e 0xd1413587bd12e2 0xbc4bc8037007a))) (q (q (w 0x85c3e985f112d6 0x3434e4281899e 0x24bc0398a4a801b 0x103c0f3879712a2) (w 0x425c08189e10b82 0x17c454f89f1211e 0xa0410b8745087a 0x11d43b5875d099e)) (q (w 0x1ddc58187731ade 0x19d4393856301b6 0x133c12f80ab0fa6 0x1f4c3b98d6f08f6) (w 0x3f0428a80168537 0x96c188846d1676 0x11d423d829b09be 0x19d46b7876b0aba))))) (q (q (q (q (w 0x1f4c21e8773101e 0xa6e1888fc084b7 0x133c01e825f1579 0xa8c33b846e8547) (w 0x1f4c4f081e503f2 0xf843fe42a384b6 0x14b4323860a8567 0x1faa173c7d306d2)) (q (w 0x642278cc305a6 0x1dac2b180f70f12 0xa6c2f7838f012e 0x3a6433e898b0622) (w 0xf8c2a28e551702 0xa8c15982e71676 0x133c10b878f0fa6 0xbc55e401984b6))) (q (q (w 0xd5c372826b03d6 0x133c14082170fa6 0x407455a409784b6 0x2a544db8139081e) (w 0xb9c369902f0b4e 0x1f4c21e8097131a 0x133c14082170f1e 0x6600c80ab04b6)) (q (w 0x1b4c751886301ed 0xacc39385570496 0x7e473283e11dd2 0x663e9825b0032) (w 0x25e43f870d1f4d 0x1da4816871b0f11 0x2c7415e8c048273 0x7ae206874515f6)))) (q (q (q (w 0x25dc4bd83bf1a85 0x74c646421792ca 0x29944bb8aad15ba 0x155c708881a8497) (w 0xa0c47a86cb03de 0xc9c281836f0482 0x1e8c1b741ef8422 0x157c4b7425b864e)) (q (w 0xdba14dcefb0503 0x154105871504e6 0x25740f783731762 0x39fa0f7c241064e) (w 0x3d4426d8f4d0806 0x240c58e86b91556 0x1d7c4828b010b16 0xa06140897084e7))) (q (q (w 0x1b9414d874f04e6 0x25f439c897312ce 0x25ba14dc73312ca 0xace4bb82a38a5e) (w 0xa6e017897b0536 0xa6c4b58283172d 0xaf614d896b1c76 0x2f1458e821b1a0d)) (q (w 0x65c4b542e78d72 0x1f344bc802f05ff 0xc4c355878c8627 0x10744ae8cc31f86) (w 0x354055431392de 0x3f3c82680aa81ab 0x24a45dc852f12ee 0x25e439c85b515e2)))))) (q (q (q (q (q (w 0x158218ac97d006e 0x25ac2a98be707a2 0x33547a985a70b82 0xdc4bc897d1f9e) (w 0xcdc3728084866f 0xdc4bc831512da 0x25dc77d8f2a862b 0x25c44fa89790a5e)) (q (w 0xc4c4bd896f062a 0xfcc20e841f12b2 0x35d219bc42112fa 0xec498876d0a52) (w 0x23cc3a68efb0fba 0x25b42da8af11256 0x25dc35c874112f6 0x25e201dc97112fa))) (q (q (w 0xdfc107803b1e2e 0x78465684588077 0xe04826897883c3 0x51c4988d1d03c2) (w 0x25744bb803b0156 0x24a45dc8bdf12ae 0x25ec4b685b515e2 0x14bc4be89710e82)) (q (w 0x16d45ef89571882 0x25c43a0833712da 0xfcc4b78843062a 0x25747e18417083a) (w 0x107c4ac842112fa 0x25aa01dc31312f6 0x33520a3c29b08b6 0x7864b78efb1bfe)))) (q (q (q (w 0x1d3c35c858f0501 0xacc37281e11aa2 0xfcc4b3878f0e72 0x78601d89650e66) (w 0x2f9a140c1b100d9 0x4054743829d145a 0xfcc80880ab009a 0x157c37281e112fa)) (q (w 0xcf2026c03b12ca 0x2ee43a7871718c6 0x13444088831746 0x157c1df87330aa6) (w 0x1364b7803b12ca 0x222480881990155 0x25ac39e874f121e 0x25bc2af8611009a))) (q (q (w 0xec4b2873307e6 0x25740f0897d1762 0x2ac10782dc809b 0x25745d883f32022) (w 0x243c44481e112fa 0x1344b8873b0e9e 0x66601d89650e66 0xdec1f381ef0505)) (q (w 0x18da0f7c79f0d96 0x2a6c1d783c319ce 0x66410c81ef0156 0x25f45d8874d07e6) (w 0x243c444895d03c2 0x1344b8873b0e9e 0x25bc01d89650e66 0x1363cf80aa8077))))) (q (q (q (q (w 0x25bc77d82b119a9 0x25f45d886e50076 0xee159895d03c2 0x40320ccc7331e51) (w 0x7864bb89311a0a 0x7be18e80e103b9 0x2112107d03d1101 0x4cc46b429d85ce)) (q (w 0x211410d8c03182e 0x1ae417387d710fe 0x1d2454e864d05da 0xffc4b58037152e) (w 0x19ec699413384ae 0x1f3446342b18156 0x641178a4085bb 0xc566568a948627))) (q (q (w 0x2a5219bc8b71529 0xd165518b450ce6 0xc5618a833706f9 0x2a5c11681330689) (w 0xc5452080ab006e 0x4ce16e8a591b56 0x88216ec2131b95 0x2a52099c1330cfe)) (q (w 0x1f946c842218a5e 0x2aa0dec1bd11ca 0x210c0a7427d84fa 0xc56396834e829f) (w 0xeb2109c2130155 0x1a4c27943298652 0xd16394834e866f 0x4b6326822d0259)))) (q (q (q (w 0x398a1a4c05f1579 0x3e421a9c7c1191e 0x1ae43268f5110ee 0xd962de840686b7) (w 0xe265d18c631c51 0xe561e485a10d61 0x64a13cc2790155 0x34ea1d0c5e30bba)) (q (w 0x12642a98ed903fe 0x6a404e8ffc83ff 0x10447e643a3835a 0xb2e26e82ca875b) (w 0x302024c049178d 0x8ec1ea40298052 0xdec1938f8b06de 0x22401a8e4e8183))) (q (q (w 0x16cc2db88f50a66 0xd9c1b78783022e 0x10cc193837d06c6 0xb1c30c80b48797) (w 0x224299809f0476 0x1e0c47a84ab0d46 0x2d4c1b7811d022e 0x94a1e8c433064e)) (q (w 0x30d40d68285013a 0x1f92203c4330bca 0xb1c05d87ad0a86 0x284036809f05a6) (w 0x101c4b5802f0143 0xeac1e98f07011e 0x10cc4ae832706ee 0x1b6c224441792f2)))))))) (q (q (q (q (q (q (w 0x112220fcc49198e 0xbc6248e71037a 0x25ac3c188f50112 0x105c090811d022e) (w 0xf2c4bc83d106f6 0x754381893120c6 0x25740d885f1039a 0x204472b41bd887a)) (q (w 0x25ba1e5c327079a 0x45c47a80f5174a 0x20641bb43d1823a 0x176421983d10e96) (w 0x6f44b681b1064e 0x1be40e081e287a3 0x99410080690c6e 0x1f0c4bb82ed04c2))) (q (q (w 0x257444d87b10ede 0x70611280ab087a 0x3c1c0f1c541095d 0x21340e085cb0baa) (w 0x1ccc835874f121e 0xa1416982d10e76 0x2fb4734825312f2 0x25c4193835706ee)) (q (w 0x25e41be83728383 0x704218803b04a6 0x7064ab83270f06 0x166c1be829f1a55) (w 0xec1f3808d12f2 0x1eca130c3271762 0x5c51281850b32 0xc3429a85410dc2)))) (q (q (q (w 0x15c0468d0d016e 0x301c00b429f80ba 0x5a186c0ff0a96 0xc5c37c80bd0a6a) (w 0xa441948157061a 0x91c1ea829f184a 0x9841bb805700ba 0x10f44ae83270382)) (q (w 0x14d422f415792ae 0x226a0e0c6f9017a 0x289414282cd0b32 0x15040368181160e) (w 0x2ce1bc80130166 0x146c44d876f002d 0x28941c28317059a 0x2cc05b808d011e))) (q (q (w 0x154059c3790382 0x2574031c05b00c6 0x24c40ab8957087a 0x6d43c78eab037e) (w 0x6f44b683d112b2 0xf9c64b40b78362 0x10dc22d8c948303 0x25b40d88157016e)) (q (w 0x255c0de878f1d56 0x25640df8931036a 0x34419440b787a2 0x13b41a2829111ea) (w 0x138c060823b0302 0x255c3c187a304b6 0x82c413415786f6 0x1e41b78bb1060a))))) (q (q (q (q (w 0x2dc1bd81570482 0x25640da81bf1262 0x25740d8832707a2 0x1d2c04f8f8480f3) (w 0x3db42ec8433035a 0xc9c1ab827112fe 0x7140dd878f0362 0x1a467040b780f2)) (q (w 0x243c176884d04ca 0x1f0c399874f137a 0x55e6a687b11382 0x172c2ea81e30b49) (w 0x26fc327873b02ae 0x10c416882d306ce 0x2ac11282531cd2 0x55e1938f6b1372))) (q (q (w 0x2ec404684310501 0xddc49a81bb134a 0x3dac49a81b102ae 0x1e40dd8327016e) (w 0x10c4046806c82af 0x3dac4d2806d9762 0x17405941bd864e 0x6f41bb855500ae)) (q (w 0x3dac49a89a502ae 0x6ec0d8843d064e 0x26c202ec0b700f2 0x1e8c12084ab01d2) (w 0x2d4c84c83730bd6 0x2dc02e837b0e96 0x17603c81bb064e 0x64c1e7808f0141)))) (q (q (q (w 0xf4c3a58407155e 0x10cc73a83ab06ce 0x264c4f18947136a 0x6c421e832700ba) (w 0x7140dd81d3039e 0x1fc05a405d80f2 0x4747348253013e 0x1ec203fcfcb0112)) (q (w 0x107c37b82cd0fca 0xc9c1b7837d01de 0xf540b240a18866 0xf3c73880a10a66) (w 0x1fc1b7837d155e 0x3bc21989e3064e 0x1fe0908fcb0112 0x1fc1bd80c109d9))) (q (q (w 0x251c4da8fcb0866 0x1174008407f9326 0x17643e180ff0c0e 0x22fc29686028023) (w 0x47408b87e70022 0x71402e807f0bb2 0x1e40e781d30376 0x46219843d0362)) (q (w 0x3ab42d285d51c91 0x344c06880d313d2 0x26940318c951362 0x196c11d825a80c7) (w 0xc9c031837b06f2 0x24d422d89a5087a 0x71402e807f0022 0x1e40e781d30376)))))) (q (q (q (q (w 0x17a2008c43d0362 0x25fc090899109de 0x71402e807f0022 0x1e40e781d30376) (w 0x2652008c1b1087a 0x25bc008855f038a 0x3a1402ec0110abe 0x10cc12c81170fce)) (q (w 0x26ca031c011064e 0x6ec4df80798b0e 0x25bc0318011006e 0x256203fc0110abe) (w 0x255a050c1c5036a 0x199a059c0a11d06 0x157c19383e507aa 0x127414440b591de))) (q (q (w 0x1b5c3d9876f0d1a 0x2d41b6819507aa 0x24c01d8181016b 0x23d475587831262) (w 0x6ec0df895d12f2 0x4401b878f0362 0x48c08d85d10be2 0x18c03f80b30142)) (q (w 0x6045d880b48143 0x26c449a80ef0126 0x2cc0508959134a 0x1fc2e8811b0246) (w 0x18e00881b100c6 0x1c0c4da81bb12d9 0x2aba049c12100ff 0x24c01b81d313a6)))) (w 0x25e2050c01100c6 0x4401b80a10a76 0x31c0630126 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1491011),(4,3456776133339973017135667135255494038388785156),(6,100066162565253),(7,1148524020670759033),(8,9408875406115842981921),(11,119860593524871),(12,139103321989175),(13,119860593524883),(14,702641815212294172),(17,10920940892388331790341),(19,1315075283132653581),(20,1365185175439756402694),(23,16979533911),(24,7674638256168252850309),(27,2040039),(29,860288142531305496),(30,16711950505),(31,17047003262),(32,136354810757172),(34,139103723774005),(35,37783433354930146722947097),(36,3300910481552998296393927656567620767825862692),(37,136901614182452),(38,1031427681042202664),(39,11437512784544503603207),(40,108203214755541699262603271),(46,9408663722089949593633),(47,16644874360),(48,8560329701575210754183),(49,9408663719341170524193),(50,114362363994247),(54,631407152995668540830442987572),(60,963857189796298777),(63,123155906043937),(66,1013416031312355440),(67,1207024624592855044),(74,515044717463179285298995593348),(75,11843381716801947181111),(76,1052282282320960853229552525329),(77,421967749017621098016838501415330152333316),(81,828762940978290711),(82,62569216823395208158838919),(83,68009715161149554038136982),(84,1139516820878729328),(85,1376296),(86,292173496529775496914872295446),(88,1026908136752160909),(89,86871888109601),(92,262462633466165444101101944862),(96,7010614028955859263540),(97,61150735075500300195430143892107182125),(98,262464748901864310168371920935),(99,1148549861475516536),(101,1153060609606942930),(106,136892821864472),(107,1416267480898620951481996684608635774309703702),(108,34894767858756870447681650797276955995298635137068),(116,86321663205428),(118,10000425012),(119,86321663090740),(121,1148535560240545856),(122,10000310324),(123,702643465285042229),(130,532377692803725957057456037941),(131,125904618569860),(132,38388006945207401125904416),(133,1026943325017047199),(134,885524789128048197636),(137,89464680079549716725309476),(148,117659959279767),(149,1148554809277931665),(150,314474553079777626238512078879),(153,139104932773974),(156,5192928284428276736184850930958389),(160,11806488200064943775769),(161,1148554810285105374),(162,2150128559605231334346751075393563),(163,76773873919498308653842456),(164,9187509976388399898676),(167,69218936142184559628288052),(170,77077101642720226835669124),(172,96718677764131256136867865),(173,11363716802699946532884),(174,981889732597473426),(175,945899833727092297571810943031),(177,14093884491595489222703),(178,6936777507566152359988),(179,51512290927688938728386912515430735925),(180,633902378470199082675871146036),(181,140203907621086),(184,703187724824897537175839735820),(185,309519165370242854677112946708),(186,9408956492909435781240),(187,1875989),(190,70126220901793329763860616),(191,56825417196149820548546612),(200,14093884489946423287870),(201,1008926177124515936),(202,6936696433976565342260),(203,1876183),(204,309521584181288422752305537053),(205,117655865139286),(206,118211594043526),(207,111225344864159681416273961),(209,7748766872050815147554488925798470),(210,945894393560854487196821233711),(213,125359358664729),(215,12013690932),(217,113812608000135),(220,1135044009657335833),(225,17282053248811273806551123588829839368),(228,11806208975237504278545),(229,702640713216827416),(232,69218124440399974285623348),(238,93091752515155400356765716),(240,911196409776374506444713959448),(245,15237582629110666403887),(246,9335137998564702265396),(247,93091752515156500069720089),(248,314474553079777614144219635737),(249,13872496543863466237993),(250,14352044306644888641580),(251,76171182117838041390915780),(252,163),(254,101166008926236),(255,1139532765945454754),(257,421971238869983576702597875999341021536281),(259,1315075283132653572),(260,1315079681447600132),(263,11843345687452890603540),(264,100616656429108),(265,125905154768936),(267,792357796324580973222295765016),(268,125905692565556),(269,13208422760010325221414),(270,774711505958502453),(271,68915560921586090655121460),(272,16174989398),(273,1026915284114505781),(279,139103321989303),(280,70622499146272975151635090492348579887),(282,262474421489161483201370275844),(283,51513548157273642575244132079219400710),(284,10847144912193109417990),(286,981897982155915292),(287,314474553079777608646191734809),(293,792357796324725164831194652720),(295,819750800968704134),(296,1035927981531660455),(297,1035923583082487942),(298,1035927981128999046),(300,8523251546600273862791),(302,7181353014),(303,139103523487865),(305,2576158207668988368353941480833032),(307,257509664014224383754369138696),(308,140752589160607),(309,16711688304),(310,1818839),(312,702640711069343769),(313,4203863354136999344627708879717314243802447937),(316,8560118003803140194344),(318,8560118009300698333224),(319,1000352270494138392211066626080),(321,81922609283096),(324,14631420108),(326,1157563659545469103),(327,77078319244940828349309135),(328,102266259734690),(330,96725429056282854917644313),(331,2576175541247758991868556340953154),(332,14020088509750529368109),(333,76773873919478515162841112),(334,89767428088344877858275366),(337,1974296),(338,9408978994412817670317),(339,13208949690512576405571),(340,9445881510652964102334),(344,139104932995112),(345,917528),(348,108203214755541697383882799),(349,85771907293237),(350,9371810781186341896216),(351,1153045214564720797),(352,138555177050236),(353,108203214782563847118413862),(354,38388006882151508784439321),(357,172883881487317051625025712916627483803678),(362,125908510883892),(363,314471831225602389870454767636),(364,136902151184436),(366,75264081708555524902273076),(368,314470018906806646047871598609),(370,14610298723676822274079),(371,124826276857169123924754470),(378,277330607474187983474303238160),(380,96718751479049958212427805),(381,93696437024583479422476329),(383,15368634392),(389,1031448024625463456),(391,1044961022732157064),(393,1139534415145738326),(394,1022420481855356980),(396,631421963886624947013768462493),(397,1044962122311270535),(401,5172608729671458850694393765396642),(402,1396163716931960851),(403,12282388532),(405,314474553079777631738687561757),(408,1144052860663316669),(409,837769598262722613),(410,118209781334044),(411,936861435589394541),(412,1387141674136010772),(416,19275672069133640936976286897315938316),(417,3137905),(419,103916265185332),(420,2031736),(421,76473265985268412507660340),(422,1139537163924217958),(423,846777896961998900),(424,828760198978109492),(425,631424683859038618785756233888),(426,846777896022474804),(428,1396149973036613654),(429,314474553079777630087809523753),(430,8782575547291691768124030245576745),(432,11437512780696078565398),(433,1121500773101920308),(434,1416241615782932048582867976830120821545877548),(435,1121500773102043188),(436,1153060608935755995),(437,139104932896993),(444,10537312308),(445,101717107875892),(446,136901614297140),(451,9445881520549575532763),(452,15385530382119017570357),(454,864792845495894069),(455,14161658060),(457,1116998273120665653),(458,14020088505352818434077),(459,34712080154090341327987238398079206686231716421663),(461,2576175538829833561149505236582446),(462,38387453493340096380002329),(463,140754200428656),(464,8265145765949974241376),(465,41210571034729980558852987841370161272),(466,123709689569415),(467,1157563659545428159),(468,1148524020133707828),(469,77077101530108795473338518),(470,7748194942846118547145597597253679),(476,14020088509750529450013),(480,15089999660526313381934),(485,41875347296860095731911220940059484212),(486,846777896961876020),(487,1139533865389334624),(489,77076658808251026444042385),(490,851275997957562420),(491,1139514621251829812),(492,9335178530957926088861),(493,2535588436701712204813492971274257),(494,14020088509751603200051),(495,11363685274753373151252),(496,1876187),(497,132506252222623),(499,103915459944500),(500,139100905906228),(501,139100905775156),(503,62870046294216368882516103),(504,14094147717),(517,314473343821745462803484106781),(520,4686031507602916499503),(521,126035128867268016761905172),(522,311992928758686608703401328670),(524,9445881515601102069975),(525,2535600817611565187643751281172505),(529,2576165636820861038088427181686846),(533,125908510998661),(534,37783433282871452972195881),(539,86320656449560),(540,10537312390),(541,138555176222816),(545,2576145825245948775514051426254880),(552,38388006895662307666550809),(553,1153061707440677054),(554,15385147560757058314260),(557,14429691956),(561,7748766872050815134043690043424806),(562,14899929286),(563,140202833617055),(564,15385147558008749203476),(565,26374619235),(566,887298196832829572),(567,8560320698221830832181),(568,950348591616016516),(569,287221736446438968159098896404),(572,72845455256526777952116878),(575,1121499673590276148),(577,77077359874610465344946338),(578,10537189508),(582,1468220762757849094),(583,1468229558850871302),(585,37782510824075525559132180),(591,1080987063388135449),(592,1040455772629491847),(593,1148557009912316066),(594,1035945575865442438),(595,68177841971287),(598,106389051208812818512216095),(600,14026965129),(609,11437553318590417379350),(610,1148541613997547677),(613,923326994590113926),(615,1843415),(617,14020097521897922011165),(618,7564011834922329342097),(619,940927521831035346569444827156),(620,1139542662422175796),(621,933444573054567718107344601165),(625,855785096552300596),(626,126034501605920164077404172),(627,1139537164662710374),(628,38387453524891682856165414),(631,1148554809278128180),(634,1613848),(635,1468229559052197894),(636,13577312602189103489072),(637,13577312604388730724400),(638,886400735498763035597200941135),(640,4259615217133325877717608864581077478777798686),(642,2150098845719558045365482201071620),(643,9224385467181551575197),(646,549700692145365843257385468049),(649,1286278),(658,2089303610390289922561633939619871),(662,15101280465),(663,1974501),(665,77075441242078467832651828),(669,123159664599064),(676,1044962122311172231),(680,1801489334743490578),(684,314468810017930061362114166815),(687,127008962437172),(694,1148557008301301812),(695,1052282282689999326292407148585),(699,2535600817613557656701536076996628),(704,846777897297674292),(710,4686022490505305563183),(712,14093884498194371043399),(713,1017936126030790834),(714,1286291),(715,15503909014),(717,1121499673590530100),(724,8338914727846705537171),(727,6789226065278165745716),(729,1121496923536261172),(731,828760199582089268),(732,122407650373614628820762655),(738,2150173131189928875084353894891550),(739,623979815286658157105034461236),(740,743183008891191348),(743,1121498024322269208),(751,633902378470018916152197267508),(758,1044962122243743889),(762,14429692038),(765,828762948495392820),(766,8449437545956878884916),(777,314474553411841525468658655257),(779,115457101795697490986917919),(793,63144577356414825140697486813760495636),(794,38387453448309597328900127),(795,74960485212600413229056052),(796,11806479192864883712025),(798,1044949475913932933),(799,1085485171967205401),(809,122060220588179),(811,8412152194057900466201),(812,11363464594522804396052),(813,6789203555527171481652),(816,81922609283100),(817,7121271975399778410631),(820,8449437548707335872564),(822,828760199246544948),(824,93091900341310668878880793),(835,314474552821352054828417941533),(839,1153058408167309398),(840,140204713058509),(844,122060220391571),(845,4575283464424686731308),(847,1126024165750628404),(848,1139534965237276850),(855,14093884496544566927454),(858,2576153250165031459983562138394644),(861,279808000370424893023302664236),(862,886400735609443500039457857577),(863,14429495348),(866,118209782235295),(867,311994441502579288907440308268),(870,11363757335096324431892),(872,136904768413748),(874,828762947757178932),(878,9372026984762030350542),(880,1080995317645164718),(881,1144046262788145326),(890,7896030709700805820502),(893,945865334027501620),(894,140754468184116),(895,896305396288897076),(896,314470019275912664308439752745),(897,86867928686625),(899,15033999456),(913,1143976435209003075),(936,11437373169107428777991),(938,9371774752391269875764),(946,869296436532379672),(947,1031425481684066356),(952,123158187925568),(959,7932987261437885997188),(960,20771641885506934479092479140827562013),(961,671110015247155224),(962,105016045478050),(963,76170222760986037715804246),(972,475426708082676179631124676660),(973,1445725306757038142),(974,140752589529248),(976,255035295425001063863829135382),(978,139100570230836),(979,9335083923479846879284),(980,140204712927451),(983,77380661420844620061180066),(987,1148557009375445154),(996,76471347316676822992912408),(1000,7084410015748688412725),(1003,314473646274736963220765335593),(1011,9798992004),(1012,122060220391581),(1014,1787965337157812228),(1015,9408852910117939150934),(1016,1751958533056086060),(1017,1823994134176776196),(1018,3318039),(1019,1139466786656657432),(1020,8560320688878263746612),(1021,1769972931565568044),(1022,9445872502353727963189),(1023,702644564997996597),(1025,11843318661460032880688),(1028,3318025),(1031,1204276),(1032,1135012671898640540),(1034,140202431144086),(1035,118211594215559),(1039,3449113),(1041,3514649),(1042,3547417),(1044,3318043),(1045,292173496603584993957834391574),(1046,3514653),(1047,17181909016),(1048,13154541620),(1049,1148524020133584948),(1051,3164365417335621246404594833367072),(1052,3252517),(1054,3186983),(1055,262474118076930293647676858374),(1056,3252519),(1059,262463237855265752723526688774),(1060,3449129),(1062,3547433),(1063,14020390255875379257397),(1064,2535600817613557656701535607037977),(1065,1783483730447679532),(1066,1787978535861379090),(1067,1819512527466643500),(1068,1842030525603495980),(1074,15532901661179784798246),(1077,3547445),(1078,8449455563653923258420),(1080,3137847),(1082,16712081633),(1084,1711436585663029340),(1086,1008892084880941089),(1091,9334773163559008436276),(1092,3547457),(1093,1153060608466002139),(1095,3318087),(1097,27381252195),(1098,126035018231867610875183154),(1099,1013430326641557663),(1100,130568490055422470280331314),(1103,3285353),(1104,3318097),(1105,38388006895661207953580057),(1106,1859780),(1107,3383639),(1108,11400231966485950660616),(1110,96718751551107551914565649),(1112,292173496529775496914805170198),(1113,13960265861),(1116,1121513967912951894),(1117,762641190346958612561259831346),(1118,38388006706510022328950809),(1121,1071984270166999175),(1122,93091567993669817861349381),(1124,933442456770242035414397665302),(1125,17047412862),(1126,285874654246197664560489668891078569840937376002752516),(1130,3481959),(1131,108505778314892924187762710),(1136,11843381719552337100862),(1137,2535581002713029497046704324870164),(1138,5172445301032246639096944953270324),(1139,11437445230550093045801),(1140,8620598554945877501520764572459049),(1141,11806208971389683367967),(1144,2194621922925911223719463556997246591612496477750804234244),(1145,3481969),(1146,80273342496792),(1148,139104932921569),(1149,1008886589873487968),(1150,138553498501241),(1151,657604719426961424),(1152,14093884496544365289527),(1155,138546787393623),(1158,118210788663431),(1161,314473344264642967556124303385),(1163,1135024762164027417),(1165,11474446838078146199614),(1166,9298280541413594202260),(1167,15790975927630359339028),(1169,26296534923593984560586777),(1170,299617157098853693286259228704),(1174,13577925166514477817921),(1178,711647910324084761),(1179,16845930644),(1180,10872848518),(1182,138546787590241),(1184,17181909233),(1185,1134992872366907445),(1190,11437553313092724842521),(1200,4888610422728648514998616997470353),(1204,419247152002633912475140212974033521770502),(1210,89464347858003058472853512),(1216,14094057606),(1219,945841693789429813),(1222,16107044928),(1223,716158662817661060),(1233,139104932602039),(1236,16107708528),(1240,711649014467035166),(1245,68177841807384),(1250,9372026980363983839438),(1252,13872496543863466238055),(1253,124826276857169123924820030),(1254,13245334269153927553118),(1255,115457101795697490987040815),(1256,11400619292548458135574),(1258,123707272642614),(1259,292173496603562474858977927190),(1260,1080994217999245484),(1261,3022388550109469136026666650640416),(1262,1148557009375518910),(1264,140752589545632),(1266,140204444229815),(1267,15369691157),(1269,287221736446443472858439221268),(1270,314470925970277376929588224038),(1273,13208440776058102145091),(1274,136904298733751),(1275,14093884489946423025695),(1277,11437373174605322534943),(1278,15504023589),(1279,1441187618040832017),(1280,8855405520568055570473),(1281,100617327526020),(1295,106115288719412),(1296,1032478869355459468289835966483),(1297,936856484767137927),(1298,1148541615004549255),(1300,16107888752),(1301,131956495745110),(1302,118209782145156),(1303,702630265440608280),(1304,314474553374993096960435986461),(1306,126458199482487),(1308,855785096552194183),(1311,140754603188397),(1323,1148557008704381135),(1329,118203875909655),(1335,1153060609539834004),(1341,4464580473187998277652),(1342,1794244),(1343,136904567292102),(1344,299617157098853693286393544736),(1346,299617156655956188533887336477),(1348,1116972980930379896),(1349,68177841807427),(1350,314473344264642967556929617951),(1352,7563885733583007129735),(1357,11806425149670295044137),(1385,1711436585125765173),(1388,1040455223410835663),(1404,11806479219254303629329),(1405,3383607),(1406,950363987329343654),(1408,3416445),(1410,108206203191135883687157858),(1412,111225861386506744732450857),(1413,11806479192864413949969),(1414,38388006967746290789048373),(1417,2056340),(1418,11363757328497979400217),(1419,11437512784544503603222),(1420,314470925933311831188131192863),(1421,38387564200847577683779625),(1422,3383679),(1428,11363757328498918924313),(1429,140204713124076),(1431,1157562001754161216),(1435,1157565308677881920),(1438,140204713124028),(1442,140204713124072),(1445,3121461),(1446,111225640025578959729721392),(1448,314470925933343350887830331423),(1450,15637348376),(1452,11363757328498919055401),(1453,86867257516055),(1454,127008962699430),(1457,833231906056503320),(1459,1720525),(1461,122060220391559),(1462,140202162249863),(1463,14093884496543291547703),(1467,140204712927420),(1468,2629943),(1469,136905372737720),(1470,13758783636),(1471,1679508),(1473,11363739315200122454036),(1477,262470492037476332793191841836),(1479,968383332164452484),(1483,1761428),(1484,9408852893621573304462),(1488,105015844151461),(1489,3416373),(1491,118211594150023),(1492,15369216147),(1493,13758603411),(1495,4685909879623765975069),(1497,1724914395571945504),(1498,287221736372624968617094840352),(1499,1139547607203840024),(1500,3449209),(1506,3383655),(1508,950360688727212182),(1510,72846562326919316090921136),(1511,314474553079777614144353992736),(1512,215421214167891416914290016281),(1514,7748766872050962707996279720042534),(1515,11400650854583918886972),(1521,123709488029855),(1522,11843332145867213127700),(1523,14899929238),(1524,2576175539735826751410799137669158),(1525,11363716799950899028004),(1528,14899929223),(1533,2576123542324171682469133957726216),(1534,17114521807),(1537,11806488200064608370720),(1538,11437512784544503603238),(1540,11437553318590417379366),(1548,14020097521899197399100),(1550,4686035998006323879967),(1551,287221736446443471758726299680),(1552,287221736446443471758726266900),(1554,1148555905367113890),(1556,37783433354935644281241632),(1557,1085495067438268552),(1558,824256599484973119),(1559,4503148070659668846165739286274198),(1561,3547447),(1569,37783212016539602115731488),(1570,1157565308677881968),(1571,89464680084040121072164881),(1572,140202430685341),(1582,127558718431395),(1583,11437373174605322436639),(1584,968375087236694163),(1588,1044961022799282309),(1589,37783470270965980770877486),(1590,136904298733752),(1593,137454121574547),(1594,100615985537171),(1596,8080520668986331078804),(1598,14020088513050473570349),(1599,11806208974137992618001),(1602,1139547610292166844),(1604,1144019871287582878),(1608,1044962122512515238),(1612,1148555359034024095),(1615,127008694296791),(1616,118210788761747),(1617,118210789040275),(1618,14430027926),(1619,9408965501208202059959),(1620,86321663098932),(1622,16711983288),(1623,72845455265533977341075596),(1631,103367511432038388318232598),(1632,517249969260299925194123394567616422330397),(1636,8523251547150365376687),(1637,999917325649092740),(1639,9408708773487305965734),(1644,140204444549313),(1647,8523224525002509566087),(1655,1153045214563803169),(1660,7261734054629726861080875672330310),(1661,1008926177124458592),(1662,314474553079777614144354091049),(1666,1080943078694789144),(1670,6494006103054195196039),(1672,77380661335251488196714671),(1674,9445872513900076630226),(1675,14093884498194169970750),(1676,38388006850631808615448607),(1677,1035953266741813289),(1680,1085495067304034440),(1681,16711606441),(1684,4543700508048247943509575008264255),(1688,1000352269977598010409483690016),(1693,981902929958592674),(1694,14647012062339038109700),(1695,123314603042287727034376258),(1697,11806425149670160670752),(1698,11806479192865823432752),(1699,1139547611030364308),(1701,7932901679850289528979),(1705,8301967182756440096913),(1706,1117018059497611305),(1709,1026918033095172228),(1711,11363716799951167463444),(1716,9150589481488032718968),(1717,118211594543263),(1719,140754468503740),(1721,269902968640626434001976442908),(1724,6383334645262242160775),(1726,93696104730988573316341785),(1727,127557309071495),(1729,14020088509750529458235),(1731,74961333834901890245099640),(1732,14093884496544902029359),(1733,124826276857168573564903465),(1737,981902380337037398),(1739,11437841578103627202598),(1741,1720444884563615838),(1742,1720444884026351671),(1743,130857387729111),(1744,122408425186410819356295234),(1745,140204713124024),(1749,16980582641),(1750,14899929250),(1752,122060220809351),(1753,118211594346631),(1755,309519165997544756919495245870),(1758,140752589136017),(1761,38387564200849226951163935),(1763,15503966423),(1766,1044962121573073032),(1767,314474553190408538990576066592),(1768,1085495069048955046),(1769,1761301),(1770,77380661420845722727334094),(1771,140204444623080),(1772,945856316234855744563084771390),(1774,140204713017569),(1775,8228216242957416915008),(1781,139104932602040),(1782,108202698242201285109932073),(1783,72846082454832482526281868),(1785,114362498031749),(1786,93696104744499372198453273),(1789,9408965514403885097150),(1790,15385147558008749203492),(1793,7261909810680282510471119617310798),(1795,2535600817613557656686691864543261),(1796,11437445232199360462895),(1800,15436906723),(1801,127557309087877),(1804,14093884491596093415511),(1806,140202431144134),(1812,11363757332347545362452),(1813,139104932864184),(1815,1035950524204638342),(1816,93696436884977388666396697),(1817,118207298977924),(1820,140204444229816),(1826,1148557008368713906),(1827,77078356093389128183595165),(1829,7647042893973143025903810782863380),(1831,52896666541324006669254792),(1834,132506252222621),(1838,89464975227449398050234376),(1839,314473646385435442613838397520),(1840,1761476),(1842,1876178),(1849,136353804632183),(1850,9408663734191356371094),(1852,1720453),(1855,2576128491667288936085707345477676),(1856,15369142419),(1858,1286277),(1861,123709957578897),(1862,123708950970527),(1863,11806425149670160539665),(1864,132506655146191),(1868,139104395993293),(1869,132506722082952),(1870,15369650324),(1871,1040449724644516002),(1872,1153060608667033757),(1873,1153060609606557853),(1877,4649138005708648972312),(1879,1044952772300816470),(1881,129757943210148),(1884,123703514824728),(1885,118211594543254),(1887,17114800369),(1888,1605653),(1890,963856087936049173),(1894,140204444549345),(1895,11364077118707749789746),(1897,17181909221),(1899,15369691284),(1900,1761485),(1903,117658683908121),(1908,1876116),(1909,9408979015306289889439),(1911,140754468626620),(1912,14698111124),(1914,108203214755541696914022447),(1915,14352044306644888551455),(1916,1044961022799651021),(1917,1080990362527146008),(1919,1044962122311065735),(1922,1396180210076278806),(1924,77380661434355418943291554),(1925,869283245211238424),(1930,131957436235919),(1937,140200551833772),(1943,314471831225602389870454898708),(1944,2150190453584401461496005454520324),(1946,4686036011203685048382),(1947,113945944534689999508381741),(1951,15503908959),(1952,35365138975855109248172054),(1958,14093884494345342033979),(1960,14093884498193834369118),(1962,11806425149670295044141),(1963,11806479219254303899693),(1965,14905541226988472623148),(1969,93998668456996079970009126),(1971,108203214755541699262930991),(1983,11363487112520941248532),(1990,11363433064927097757716),(1992,108202919607636518030991401),(1995,111225344855152482161532969),(1999,1013398437381013534),(2001,15680241429891399876656),(2004,14020088505352482988085),(2005,93696104915636158239940630),(2008,1044958821762605192),(2013,860288145685758111),(2017,869299743725289634),(2018,626450254497965287935378170004),(2021,8264965591174996852832),(2022,115457101795695841719599151),(2025,111225861386506744799698991),(2027,140754602959008),(2028,9150409306713055330424),(2030,55314223014629288371585052),(2032,1139548161390158012),(2033,8560325195776425787526),(2034,9150598493085333971064),(2036,136904835514422),(2040,15348222528170928521238),(2041,14093884494345342009395),(2042,767558491469035524589986586649),(2047,120410952949910),(2049,8523220018653901873302),(2053,126456051982423),(2055,11806425167262682431505),(2056,96718677764131257546350633),(2057,115457101755155197461012511),(2062,314470925933343354736255344681),(2063,76775645027646455489609894),(2064,114362498449417),(2066,8449613206687204286623),(2067,127558718357668),(2069,139646433239127),(2071,140752589545631),(2072,17047625854),(2073,1153060609606852813),(2074,136904566931604),(2079,9445872513900076630225),(2085,14093884498194371297374),(2086,13872514559911377379369),(2089,1130507972356915350),(2090,1153045214363517087),(2094,139654688743550),(2097,85768417058849),(2098,114362363207689),(2100,626470203840213424454034014365),(2105,124809201172684),(2106,314474553190408538990575878175),(2117,127558718603397),(2126,846764701413154949),(2129,15504023716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743080 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2642049d06310f9 0x5943f340a18b0e 0x30bc1ea8ca9029a 0x39d42ec81fb0352) (w 0xc9c21982592006 0x6540a989b0816b 0x60c0c3808d0522 0x9341248ca907aa)) (q (w 0x1b41bb40b7934a 0x269449a8327016e 0x6ec0d88063016a 0x427421b406d8022) (w 0xddc126824907aa 0x3aac0df803b1262 0x1b44ae897912b2 0x6c419385f1016a))) (q (q (w 0x4403180370f1e 0x24c2036c05d02c2 0x25b43c181d511ca 0x2d603f81b102c2) (w 0x5fc47d80ef09a9 0x251c1e9808d0326 0xf5405a81cf03a6 0x39d41d581fb0a66)) (q (w 0x1fc21982592006 0x6c4193805d00da 0x51a008c01100c6 0x176008843d0376) (w 0x2564031c45b00f1 0xa6c4b5405d80ba 0x1e602b83ee80db 0xd442d7811d0b91)))) (q (q (q (w 0x584193837903fa 0x74c4a3405d80ba 0x7544b640b59262 0x2e8468640b7839e) (w 0xf5404688fb0b36 0x3eec21480ef01d2 0xd9c3aa83730bf6 0x34619389e3155e)) (q (w 0x35e46868d5b0b35 0x1e0c1ea8669011a 0xdcc2fd8fbb01de 0x25744bc83670eaa) (w 0x6c419380d103a6 0x1fc02e81610022 0xdba068c0b7016a 0x3eec1ea80351c9e))) (q (q (w 0x16dc1a783510112 0x25743c188f50113 0x222069c161064e 0x74c4f18fcb01de) (w 0x34408e811701a6 0xc9c03f80b7016a 0x151c01840898362 0x1f9c068c09f0063)) (q (w 0xdbc08b811d058e 0x196a069c327085e 0x34c0fc80ff864e 0x25740dd89a481a7) (w 0x22406980ff0247 0x6ec4bc40ff8362 0xde41a74147937e 0xb744db4153864e))))) (q (q (q (q (w 0x33f45bd89bc82af 0xb3c16481570156 0x26e400889c307e6 0x32b410f4157806e) (w 0xc419389b10192 0xdbc06082c705a2 0xfac160815706c6 0x6ec0a983af07aa)) (q (w 0x34c0a38123064e 0xc602e81b10112 0xebc67e8b7b12ed 0x1e0c3e4834f0582) (w 0xdc4b88161064e 0x2f2060c0ab080a 0xd8c07f85470592 0x51c060805b00aa))) (q (q (w 0x34c018895912fa 0x6c4008805d0112 0x6c40698147007a 0x25ba018c08900ba) (w 0x45c3c188f50bfa 0x24c40df8959023a 0x16e0188161064e 0x23fc07785fd1291)) (q (w 0x73c49a811d022e 0xc6193803100b6 0xc400883790ea9 0x26740e289788063) (w 0x2ec5d0858080b7 0x69c2eb823d0122 0x3eec08e801302ba 0x17604e8429002a)))) (q (q (q (w 0x133404a805706e5 0x474005832700ba 0xab405d405d813a 0x2742a3805d0542) (w 0x24c0d881c504e2 0xc405980151f76 0x1b65f1806c80bb 0x24c008843d00ba)) (q (w 0x33f202ec0310166 0x255c4b889770786 0xebc0a4408992fa 0x265c4cd8cfd132a) (w 0xb0404481c51342 0x1d5c71580ab0faa 0x17402d83730482 0x24c00883f31f76))) (q (q (w 0x4741938cdf002a 0x47427180310166 0x19b200ac0310166 0x17619382570cc2) (w 0x138c08b82110039 0x7402e80aa803b 0xc40e280150166 0x1760178990803b)) (q (w 0x2f8c02e86610b8d 0x10f419381c5003a 0x5401880930166 0x2cc008843d00da) (w 0x1d5200ec0310126 0x171c1e5405d8506 0xdc19382831c56 0x17408b88f50422)))))) (q (q (q (q (q (w 0x24c0598011087a 0xc400e805b002a 0x2fc2a5899a80bb 0x1e1467e808b0066) (w 0x20441f98fbb0f32 0xc9c1e683cb075e 0x2ac4cb8983087a 0xdcc2fd82528113)) (q (w 0x224160408b864e 0xdc0458fdd006e 0x9c44d08e2b007a 0x7402d805d038a) (w 0xc40598093002a 0x24a00ac0110362 0x16c0e280a117c6 0x16c036801506fa))) (q (q (w 0xdf4008843d0126 0x1a940f6401d802a 0x10f415e89788063 0xf600a837d0022) (w 0xc41bc87a709b1 0x1e2a018c01d064e 0x91c14490530d52 0xde463c8fc5014e)) (q (w 0x13647dd811d07d6 0x60c01c898e80b7 0xfac65488870c6e 0x1f3c37e403980b6) (w 0x6c421e80310072 0x7400a837d06f6 0x116c00e403183f2 0x14341f381948073)))) (q (q (q (w 0x1e4544405b8746 0x23c65783d5032a 0xc9c1bb805b1fca 0x6840c2405b8a96) (w 0x3eec1ea808d08f2 0x16a02ec54b085e 0x16e02e81951fb2 0x27c6f7808f1fc9)) (q (w 0x1b62a583d512c2 0x1e60a680e90305 0x254402e806d00b6 0x1761bc818280b7) (w 0x1b608e8d53002d 0x1b423684710acd 0x5441bc8187011e 0x17603c819500ba))) (q (q (w 0x3eec0468379030d 0x11c4398405d80ba 0x5c83983310036 0x3442eb85cd011e) (w 0xc044b0809f1bde 0xc9c1f383d51f76 0x74018805d0a96 0x251200bc0110362)) (q (w 0x6c402d80170b0e 0x73c00e801506fa 0x27e200bc039007a 0xdf401c80171dbe) (w 0x7200bc03d002a 0x4401887df1b7a 0x5c00a837d087a 0xa241bc8b7e8037))))) (q (q (q (q (w 0x252201cc6050b9a 0xe202dc94b0abe 0xc43ef801d0362 0xdf40088017087a) (w 0x1ae402d4039802a 0xe42eb8cef033e 0x1ce43a7890b11e6 0x25544a986510e66)) (q (w 0x1f7c00d8951129e 0x4421e8031002e 0x541bd80ab06fa 0x2a4a008c03d039e) (w 0x740b08587066a 0x4400a837d155e 0x2ca008c03d03a6 0x51c01e81bb00c6))) (q (q (w 0x4600a837d0022 0x15e200acd230155 0x2aca00bc55303fe 0x762c4801b899e) (w 0xa22018c02f1481 0x2aa01cc5db0bc2 0x17443f7403d8cfa 0x1763df838680b7)) (q (w 0xe82031c1210de9 0x2dc05a406d8ba6 0x2263a282fa80f3 0x2c5a045c689109d) (w 0x75c548408d8e7e 0x24639f8360811f 0x1af204ac52f1239 0x7e4185409d8c9a)))) (q (q (q (w 0x28634286c6813f 0x23aa027c73f009d 0x1ee40b440a78376 0x2de06785a8816b) (w 0x232205dc74511ad 0x1ce451840bd8e92 0x3060fc830e817f 0x102a064c73f0835)) (q (w 0xadc0d240d1836a 0x3a6360839a81a7 0x184a077c3bf0825 0x1c4c67c40ff8ebe) (w 0x51e3a081a28247 0x98a0a4c74d018d 0x1ce4211414d8e82 0x54e10d8bd482a3))) (q (q (w 0x392a04dc2050135 0x1d0411841578e6e 0x59639b863282bb 0x2aa0b4c67b0155) (w 0xc1c055417f8606 0x60e10680aa8303 0x2aa0c2c2f70155 0x19fc05541878622)) (q (w 0x68632f80aa832b 0x2aa0d1c6770155 0x19ac05541a58cca 0x6a61c180aa834f) (w 0x2aa0dec38b0155 0x20c05541c186fe 0x1f603e80aa8107 0x2aa0eac37b0155))))))) (q (q (q (q (q (q (w 0x90c05541d7848a 0x7b610a80aa83c7 0x2aa040c0810155 0x90405541fb84de) (w 0x12e02580aa83fb 0x2aa105c2750155 0x9dc055420d84f6 0x84612b82548157)) (q (w 0x93a10ac25704a1 0x95c129421f84ae 0x87612b821c8463 0x1a0211dc2570721) (w 0x95c1c9423d84ae 0x90e12b838c8483 0x362122c74104e5 0xaac10e40d98d06))) (q (q (w 0x2e210ec61b0c3e 0x12c3ac424789ae 0x93e6c482f48493 0x3f0a128c5a717cd) (w 0x70413c836f0306 0x9ac6d58a688307 0xdc4b84253931a 0x95e28f84ac84ab)) (q (w 0x333a12ccbe51a61 0x11c212dc1e30382 0x155c8458ef91afe 0x317424085610e56) (w 0x7041b742618c92 0x94607c825084c7 0x136c207825d072d 0x2c0435c8f351ea2)))) (q (q (q (w 0x1d3c4818b1d120a 0x15fa137c75f0e72 0x3e42d38719160a 0x103c04681510f2a) (w 0x2c745e2890f1866 0x1ce439a874f1206 0xeec7aa408d8d72 0x9ce117896284e3)) (q (w 0x142c18d8e130fcd 0x367c32e86110dba 0xc8419f4275892e 0x65c552427781ba) (w 0xa062c38a9304f7 0x14bc552429b8b12 0x23ea150c589053f 0x34ea155c6bf1062))) (q (q (w 0x3294708832f0b26 0x1dfc74f857b11f6 0x36cc4f1847d08ea 0x55470e42ad8aa6) (w 0x3b640c941559d0a 0x161c5498bfd02aa 0x27aa15bc96d13c6 0x32b455242bd87fa)) (q (w 0x20d40fa87a0858f 0x941048137027a 0x1934116811304ca 0x17842bf413d85da) (w 0x20544f18d3b0326 0xb260de8e388413 0x2a92166c0f11995 0xb4621d8b450ce6))))) (q (q (q (q (w 0x35fc169c8a503ed 0x1f9c552867308f6 0x2abc75f80f101d6 0x25455240f18eee) (w 0xb443bb80f116fe 0x26a04ac2b7155e 0x1cd42bb40f187ea 0x1c7c6cb87b2856f)) (q (w 0x2f147c88ded0d6e 0xb76116874915f6 0x5160da814502dd 0x191217ac2db0155) (w 0x31a20ebc49b03ae 0x6860d0861103da 0x5f60d3849702f9 0x154c70e8b670325))) (q (q (w 0x126437d42f797fa 0xbde2a989e305ee 0x2e5a17dc4991219 0x25476c8209130e) (w 0x592104c2f70aa6 0x350c4408ba31602 0x19cc66c8a5b038a 0x3afc5568aa508f6)) (q (w 0x52a0b2c3c901c2 0x841a0816d0b3a 0x8cc03b8003004a 0x22041af813f15f2) (w 0x20a457d8823105a 0x21844348ba31012 0xc7436683f504b2 0x290c4918bd10206)))) (q (q (q (w 0x1d6452d81a9038a 0x1cdc0b2819519b2 0x2a9c3a38aa90792 0x38475f8aad006e) (w 0x29ba010ca9305a2 0x368c3da8b3d068e 0x1a5c7cb40779d7e 0x1fe4521851d027a)) (q (w 0x2a9423d86730da2 0x220c442884911e6 0x278c0e283c31a86 0x8403b8ab11552) (w 0x2ab432680951326 0x2abc01b8aa71d7e 0x25b41048a930b0e 0x4f616c8e3880ef))) (q (q (w 0x1dc0a5c1950491 0x2abc010813d14b6 0x264c1048a930b0e 0xb1a010c96d012a) (w 0x121c1ad407785b2 0x2fc408f85a70afa 0x1dc52d40958aa6 0x59614f8aac80ef)) (q (w 0x2dac2bf811911f5 0x2c747f98d7c8233 0x103c48789031866 0x1c3448d8f0482db) (w 0x103c07e816d0e9e 0x352c7788cfa82db 0xaac24886ff035e 0x278c5b5811911f6)))))) (q (q (q (q (q (w 0x3b6403641198d7e 0x1d040b689b50232 0x2acc35c85871526 0xaaa036c64b0042) (w 0x290c6d9814f055a 0x154c35f816500da 0x1dc55785871526 0x2aba036ca5b13c6)) (q (w 0x2a9c01b80778502 0x6f43ac406d80da 0x15bc7b14119832a 0x40c116835f10e6) (w 0x32b41c08a43063a 0x8455986b90e86 0xdc553826b0c9a 0x4645528587155e))) (q (q (w 0x9ec5498587155e 0x60a036c06d14b6 0x6141118291065a 0x78c106827902fe) (w 0x1b44b6414f834e 0x11dc3378d2080db 0x64c69d8c2a82db 0xdf4163418393c6)) (q (w 0x52c17687a08413 0xdc5538aad07fe 0x40c03680211566 0x8364b682091486) (w 0x6543d287e10eb5 0x86c3eb42238096 0x24c111864d045a 0x2ab435c80bb041a)))) (q (q (q (w 0x2a9c21e80211566 0x290c081806d006e 0x2a4c14f896d0412 0x3b4c29787e08177) (w 0x8421e820d954a 0x21cc1ac421b80da 0x19cc025822d11d2 0x2ab455283ff195a)) (q (w 0xdc553821b1b56 0x8455982091486 0x5b40c1421b80da 0xbb43268bfa82db) (w 0x2a94339816d155a 0x4d407e89b51ffe 0x2acc10d80f9026e 0xdc553806d0042))) (q (q (w 0x52c4b682091486 0x1de4b680770176 0x87205dcbb30f29 0x2c09ac5610e56) (w 0x2a94339847b1fc6 0x2abc01b8077002a 0x25b413d8a930b0e 0x251c29e81928017)) (q (w 0x130453e88ad092a 0x11ec5568fe3097a 0x2abc01b852f0ce6 0x38c457d887f0b0e) (w 0x84559800b1486 0x25b413d8a9300da 0x20aa005caa500ee 0xc741ff82d70262))))) (q (q (q (q (w 0x4c6383856080ef 0x31841b882cf0461 0x99208dc32f0236 0x4de176864d053a) (w 0x18343158573027d 0x11ec10e8bc5103e 0x2a9443f88830ce6 0x24c1de80e1088e)) (q (w 0x1d0c00580691326 0x2acc35c806d05da 0xdc553864d0042 0x9ec5498587155e) (w 0x67c28e8a7e82db 0x31fc44288f3154a 0x8455986b900da 0x2abc01b8aa70c9a))) (q (q (w 0x60e13d8a930b0e 0x67c11485270d35 0x2c7447981530dde 0xbb443f8885178a) (w 0x4c20c9c64d0d72 0x64c2228d290e5e 0x26d40c183bb0762 0x1ec4a380790c6a)) (q (w 0x16543f3805900ae 0x1b4176800b02da 0x2ac46d58aad0d72 0xdc55380211566) (w 0x9ec5498587155e 0xcc81a8aa480af 0x2abc0058057006a 0xd613d8a930b0e)))) (q (q (q (w 0x59202bc52f1559 0x290c1ff822d026e 0x8455980350412 0x2a9c036800b00d2) (w 0x2a4c2c38aaf006e 0x1ddc106403584f6 0x842c38aaf006a 0x9ec549806d087a)) (q (w 0x20c005403592da 0x12c6564059806a 0x264c4eb880e8097 0x1f404088fb0b2a) (w 0xffc4b680790206 0x2a4c3a1800b00da 0xd40108ab304f6 0x54557400b80b2))) (q (q (w 0x9ec549896d0b0e 0x2e0058a43006a 0x2e0a01ac2130da9 0x357a015c02d0056) (w 0x28426d402d876e 0xdbc3c2820a80b3 0x1c4102826680f3 0x4c674287e68143)) (q (w 0x4de326822d13d9 0x4d6339847b0269 0x2a9c552864b00ad 0x5962978abe80af) (w 0x5b615484530511 0x329c09382bb16f9 0xdd4394832f1932 0x7040f1825b0632)))))))) (q (q (q (q (q (q (q (w 0x5b6210816d03f2 0x2b244b88671132d 0x14fc35387048307 0xcbc07b8b7c8327) (w 0x82e139897a8413 0x1052106c1c10631 0x86e016833d1dea 0x88e39d873f148d)) (q (w 0x1ebc02d81810325 0x78c32087250f56 0x6063e181a50d92 0x2bf439682a50905) (w 0x7040f1825b1a22 0x1f9a0c9c7bb0842 0xb720d2c07d0102 0x15ec2bf8727090e))) (q (q (w 0x9660da8a848493 0x9267d580f90491 0x14aa12dc6a91bb9 0xbb4703426789f6) (w 0x25944ab873b0022 0x19444b8896312f6 0x9e6654886c84e7 0x1e74296805b0c11)) (q (w 0x67a140c7b90f52 0xbb4053419f89fe 0x288463586ee8523 0x15d431384890c52) (w 0x8e6002854f0472 0x1fb419e8053197d 0x8c4b4405381ce 0x8e402940018002)))) (q (q (q (w 0x67c24740239082 0x1642dc405389ee 0x224402985750b7e 0x8b411583c110ae) (w 0x317c38e8721044e 0x243c619810f13f6 0x242c4798903114e 0xedc6c140538766)) (q (w 0x3b6401c801680b3 0x3b64144401783f2 0x614007832281cf 0x290a007c1f902fe) (w 0x2eac144410f8b12 0x7e45fe8155024a 0x255c2d08780824b 0x384434f417f92e2))) (q (q (w 0x39c16a8b8f0ede 0xe24482419f8d7e 0x258c4b2874f077e 0x5c2a98efb12f6) (w 0x1cd4267827b0b12 0x1fa409242278446 0x4962a98db10af6 0x259c4bd817f12c5)) (q (w 0x5c11389a9024a 0x496267827b0b12 0x375415b80db126d 0x9f20bfc74d0fca) (w 0x7b604081a303da 0x5fc0e0800f12de 0x1cec4ab83c90b42 0x25ec4b88e8508fa))))) (q (q (q (q (w 0x15ec0928a2d1df6 0x162400b8bfd0aa6 0x2ff40cf84cf04f6 0x7e42a98db10af2) (w 0x4962c4827a801f 0x3a0bfc6fb08c9 0x2eac69d400f9b8e 0x7e47428155171e)) (q (w 0x43e087896282ab 0x5fa048cd3d0121 0x5fe0fc85531b62 0x3c29782a112dd) (w 0x9240c1400f899e 0x243c4818c3310d6 0x2804087c74f021e 0x36c42bc821102aa))) (q (q (w 0x1cd42a98223002e 0x23f20c1cdc7001e 0x10ac4b7419f802e 0xf242d082b701b6) (w 0x3bec4b889570e76 0x15e45168155024a 0x60c2a98dc717ce 0x43a0c1c021033e)) (q (w 0x60c3db82230e6a 0x346c0aa81f9001e 0x154c6e3852f0af2 0x2602007c183001e) (w 0x154c0078db10ca6 0x39a007c4cf02fe 0x3e00785e10bb6 0x230441682570289)))) (q (q (q (w 0x124c234891f0802 0x25ba073c5a1077e 0x132c3ff410f832e 0x12dc03080810962) (w 0x11d424b8597097a 0x81c13b406183f2 0x1a14480825c8103 0x13c28241458d12)) (q (w 0x1cfc39a83ff06ba 0x11ca044cc330112 0x6545a2417f863e 0x25f20c1ca4f14a6) (w 0x4520cfc195168a 0x20c498405180a2 0x1edc3488174822b 0x5c571417583f2))) (q (q (w 0x88e15883488423 0xb6c6fa8b79014d 0x2ac4e1831d0e92 0x67c0c18acb007e) (w 0x5c00a8195174e 0xbec2a98817006e 0xa1c14590688307 0x142414486a10666)) (q (w 0x65424c8e11097e 0xbec76c8197002a 0xdc6d685f50b2a 0x67e0fc83490446) (w 0x39e46b481ff1b0d 0x2b8c5d789bf1db2 0x7e42a9899d02ea 0x3f438588b082eb)))))) (q (q (q (q (q (w 0x3841de831d057a 0xda469d8d868447 0x26fc73c805f1db2 0x8443c78baf0fc6) (w 0x26742f8843d02ea 0x17e0cf81f90aa6 0x65c1448e11016d 0x1ffc07b8ebb1db2)) (q (w 0x25c16b40b78aa6 0x2da04bc3bd05f2 0xdc2a98b971cf2 0x17e0cf805f02eb) (w 0x1f9a056c0fd0159 0xe43f040fd98ea 0x67e0ca875308ea 0x10f42f88dad1cc2))) (q (q (w 0x1d24056421183f2 0x17c1084227863a 0xbd422342118692 0x38cc44082fb102e) (w 0x1b3407581d31746 0x268401f897d14a6 0x1d646eb80db0352 0x5a42a98b971cf2)) (q (w 0x16841a48211077e 0x2dbc1c4892682d3 0x3ac5d38e328353 0x8462a989891356) (w 0x39e400a85a70352 0xefc2a98dad172e 0x5a460e81f90ebe 0x2afa0b4c3490b42)))) (q (q (q (w 0x17c0b481a9832e 0x5a66d987e680bf 0xaf44d08a5301d6 0x154c39b83bf183a) (w 0x1774144422b81b6 0xe411589b71ad6 0x2e5c73c819708ea 0x7e42a98dad1cc2)) (q (w 0x4092115c5a103a6 0x25f460e89590bc6 0x39844b784810072 0x8ae11581f91b5a) (w 0x128c3da90330071 0x2ad211cc1f90ed2 0xd24124c037032e 0x1ed411c8d1484af))) (q (q (w 0x8e646585530ed2 0x4dc6e18db30421 0x10e4514855305da 0x5842a98b971cf2) (w 0x17c0ba81a90472 0x17e12b83490456 0x592108c22d1811 0x8ac1a4805f1b56)) (q (w 0x5962678aa480bf 0x2a115c4e7154d 0x17e02f8239899e 0x9de58483430d5d) (w 0x4e01b80130235 0x5a208dc8e10881 0x154c73c81750b2a 0x11445d389ac82d3))))) (q (q (q (q (w 0x296c53489651476 0x38cc0b4826b0aa6 0x154c73c81750b2a 0x5a66d5805f0dca) (w 0x26b213dc1bd0eb5 0x36cc5d38a3b073a 0x25945328a5f0d72 0x9f62a9803714b6)) (q (w 0x94c55a85f31cbd 0x1d7432486150016 0x3a8475187530d26 0x17d42d3827d0f9a) (w 0x17c6d68e6102ea 0x7e43bb8169006e 0x9f60cb8a5c84a7 0x36cc21c428780be))) (q (q (w 0x26da145c553172e 0x29141ce8abf012a 0x65c55d8ab50d72 0x2e5c21c80370516) (w 0x5a4129810f02ea 0xa1c08c805f00da 0x1b61e3865880bf 0x65c56084750071)) (q (w 0xe60fc8dad1cc2 0xe2087cf150f61 0x3a7c05b403980be 0x154c5cb85611cf2) (w 0xe41a4405f83f2 0x641178a4e8073 0xe62678038816f 0x2d420b4c1f90419)))) (q (q (q (w 0x2f5c714420d8b6a 0x1cdc6e7422f8e6e 0x36cc0984253877e 0x38a2098c55318ea) (w 0xa1e1e480e11152 0xf5a14ec1f91849 0x7e42ef429f83f2 0xa960fc89388543)) (q (w 0x3c22154c1f91a75 0x7e47e142ab83f2 0xac60fc8532855b 0x3baa05ac1f90169) (w 0x7e472342c783f2 0xb460fc83d8859f 0x11ba16ec1f90d89 0x7e43fc42f583f2))) (q (q (w 0x7460fc81d085ef 0x7fa180c1f906a5 0x7e416641ff83f2 0x5f60fc817c859b) (w 0x64a0a7c1f9029d 0x7e403c419383f2 0x6060fc818080f3 0xc7406f80e50011)) (q (w 0x8cc619886b0d9a 0x30645f481b51242 0xc741de83ff0d0e 0x23d2004c7370e92) (w 0x1a645f882cd0856 0x17c404987030bca 0x119424381228127 0xfcc49085e50efa))))))) (q (q (q (q (q (q (w 0x3084468886b12b2 0x25c423486cd057a 0xc741df8737006e 0x6d60de8dea8247) (w 0x8bc1c4812f1fe1 0x1d7c3a2825307fe 0x90a097c3bf063a 0x26f20dec3570032)) (q (w 0x9b20fcc99b175e 0x26b42a98b671bbe 0x297c52d86b9073a 0xdc0da896514d6) (w 0x1d4c08c87e084a7 0x94e1298119832a 0x6d4166c0151475 0x6d626782530232))) (q (q (w 0x7fc1ce810b136d 0x2d9c0cb810512de 0x5d2082c6b90aa6 0x42e2a98ba70bea) (w 0x88c4d081830be9 0x25f40e9810b1386 0x95c0828349036a 0x46411c8349036a)) (q (w 0x65c52241058692 0x4160828349002a 0x41208cc0831f61 0xe52082ca29099e) (w 0x15820bacb291696 0x5560aa8465033e 0xd2408282c904f9 0x67e2f2826c8307)))) (q (q (q (w 0x6545a28ecd02a9 0x27020aac5530592 0xdc5648227033e 0x6545a281551286) (w 0x17dc27e8ab4833f 0x1bac69f8db70dd2 0x248422388591f52 0x1c643b0876307f6)) (q (w 0x230446887130d12 0x8bc610886b1102 0x1c18e86cd08d2 0x1cdc0e98c4306ae) (w 0x6d40708994836b 0xdc0e98197033e 0x6545a281551286 0x111c3758fa8833f))) (q (q (w 0x11a443588811242 0x25ba091c1230d9a 0x48c06d81b59dae 0x250c0cf906312f6) (w 0x840ca8b4502aa 0xe40c181951d9a 0xb32010c349020a 0x5452841238592)) (q (w 0x17da0c1c195168a 0x1054073818f0a46 0x111c0b782e30732 0x247c44088c1105a) (w 0x2624070849308aa 0x1e3c00a8155000e 0x310c1df856b04ba 0x39e0c1873703a6))))) (q (q (q (q (w 0x3b3407380151485 0x8409180d5032a 0x861a481050072 0x7c40580af010d) (w 0x3e43f381f5050e 0x2f9c34c81710532 0x2db4416824b1242 0x247c440886b0bca)) (q (w 0x11545948175137a 0xc7411380e10926 0x540aa8a4d1336 0x2b740e98737077e) (w 0x25dc5628acd155a 0x2d14164802114ca 0xe40ca81051d9a 0x2ad200fc349006e))) (q (q (w 0x297c3e680219da6 0x83482e4087806e 0x90a057c673136e 0x3563ac87530f9a) (w 0x263408580af010d 0x380a043c35701aa 0x22ec46a85b10c1a 0x3eac7a088731ec6)) (q (w 0x8b435c8745063a 0x1c3c0a640af8c9a 0x34f41028071118a 0x215c429888f015e) (w 0xd5c003831d1f1a 0x1c042068409045a 0x3eaa038c64d0d72 0x1d1457d8d8b04a2)))) (q (q (q (w 0x1c421c899e815f 0x15ac55f86731dae 0x27042a98ba715aa 0x2b240578861041a) (w 0x21c5728dd3006e 0x42c4ac4071931a 0x1c44b8897d041a 0x7c4c68349006e)) (q (w 0x1d5c0de8aa480e3 0x1c421d8b2f1da6 0x144a038c01f0692 0x265c4dc8087974e) (w 0xc7456588a308a2 0x36847b140d58aa6 0xcfc42b86950406 0x218420488790ef2))) (q (q (w 0x1c04216858d122a 0xc7435c875f015e 0x8b439b8357000e 0x35446587490c9a) (w 0x40424640d5806e 0x374c06a898c81cf 0x1c400f83490072 0x10e4269895681ab)) (q (w 0x3b5c0578095122a 0x25c4106895912de 0xd2406a897d006e 0x356038801f131a) (w 0x25459484391325 0x2a944da88611dae 0x2a9c559823f015e 0x25618e8037099e)))))) (q (q (q (q (q (w 0x32b476987d90485 0x25604a898c815f 0x2544b680af12dd 0x7c1a4807101aa) (w 0x268c52e407186ae 0x67204acabf148a 0x36cc52e83810026 0x1c40cb8a450aa6)) (q (w 0x2ad2009c01f0692 0x2b0455d8037026e 0x10f41ab8243195a 0x370c08589aa80e3) (w 0xdc5268a4705da 0x370c08589b6815f 0x3560cb824905da 0x36cc16e85f503f1))) (q (q (w 0x1c405780d50aa6 0x232c0098349003e 0x133c4b640138472 0x10645b3828880e3) (w 0x2ff401b8a5d0f82 0x20ba057c1970aa6 0x238a06ac9650f82 0x2afc55d83bf1ba6)) (q (w 0x2bc0cb81d3002e 0x276a00bc19702ca 0x25ec1df8ed70126 0x5c4bb8ed30f6a) (w 0x1c400b896f015e 0xe400f8013002e 0x2f8c4dc40138692 0x121200bcaa7148e)))) (q (q (q (w 0x14bc52e401f87e2 0xd2400986e504d6 0x2be6d581a88127 0x14bc818812f1489) (w 0x2be2a980af002a 0xdda080c11903d1 0x31cc1d3828d0462 0x3a6c01980f70412)) (q (w 0x2f9c7ff82890ac6 0x36ac0908d6b0262 0xdc2978e111282 0x19e43ac82431b66) (w 0xce2a986e504d6 0x27045d7801f133d 0x7e2a98db315ca 0x7c8188c1d136d))) (q (q (w 0x14bc3ac82430066 0x1b9413586791b56 0x1fc83a401f815e 0x133c0198ab3136a) (w 0x36ac21d83bf0e6e 0xe404980af003e 0xa200fc3490026 0x2fa42618beb0466)) (q (w 0x258c18e80090d9a 0x259c2b58033002a 0x30cc01b897112e6 0x1cdc3be892110d6) (w 0x30744ac875f077e 0x9ac4b28dab12f6 0x7c038897d0dca 0x375c1a480130072))))) (q (q (q (q (w 0x2600983490cf2 0x61466481ed1405 0x184477f901f083a 0x53a009c1e3034e) (w 0xa60e0801f834a 0x111a019c52d0989 0x35cc3bd40399006 0xb8203fc75f1832)) (q (w 0x1fcc4298f5b0d86 0x3f2037c06f0fda 0x125405240939d0a 0x1ae035806e814b) (w 0xc7408d870d183d 0x1f1c7eb406f87fe 0x2b8405b8a66815f 0xcec423833e816f))) (q (q (w 0x3f8c15d8e9c81fb 0x188c30d81fb0e56 0x19cc23d88b90486 0x5d43498a95195a) (w 0x25ac01b8a41063a 0xd2400481331542 0x3b4c45c87e0820b 0x240998a95195a)) (q (w 0x238c00a410b8692 0xd2400481331542 0x4644f28a588233 0xf242d081050216) (w 0x4cc4b58aa1038e 0xd240048a9d1d8a 0x42e2d6902a820b 0xd2401b87f71591)))) (q (q (q (w 0x1d6c3e689648233 0xd24090c19516c6 0xffc3cd82f88247 0x48c1de897d0d72) (w 0x3e4438689cc8247 0xc9404d857301fa 0x1034204835f0ea2 0x362c80e8f6310c2)) (q (w 0x25cc4be86b90137 0xc7401b900b000e 0x25ea07ec22d0c9a 0x161408c80fd0246) (w 0x258c08283490216 0x2aea07ec1050b0a 0x25c10080db206a 0x2b7c52683bd00de))) (q (q (w 0x402c08580fd131a 0x1be1a48037020a 0x1ae418e822d0135 0x25ec09089630c9a) (w 0x26344b9897d0b5a 0x1bc0e381cd04aa 0xdc082900b000e 0x2cdc417406f8692)) (q (w 0x6545a2897a812f 0x44c19280f08137 0x2ad41168e0911ce 0x1ed45a28ed3125a) (w 0x23cc4bd831d006e 0x220c4428afb1092 0xd2404d8d4310fe 0x31141cf40f1877a))))))))) (q (q (q (q (q (q (q (q (w 0x258c1a4809701e2 0x73404b40f18b0a 0xd2403780f1038e 0x2edc4bd406f820a) (w 0x3c61a48585012f 0x122429180c31715 0x1bc41fc871d0e1a 0x1ae470c86af028e)) (q (w 0x58c4b8864d0886 0x25f42d687431b36 0x2f1458e8ba311e6 0x350c43f8881110a) (w 0xef44b3803705da 0x16140788977002a 0x2d545a240c38692 0x30c2c2897b01e3))) (q (q (w 0x73404b40c38692 0xd2403780c3038e 0x16b4195406f820a 0x161412a897d012f) (w 0x30c2c280d48187 0x1302061c349131a 0x3f628e8529022a 0x24842d58cc10729)) (q (w 0x23041fd886b0bee 0x1cdc22a84930d9a 0x3f476085a10792 0x258c4b7819508f6) (w 0x16144bb8349000e 0x37b452240fd8186 0x25c481a864d046a 0x1d8434a8683006e)))) (q (q (q (w 0x37f43be82010e32 0x21fc4408bc51602 0x350c06d80df01ca 0xf2439b88e3106e) (w 0x30c2c280fd12ee 0xd24082806f0b42 0x25f406a83488187 0x73412a898d012e)) (q (w 0x4141a480c3038e 0x32b44b740c380de 0x3561a485850b9e 0xee438c876111e1) (w 0x19345e28b010efa 0x25c443f88810e8e 0x37c07286830d2a 0x238c41b8d431886))) (q (q (w 0xf2439b8037002a 0x3544bb89670b42 0x1bc08283490b0a 0xa746fd40d58186) (w 0x179c18482fd0dc2 0xc040e5895908c2 0x25f44b287c10842 0x263412a85cf012e)) (q (w 0x6c40e381cd036e 0x41403780c301aa 0x9ea037c349006e 0x16144ab4097832a) (w 0x2c03780091322 0x1764213810e80df 0x30e07c8b5b1732 0x36743bd85bd1b6d))))) (q (q (q (q (w 0x2c744908f511c32 0x163419e886110d6 0x1d7c35c831d0e6e 0x3cc435d82c281ab) (w 0x2c7473f814681bf 0x21fc34b8695178a 0x1d7c1768d431852 0x39667e840307f2)) (q (w 0x38ac12180191fd1 0x3e41ab809481f3 0x1f2c3a98673032a 0x1bc1a485f10876) (w 0x1f2c0ca875281f3 0x38aa082c34901fb 0x17c421d81050486 0x3e421e834900de))) (q (q (w 0x1d74357905c820b 0x3340678c731c8a 0x21fc55a80f7163a 0x169c7178d431166) (w 0x14b430586010362 0x246a383690576 0x1f2c7698e1111f2 0x1bc1a48015006e)) (q (w 0xd242f8843b020a 0xe7c07c83bd00de 0xd242f8843b0f96 0x1f6404b40cd80de) (w 0xf2407080d4819f 0x3b345358965000e 0x296451d803714be 0xd240048195019e)))) (q (q (q (w 0x1f6434740d5931a 0xd240048a591172 0x297c3ec802081ef 0x40c4e84021806e) (w 0x3e618e822d1c52 0x1f64082cfe90ea5 0x38401080f91476 0x8601b900b0792)) (q (w 0x844b287d9105d 0x861a480d501ee 0x297406ac67305e9 0x1bc010834913ea) (w 0x1a1c5654021819a 0x2b0207ccac3148e 0xbd4085ca45161a 0x3ae207cc1c501f2))) (q (q (w 0x3e44b88963161a 0x65403780371d9a 0x3e601080cd0692 0x2b7c34381c512ed) (w 0x3e45268acd1d9a 0x65401080cd00de 0x3e61a480150692 0xd2400480d51529)) (q (w 0xdc06a8ab4821f 0x18ac3918f30822b 0x1c7c19082350c5e 0x2c04594806d0116) (w 0x16742d18bc51746 0x284471887f1102 0xf2407081c50c72 0x19343a382ed087a)))))) (q (q (q (q (q (w 0x46406a896e8233 0x1b406f4119822a 0x16742d18b29005a 0x22040b98bc51746) (w 0x350c07080a110fe 0x6c455b8a751d72 0x1e3c3df8fd71da6 0x4543a3864d0232)) (q (w 0xf2439b8349021e 0x33401082ed00de 0x35455d402181f2 0x8603783490042) (w 0x8403780d51329 0x4cc55040218692 0x2a9c2c2825480db 0x1f34483406f806e))) (q (q (w 0xa2204bc097165e 0x1dc2066ca7d0366 0x241a4806d012e 0x3a1409a81aa812f) (w 0x1b404b83490042 0x1d4a04bc0090692 0x25c4bd87cd16aa 0x161403640d58692)) (q (w 0x35404b896481bf 0x3562c2800a812f 0x2c1a4800901bd 0x3e6298828881bf) (w 0x43e23d82d30981 0x24c404784f50199 0x6444978889201e 0x1ae458c83ff12b2)))) (q (q (q (w 0x54289896312fa 0x84036806f0136 0x2406f800b0692 0x3a1409a406f812e) (w 0x8404bc96f011f 0x1be06f806f0692 0xaac44286b71f45 0xebc1f686931a86)) (q (w 0x1ed41768b3d1656 0x2424f806c8137 0x1bc4bb834900de 0x6f4047809480df) (w 0xb04715802101fa 0x1ff204ac34900de 0x3214445817b13c2 0x9dc56040df8f96))) (q (q (w 0x1e343ae86930136 0x169c0d8817b1fc2 0xda429686010c16 0x193412188f901be) (w 0x8ac04a843d05da 0x38ac3e580370be2 0x1bc16080fd1a8e 0x2aea04ac3490042)) (q (w 0x351c04a88f901be 0x1bc1a482c10042 0x1f9c0fe866280df 0x694087409598ea) (w 0x2a5204dc1951752 0xd2404d85850012 0x2c03787770042 0x240478a9481bf))))) (q (q (q (q (w 0x3fd207ec0210692 0x161407e410f8e8e 0x25bc06fc00b01be 0x8403787770136) (w 0x841a480970692 0x42c55a40df81be 0x6547668a5d006e 0x543bb809b019e)) (q (w 0x1bc1a4802101be 0x33e01b8ab48137 0x3d4456040fd811e 0x1f6415f8fd70b4e) (w 0x30cc52e892f03ca 0x1bc07b80fd021e 0x8406f809b011e 0x27d408240f78692))) (q (q (w 0x23c07b8a5d0fb2 0xd2401080df0136 0x36dc58e8e1881ef 0x394084887f0912) (w 0x193417681cf1d1e 0xefc67e83f90806 0x1ec05883ee81cb 0x76407289490a8e)) (q (w 0x2adc1df81f1136e 0xcdc1ed407b94ea 0x36c0bc894908ea 0x31c6de852d144a) (w 0x1efc02e81431fae 0x2a5455a807b1582 0x2404d808f01ee 0x144c0378737006e)))) (q (q (q (w 0x17601080df0692 0xd2402e80970135 0xffc06b405d8042 0x29344bb8adf0206) (w 0x1cdc0ca80151d9a 0xefc01b8ac50e8e 0x225c144407b931a 0x1ec0478aba812f)) (q (w 0x2406f805d153a 0x8603780210692 0xa22004c0090442 0x21d406a405da0aa) (w 0x2601083490012 0x2600482a30041 0x8625b8d7f0949 0x24429883f0121))) (q (q (w 0x20fa037c357000e 0x25d47e6404f809e 0xd34564407b85be 0x1cd4760802c811f) (w 0x246487886b0012 0x22204dc31314b1 0x30cc00484c301f6 0x362427c85c48113)) (q (w 0x140407480b92096 0x214401686950b3a 0x1ce439a80e1017e 0x18b2058c75f0012) (w 0x2a8205fc62b018a 0x1f1c0b6409b8136 0xb8c37480be81af 0x37e38f821b1a8a))))))) (q (q (q (q (q (q (w 0x2439a83dd0679 0x82c00c897a81cb 0x1c7c1d680be81d3 0x3de35c873b0e3a) (w 0x294a079c0f31545 0x2a5a07dca41001e 0x2a8207ecacb001e 0x162082cae5001e)) (q (w 0x2439a8ad31ae6 0x26cc00789c280b3 0x29ac0078a588213 0x2a4c0078ab28217) (w 0x2a640078ad6821f 0x29b40078a8e822b 0xc60188a508233 0x4861e383df01c9))) (q (q (w 0x48e004873502b5 0x4be34d82670de5 0x1cd418f83b50679 0x26c54941318012) (w 0x217c29482f28137 0x1a6c3fd86ed0dde 0xa663080288267 0x241ff804f1811)) (q (w 0x2b040078a94809f 0x41e0d08106826b 0x13e44e785890595 0x58c20189130de2) (w 0x2439a8fd30d82 0x133c04d413785c6 0x50e00485890016 0x2aa0a3c4cf011d)))) (q (q (q (w 0x25140d381e30106 0xb6c10084cf1482 0xef45428e8f0672 0x21ac44485890016) (w 0x2439a874f121e 0x1cb480186e28107 0x1f408e81d7014a 0x69c04981e31dfe)) (q (w 0x133c4c889b31482 0x71404140938016 0x1e3c2c486e50126 0x17b2041c0090e72) (w 0x133c4c88945034e 0x244c06882f10016 0x242c487350106 0x2962678aa08107))) (q (q (w 0x30cc091804f0105 0x1ce43a7890f10d6 0xa92027c0090e6a 0x4ec13f87f30086) (w 0x13c06d80e301ba 0x222458e88f3026e 0x1d3c48789031216 0x13e00487350e72)) (q (w 0x1302041c01d1545 0x69c2ab89d9034a 0x32c51f87fd0a5a 0x37743dc87a914ae) (w 0x29402780830ed2 0x16240058143028e 0x2902027c0090dca 0x2b7a054ca590152))))) (q (q (q (q (w 0x8e2055ca9d001e 0x47600480cb8b12 0x4740a3c2211539 0x1e4a027c04f029b) (w 0x1d3c4818b1d1e7e 0x97454c81150e7e 0x13c34486851586 0x5f2027c0090e6a)) (q (w 0x29b424b8ca3034a 0xa220a7c00714f2 0x371c2f185dd00c2 0x556651827480c3) (w 0x59c11285a71bb1 0x243c61983ff1812 0x41a0adc903163a 0x220b1c6111dfe))) (q (q (w 0x30454a41658b12 0x59e3248595034a 0x59c0b6c2f51529 0x19240b28a9302cf) (w 0x13e08e814f009e 0xca0b1c1a702c5 0x161c02740339892 0xab4131404f8012)) (q (w 0x296052800a82df 0x1cd403b813b1e5d 0x42203bc0090e7e 0xa0416381b1015a) (w 0x2a7417480771546 0x2c0a182210776 0x13c18e873f0b12 0x2408e808f008a)))) (q (q (q (w 0x4c197801e80ef 0x2a40e0816f0dca 0x29040f1800914b2 0x18fc3e7805c803f) (w 0x16240058e991ba2 0x24c0b0816c80bb 0x78c0d389b300ba 0x2c3c780451482)) (q (w 0x2a3202ec0090b12 0x1cd402e81bb02ce 0x1e3c00f83bb034e 0x16240058293008a) (w 0x2764080401f8012 0x377414082c705ea 0x27742c4800b059e 0x7c5518f230326))) (q (q (w 0xa4c02280771482 0x47404781a7009e 0x2408e89170012 0x21ac4628088803f) (w 0x1c18e80090e6a 0x14f407c404f86ae 0x14642f181ac80bb 0x2a5203bcd9f138a)) (q (w 0x7cc54e408993fa 0x1cd40278221121e 0x13e00487391532 0x214c42080890091) (w 0x23cc0918f7f026e 0x242c426886b163a 0xbb43a7890f1206 0x2a6453687350ca2)))))) (q (q (q (q (q (w 0x13c0a380090e72 0x12844ec82d08093 0xe3c0318c891d22 0x9343958bc915fa) (w 0x2dfc2b48b131d0a 0x3b1477482a50ac6 0x13c520804901b6 0x2c0a183130482)) (q (w 0x7c3a6878f0b12 0x2408e808f008a 0x295c3fe8134803f 0x162400587a90f72) (w 0x23c022801f1546 0xbd200fc009023a 0x7c48b40458cba 0x97200fc009023a))) (q (q (w 0xbc04d4049894e 0x118a027c0090472 0x1cec36182290822 0x14409f40898c9e) (w 0x2fc3fa879100d6 0x3dc0698f5b049e 0x110438e871f0642 0x7740688131150a)) (q (w 0xef40e281ef052a 0x21ac412888901c2 0x2c740a28bc5121e 0x1cec39a874f1206) (w 0x279c55240518012 0x2a540d180c080d7 0x1444c88595034a 0xbc0278009079e)))) (q (q (q (w 0x7c0b2811d0012 0x1894267805680a3 0x7c004805102ca 0x24e2978a9c80af) (w 0x15c12f80a9805e 0x7c00480510c96 0x15e2678a6c80a3 0x2b60048a8b14e2)) (q (w 0x2c245a684dd025d 0x2a432782ed0d72 0x28c22240a984be 0x73c175813f04ca) (w 0x215c45080a900e6 0x20944448f7f0246 0x242c479886b109a 0x2f1458e80890092))) (q (q (w 0x84411c80311206 0x193c3a7890f1866 0x24027873b0e6a 0x2411c825f02ee) (w 0x10f43a680510482 0x7c0b280ad009e 0x3c00d40498012 0x5ec3e881388037)) (q (w 0x180402d869116fe 0x1ee414082af0a5a 0x2a8c6ee8b770f52 0x2400d83cf005e) (w 0x594027843d0092 0x25200fc01f0c4a 0x133c48b40498382 0x7c0b28ab10012))))) (q (q (q (q (w 0x13e0d38060803f 0x1464bf89971322 0x2439a802d048d 0x26840078990805b) (w 0x78c5ae80288113 0x68c75940298382 0x243c4358120812b 0x2c2051c9051602)) (q (w 0x9a2054c0090ce2 0x119c55140ad83be 0x424058c01b1526 0x395452c40c18216) (w 0xc002806e81a3 0x214c449889910aa 0x2c740f58d9d10b2 0x1a5c373859d15f6))) (q (q (w 0x29ec117886110d6 0x1cd41e48671008e 0xc743af80090e72 0x2a5c2e987e8808f) (w 0x3aba037c9971372 0x2e0c10081a7099e 0x34e004804700de 0x11ec08385391afd)) (q (w 0x1442678a950f0e 0x7c3bb80090c92 0x3de0b2800b00de 0x1d3c487886b01a5) (w 0x1ce439a804701ee 0x5940058009003e 0x5e00b8a96808f 0x290454a81c10025)))) (q (q (q (w 0x5c0658a590027 0x3043c786e5008e 0x8da023c1650012 0x20f444c8551000a) (w 0x236c46c889f08d6 0x21ac2ce8afb0caa 0x19c453d822f10c2 0x2439c87350792)) (q (w 0x142002c31d0ebe 0x59400584cf01a2 0x29640428a4080a3 0x263402880050196) (w 0x30400f800b008e 0x2a4a002c00902ca 0x11e55389b5009e 0x2c4c1c785070511))) (q (q (w 0x3e7c028cb7f1d1a 0x11c26789911366 0x59400280db01c2 0x133c04a8a94800b) (w 0x21ac5c180478402 0x1ae414b8693121e 0x1d3c4818bc513e6 0x24325873b0e6a)) (q (w 0x1c7c023833e81a3 0x2c068802d1ece 0x3cd44f982970d26 0x2c04487886b0d72) (w 0x1d3c4818bc5120a 0x2439d87350c96 0x26ca016c0090182 0x2c2678a5907c6)))))))) (q (q (q (q (q (q (w 0xb60168047931a 0x30cc18e858d1199 0x3464818b1d121e 0x122035c4cf00d5) (w 0x26cc5208ec51d0a 0x31f4068806b14b2 0x38c3af86b913e6 0x7c0b2802d01ba)) (q (w 0x240c5e289051602 0x1cec39a864b0e9e 0x3040238009000a 0x242c381650012) (w 0xb62678a98800b 0x240028aa90b0e 0xc040400582ca 0x224c41c889510aa))) (q (q (w 0x185c02c885910a6 0x2e8c580892f18fa 0x21bc61985bb0b86 0x103c4a682c50192) (w 0x2439c8735063a 0xa452140038ebe 0x11e5538a5b1526 0x133c52c8013152d)) (q (w 0xc02386e50f1e 0x53c0028165003e 0x4e0c38bcc8007 0x4c024c4cf14b1) (w 0x192435b85450027 0x24bc3a78d170016 0x253457d8c331206 0x2439c8735081e)))) (q (q (q (w 0x12404289d480b3 0x263402c80470093 0x59400f80090006 0x15643574003800a) (w 0x2f1458e8c7d054e 0x241448184db1602 0x1ae43258f350e9e 0x2439c87350dca)) (q (w 0x1adc00940478ebe 0x2534619892f1a2e 0xf40048739081e 0x263400580490a8a) (w 0x7c0048003008e 0x4d2001c00502ca 0xf2453d878704c2 0x2bc0f289911d8a))) (q (q (w 0x43c3bb801b1546 0x160b2801f0012 0x3ec01480d71545 0x59408786e5000a) (w 0x133c07940138012 0x594087810b0026 0x25409a40138012 0x2c5407282010d26)) (q (w 0x5a44c88ec50792 0x43c00f801b1546 0x3ec372800902ca 0x24144358b01000a) (w 0x1cd4325874f121e 0x3ca002c0090e76 0x4c07e80050036 0x59400480030216))))) (q (q (q (q (w 0xc0168aa88007 0xe004858702ca 0x48c05180df0679 0x22241df873501de) (w 0x240c5e2890f10d6 0x10f44828b010116 0x142002c0090c96 0x161c004401383b2)) (q (w 0x1b9c37580ba8053 0x6ec07f8405151a 0x2439c83bf0e6a 0x4c762402d8ebe) (w 0x14606d84cf1366 0x1fa02ccee90269 0x46c58085bb0b86 0x3fc20288810d06))) (q (q (w 0xefc39a81bb0282 0x1d7c004873901c2 0xc014805700a2 0x2402c801f02ca) (w 0x59400580db0052 0x2c0402b807e80b3 0x220434185bb0b86 0x1cd40a080ff0d6a)) (q (w 0x25a035c3bf0012 0x1f7c01e85451d36 0x3ac1348e8d034a 0x26444d9801303b2) (w 0x10f43bb874d099e 0x1ae004806b0f1e 0x2e8c58084d701b1 0x13840bf85bb163a)))) (q (q (q (w 0x1ad483a887f1102 0x1cd40a080ff080a 0x1d7c0048739077e 0x11454a407f838a) (w 0x58400b84cf0052 0x2439a81c505ae 0x594035807f077e 0xc02c802900ae)) (q (w 0x55c4e44017803e 0x68c297847b153a 0x1ce42678017152a 0xc02c80090e6a) (w 0x5940058029003e 0x43c0228134802f 0xa4004801702ca 0x1d3c53d800480d7))) (q (q (w 0x1ac07e8a350c96 0x4242ec816b153a 0x7c00183bf0e6a 0x43c2678aa300b2) (w 0xa400b800902ca 0x8423a805a800b 0x14bc147816b0302 0x86267803d0a8a)) (q (w 0xcf401ec71f017d 0xfdc4358bc50d76 0x28c2ce85a3056a 0x664492890f1206) (w 0x28d4325874f056e 0x8454e806b01fa 0x2a8c002822301f6 0xefc3bb8735099e)))))) (q (q (q (w 0x46408a8059003e 0x5940148017021e 0xc0e281610012 0x3ec0b18134800b) (w 0xcc4d981bb057a 0x2a8c00483bf0e6a 0x1ba401e406b899e 0x21ac0778bc5067a)) (q (w 0x240c05182e307ee 0x2494540890f120a 0x3f451a864b0e9e 0x3ec0108a9d00d6) (w 0xcc4d981bb057a 0x1ddc39a84cf1546 0x2240048115077e 0x16400b810f000a))) (w 0x240b280030052 0x3803e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,28137207186817896339439502499216852953894236790789),(1,3557097497),(3,1491011),(4,983093),(5,1835104),(6,100066162565253),(7,17114521721),(8,100609676443681),(9,123705729720468),(10,16711606312),(12,139103321989175),(13,118205956694112),(14,1144032511308800025),(15,8321933337),(17,424771365982760769436281151923890157521342790795070321387837050539677499067528979995716403204),(19,1315075283132653581),(21,11363739322896838205445),(22,38388006967725399262617625),(23,16979533911),(24,963870384137904182),(25,140202833338525),(26,8449437548705657290792),(27,2040039),(28,279807093712908628154850344992),(29,860288142531305496),(31,17047003262),(32,136354810757172),(34,1040457423104737333),(35,38388006967747942606610463),(36,8301579830302633099318),(37,136904566013992),(38,1031427681042202664),(39,1040449722093314088),(40,1013357198715371541),(41,18932511305225710249063502440358523701265348577257556170579999),(43,15100198979),(45,1148541615004549206),(46,14631444625),(47,118209782186037),(48,8560329699923325263912),(49,824246153117728854),(50,114362363994247),(54,136903559970902),(55,8486515639903416729628),(56,14429192216),(59,5152326320370296930123531448213654),(60,574461306762619314506298589224),(61,63476640706446060395527676860079349768),(62,9195020328),(65,1143983582705532953),(67,118211594150045),(68,702630819223224348),(70,4361032538129263103672664084357151),(71,1035945570361876582),(72,1697964820047290421),(73,125908443594838),(74,129757741350952),(76,1052282282320960853229552525329),(77,963838496421363776),(78,108203214796074095909134377),(79,125909182693536),(80,257509664014224383753630941189),(81,1697925782552551444),(82,138546787385430),(83,11806208971389683359769),(84,157164166899813705862450845675527224868688263759632555302195535897),(85,1080933187922559062),(86,140752589430943),(87,140202833617056),(88,7121159354069992341590),(89,86871888109601),(90,9408979014206778236980),(91,1117016410968490048),(92,262462633466165444101101944862),(94,113945095885355379520225302),(95,3991994022093203360272890240148300787284803624),(96,4649124494912048857118),(97,5192928280498898865038376628051991),(98,262464748901864310168371920935),(99,1148549861475516536),(101,14429397017),(102,112163340558471),(103,16711975014),(106,15033098265),(115,98530627489892763070308375),(116,123708011151384),(118,10000425012),(120,1148557009911480344),(122,10000310324),(126,1035897191648772182),(130,1134976383652405334),(131,1040457418541154344),(132,711638018477965342),(133,864760405808562240),(134,885524789128048197636),(135,1008875593884500054),(137,89464680079549716725309476),(138,69277353599062),(140,69277353427011),(146,123159731707929),(148,117659959279767),(149,1148554809277931665),(150,314474553079777626238512078879),(153,33615920458638984900718693280208906608551974502440),(154,125352782274646),(158,140204444229684),(164,1148554810285105300),(165,16710533160),(166,61578422951961),(168,314473344264683521396938883134),(169,945894393560854487196821544998),(170,76775645023141755612610743),(171,933476915768205935775851126804),(172,96718677764131256136867865),(173,7647042894578307240754746445193269),(174,8620910540316525224013882622099503),(175,945899833727092297571810943031),(177,1040457420286173224),(180,77077876451004021784944680),(203,1876183),(205,117655865139286),(209,15638241320),(210,9799016488),(211,15638257704),(215,12013690932),(218,14429618200),(220,1135044009657335833),(225,17282053248811273806551123588829839368),(228,11806208975237504278545),(232,8449478081103512387636),(234,101717106917416),(240,911196409776374506444713959448),(241,127005875298344),(251,76171182117838041390915780),(254,100616522227752),(259,1315075283132653572),(263,11843345687452890603540),(265,125905154768936),(266,1035927981531652137),(267,792357796324580973222295765016),(268,125905692565556),(270,70126147164355527891656745),(271,819750800901324841),(280,1035923583015108649),(285,1116998273120780329),(286,9150666052579048063017),(290,513166913346796725143889849449263965683777),(300,299617156655956188533887328285),(301,1148557008570163405),(303,139103523487865),(308,140752589160607),(311,172884214037729677036866542886198855614495),(312,11806425149670294986797),(313,343042845055793705270091545691927538376728),(316,8449455563654527238196),(320,1148557008301195350),(321,81922609283096),(324,14631420108),(325,14429905053),(328,96718234826095207435722777),(331,2576175541247758991868556340953154),(333,15033376793),(335,139100905914420),(336,77380661434328480975609908),(337,1974296),(338,1212550),(340,119861197504711),(341,9445881522748464226476),(344,9408623198495705374772),(345,917528),(348,108203214755541697383882799),(352,138555177050236),(361,9298240004618901397700),(362,125908510883892),(364,136902151184436),(366,14429905055),(370,14610298723676822274079),(371,124826276857169123924754470),(378,1044961022732107829),(379,1044961021591584820),(381,14429528199),(383,15368634392),(393,1139534415145738326),(394,1022420481855356980),(402,1396163716931960851),(403,12282388532),(419,103916265185332),(421,76473265985268412507660340),(424,828760198978109492),(426,846777896022474804),(433,1121500773101920308),(434,1416241615782932048582867976830120821545877548),(435,1121500773102043188),(436,1153060608935755995),(437,139104932896993),(444,10537312308),(446,136901614297140),(466,123709689569415),(468,1148524020133707828),(496,1876187),(500,139100905906228),(540,10537312390),(541,138555176222816),(557,14429691956),(575,1121499673590276148),(615,1843415),(621,933444573054567718107344601165),(626,126034501605920164077404172),(628,38387453524891682856165414),(631,1148554809278128180),(649,1286278),(658,2089303610390289922561633939619871),(662,15101280465),(663,1974501),(669,123159664599064),(676,1044962122311172231),(687,127008962437172),(694,1148557008301301812),(712,14093884498194371043399),(715,15503909014),(729,1121496923536261172),(732,122407650373614628820762655),(796,11806479192864883712025),(798,1044949475913932933),(811,8412152194057900466201),(855,14093884496544566927454),(861,279808000370424893023302664236),(872,136904768413748),(946,869296436532379672),(947,1031425481684066356),(978,139100570230836),(1003,314473646274736963220765335593),(1011,9798992004),(1016,1751958533056086060),(1021,1769972931565568044),(1023,702644564997996597),(1032,1135012671898640540),(1039,3449113),(1048,13154541620),(1049,1148524020133584948),(1062,3547433),(1067,1819512527466643500),(1074,15532901661179784798246),(1077,3547445),(1080,3137847),(1082,16712081633),(1092,3547457),(1107,3383639),(1118,38388006706510022328950809),(1121,1071984270166999175),(1145,3481969),(1146,80273342496792),(1170,299617157098853693286259228704),(1182,138546787590241),(1222,16107044928),(1245,68177841807384),(1250,9372026980363983839438),(1253,124826276857169123924820030),(1258,123707272642614),(1260,1080994217999245484),(1274,136904298733751),(1275,14093884489946423025695),(1278,15504023589),(1279,1441187618040832017),(1295,106115288719412),(1297,936856484767137927),(1301,131956495745110),(1303,702630265440608280),(1306,126458199482487),(1308,855785096552194183),(1329,118203875909655),(1341,4464580473187998277652),(1342,1794244),(1344,299617157098853693286393544736),(1346,299617156655956188533887336477),(1357,11806425149670295044137),(1388,1040455223410835663),(1408,3416445),(1412,111225861386506744732450857),(1413,11806479192864413949969),(1421,38387564200847577683779625),(1422,3383679),(1450,15637348376),(1452,11363757328498919055401),(1453,86867257516055),(1454,127008962699430),(1459,1720525),(1467,140204712927420),(1473,11363739315200122454036),(1483,1761428),(1498,287221736372624968617094840352),(1500,3449209),(1506,3383655),(1511,314474553079777614144353992736),(1537,11806488200064608370720),(1538,11437512784544503603238),(1558,824256599484973119),(1561,3547447),(1571,89464680084040121072164881),(1590,136904298733752),(1598,14020088513050473570349),(1608,1044962122512515238),(1615,127008694296791),(1616,118210788761747),(1666,1080943078694789144),(1676,38388006850631808615448607),(1697,11806425149670160670752),(1699,1139547611030364308),(1706,1117018059497611305),(1719,140754468503740),(1727,127557309071495),(1733,124826276857168573564903465),(1737,981902380337037398),(1743,130857387729111),(1753,118211594346631),(1755,309519165997544756919495245870),(1766,1044962121573073032),(1774,140204713017569),(1781,139104932602040),(1785,114362498031749),(1804,14093884491596093415511),(1813,139104932864184),(1834,132506252222621),(1838,89464975227449398050234376),(1842,1876178),(1849,136353804632183),(1856,15369142419),(1858,1286277),(1861,123709957578897),(1890,963856087936049173),(1895,11364077118707749789746),(1899,15369691284),(1900,1761485),(1908,1876116),(1911,140754468626620),(1915,14352044306644888551455),(1917,1080990362527146008),(1925,869283245211238424),(1944,2150190453584401461496005454520324),(1946,4686036011203685048382),(1947,113945944534689999508381741),(1958,14093884494345342033979),(1960,14093884498193834369118),(1963,11806479219254303899693),(1971,108203214755541699262930991),(2005,93696104915636158239940630),(2027,140754602959008),(2056,96718677764131257546350633),(2057,115457101755155197461012511),(2064,114362498449417),(2067,127558718357668),(2071,140752589545631),(2079,9445872513900076630225),(2086,13872514559911377379369),(2098,114362363207689),(2129,15504023716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743080 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x24944d981b104d1 0x1f7c32882ed005a 0xefc54a852f153a 0x1ddc39a874d087a) (w 0x133c00487390f1e 0x1abc32e8a96800b 0x180c28985a71afe 0x23cc29680a91322)) (q (w 0x11ec1f0886b163a 0x243c481890b0146 0x2634328904d152a 0x26cc0ef82690fb6) (w 0x1d7c004873900a2 0x296454c80570be2 0x133c00f8003000a 0x2a540228a96802f))) (q (q (w 0x58445e8049008e 0x142678a990012 0x8600b801f0006 0x11ec308865d0439) (w 0x26340238a95152e 0x844c88e551d0a 0x2a640028a59002e 0x16001801f099e)) (q (w 0xa6a00bc49702a9 0x872002c009000a 0x428c308865d0c7a 0x242c380048043) (w 0x7141078a84800b 0xefc17689910c72 0x20c060801b0066 0x42432885f10e6a)))) (q (q (q (w 0x1400f80510012 0x2ed2014c003029a 0x4d438b8a3513fa 0xefc0dd82ed124a) (w 0xb600486510e6a 0x99419e8f3101f9 0x28c426886b008a 0x45439a904d121e)) (q (w 0x28409a80730232 0x19440f3894505de 0x79476289910792 0xb40858083015e) (w 0x7c001814d0052 0x242f880050036 0xf40228a34807b 0x42c05781e5026a))) (q (q (w 0x7c041801b005a 0x17c400480050006 0x31f2001c029029a 0xa6a002cb590e3a) (w 0x2ba001c0090006 0x161c001401f83ce 0xa615980038012 0x3bea016c0030545)) (q (w 0x29ec01ec64900c2 0xb744b18b9701b6 0xa4372800912d6 0xf400440458006) (w 0xa4372800312d6 0xac34984e4807b 0x9c04a85230b3e 0x20d44b78133040e))))) (q (q (q (q (w 0x25c435c815d0fe2 0x23cc5c18201009e 0x242c619886b178a 0x1d3c48789051206) (w 0x258c06d831d007a 0x25cc39a82dd172e 0x25ac007897d0e72 0x3a44b680290012)) (q (w 0xef41e2800312ca 0x255c02283c9076a 0x17c4b540278006 0x1ffc0da402b8006) (w 0x232006c003001a 0x342cb89711df6 0xa4372802b12c6 0x3c4be802712b2))) (q (q (w 0x36001800912d6 0x25ac0068553010d 0x27144b740278006 0x37340d2855b15b2) (w 0x3c0d38c9f0a5a 0x25ac01486e50012 0x27fc498402b8006 0xb9c2d380c51d16)) (q (w 0x3d3413890131396 0x25944448b1d080a 0x1d3c074890f1206 0x3bec35c8047011a) (w 0x25cc39a802b12e2 0x25ac007897d0e72 0x3401486e50012 0xae001802712b2)))) (q (q (q (w 0x258c0f18c9112dd 0xc4b58497034e 0x27dc4388c04807b 0x367c5ae86b7044a) (w 0x11620780090e72 0xac4b6803d12de 0x3c4be802712b2 0xf6001800912d6)) (q (w 0x544207828b12c5 0x16d401e89711df6 0x25f439a802b12da 0x1b94004896b001e) (w 0x9c4ac800d0052 0x58c17a400d8006 0x9e001896f034e 0x2443068f67017d))) (q (q (w 0x25bc0d1847b0c36 0x1ae463e82970d26 0x25cc4b38f350ebe 0x25c41ab89bb12ee) (w 0x240c5e289051602 0xb40138efb0e9e 0x3439e87350006 0x3a040d2402b8012)) (q (w 0x55c29680db0982 0x26ec4b7847b07c2 0x1cf439a874f0006 0x25ba01ec009001a) (w 0x25940b4804985ea 0xb40138efb007a 0xc015897d0012 0xae0d1896e804f)))))) (q (q (q (q (q (w 0xbd2013c003004e 0xf842968d7f020e 0xc4b781a708f6 0x57426d8364809f) (w 0x1ae47a88e191e6e 0x25cc4b38f350ebe 0x242c18e80031376 0x2c745e2890f1866)) (q (w 0x1cf439a874f1206 0x79402440518012 0x25f401e8965015e 0x25c40048efb00a2) (w 0x25b40138963009e 0xc006802d12ee 0x342c180030056 0xc038400d8012))) (q (q (w 0x14b423d8020804f 0x25b4006896f07c2 0x419415c40218006 0x3cd412280b900f6) (w 0x259c39a875f008e 0x2f14426865112e6 0x2c040028903163a 0x14b4487886b120a)) (q (w 0x25bc23d809107c2 0x1cf40168977209a 0x9c006896b1376 0x844b8896d0012) (w 0x176404f402b8006 0xac4be896f12b2 0x243c44482170362 0x26ec39e8977209a)))) (q (q (q (w 0x25ac4b6802f001a 0xb40048003004e 0x144c0218074807b 0x201c409802304ca) (w 0x3bdc17280b30002 0x62c0c681bf0802 0xefc01e818904b2 0x259410b82ed2022)) (q (w 0xbc4b989670e6a 0x229c42688890ca2 0x1448588f31206 0x243c43589051602) (w 0xb44bb873d209a 0xc013896b1376 0x262000c009001a 0x36dc35d85210912))) (q (q (w 0x1dec270859d0b72 0x242c4b387350efa 0x24c4785802112e2 0x7944ab83c903ce) (w 0x4015897d015e 0x11ec048897310ae 0x2c04002896d12de 0x4134487886b120a)) (q (w 0x26ec01689770e7a 0x34001802712d6 0x1cd476740058012 0x27400240238012) (w 0xf24011871d0e3e 0x405781e512ae 0x243c435802b12fa 0x11ec8268903178a))))) (q (q (q (q (w 0x34016897712de 0x9c4b5873d1376 0x844b8896d0012 0xcc51740018006) (w 0xc745ad897d0046 0x25c40008fab00a2 0x30cc435847b0042 0x1944826890f12de)) (q (w 0x1cf44dd802d12ee 0xc4b6802712d6 0x25ba000c009001a 0x1b9400b40058006) (w 0x5e0048029001e 0x328402e8df30fcd 0x11ec53e80cd0552 0x1ae40f08ed91dae))) (q (q (w 0x4002801712e2 0x1d3c48588f30dca 0x1cd4007897d0e72 0x3400480290ca2) (w 0x1da002c00312d6 0x30140ed811f07e6 0x8944b281e1043e 0x56c4ac86b70db2)) (q (w 0x1146cf8b5d138a 0x424b896f0cba 0x23cc4878c330dca 0x25f439c874f1216) (w 0x194439a896b001e 0x258c00680090052 0x18c200bc003000a 0x3eac35c8d8b14c6)))) (q (q (q (w 0x258c00b8971045a 0x240c6198bc5000a 0x25f439c874f121e 0xc39a896b001e) (w 0x3400480290ca2 0x600480010b06 0xbda001c93d0149 0x184423d865d03ee)) (q (w 0x161c00140058002 0x1f425e400392f6 0x11ec16a81a30932 0x409a004c96b0002) (w 0x4109847b0346 0x84c0d18078801b 0x402681d5064e 0xb543088548802f))) (q (q (w 0x19443278ac508f6 0xb52010c0010c92 0x42a989631b66 0xbc0cb819a8047) (w 0x197404740278006 0xf840af852d05ee 0x220c58e8bb908f6 0x24c1768c0310fe)) (q (w 0x8ec3d28991038a 0xc4c3a6800d06ae 0x25ac013809b1526 0x4001802f032e) (w 0xe428e86008053 0x96c1d7869300b6 0x2a8c5bb87b91bba 0x1e944c881c50052))))))) (q (q (q (q (q (q (w 0x25ac3a683570476 0x194404d82ed0626 0xbc0138a930126 0x400681970006) (w 0x41bc8ee88053 0x72402a8c2c8057 0x12544a288890972 0x2c246c980cd11ee)) (q (w 0x1f9c34986a900ca 0x14b441880f50696 0x11ec1f08ee91cca 0x4193809305da) (w 0xa0406681e8805b 0x2a8c3f386a9016a 0xb441880f50696 0x264423d8ee91cca))) (q (q (w 0xc42af808f0056 0x2a4c04d83130052 0xbc0068197004e 0x12a001c0010006) (w 0xbec25e400d8002 0x11ec16a84990ce6 0xc02040278002 0x9e01380298002)) (q (w 0xb6014897b0372 0x2c6c5aa86d112c5 0x401b89710b5a 0x259416c8dea805f) (w 0xc1518977005e 0xdac005806d001a 0x4013802d0052 0x34078897c801b)))) (q (q (q (w 0x35401680290006 0xa41b5802700da 0x14b417b4003805a 0x423d81a307c2) (w 0x25e42c1800b001b 0x1ae43eb40098012 0xa60028970804f 0x194411686b902a5)) (q (w 0x41344818b1d178a 0x14bc4bb80290e8a 0x1ddc004897905fe 0x14c54d40098006) (w 0xd5c00383fd1eae 0x14ea014c90f1112 0x25e4004897d001e 0x432017c00d005b))) (q (q (w 0x121c58580bd0222 0x9401984b912ae 0x44c72e895900d2 0x1ccc4b982ed0052) (w 0x30cc192884d1112 0x8b439f904d121e 0x964be800f12d6 0x341424390211cb9)) (q (w 0x2bc06181e7017a 0x213401289650f8e 0x14b4826822d121e 0xf844bb89711df6) (w 0x1ddc151847b000a 0x3c4b5873f0006 0x25e4017802d12fa 0x3b41a840098012))))) (q (q (q (q (w 0xa6c0044025835e 0x4012400d801a 0x40068040804b 0x266c1bc8ed6801b) (w 0xffc0108a810786 0x1ccc29780ab153a 0x86000873f0006 0x14bc54e845b1335)) (q (w 0x860008021038a 0x3f436b865d1185 0xfc10c81130562 0x9e41aa83150402) (w 0x42404483af06f2 0x19443998c03124a 0x222431c8291109a 0xbb439f904d121e))) (q (q (w 0xa600080030042 0x22408783790025 0x2a9a009c0010212 0x4c3af802700de) (w 0x12013c0030ca2 0x9c00180058eee 0xa4431c802903a6 0x4134176890f1112)) (q (w 0x1cfc00180210dca 0x341ab843d0476 0x8600485870012 0x264a013c52f1319) (w 0x476b84cf06f2 0xd7c44680e68053 0x1a5c2c8871f0ff6 0x103414b86310c5a)))) (q (q (q (w 0x8b479a86b90812 0xd5c0038a99152e 0x2f144878c330ca2 0x1cfc8268903163a) (w 0x1e00180270196 0x43a007c00f0039 0x2a8c4a28589003e 0x21341168c47001e)) (q (w 0xc39f904d121e 0x1c08580fd0ca2 0x1b940024007804e 0x840038003004e) (w 0x242c38009001a 0x5a002c0010082 0xd4141800783fa 0x26000896303aa))) (q (q (w 0x36002802312d5 0x742007c00512c5 0x23d40328a391446 0xac13987650ece) (w 0xf844bb88310a5a 0x2c151803b08f6 0xc39987770b06 0x4193855f0012)) (q (w 0x260068005001e 0x161c00289d50536 0x1c3f340058012 0xc9c0ea8767004a) (w 0x2642003c0010426 0x1940e8400d8052 0x20c429680630fce 0x11ec1f089b30ece)))))) (q (q (q (q (q (w 0x2a5c52c826f143e 0x243c4448159099e 0xc39987390e9e 0x28ac02b83270abe) (w 0x20cc093400f8002 0x56408580b10752 0x20c43a7890f1112 0x3f400d847b0e76)) (q (w 0x28ac006800f0106 0x1ccc2c4829b0a5e 0x4003855f0006 0x161c00480050056) (w 0x14bc56240098012 0x1c00486510c9e 0x10400080050abe 0xb4c17b40058002))) (q (q (w 0xc3bb847b0ce6 0xe2978001000a 0xde2002c00105b1 0x407640078002) (w 0x3600083468013 0xc9a007c00101e9 0x41f440178002 0x76000856c8037)) (q (w 0x16ca00fc00106cd 0x423f40218002 0x96000829e8047 0x195a013c0010541) (w 0x41b140298002 0xb600084ee8057 0x42017c00106f9 0x409e40118002)))) (q (q (q (w 0x6000814a8063 0x25ba019c43b15c1 0x49455e40358006 0x162454f40398006) (w 0xe600580350072 0x26004800f0fcd 0xe2007c02912dd 0x8b427440398002)) (q (w 0xc00780388077 0x35401a400b8016 0x97c55f400b8016 0x2a007c003157a) (w 0xe60018a95099e 0xf601c85870069 0xf455e88750015 0xa9201fc0031576))) (q (q (w 0x1ae401d40418012 0xc5228ab5007e 0xdc55a803f0c9a 0x4001803d157a) (w 0xee001803d157a 0x40bc10a812900cd 0x12a425982850a2e 0x1d4c4ec86010512)) (q (w 0x1e346b7852d08ea 0x1f2c006800906d2 0x1b9411d80371a8e 0x2c01c856b007e) (w 0xf455e40098006 0x600080438006 0x2dc00c80091c55 0xf400585f10066))))) (q (q (q (q (w 0x2972004c0010076 0x26da00cc0030076 0xe401f8ab5025a 0x2400080ad0006) (w 0x10c00c87d9006e 0x260018a450016 0x2c2f88e2b0065 0x24021802f007a)) (q (w 0x2400a80428033 0x220c4328020802b 0xebc4088d430872 0x26dc08b87e70046) (w 0xac1b782250462 0x19345e783f3003e 0x10c0178037002e 0xbb468c843d0eee))) (q (q (w 0x6401c8015007e 0x2ad400180090022 0x460018043006e 0x2402189f50015) (w 0x26001801114ba 0xff4292401192fa 0x35401440158002 0xc2678a94802f)) (q (w 0x2acc00b80108033 0x4600180090002 0x46aa864d019d 0x27646bf40178006) (w 0x1043b4801d207e 0x7600187b91bba 0x245518b770209 0x3e267800e803f)))) (q (q (q (w 0x54144902f1385 0x6c45298acb16ce 0x343058b771dde 0x1f2c6a38369074a) (w 0xb0403680411c56 0x1b94267800f006e 0x4001800905da 0x8f436b82aa801f)) (q (w 0x1ee400e801b004a 0x133c5518105003e 0x161c00480030002 0xfc01a800f0dca) (w 0x34013401b8016 0xcc06387b916ee 0x6c00485f115c6 0xfc005800f0dca))) (q (q (w 0xb040178e2a801b 0x2c01f800f001a 0x27540538012801b 0x242f8803f05da) (w 0x22240ac85870002 0x401f904d121e 0x3401a8e73157a 0x3e001800b099e)) (q (w 0x4e00180091581 0x1cc4bf812b1265 0x265c4c481c3002a 0x2ad200dc001006e) (w 0x291200ac003002a 0x4ac4a4401d8006 0x4fc0398003136e 0x207c00e8103002a)))))))) (q (q (w 0x6c400d81591106 0x5247eb80db000e 0xdc00c80130f7e 0xbb400b86e5001e) (w 0xfc006800b006a 0xb456040018002 0x2400580010086 0x60018a5d0006)) (w 0x42001c0430062 0x4002800318da 0x86 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h50 h64 h76 h100 h106 h110 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743080 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,Z4016,Z883,Z883⟩,Z1561,(R (R Z2482 u108 108) u110 110)⟩,⟨⟨(R u100 Z183 100),Z3615,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u21 Z1046 21),Z4093,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u106 Z1755 106),Z2695⟩,⟨⟨Z520,Z3854,Z520,Z520⟩,Z1218,(R u37 Z1972 37),Z2907⟩,⟨⟨(R Z719 u110 110),Z3941,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1427,(R Z2222 u123 123),(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3436,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z933,Z4035,Z933,Z933⟩,Z1586,(R Z2592 u122 122)⟩,⟨⟨Z335,Z3694,Z335,Z335⟩,⟨(R u85 Z1104 85),Z4131,(R u85 Z1104 85),(R u85 Z1104 85)⟩,Z1810,Z2792⟩,⟨⟨Z557,Z3879,Z557,Z557⟩,(R u57 Z1245 57),Z2021,(R u57 Z2928 57)⟩,⟨⟨Z764,Z3960,Z764,Z764⟩,(R u85 Z1481 85),Z2345,Z3240⟩⟩,⟨⟨⟨Z87,Z3501,Z87,Z87⟩,⟨Z970,Z4055,Z970,Z970⟩,(R (R Z1629 u28 28) u64 64),(R Z2642 u123 123)⟩,⟨⟨(R u1 Z408 1),Z3759,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u21 Z1144 21),(R Z4147 u50 50),(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R (R u100 Z1870 100) u108 108),Z2815⟩,⟨⟨Z618,Z3904,Z618,Z618⟩,Z1313,Z2052,(R u57 Z3010 57)⟩,⟨⟨Z787,Z3979,Z787,Z787⟩,Z1515,Z2401,Z3297⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3563,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1011 u28 28),Z4073,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1657,Z2678⟩,⟨⟨Z471,Z3817,Z471,Z471⟩,⟨Z1190,Z4165,Z1190,Z1190⟩,(R u37 Z1913 37),Z2855⟩,⟨⟨Z671,(R Z3923 u76 76),Z671,Z671⟩,(R Z1366 u28 28),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R u57 Z3111 57)⟩,⟨⟨Z817,Z3999,Z817,Z817⟩,Z1540,Z2425,Z3314⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3357,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z908 u50 50),Z4020,(R Z908 u50 50),(R Z908 u50 50)⟩,Z1566,(R Z2486 u108 108)⟩,⟨⟨Z284,Z3619,Z284,Z284⟩,⟨(R u85 Z1065 85),Z4098,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1782,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z528,Z3861,Z528,Z528⟩,Z1222,(R u101 Z1986 101),Z2911⟩,⟨⟨Z724,Z3945,Z724,Z724⟩,Z1435,(R u44 Z2242 44),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3447,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z943,Z4041,Z943,Z943⟩,Z1591,Z2613⟩,⟨⟨(R Z348 u69 69),Z3719,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1108 85),Z4135,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u100 Z1847 100),Z2796⟩,⟨⟨(R Z561 u76 76),Z3883,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u121 Z1268 121),Z2031,(R u121 Z2941 121)⟩,⟨⟨Z773,Z3964,Z773,Z773⟩,(R u85 Z1490 85),Z2385,Z3257⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3510,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z980,Z4059,Z980,Z980⟩,Z1635,Z2647⟩,⟨⟨(R u65 Z434 65),Z3767,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1157 85),Z4152,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u101 Z1889 101),Z2837⟩,⟨⟨(R Z643 u5 5),(R Z3910 u50 50),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1328,(R u100 Z2056 100),(R u57 Z3014 57)⟩,⟨⟨Z791,Z3983,Z791,Z791⟩,Z1519,Z2409,Z3301⟩⟩,⟨⟨⟨Z141,Z3569,Z141,Z141⟩,⟨Z1017,Z4077,Z1017,Z1017⟩,(R u37 (R u1 Z1677 1) 37),Z2682⟩,⟨⟨Z491,Z3823,Z491,Z491⟩,Z1197,(R u101 Z1934 101),Z2863⟩,⟨⟨Z687,(R Z3927 u76 76),Z687,Z687⟩,Z1372,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R u121 Z3132 121)⟩,⟨⟨(R Z824 u76 76),Z4003,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1544,Z2429,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3408,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z923,(R Z4026 u50 50),Z923,Z923⟩,Z1573,(R u121 Z2516 121)⟩,⟨⟨Z289,Z3651,Z289,Z289⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4102,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u100 Z1796 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z532,Z3866,Z532,Z532⟩,Z1226,(R u101 Z1996 101),(R u57 Z2918 57)⟩,⟨⟨Z747,Z3951,Z747,Z747⟩,(R Z1445 u76 76),(R u101 Z2313 101),Z3231⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z954,Z4045,Z954,Z954⟩,Z1597,Z2619⟩,⟨⟨Z392,Z3725,Z392,Z392⟩,⟨(R u85 Z1112 85),Z4139,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u100 Z1857 100),Z2802⟩,⟨⟨(R u44 Z569 44),(R Z3895 u76 76),(R u44 Z569 44),(R u44 Z569 44)⟩,(R u121 Z1280 121),(R u100 Z2044 100),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z777,Z3968,Z777,Z777⟩,Z1501,Z2390,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3519,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z984,Z4063,Z984,Z984⟩,Z1645,Z2665⟩,⟨⟨(R u65 Z443 65),Z3786,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1167 85),Z4156,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u101 Z1895 101),Z2841⟩,⟨⟨Z648,Z3915,Z648,Z648⟩,(R Z1338 u122 122),(R Z2086 u42 42),Z3096⟩,⟨⟨Z795,Z3987,Z795,Z795⟩,Z1529,Z2414,Z3305⟩⟩,⟨⟨⟨Z155,Z3575,Z155,Z155⟩,⟨Z1030,Z4085,Z1030,Z1030⟩,(R u101 (R u65 Z1703 65) 101),Z2686⟩,⟨⟨(R u106 Z503 106),Z3828,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1202,(R u101 Z1941 101),(R Z2884 u64 64)⟩,⟨⟨Z697,(R Z3933 u76 76),Z697,Z697⟩,(R Z1390 u123 123),(R u44 Z2177 44),(R u121 Z3144 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4008,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1550,Z2435,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3427,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,Z4031,Z927,Z927⟩,Z1582,Z2586⟩,⟨⟨Z309,Z3668,Z309,Z309⟩,⟨(R u21 Z1080 21),Z4127,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u100 Z1800 100),(R Z2776 u50 50)⟩,⟨⟨Z551,Z3875,Z551,Z551⟩,Z1231,(R u101 Z2000 101),(R u57 Z2923 57)⟩,⟨⟨Z755,Z3955,Z755,Z755⟩,(R u21 Z1461 21),(R u101 Z2322 101),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z962,Z4049,Z962,Z962⟩,Z1601,Z2630⟩,⟨⟨Z402,Z3742,Z402,Z402⟩,⟨(R u21 Z1140 21),(R Z4143 u50 50),(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R (R u100 Z1866 100) u108 108),Z2811⟩,⟨⟨Z576,Z3899,Z576,Z576⟩,(R Z1309 u28 28),(R u100 Z2048 100),(R u57 Z3000 57)⟩,⟨⟨Z782,Z3974,Z782,Z782⟩,Z1510,Z2395,Z3293⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3525,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z990,Z4069,Z990,Z990⟩,Z1653,Z2674⟩,⟨⟨Z455,Z3793,Z455,Z455⟩,⟨Z1180,Z4161,Z1180,Z1180⟩,(R u37 Z1906 37),Z2851⟩,⟨⟨(R Z665 u69 69),(R Z3919 u76 76),(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1362 u28 28),(R u121 Z2102 121),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z807,Z3991,Z807,Z807⟩,Z1536,Z2418,Z3309⟩⟩,⟨⟨⟨Z173,Z3598,Z173,Z173⟩,⟨Z1039,Z4089,Z1039,Z1039⟩,(R u100 Z1751 100),(R u100 Z2690 100)⟩,⟨⟨Z512,Z3833,Z512,Z512⟩,Z1214,(R u37 Z1960 37),Z2888⟩,⟨⟨Z708,(R Z3937 u76 76),Z708,Z708⟩,Z1421,(R (R Z2217 u108 108) u123 123),(R Z3179 u64 64)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4012,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1557,Z2469,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,Z4017,Z894,Z894⟩,Z1562,(R (R Z2483 u108 108) u110 110)⟩,⟨⟨(R u100 Z186 100),Z3616,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4095,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u106 Z1756 106),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z522,Z3858,Z522,Z522⟩,Z1219,(R u37 Z1974 37),Z2908⟩,⟨⟨(R Z720 u110 110),Z3942,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1429,(R u44 Z2229 44),Z3186⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3437,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,Z4036,Z934,Z934⟩,Z1587,(R Z2593 u122 122)⟩,⟨⟨Z343,Z3701,Z343,Z343⟩,⟨(R u85 Z1105 85),Z4132,(R u85 Z1105 85),(R u85 Z1105 85)⟩,Z1811,Z2793⟩,⟨⟨Z558,Z3880,Z558,Z558⟩,(R u57 Z1248 57),Z2025,(R u57 Z2929 57)⟩,⟨⟨Z768,Z3961,Z768,Z768⟩,(R u85 Z1482 85),Z2349,Z3241⟩⟩,⟨⟨⟨Z88,Z3505,Z88,Z88⟩,⟨Z971,Z4056,Z971,Z971⟩,(R Z1630 u64 64),(R Z2644 u123 123)⟩,⟨⟨(R u1 Z411 1),Z3762,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 Z1145 21),Z4148,(R u21 Z1145 21),(R u21 Z1145 21)⟩,(R u37 Z1878 37),Z2824⟩,⟨⟨Z619,Z3905,Z619,Z619⟩,(R Z1314 u28 28),Z2053,(R u57 Z3011 57)⟩,⟨⟨Z788,Z3980,Z788,Z788⟩,Z1516,Z2402,Z3298⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1013 u28 28),Z4074,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1658,(R u100 Z2679 100)⟩,⟨⟨Z473,Z3818,Z473,Z473⟩,⟨Z1191,Z4166,Z1191,Z1191⟩,(R u37 Z1915 37),Z2856⟩,⟨⟨Z678,(R Z3924 u76 76),Z678,Z678⟩,Z1367,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),(R u57 Z3112 57)⟩,⟨⟨Z818,Z4000,Z818,Z818⟩,Z1541,Z2426,Z3315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,Z4021,Z920,Z920⟩,Z1569,(R (R Z2487 u108 108) u110 110)⟩,⟨⟨Z285,Z3620,Z285,Z285⟩,⟨(R u85 Z1066 85),Z4099,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1785,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z529,Z3862,Z529,Z529⟩,Z1223,(R u101 Z1987 101),(R u57 Z2914 57)⟩,⟨⟨Z730,Z3946,Z730,Z730⟩,Z1438,(R u44 (R (R Z2244 u36 36) u42 42) 44),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3454,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z944,(R Z4042 u50 50),Z944,Z944⟩,Z1592,Z2615⟩,⟨⟨(R Z349 u69 69),Z3721,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1109 85),Z4136,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u100 Z1848 100),Z2797⟩,⟨⟨(R Z562 u76 76),Z3884,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u121 Z1271 121),(R Z2033 u36 36),(R u121 Z2942 121)⟩,⟨⟨Z774,Z3965,Z774,Z774⟩,(R u85 Z1493 85),Z2387,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3512,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z981,Z4060,Z981,Z981⟩,Z1639,Z2652⟩,⟨⟨(R u65 Z437 65),Z3769,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1158 85),Z4153,(R u85 Z1158 85),(R u85 Z1158 85)⟩,(R u101 Z1890 101),Z2838⟩,⟨⟨(R Z644 u5 5),Z3911,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1331,Z2057,(R u57 Z3015 57)⟩,⟨⟨Z792,Z3984,Z792,Z792⟩,Z1520,Z2411,Z3302⟩⟩,⟨⟨⟨Z146,Z3570,Z146,Z146⟩,⟨Z1020,Z4078,Z1020,Z1020⟩,(R u37 (R u1 Z1678 1) 37),(R u100 Z2683 100)⟩,⟨⟨(R u106 Z492 106),Z3825,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1199,(R u101 Z1935 101),Z2872⟩,⟨⟨Z690,(R Z3930 u76 76),Z690,Z690⟩,Z1373,Z2170,(R u121 Z3137 121)⟩,⟨⟨(R Z825 u76 76),Z4004,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1545,Z2430,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,Z4027,Z924,Z924⟩,Z1574,Z2537⟩,⟨⟨Z291,Z3661,Z291,Z291⟩,⟨Z1076,Z4124,Z1076,Z1076⟩,(R u100 Z1797 100),Z2753⟩,⟨⟨Z534,Z3868,Z534,Z534⟩,Z1227,(R u101 Z1997 101),(R u57 Z2919 57)⟩,⟨⟨Z748,Z3952,Z748,Z748⟩,(R Z1446 u76 76),(R u101 Z2316 101),(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z956,Z4046,Z956,Z956⟩,Z1598,Z2620⟩,⟨⟨Z395,Z3726,Z395,Z395⟩,⟨(R u21 Z1130 21),Z4140,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u100 Z1860 100),Z2803⟩,⟨⟨Z570,Z3896,Z570,Z570⟩,Z1282,Z2045,(R u57 Z2947 57)⟩,⟨⟨Z778,Z3971,Z778,Z778⟩,Z1504,Z2391,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3521,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z985,Z4064,Z985,Z985⟩,Z1646,(R (R Z2668 u36 36) u50 50)⟩,⟨⟨(R u65 Z447 65),Z3787,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1168 85),Z4157,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u101 Z1896 101),Z2842⟩,⟨⟨Z650,Z3916,Z650,Z650⟩,(R Z1339 u122 122),(R u121 (R u106 Z2093 106) 121),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z796,Z3988,Z796,Z796⟩,Z1530,Z2415,Z3306⟩⟩,⟨⟨⟨Z158,Z3577,Z158,Z158⟩,⟨Z1036,Z4086,Z1036,Z1036⟩,(R u101 (R u65 Z1704 65) 101),(R u100 Z2687 100)⟩,⟨⟨(R u106 Z504 106),Z3829,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1203,(R Z1957 u110 110),(R Z2885 u64 64)⟩,⟨⟨Z698,(R Z3934 u76 76),Z698,Z698⟩,(R Z1391 u123 123),(R u44 Z2179 44),(R u121 Z3150 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4009,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1553,(R u44 Z2446 44),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3428,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,Z4032,Z929,Z929⟩,Z1583,(R Z2588 u122 122)⟩,⟨⟨(R Z323 u5 5),Z3670,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u21 Z1083 21),Z4128,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u100 Z1801 100),(R Z2778 u50 50)⟩,⟨⟨Z554,Z3876,Z554,Z554⟩,Z1235,Z2009,(R u57 Z2924 57)⟩,⟨⟨Z757,Z3957,Z757,Z757⟩,(R u21 Z1462 21),(R Z2325 u110 110),(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z967,Z4050,Z967,Z967⟩,Z1603,Z2636⟩,⟨⟨Z403,Z3752,Z403,Z403⟩,⟨(R u21 Z1141 21),(R Z4144 u50 50),(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u100 Z1867 100),Z2812⟩,⟨⟨(R u44 Z578 44),Z3900,(R u44 Z578 44),(R u44 Z578 44)⟩,(R Z1310 u28 28),(R u100 Z2049 100),(R u57 Z3001 57)⟩,⟨⟨Z783,Z3975,Z783,Z783⟩,Z1511,Z2398,Z3294⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3540,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z995,Z4070,Z995,Z995⟩,Z1654,Z2675⟩,⟨⟨Z459,Z3794,Z459,Z459⟩,⟨Z1182,Z4162,Z1182,Z1182⟩,(R u37 Z1907 37),Z2852⟩,⟨⟨(R Z666 u69 69),(R Z3920 u76 76),(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1363 u28 28),(R u121 Z2106 121),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z811,Z3992,Z811,Z811⟩,Z1537,Z2420,Z3310⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3608,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1040,Z4090,Z1040,Z1040⟩,(R u106 (R u100 Z1752 100) 106),Z2691⟩,⟨⟨Z515,Z3835,Z515,Z515⟩,Z1215,(R u37 Z1961 37),Z2893⟩,⟨⟨Z709,(R Z3938 u76 76),Z709,Z709⟩,Z1422,(R (R Z2219 u108 108) u123 123),(R Z3180 u64 64)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4013,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1558,Z2470,Z3330⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3341,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z897,Z4018,Z897,Z897⟩,Z1563,(R (R Z2484 u108 108) u110 110)⟩,⟨⟨(R Z188 u76 76),Z3617,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u85 Z1060 85),Z4096,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u106 Z1758 106),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z524,Z3859,Z524,Z524⟩,Z1220,Z1983,Z2909⟩,⟨⟨(R Z721 u110 110),Z3943,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1431,(R u44 Z2230 44),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3439,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,Z4037,Z936,Z936⟩,Z1588,Z2594⟩,⟨⟨Z344,Z3703,Z344,Z344⟩,⟨(R u85 Z1106 85),(R Z4133 u50 50),(R u85 Z1106 85),(R u85 Z1106 85)⟩,Z1817,Z2794⟩,⟨⟨(R Z559 u76 76),Z3881,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u57 Z1251 57),Z2026,(R u121 Z2939 121)⟩,⟨⟨Z771,Z3962,Z771,Z771⟩,(R u85 Z1487 85),(R Z2351 u42 42),Z3245⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3508,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z972,(R Z4057 u50 50),Z972,Z972⟩,(R (R Z1631 u28 28) u64 64),(R Z2645 u123 123)⟩,⟨⟨(R u1 Z423 1),Z3763,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1154,Z4150,Z1154,Z1154⟩,(R u37 Z1882 37),Z2829⟩,⟨⟨Z621,Z3908,Z621,Z621⟩,Z1317,(R u100 Z2054 100),(R u57 Z3012 57)⟩,⟨⟨Z789,Z3981,Z789,Z789⟩,Z1517,Z2404,Z3299⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1014 u28 28),Z4075,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1659,Z2680⟩,⟨⟨Z476,Z3820,Z476,Z476⟩,⟨Z1194,Z4167,Z1194,Z1194⟩,Z1931,Z2859⟩,⟨⟨Z681,(R Z3925 u76 76),Z681,Z681⟩,Z1368,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z3117 57)⟩,⟨⟨Z819,(R Z4001 u50 50),Z819,Z819⟩,Z1542,Z2427,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z4024,Z921,Z921⟩,Z1571,Z2488⟩,⟨⟨Z287,Z3644,Z287,Z287⟩,⟨(R u85 Z1068 85),Z4100,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R Z1787 u36 36),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z530,Z3863,Z530,Z530⟩,Z1224,(R u101 Z1988 101),(R u57 Z2915 57)⟩,⟨⟨Z734,Z3947,Z734,Z734⟩,(R Z1441 u76 76),(R u44 (R (R Z2247 u36 36) u42 42) 44),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z945,Z4043,Z945,Z945⟩,Z1595,Z2616⟩,⟨⟨Z359,Z3722,Z359,Z359⟩,⟨(R u85 Z1110 85),Z4137,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u100 Z1850 100),Z2798⟩,⟨⟨(R Z563 u76 76),Z3885,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u121 Z1274 121),(R u100 Z2042 100),(R u121 Z2943 121)⟩,⟨⟨Z775,Z3966,Z775,Z775⟩,Z1496,Z2388,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3515,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z982,Z4061,Z982,Z982⟩,Z1642,Z2654⟩,⟨⟨(R u65 Z440 65),Z3774,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u85 Z1159 85),Z4154,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u101 Z1891 101),Z2839⟩,⟨⟨Z645,Z3912,Z645,Z645⟩,(R Z1336 u122 122),Z2064,Z3052⟩,⟨⟨Z793,Z3985,Z793,Z793⟩,Z1521,Z2412,Z3303⟩⟩,⟨⟨⟨Z149,Z3572,Z149,Z149⟩,⟨Z1023,Z4083,Z1023,Z1023⟩,(R u101 (R u65 Z1692 65) 101),Z2684⟩,⟨⟨(R u106 Z495 106),Z3826,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1200,(R u101 Z1937 101),(R Z2880 u64 64)⟩,⟨⟨Z692,(R Z3931 u76 76),Z692,Z692⟩,Z1375,(R u44 Z2171 44),(R u121 Z3138 121)⟩,⟨⟨(R Z829 u76 76),Z4006,(R Z829 u76 76),(R Z829 u76 76)⟩,Z1546,Z2432,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3418,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,Z4028,Z925,Z925⟩,Z1579,Z2579⟩,⟨⟨(R Z298 u69 69),Z3663,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u21 Z1077 21),(R Z4125 u50 50),(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u100 Z1798 100),Z2767⟩,⟨⟨Z538,Z3873,Z538,Z538⟩,Z1228,(R u101 Z1998 101),(R u57 Z2921 57)⟩,⟨⟨Z749,(R Z3953 u50 50),Z749,Z749⟩,Z1447,(R u101 Z2317 101),(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z957,Z4047,Z957,Z957⟩,Z1599,Z2623⟩,⟨⟨Z400,Z3727,Z400,Z400⟩,⟨(R u21 Z1131 21),(R Z4141 u50 50),(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u100 Z1863 100),Z2804⟩,⟨⟨(R u44 Z572 44),Z3897,(R u44 Z572 44),(R u44 Z572 44)⟩,Z1288,Z2046,(R u57 Z2950 57)⟩,⟨⟨Z780,Z3972,Z780,Z780⟩,Z1506,Z2392,Z3291⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3522,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z986,Z4065,Z986,Z986⟩,Z1650,(R (R Z2670 u36 36) u50 50)⟩,⟨⟨(R u65 Z449 65),Z3789,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u85 Z1170 85),Z4158,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u101 Z1898 101),Z2849⟩,⟨⟨Z651,Z3917,Z651,Z651⟩,(R Z1340 u122 122),(R u121 (R u106 Z2096 106) 121),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z797,Z3989,Z797,Z797⟩,Z1532,Z2416,Z3307⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3578,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1037,(R Z4087 u50 50),Z1037,Z1037⟩,(R u106 (R u100 Z1749 100) 106),Z2688⟩,⟨⟨(R u106 Z505 106),Z3830,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1205,Z1958,Z2886⟩,⟨⟨Z702,(R Z3935 u76 76),Z702,Z702⟩,(R Z1392 u123 123),Z2196,Z3155⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4010,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1554,(R u44 Z2448 44),Z3326⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3432,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z930,Z4033,Z930,Z930⟩,Z1584,(R Z2589 u122 122)⟩,⟨⟨Z331,Z3672,Z331,Z331⟩,⟨(R u21 Z1086 21),Z4129,(R u21 Z1086 21),(R u21 Z1086 21)⟩,Z1808,Z2790⟩,⟨⟨Z555,Z3877,Z555,Z555⟩,(R u57 Z1239 57),Z2011,(R u57 Z2925 57)⟩,⟨⟨Z760,Z3958,Z760,Z760⟩,(R u85 Z1475 85),Z2339,Z3237⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z968,Z4051,Z968,Z968⟩,Z1606,Z2639⟩,⟨⟨Z404,Z3756,Z404,Z404⟩,⟨(R u21 Z1142 21),(R Z4145 u50 50),(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R (R u100 Z1868 100) u108 108),Z2813⟩,⟨⟨(R u44 Z583 44),Z3901,(R u44 Z583 44),(R u44 Z583 44)⟩,(R Z1311 u28 28),(R u100 Z2050 100),(R u57 Z3002 57)⟩,⟨⟨Z784,Z3977,Z784,Z784⟩,Z1512,Z2399,Z3295⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3545,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z996,(R Z4071 u50 50),Z996,Z996⟩,Z1655,(R u100 Z2676 100)⟩,⟨⟨Z462,Z3797,Z462,Z462⟩,⟨Z1188,Z4163,Z1188,Z1188⟩,(R u37 Z1908 37),Z2853⟩,⟨⟨(R Z669 u69 69),(R Z3921 u76 76),(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1364 u28 28),(R u121 Z2109 121),Z3105⟩,⟨⟨Z812,Z3997,Z812,Z812⟩,Z1538,Z2421,Z3311⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3610,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1041,Z4091,Z1041,Z1041⟩,(R u106 (R u100 Z1753 100) 106),(R u100 Z2692 100)⟩,⟨⟨Z518,Z3840,Z518,Z518⟩,Z1216,(R u37 Z1969 37),Z2899⟩,⟨⟨Z714,(R Z3939 u76 76),Z714,Z714⟩,Z1424,(R (R Z2220 u108 108) u123 123),(R Z3181 u64 64)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4014,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1559,Z2471,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3351,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z906 u50 50),Z4019,(R Z906 u50 50),(R Z906 u50 50)⟩,Z1565,(R Z2485 u110 110)⟩,⟨⟨(R Z270 u5 5),Z3618,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u85 Z1062 85),Z4097,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1765,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z525,Z3860,Z525,Z525⟩,Z1221,(R u101 Z1985 101),Z2910⟩,⟨⟨(R Z723 u110 110),Z3944,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1433,(R u44 Z2233 44),(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3441,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z941,Z4040,Z941,Z941⟩,Z1589,Z2610⟩,⟨⟨Z346,Z3716,Z346,Z346⟩,⟨(R u85 Z1107 85),Z4134,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u100 Z1845 100),Z2795⟩,⟨⟨(R Z560 u76 76),Z3882,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u121 Z1265 121),Z2027,(R u121 Z2940 121)⟩,⟨⟨Z772,Z3963,Z772,Z772⟩,(R u85 Z1488 85),Z2382,Z3252⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3509,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z979,Z4058,Z979,Z979⟩,(R (R Z1632 u28 28) u64 64),(R Z2646 u123 123)⟩,⟨⟨Z429,Z3764,Z429,Z429⟩,⟨(R u85 Z1156 85),Z4151,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u37 (R Z1888 u5 5) 37),Z2832⟩,⟨⟨Z622,Z3909,Z622,Z622⟩,Z1326,(R u100 Z2055 100),(R u57 Z3013 57)⟩,⟨⟨Z790,Z3982,Z790,Z790⟩,Z1518,Z2406,Z3300⟩⟩,⟨⟨⟨Z139,Z3568,Z139,Z139⟩,⟨(R Z1015 u28 28),Z4076,(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R u37 (R u1 Z1672 1) 37),(R u100 Z2681 100)⟩,⟨⟨(R Z481 u42 42),Z3821,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1195,(R u101 Z1932 101),Z2860⟩,⟨⟨Z684,(R Z3926 u76 76),Z684,Z684⟩,Z1369,(R (R (R u106 Z2168 106) u110 110) u122 122),(R u57 Z3118 57)⟩,⟨⟨Z823,(R Z4002 u50 50),Z823,Z823⟩,Z1543,Z2428,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3388,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,Z4025,Z922,Z922⟩,Z1572,(R Z2511 u50 50)⟩,⟨⟨Z288,Z3649,Z288,Z288⟩,⟨(R u85 Z1069 85),Z4101,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R Z1788 u36 36),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z531,Z3864,Z531,Z531⟩,Z1225,(R u101 Z1995 101),(R u57 Z2916 57)⟩,⟨⟨Z740,Z3948,Z740,Z740⟩,(R Z1443 u76 76),(R u37 Z2278 37),Z3211⟩⟩,⟨⟨⟨Z61,Z3460,Z61,Z61⟩,⟨Z946,Z4044,Z946,Z946⟩,Z1596,Z2618⟩,⟨⟨Z365,Z3724,Z365,Z365⟩,⟨(R u85 Z1111 85),Z4138,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u100 Z1856 100),Z2799⟩,⟨⟨Z566,Z3886,Z566,Z566⟩,(R u121 Z1277 121),(R u100 Z2043 100),(R u121 Z2944 121)⟩,⟨⟨Z776,Z3967,Z776,Z776⟩,Z1500,Z2389,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3517,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z983,Z4062,Z983,Z983⟩,Z1644,Z2656⟩,⟨⟨(R u65 Z441 65),Z3784,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1166 85),Z4155,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u101 Z1894 101),Z2840⟩,⟨⟨Z647,Z3914,Z647,Z647⟩,(R Z1337 u122 122),(R u57 Z2080 57),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z794,Z3986,Z794,Z794⟩,Z1527,Z2413,Z3304⟩⟩,⟨⟨⟨Z152,Z3574,Z152,Z152⟩,⟨Z1029,Z4084,Z1029,Z1029⟩,(R u101 (R u65 Z1698 65) 101),(R u100 Z2685 100)⟩,⟨⟨Z502,Z3827,Z502,Z502⟩,Z1201,(R u101 Z1938 101),(R Z2881 u64 64)⟩,⟨⟨Z694,(R (R Z3932 u50 50) u76 76),Z694,Z694⟩,(R Z1389 u123 123),(R u44 Z2175 44),(R u121 Z3143 121)⟩,⟨⟨Z830,Z4007,Z830,Z830⟩,Z1547,Z2434,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3424,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z4030,Z926,Z926⟩,Z1580,Z2580⟩,⟨⟨Z300,Z3665,Z300,Z300⟩,⟨(R u21 Z1078 21),Z4126,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u100 Z1799 100),Z2768⟩,⟨⟨Z550,Z3874,Z550,Z550⟩,Z1230,(R u101 Z1999 101),(R u57 Z2922 57)⟩,⟨⟨Z753,Z3954,Z753,Z753⟩,(R u21 Z1449 21),(R u101 Z2320 101),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z959,Z4048,Z959,Z959⟩,Z1600,Z2626⟩,⟨⟨Z401,Z3729,Z401,Z401⟩,⟨(R u21 Z1133 21),(R Z4142 u50 50),(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R (R u100 Z1865 100) u108 108),Z2806⟩,⟨⟨(R u44 Z574 44),Z3898,(R u44 Z574 44),(R u44 Z574 44)⟩,Z1305,Z2047,(R u57 Z2953 57)⟩,⟨⟨Z781,(R Z3973 u50 50),Z781,Z781⟩,Z1507,Z2394,Z3292⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,Z4066,Z989,Z989⟩,Z1651,(R (R Z2673 u36 36) u50 50)⟩,⟨⟨(R u65 Z450 65),Z3792,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1171 85),Z4160,(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R u101 (R Z1904 u69 69) 101),Z2850⟩,⟨⟨Z654,(R Z3918 u76 76),Z654,Z654⟩,Z1341,(R u121 (R u106 Z2100 106) 121),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z805,Z3990,Z805,Z805⟩,Z1533,Z2417,Z3308⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3579,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1038,(R Z4088 u50 50),Z1038,Z1038⟩,(R u100 Z1750 100),(R u100 Z2689 100)⟩,⟨⟨(R Z506 u76 76),Z3832,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1213,(R u37 Z1959 37),Z2887⟩,⟨⟨Z705,(R Z3936 u76 76),Z705,Z705⟩,(R Z1393 u123 123),Z2209,Z3158⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4011,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1556,(R Z2459 u64 64),Z3327⟩⟩⟩,⟨⟨⟨⟨Z35,Z3434,Z35,Z35⟩,⟨Z932,Z4034,Z932,Z932⟩,Z1585,(R Z2591 u122 122)⟩,⟨⟨Z334,Z3684,Z334,Z334⟩,⟨(R u85 Z1103 85),Z4130,(R u85 Z1103 85),(R u85 Z1103 85)⟩,Z1809,Z2791⟩,⟨⟨Z556,Z3878,Z556,Z556⟩,(R u57 Z1242 57),Z2019,(R u57 Z2927 57)⟩,⟨⟨Z763,Z3959,Z763,Z763⟩,(R u85 Z1478 85),Z2344,Z3239⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,Z4052,Z969,Z969⟩,(R (R Z1628 u28 28) u64 64),(R Z2641 u123 123)⟩,⟨⟨Z405,Z3758,Z405,Z405⟩,⟨(R u21 Z1143 21),(R Z4146 u50 50),(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R (R u100 Z1869 100) u108 108),Z2814⟩,⟨⟨(R Z586 u28 28),Z3903,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1312 u28 28),Z2051,(R u57 Z3003 57)⟩,⟨⟨Z785,Z3978,Z785,Z785⟩,Z1513,Z2400,Z3296⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3546,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1010 u28 28),Z4072,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1656,Z2677⟩,⟨⟨Z465,Z3816,Z465,Z465⟩,⟨Z1189,Z4164,Z1189,Z1189⟩,(R u37 Z1909 37),Z2854⟩,⟨⟨(R Z670 u69 69),(R Z3922 u76 76),(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1365 u28 28),(R u106 Z2152 106),(R u57 Z3106 57)⟩,⟨⟨Z813,Z3998,Z813,Z813⟩,Z1539,Z2424,Z3312⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3614,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u21 Z1044 21),Z4092,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u100 Z1754 100),(R u100 Z2693 100)⟩,⟨⟨Z519,Z3841,Z519,Z519⟩,Z1217,(R u37 Z1970 37),Z2906⟩,⟨⟨Z718,Z3940,Z718,Z718⟩,Z1425,(R (R Z2221 u108 108) u123 123),(R Z3182 u64 64)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4015,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1560,Z2481,Z3333⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
