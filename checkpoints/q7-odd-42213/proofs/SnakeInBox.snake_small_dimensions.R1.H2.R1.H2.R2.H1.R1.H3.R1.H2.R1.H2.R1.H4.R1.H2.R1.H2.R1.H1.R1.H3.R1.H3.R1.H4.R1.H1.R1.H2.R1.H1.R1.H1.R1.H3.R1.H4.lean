import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 68723570810909) (lf 1859683) (lf 3162443)) (node (lf 2080563207) (lf 127008023109831) (lf 128108474212521) (lf 3473789)) (node (lf 10805829777) (lf 62128917192777) (lf 679987) (lf 138549069316126)) (node (lf 12819226767) (lf 104576584825608357357961242) (lf 14093884494345342271550) (lf 14362173526))) (node (node (lf 40133852209159) (lf 139100905971869) (lf 108203214782563847118798918) (lf 3318163)) (node (lf 87971199107208) (lf 936859236700815496) (lf 68727060930661) (lf 9664225296)) (node (lf 99517413531813) (lf 8855446076609906966728) (lf 8389566565) (lf 98967321215016)) (node (lf 11879686289) (lf 15101305051) (lf 1144052860462170336) (lf 131956697071716))) (node (node (lf 13758603405) (lf 1564833) (lf 66527500755045) (lf 3424615)) (node (lf 51131384602653) (lf 7315628109) (lf 69826572574799) (lf 125354526933016)) (node (lf 26940786663461) (lf 120960373522580) (lf 16712130775) (lf 123157382692916)) (node (lf 103915996995749) (lf 69825498701903) (lf 3277083) (lf 136355548954736))) (node (node (lf 15944596496403) (lf 15369576645) (lf 66528037642281) (lf 3424627)) (node (lf 8191210140627843072142) (lf 14027448519) (lf 13577312605488242360368) (lf 126454307012636)) (node (lf 4094042157) (lf 1108007568553951382) (lf 2072701) (lf 16643981379)) (node (lf 991273) (lf 140202699514015) (lf 3359031) (lf 991273)))) (node (node (node (lf 1613961) (lf 12685107357) (lf 59930162274341) (lf 3293515)) (node (lf 10604445847) (lf 1646665) (lf 136904835670185) (lf 3383707)) (node (lf 10805813393) (lf 123709085573321) (lf 2023635) (lf 548899)) (node (lf 62125695688745) (lf 14832853147) (lf 2089213) (lf 138552827412566))) (node (node (lf 10268844169) (lf 69823216705567) (lf 108203214782563297027211302) (lf 3473761)) (node (lf 32437673631771) (lf 12175328519692063703106) (lf 68727060930605) (lf 131951059927056)) (node (lf 15369314469) (lf 8855446076609772716176) (lf 8523817079) (lf 123156577386536)) (node (lf 132503030800529) (lf 16980386013) (lf 3227907) (lf 15772467302))) (node (node (lf 96217938927759) (lf 104466222547104) (lf 62129454243913) (lf 3211631)) (node (lf 8117414157133615939724) (lf 14832738501) (lf 69826438094895) (lf 131951596797976)) (node (lf 92919941079177) (lf 52232775721031) (lf 2039929) (lf 15772057652)) (node (lf 846776247694688404) (lf 69825364418591) (lf 3162411) (lf 139654620758136))) (node (node (lf 10537345173) (lf 1630279) (lf 128108608659657) (lf 3408249)) (node (lf 53328528793625) (lf 14966972615) (lf 1007733) (lf 136349911810076)) (node (lf 15906218149) (lf 53332287348809) (lf 14020088513050138345532) (lf 123158724870216)) (node (lf 1405189057927249944) (lf 53332690051153) (lf 3350935) (lf 1405189057927249944)))) (node (node (node (lf 1351829) (lf 12685058221) (lf 107598678076773038304034852) (lf 3408215)) (node (lf 18143619768329) (lf 99135754527523827993837576) (lf 893035) (lf 3506559)) (node (lf 303139) (lf 123709085573265) (lf 2056371) (lf 15301640227)) (node (lf 62125695639569) (lf 68725987057755) (lf 16980582625) (lf 15033262176))) (node (node (lf 13490266249) (lf 12819325087) (lf 9076870068535266394310) (lf 3375461)) (node (lf 120407194837147) (lf 1925327) (lf 139104396091621) (lf 86871619387416)) (node (lf 1368103) (lf 1761491) (lf 8523800679) (lf 15771959336)) (node (lf 483379) (lf 16980353181) (lf 3350935) (lf 139653412798566))) (node (node (lf 26940249612297) (lf 811075) (lf 57731273269289) (lf 3342703)) (node (lf 86441664369572614550798358) (lf 6376005711) (lf 140203773452495) (lf 86871887822876)) (node (lf 1044931881915957384) (lf 103366625961301253300994070) (lf 2056315) (lf 139650057355316)) (node (lf 319511) (lf 140202833862871) (lf 3326251) (lf 319511))) (node (node (lf 1286293) (lf 47833655336967) (lf 132506789404841) (lf 3506553)) (node (lf 53328528777233) (lf 1712209) (lf 1007735) (lf 92369580261406)) (node (lf 4228259887) (lf 48934106505241) (lf 139104127525053) (lf 15772221512)) (node (lf 12819325083) (lf 53332287299617) (lf 3293509) (lf 12819325083)))) (node (node (node (lf 4764917767) (lf 16980091053) (lf 1062975421309026468) (lf 3539287)) (node (lf 84628054144109948558278664) (lf 128107132035271) (lf 1958123) (lf 86871082516496)) (node (lf 1351717) (lf 123709085556881) (lf 1126035161941164210) (lf 16107044899)) (node (lf 132503030849705) (lf 53332555702301) (lf 2072801) (lf 138553498501216))) (node (node (lf 110512261243017) (lf 17114325151) (lf 9076870068535266164902) (lf 3506533)) (node (lf 33537319477275) (lf 6241787981) (lf 1957999) (lf 10201096216)) (node (lf 127005338443943) (lf 14832672917) (lf 974951) (lf 139649252048936)) (node (lf 4094074917) (lf 69825498701915) (lf 3211529) (lf 16644923512))) (node (node (lf 7674638256168252850312) (lf 1459221259950268482) (lf 66527500738633) (lf 3457393)) (node (lf 105014032031895) (lf 5302181903) (lf 1974385) (lf 109961632350236)) (node (lf 1433773) (lf 103367511432038389123694614) (lf 8523833435) (lf 15301640259)) (node (lf 434217) (lf 140202699612319) (lf 3375413) (lf 434217))) (node (node (lf 47830433718291) (lf 98531217785703672605851654) (lf 132506789388489) (lf 3375485)) (node (lf 10805829789) (lf 53331750412305) (lf 1007699) (lf 125354929586206)) (node (lf 7449600047) (lf 66526963769369) (lf 14093884496544902529118) (lf 139651399532616)) (node (lf 68723570860085) (lf 12986944728738332016672) (lf 3408201) (lf 68723570860085))))) (node (node (node (node (lf 1155209) (lf 68723570745373) (lf 6913040483) (lf 3195211)) (node (lf 5838725143) (lf 117661570236615) (lf 136905372803273) (lf 3506557)) (node (lf 15100813471) (lf 53331750363153) (lf 111830139851395718072385586) (lf 139648580960286)) (node (lf 16040452239) (lf 14967087323) (lf 9408965512754617893054) (lf 15772336214))) (node (node (lf 40133852274697) (lf 1564735) (lf 108203214782563847118798886) (lf 3375457)) (node (lf 87971199090824) (lf 1044945627757707400) (lf 62129722662989) (lf 109960827043856)) (node (lf 125905692598437) (lf 8265082710607389065360) (lf 8389566517) (lf 11274838056)) (node (lf 132503030833297) (lf 16980353243) (lf 3162371) (lf 136354743648356))) (node (node (lf 17043571204103) (lf 12685025441) (lf 57731273498697) (lf 3457383)) (node (lf 121508719763613) (lf 14832771277) (lf 69826572574767) (lf 126454038577176)) (node (lf 3288670247) (lf 14765555860) (lf 17114783975) (lf 125356405981236)) (node (lf 103366241173668) (lf 69825498701855) (lf 3522847) (lf 138554572243056))) (node (node (lf 1243008891927830546) (lf 15369609413) (lf 62129453998121) (lf 3473779)) (node (lf 1318945) (lf 14966989007) (lf 13577312604388730732592) (lf 10469859356)) (node (lf 7315267629) (lf 1108003719927611542) (lf 14020088513050675347548) (lf 16912449603)) (node (lf 991257) (lf 9371954918371161194702) (lf 3522871) (lf 991257)))) (node (node (node (lf 1220749) (lf 16980091067) (lf 107598678076773038304280644) (lf 3342667)) (node (lf 14362542231) (lf 44535120453701) (lf 8855486620552901755048) (lf 3408255)) (node (lf 15100813469) (lf 132505178595529) (lf 2023603) (lf 13422362659)) (node (lf 62125695688721) (lf 14967070875) (lf 2089209) (lf 139652339056726))) (node (node (lf 11342585993) (lf 4228243487) (lf 128108608643271) (lf 3490145)) (node (lf 50029859676187) (lf 1695949) (lf 68726792429645) (lf 136349106503696)) (node (lf 12148121765) (lf 1728595) (lf 8121147495) (lf 125355600674856)) (node (lf 1466419) (lf 15101304989) (lf 3252619) (lf 131956831289446))) (node (node (lf 113810124972175) (lf 565315) (lf 62129454243881) (lf 3244399)) (node (lf 8117414157133615890572) (lf 15906480269) (lf 110620845065368920025317422) (lf 136349643374616)) (node (lf 792726454291169416) (lf 52232641470535) (lf 13872496543863466164312) (lf 131953475846196)) (node (lf 103366241058964) (lf 105785658228184424664121374) (lf 3244331) (lf 139654889193596))) (node (node (lf 12147957909) (lf 47834058006599) (lf 128108608659625) (lf 3424633)) (node (lf 53328528793617) (lf 13893165199) (lf 958563) (lf 138548935098396)) (node (lf 15906218125) (lf 66526963769431) (lf 114852565098911132447113276) (lf 125357748158536)) (node (lf 1531963) (lf 53332690051105) (lf 3547567) (lf 1531963)))) (node (node (node (lf 1613973) (lf 12685058205) (lf 1062977070778040516) (lf 3424599)) (node (lf 1677910025) (lf 99135754527527676485877768) (lf 909419) (lf 3539327)) (node (lf 319523) (lf 132505178595473) (lf 1859795) (lf 15435874339)) (node (lf 11215841098488869093392) (lf 53332555816989) (lf 2072825) (lf 15772418144))) (node (node (lf 92919001391241) (lf 17114325179) (lf 9076870068535266394278) (lf 3391845)) (node (lf 119859250954395) (lf 1925339) (lf 139104127590573) (lf 10200834072)) (node (lf 6912548903) (lf 1794259) (lf 8523800663) (lf 131952670539816)) (node (lf 12550840499) (lf 9298167940976811278492) (lf 3416479) (lf 16107044971))) (node (node (lf 6493974569610265067656) (lf 1613893) (lf 66528037642341) (lf 3375473)) (node (lf 86441664369572614550765582) (lf 7449747535) (lf 140203773452463) (lf 10469269532)) (node (lf 1044931881915941000) (lf 103367511432038939215151126) (lf 8523849851) (lf 13422362691)) (node (lf 4228276263) (lf 123710025097375) (lf 3178801) (lf 4228276263))) (node (node (lf 12147990677) (lf 56630687948871) (lf 136904835915977) (lf 3539321)) (node (lf 53328528744465) (lf 53331750412361) (lf 974931) (lf 98966650126366)) (node (lf 7449485359) (lf 66526426882073) (lf 1139548160517701820) (lf 131954818023496)) (node (lf 9224227824150620029082) (lf 12986944728738600517712) (lf 3211591) (lf 9224227824150620029082)))) (node (node (node (lf 4765048839) (lf 16980091037) (lf 1062977070777794724) (lf 3440987)) (node (lf 720660063086346376) (lf 114912455614601) (lf 1925347) (lf 9663963152)) (node (lf 55528357437477) (lf 132505178579089) (lf 8389599349) (lf 16643981347)) (node (lf 11879702673) (lf 68725987057693) (lf 2040049) (lf 139653010145376))) (node (node (lf 10537279629) (lf 140200551866527) (lf 9076870067985174806694) (lf 3539301)) (node (lf 51129505521691) (lf 7315529805) (lf 69826572574823) (lf 109961363914776)) (node (lf 11678318759) (lf 14765670596) (lf 974935) (lf 12080144436)) (node (lf 3557072917) (lf 53332690001999) (lf 3391763) (lf 16913358972))) (node (node (lf 7674638256168252833928) (lf 13758963909) (lf 66527500738601) (lf 3482023)) (node (lf 105014031999119) (lf 7449862223) (lf 62129856946257) (lf 117658213859356)) (node (lf 128655344124076) (lf 122609976533143) (lf 8523833403) (lf 15435874371)) (node (lf 434201) (lf 140202699579599) (lf 3391797) (lf 434201))) (node (node (lf 47830433718279) (lf 118211393167559) (lf 132506789388457) (lf 3391869)) (node (lf 88521357598865) (lf 53331750395977) (lf 1007667) (lf 126454441230366)) (node (lf 11879702695) (lf 66526426767385) (lf 14093884496544902529086) (lf 123159664394326)) (node (lf 68723570860061) (lf 12986944727638820388896) (lf 3424585) (lf 68723570860061))))) (node (node (node (node (lf 1220745) (lf 11658617006051033448476) (lf 15504023779) (lf 3244363)) (node (lf 5838659591) (lf 126457663258823) (lf 136905372803241) (lf 3539325)) (node (lf 88521223381137) (lf 62127843385361) (lf 2056439) (lf 11274616867)) (node (lf 8781505959783715618958) (lf 14832853203) (lf 17114833145) (lf 131955757547606))) (node (node (lf 40134926016521) (lf 4228341791) (lf 108203214755541699262988326) (lf 3408225)) (node (lf 1269787) (lf 1044949476249747592) (lf 62129722662957) (lf 117657408552976)) (node (lf 12148088997) (lf 8855446076609906966672) (lf 7852564533) (lf 109962437656616)) (node (lf 11879653521) (lf 14832853149) (lf 3187075) (lf 138553766936676))) (node (node (lf 25840603766799) (lf 1548465) (lf 57731273498665) (lf 3506535)) (node (lf 8117288054694580748428) (lf 15906513101) (lf 69826438291535) (lf 10201423896)) (node (lf 3288670245) (lf 1761367) (lf 17114783959) (lf 126455917625396)) (node (lf 103366241173652) (lf 69825364451415) (lf 3178789) (lf 139654083887216))) (node (node (lf 10537345173) (lf 1679557) (lf 66527500509225) (lf 3252619)) (node (lf 18144022470673) (lf 16040730831) (lf 132507057660081) (lf 15771861020)) (node (lf 7315234853) (lf 1108007568553853078) (lf 14020088513050675347516) (lf 17046683715)) (node (lf 3557105689) (lf 9371954918371161129118) (lf 3227961) (lf 3557105689)))) (node (node (node (lf 1351821) (lf 103916399665309) (lf 107598678076773038304280612) (lf 3359055)) (node (lf 14362591383) (lf 40136939708425) (lf 9150666052578913616040) (lf 3441023)) (node (lf 10805780625) (lf 114912858284177) (lf 2056419) (lf 14362001443)) (node (lf 62125695672361) (lf 9224371956933029675162) (lf 2089201) (lf 125359358771296))) (node (node (lf 11342651529) (lf 8523341871) (lf 131407277777095) (lf 3514795)) (node (lf 10404369013426501156891) (lf 1925325) (lf 68726792429613) (lf 138548129792016)) (node (lf 15369347237) (lf 6107619411) (lf 8121147479) (lf 126455112319016)) (node (lf 434227) (lf 16980353229) (lf 3293443) (lf 136354877866086))) (node (node (lf 113811198828687) (lf 581699) (lf 66527500755017) (lf 3285391)) (node (lf 1302559) (lf 1695823) (lf 110621361578709332567638062) (lf 138548666662936)) (node (lf 1044931881915957412) (lf 52232641372183) (lf 16712130793) (lf 136351522422836)) (node (lf 516135) (lf 123710025195679) (lf 3260715) (lf 516135))) (node (node (lf 1253525) (lf 56630151028807) (lf 136905372803303) (lf 3449251)) (node (lf 18143888220177) (lf 16040714383) (lf 958547) (lf 139648446742556)) (node (lf 1433647) (lf 53332287348761) (lf 14020088509751603462204) (lf 126457259802696)) (node (lf 4228358203) (lf 53332555800657) (lf 3178821) (lf 4228358203)))) (node (node (node (lf 1613989) (lf 16980091061) (lf 1062977070778040484) (lf 3473751)) (node (lf 2214797333) (lf 99135754527527676485861384) (lf 876643) (lf 83572547584016)) (node (lf 417827) (lf 123709085556937) (lf 1859763) (lf 876579)) (node (lf 11879702697) (lf 68725718605853) (lf 16980517089) (lf 131956428636256))) (node (node (lf 110511187435657) (lf 12819226783) (lf 8781695141208057757862) (lf 3424613)) (node (lf 119859250970779) (lf 128657491869900) (lf 8855504637150434525356) (lf 92369177608216)) (node (lf 6912598055) (lf 14698602707) (lf 1040503) (lf 136350717116456)) (node (lf 12483723443) (lf 1826911) (lf 3547567) (lf 16108052592))) (node (node (lf 7674566190327676371080) (lf 55530505183301) (lf 62129454227529) (lf 3408241)) (node (lf 105014166282391) (lf 6375989319) (lf 131407143362735) (lf 92369446043676)) (node (lf 385059) (lf 103367511405016791359471638) (lf 8389615707) (lf 14362001475)) (node (lf 4228177943) (lf 140202699612375) (lf 3211569) (lf 4228177943))) (node (node (lf 1482901) (lf 56630687883271) (lf 136904835915945) (lf 3187075)) (node (lf 88521357631641) (lf 62127843434569) (lf 974899) (lf 117658348077086)) (node (lf 4228243495) (lf 66526963769417) (lf 2089087) (lf 136352864600136)) (node (lf 1548349) (lf 12986944728738600517664) (lf 3227975) (lf 1548349)))) (node (node (node (lf 1122313) (lf 103915996946589) (lf 1892455) (lf 3277149)) (node (lf 87971199107220) (lf 128106595147913) (lf 2056427) (lf 92368640737296)) (node (lf 55528894341157) (lf 132506252353737) (lf 8121131109) (lf 16912449571)) (node (lf 132503030849681) (lf 68725718491165) (lf 2040033) (lf 126459138850916))) (node (node (lf 95118293082253) (lf 140200551768223) (lf 1908841) (lf 3359079)) (node (lf 51131384569883) (lf 6241755205) (lf 62129856897103) (lf 117657945423896)) (node (lf 15436464295) (lf 14765670548) (lf 17114800375) (lf 109963242962996)) (node (lf 7852171285) (lf 69825498701911) (lf 3326229) (lf 17046683755))) (node (node (lf 82814444134824463330082835) (lf 15369576645) (lf 57731139051561) (lf 3359091)) (node (lf 7010483411371519295630) (lf 7449731087) (lf 13577312605488510992464) (lf 123155772080156)) (node (lf 1417261) (lf 1108007568553951430) (lf 17114816731) (lf 1925187)) (node (lf 991285) (lf 122609976598687) (lf 3473717) (lf 991285))) (node (node (lf 5838675991) (lf 127007486189767) (lf 136904835899593) (lf 3416479)) (node (lf 10805829785) (lf 62128917192781) (lf 811091) (lf 131951999451166)) (node (lf 12819226791) (lf 6241869907) (lf 14093884496544902398014) (lf 125358687682646)) (node (lf 33538661785629) (lf 15101305041) (lf 3457353) (lf 33538661785629))))) (node (node (node (node (lf 1351817) (lf 12685107381) (lf 1876069) (lf 3260747)) (node (lf 118208171548823) (lf 126458200178887) (lf 132506789159081) (lf 3359103)) (node (lf 10805813401) (lf 62128917192721) (lf 2023651) (lf 12080021539)) (node (lf 1450033) (lf 16846135515) (lf 17114833137) (lf 136353804124246))) (node (node (lf 9740061028098951421958) (lf 8523341883) (lf 108203214782563847118569510) (lf 3440993)) (node (lf 17044376608787) (lf 1044949476249731208) (lf 68727060930637) (lf 15771762704)) (node (lf 125906229469349) (lf 8855446076609906933904) (lf 2023543) (lf 117659019165736)) (node (lf 16174686377) (lf 15101305037) (lf 3195139) (lf 139653278580836))) (node (node (lf 43432789811215) (lf 1548449) (lf 66528037642343) (lf 3178861)) (node (lf 8117414157133615939732) (lf 14027432077) (lf 69826438291503) (lf 15771828248)) (node (lf 3288670217) (lf 48934106587207) (lf 16577781975) (lf 12080472116)) (node (lf 99517749035156) (lf 69825364418639) (lf 3227941) (lf 138555109113976))) (node (node (lf 99516339658901) (lf 1876165) (lf 136904835916005) (lf 3375481)) (node (lf 53328528793629) (lf 14027448463) (lf 974965) (lf 131951865233436)) (node (lf 7315365933) (lf 9076798001593970114710) (lf 14020088513050675216444) (lf 117661166649416)) (node (lf 8120606745) (lf 1843297) (lf 3178813) (lf 8120606745)))) (node (node (node (lf 1613965) (lf 139100906021045) (lf 107598678058756990325784612) (lf 3359063)) (node (lf 1253401) (lf 99135754527527676485877828) (lf 1925227) (lf 3473791)) (node (lf 15100813465) (lf 132506252353743) (lf 2056403) (lf 15033172003)) (node (lf 62125695672337) (lf 1810525) (lf 2089185) (lf 126458870415456))) (node (node (lf 13490135177) (lf 8523341855) (lf 128108608413863) (lf 3539297)) (node (lf 102815008792731) (lf 1794255) (lf 110016824881924623630434348) (lf 85772107743256)) (node (lf 15369412773) (lf 5839151123) (lf 991351) (lf 11275165736)) (node (lf 3557187603) (lf 14832738461) (lf 3326211) (lf 138553901154406))) (node (node (lf 113261375783055) (lf 680003) (lf 66527500754985) (lf 3309935)) (node (lf 86441664234464075638292494) (lf 5436465223) (lf 110621361574202983892762670) (lf 139648178307096)) (node (lf 1044928033423917192) (lf 103367511432038939215151174) (lf 16712122600) (lf 138550545711156)) (node (lf 516119) (lf 123710025162959) (lf 3309867) (lf 516119))) (node (node (lf 12147957909) (lf 56630687899719) (lf 132506789404873) (lf 3473785)) (node (lf 53328528777241) (lf 8781650092566125265038) (lf 958515) (lf 10603487262)) (node (lf 3288719399) (lf 66526426882121) (lf 16980353213) (lf 13422649416)) (node (lf 12819325107) (lf 53332555735073) (lf 3227973) (lf 12819325107)))) (node (node (node (lf 882795696851353736) (lf 12684992669) (lf 1044961022799544484) (lf 3490135)) (node (lf 2214797321) (lf 114912455614661) (lf 1941739) (lf 85771570872336)) (node (lf 811043) (lf 132506252353741) (lf 1728691) (lf 1925155)) (node (lf 97318524493969) (lf 68725987057741) (lf 2072817) (lf 136354475212896))) (node (node (lf 110512261177481) (lf 17114325167) (lf 9076843046387410583718) (lf 3457381)) (node (lf 1286173) (lf 5436448837) (lf 9298240007368015970476) (lf 98966247473176)) (node (lf 6912532487) (lf 14832787653) (lf 7986798679) (lf 138549740404776)) (node (lf 1482805) (lf 53332690034775) (lf 3383707) (lf 16643981419))) (node (node (lf 7674638256168252850316) (lf 1459208065542299714) (lf 62129454227497) (lf 3441009)) (node (lf 87421577519247) (lf 7449731143) (lf 8855513644349823500462) (lf 98966515908636)) (node (lf 10994736881380318609442) (lf 103367511432038939215052822) (lf 8389615675) (lf 15033172035)) (node (lf 11437512784544167936022) (lf 122610245099679) (lf 3326257) (lf 11437512784544167936022))) (node (node (lf 1237015) (lf 98530627489893313900199942) (lf 128108608430249) (lf 3219847)) (node (lf 88521357631633) (lf 62128917192783) (lf 1007715) (lf 123155906297886)) (node (lf 7449468967) (lf 53332287234073) (lf 69826438225983) (lf 138551887888456)) (node (lf 33539064504349) (lf 12986944728738600452128) (lf 3375433) (lf 33539064504349)))) (node (node (node (lf 40133315338247) (lf 139100905971885) (lf 61029942616163) (lf 3211615)) (node (lf 84122707067016) (lf 1044949476249747652) (lf 1941613) (lf 98965710602256)) (node (lf 10773132750418941878306) (lf 132505178546321) (lf 8121131061) (lf 17046683683)) (node (lf 11879686313) (lf 12839492372788972978204) (lf 1974497) (lf 15772450916))) (node (node (lf 112710479126669) (lf 1564861) (lf 62129454243941) (lf 3408231)) (node (lf 51129505521685) (lf 7315497029) (lf 62129856897071) (lf 123155503644696)) (node (lf 1384489) (lf 14094467220) (lf 16712130791) (lf 117659824472116)) (node (lf 93091568025196665124454420) (lf 53332690001951) (lf 3522841) (lf 17047576702))) (node (node (lf 1220629) (lf 1646789) (lf 66528037642313) (lf 3391859)) (node (lf 8191210140627843104910) (lf 100949364644900102929432590) (lf 13577312605488510992432) (lf 125354795368476)) (node (lf 3288703013) (lf 999917328870719638) (lf 17114816699) (lf 16107044931)) (node (lf 335897) (lf 140202699579551) (lf 3522869) (lf 335897))) (node (node (lf 5838659603) (lf 127008023060679) (lf 136904835899561) (lf 3441021)) (node (lf 123705863954585) (lf 53331750395921) (lf 811059) (lf 136350046027806)) (node (lf 16040452263) (lf 6241869851) (lf 14093884496544365527102) (lf 126458199326806)) (node (lf 68723570810925) (lf 123709890896033) (lf 3490121) (lf 68723570810925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f361378369069d 0x8bc3e7c5530af9 0x8dc0ad47d18a6a 0x13e42be42338466) (w 0x19f4319423789e6 0xd423e9c6550c67 0x7121a8c35709e6 0xf6c1ae43578426)) (q (w 0x1a2430747d58a8a 0x178634485e08faf 0x19ea3ecc3c30fa1 0x1f7631287db8cfa) (w 0x1f861fa87df8ac6 0x13a3f1c4ab072e 0x1454219404f8306 0x12ec2bd47e58a16))) (q (q (w 0x13d428083528fcf 0x14062a2836089eb 0x19e43f4c6890d0d 0xd7c28483648fd7) (w 0xd9612f833e86bf 0x1f6c32a47ed80ea 0x1fc626e85630fdf 0x164c3f9c59d0f31)) (q (w 0x8c411a815a8feb 0x1fde07e80a08463 0x199a3fcc4030841 0xcf23fdc6870d12) (w 0x40c37f47fd80de 0x164c3e547ff8f2e 0x19dc30148018b16 0x43c07e86f69007)))) (q (q (q (w 0x1b342c486ce900b 0x20263448622900f 0x20361fc880b8d0e 0x16de2db865d0a05) (w 0x11cc32ec53f0a9d 0x204622384e0901f 0x1f1c409c5890f91 0x196c30a48159002)) (q (w 0x120420948178c86 0x183e404860e9033 0x18b43154809869e 0x206e27c85788c57) (w 0x96c19d481d869e 0x20860e7857c903f 0x1b5a411c6890cf1 0x67c0ad482580de))) (q (q (w 0x96e12d8342904f 0x20a629e85410f15 0x194a415c06f0e41 0x20be31e882d8d12) (w 0x27a418c06f0e99 0x1bc3a8483380de 0x173c3108608906b 0x207241bc1570552)) (q (w 0x153a16cc2d905ba 0x16c42e842dd8912 0xcc419e45d182ae 0x20e629987c8903b) (w 0x20ee1fb880b0fa1 0xcf2412c0691049 0x19f42ed483d8762 0x1b2422986c08bb7))))) (q (q (q (q (w 0x21060878740907f 0x18f2421c66d0cd5 0x211e31888458d12 0x55a424c5590af9) (w 0x20b434345cf8b9e 0x67c09081528d0f 0x212e11b8352905b 0x213608380670145)) (q (w 0x213e24381a702a1 0x1972428c66d0cfd 0xe6c2b3442f885e 0x215600e80a290a7) (w 0x28242bc0f107ed 0xe3c2b34859806a 0x2176133833e90b7 0xf8a42fc0650145))) (q (q (w 0x97420b438b8716 0xaa4401864887c7 0x184a401c4cb0c93 0x218634686138cda) (w 0x19b42fd4863869e 0x16a2433c62710cb 0x21a600085cb0cca 0x104c20b8169096d)) (q (w 0x83c10f815a82d3 0x87e3ef83f2841f 0x16ce2d9867b0acd 0xfec33dc7dd0acd) (w 0x21b6332860490d7 0x21be29983bd069d 0x15f2438c1b302b5 0x16c42d748739016)))) (q (q (q (w 0x1a4431583f28b5f 0x185a2d8c7d90786 0xc041fd46178c5a 0x21de33d83f490eb) (w 0x56a43cc60f07e9 0x18b42ff487b8abe 0x16fe2da85be8bff 0x2316c30707f1)) (q (w 0x158a2d4c5ab0b52 0x16d42f145ab857e 0x21f609c815a8bc7 0x1d0c250859b0e95) (w 0x166c250873290ff 0xa4a441c72b1103 0x322442c30108c6 0x16d42ef4887815e))) (q (q (w 0x177e43481568b6b 0x55a434c301051d 0x13dc20545cb8b96 0x181630282a89113) (w 0x56a445c20702b5 0x1962106c21d041a 0x1966314821d8cb6 0xe32446c3fb09c6)) (q (w 0xe362ae83d90162 0x1a8a1ecc65b0bf9 0x32a2fec301060e 0xc8402d488f8076) (w 0x224e25984149123 0x168e2d285a30001 0x16960c381f50491 0x21ea44ac0ef07e9)))))) (q (q (q (q (q (w 0x404124449d893a 0x17c1c7833c90f7 0x22661338416912f 0x226e1a8860f07f1) (w 0x227639383bd0e71 0x15244fc23b0b05 0x1dc04d48a18052 0x14c16383209147)) (q (w 0x2c406348a580b2 0x229e25085628163 0x22a625481ff0ac9 0xfca17dc2fb07e5) (w 0xec45048ab8c1e 0x157e2af889e9143 0xd3a44fc0390145 0x84444548ad89f2))) (q (q (w 0x15e434384de8423 0x22be198833e9117 0xd54458c4fd0841 0x22d618282929167) (w 0x16245bc04d01bd 0x12ec2bc48b98092 0x2a405588369177 0x22fe34384e0917b)) (q (w 0x19b434648c18af2 0x2316269815a9187 0xd72463c8510c69 0x85c0ad43cf879e) (w 0x208c31e48c98412 0x128421185650c7b 0x11f42a748238806 0x109c40b83549197)))) (q (q (q (w 0x208e2908822919b 0x20da467c1190395 0x1092468c4c5098e 0x11cc2a748d389fa) (w 0x195e336865691ab 0x1284211864109be 0x154c25d882291af 0x100c25d88d691b3)) (q (w 0x236e00381c691af 0x1f4246ec06b0146 0x211c20648df8792 0x238e3e984de91c3) (w 0x18d2472c4f70841 0x231c20646358cda 0x1484256811b0ad6 0x230e46186408237))) (q (q (w 0xd3a460c5531181 0x196c32148e78c2a 0x46e101811a8c87 0x1d42474c02f10bd) (w 0x11445e48eb83b2 0x10c02285de91db 0x34406980a9014e 0x12842b2404381ca)) (q (w 0x177e32d8636814f 0x18de05080050139 0x28c32dc009067d 0xd0a478c06d11df) (w 0x119c2a748f3871e 0x71247bc53f11eb 0x195c2fd48f980de 0x94182829509c6))))) (q (q (q (q (w 0x159c428866a804b 0x17ee28d85530a96 0x199a32bc8d306a9 0x9bc2a583510fae) (w 0x1fec2a5466b86de 0x7ce05781f290a3 0x214629488510f9d 0x77c47dc1e10d95)) (q (w 0x196a47fc59d11fb 0x43c05188dd0a2e 0x240e0db88309203 0x1dca0bec17d0275) (w 0x1ee2482c78504de 0x1bc19f490783c2 0x158c3f784e29213 0x167448189008fdf))) (q (q (w 0x22e612288b89203 0x2402481c06b0145 0x14540e1490183c2 0x8c2486c4151217) (w 0xc1414a412b8256 0x244628a81c6921f 0x2489c3311211 0x154c3f745af8b5e)) (q (w 0x245604186fc8fdf 0x28a48bc26f084d 0x4bc0e349198052 0x247620184229237) (w 0x160a467c1f5119d 0x34065491f8972 0x248e20184249243 0x21841a9492584de)))) (q (q (q (w 0x249629b892490c3 0x249e34a81910d91 0x14cc25d826f1199 0x24a61b88774919b) (w 0x190247fc90111fd 0x82c0ad46418cda 0x146c428420b8432 0x214620284308433)) (q (w 0x170a478c50911e1 0x7843a645c38bd6 0x23fc2ce85eb83b2 0x24062a9857a91ff) (w 0x17ba41cc52d1071 0x13a436c2a910da 0x126426b404f85da 0x12d624b84b489af))) (q (q (w 0x153a25bc497096d 0x19c1ab492b8a82 0x12be24884ae80cf 0x962496c50b0389) (w 0x93413b42598496 0x9e6126827884ef 0x133208fc111023d 0x92c12b44cd8926)) (q (w 0x133e24984ce84af 0x2282265c4930995 0x110c49248a1820a 0x1f3629b87cc924b) (w 0x235a2fdc5290bf5 0x10fc46c48d7887e 0x1f8e29087e291b3 0x19aa16cc3c705b1))))))) (q (q (q (q (q (q (w 0x644012466b8a6e 0x233622488cc804b 0x208a468c49311a1 0x16b40004823887e) (w 0x62d380008b5b 0x55a02ec5bb00b9 0x17340ab45a78b92 0x16ee30082a882af)) (q (w 0xaa22e4c6030551 0x182415445cd8c0e 0xaa630582a88c03 0xe0216fc60d05bd) (w 0x197c28143818c36 0x181e33085028c07 0xb7a281c6630a05 0x19f402e42df8d12))) (q (q (w 0x180e33e860280bb 0x169a303c66d0c0d 0x19d42dd45a78cea 0x633b80008b77) (w 0x171a2e4c6770b91 0x19942f245c78cca 0x17be33285ee8bcb 0x55a2fac6650be9)) (q (w 0x19342e641578c9a 0x17c631085f08b9b 0x18022d6c6210b59 0x17a42de46018c42) (w 0x175e2f485d68b7b 0x23622f4c53111ad 0x14cc16c46098a62 0x182e226866a85b3)))) (q (q (q (w 0xad2012c4630049 0x1484053460d8f72 0x29c05e8562814f 0x1a2c2e187db01a2) (w 0xf2411788df0d26 0x1d1205ec4a10aa6 0x16a230dc73d04de 0xd4c1a8832f04e2)) (q (w 0x1d2c25d87448c43 0x197e09281c68c9b 0x19863a584530e85 0x198e229845f0ed5) (w 0x199622084530f55 0x19ae28d851d0f49 0x147e28e851f0e85 0x19b639e84590e85))) (q (q (w 0x34a05ec5210179 0x34c02380d111da 0x34e1298340808f 0x70a33ac37710e9) (w 0x72a33bc1b30022 0x13dc2b1467d9242 0x148431987db081a 0x21d618082948d13)) (q (w 0x19de0d986770389 0x6860d0819b02b5 0x100c25d81330845 0x23661dc884891af) (w 0x23b617b82fd0551 0x2472497c4a309b9 0x6cc0f949318266 0x19de33b81a09267))))) (q (q (q (q (w 0xfd249ac80b07e9 0x109249bc3930772 0xf0c2c049398266 0x14d446b493b845e) (w 0x24f6039833c91af 0xcf240fc3ad103d 0x12ec210493f80ea 0x8a42be49418806)) (q (w 0x45c20687108453 0x128420549438222 0x9443ac8763128b 0x154c05349478496) (w 0x8162f382049293 0x1cc065800f0681 0x7ec2ab85668bcf 0x25362a285829297))) (q (q (w 0x253e0b881730af5 0x25460b881730b01 0x12442dd8647095d 0x151c13f835c92a7) (w 0x125624a840c92ab 0x19ba4abc5d70551 0xb6c21049598bbe 0xadc12b42d585aa)) (q (w 0x256e201840a85b7 0x248a4aec3310681 0xb4c2bc49238a56 0x12524afc3c107f2) (w 0x5842b244958922 0xcc449e4961895a 0x2226444856492c7 0x19c24b2c2f30525)))) (q (q (q (w 0x192c26549678bfe 0x25a62ad857a8c97 0x25ae19f82c90765 0x132a4b6c6430cdd) (w 0x219c14a44cb8ca2 0x13c42bf465187f2 0x1606461857f8b02 0x15aa433c5391261)) (q (w 0x57c0b0840d09ee 0x1f6c319852102c6 0x158c463840a8ad7 0x24c629084ab056e) (w 0xa924aac33112a9 0x1f3a237c46f04fe 0xf0c3e54935926a 0x154c43b496f8e02))) (q (q (w 0xcfc16482b492e3 0xee43004973867a 0xee430249758782 0xe3c40e49778782) (w 0x25ee170832092f3 0x15606d80d500a9 0x72a06ac511038d 0x154c10f40db8426)) (q (w 0x25fe319840a92fb 0x1fb24c0c5391271 0x15542b149838662 0x10c40bf813a930b) (w 0x50426f413b886e 0x5fe10e840d123a 0x261e1fa880b0af1 0x1b524c4c5530af1)))))) (q (q (q (q (q (w 0x12ac205498b92c6 0x1dd24c6c52104aa 0xfe24c7c37906ee 0x6c13b42d585aa) (w 0xb4c16784208037 0xa3c3a942d585aa 0x15a4c8c24d0496 0xd72001c0590006)) (q (w 0x210c2a5405787aa 0x10c421784329327 0xba41ad8282885f 0x10c607f88dc86b7) (w 0xcfa4cac62b0ce1 0xe6c3f0499784ba 0x166c399499981de 0x12ec2a987f09337))) (q (q (w 0x267e301868a933b 0x14c425d85531115 0x2f604180bc9117 0x1c844d0c02f1205) (w 0x43c2ce873503ba 0x128420c872a9347 0x145c48449a5893e 0x167439a49a78012)) (q (w 0x43c051882b03ba 0x26a608780a29057 0x1cca4d5c1dd0e69 0x26b6392845f0b3e) (w 0x237c37889a70861 0x26b42a586670fd2 0x146c41581dd0e42 0x1ce429485990e6e)))) (q (q (q (w 0x1c94393836f0b1e 0x244a218c7351346 0x77439089a38012 0x167441587350862) (w 0x20ae2c987368863 0x154c4d28369043d 0x1ccc393889d0a46 0x144c198838f0e6e)) (q (w 0xd0c2c9859b0606 0x24392869d067e 0x28c0178029000e 0x77439a858b0e72) (w 0x2696218872900da 0x159c4d3c7dd07ed 0x148c2a98201060e 0x1b5434e87370e66))) (q (q (w 0x4342c9859b0e72 0x26b6071858b020e 0x26b436a839b0e6d 0x10c439481070b26) (w 0x162c44e49a5934a 0xf0c2c58738935b 0x15041b080870de2 0xed421887290662)) (q (w 0x10c62188729135a 0xd4a4d6c4f906a5 0x26924d7c3f50c1e 0x26541fc44318862) (w 0x16cc34549a58a96 0xe6c10087cf0aa6 0x10c621889aa9363 0x26924d5c45f0a95))))) (q (q (q (q (w 0x153a4d2c45f0602 0x9b421049b388da 0x12ec2bf426d897a 0x236e28b88da936b) (w 0x210c2b184f10a95 0x26de31286270fb6 0x72c28b80151211 0x15b24dcc06f038a)) (q (w 0x91c46e49bb918e 0x1bc28b81c511bb 0x28c12381ca937b 0x24244dfc009002a) (w 0x26f603789bd1383 0x26ba218c4310e42 0xfca4e1c87709f2 0x14b41df854b132a))) (q (q (w 0x234e46987cc938b 0x127c23384050825 0x272629987ce938f 0x262e1c7839b1315) (w 0x1ad24e5c26f06a1 0x1c824e6c43103c6 0x162c39a49cf83b6 0x273439a49d1939a)) (q (w 0x148422989b6939b 0x78c39a49b78942 0x21ce43983f493a7 0x14fc2338405085d) (w 0x275e25d872d13ab 0x12e4395859b0e66 0x1f844c3888113b3 0x27344e887390aa6)))) (q (q (q (w 0x22064e887390a6a 0x139c29089d9130d 0x274439c85531102 0x139e4e6882b139a) (w 0xdf420582c10c09 0x188413584ed09fa 0x1c821bec53306a6 0x29c4c584110372)) (q (w 0x1cdc2a985210942 0x27344e887390b26 0xa3c1be87271057 0x18cc3ed87d710ca) (w 0x189431186270126 0x1c1418083f90ca2 0x10c435a872f0e46 0x24e27389d10e72))) (q (q (w 0x266a1bec16512a5 0x24e21e89cd0126 0x188403c807b0b5d 0xb7a03dc6050552) (w 0x1f5c260826b05b2 0x1f5c03d82d98fd2 0xfe439386230a66 0xcec1c883010662)) (q (w 0x164c2cd87370e66 0x1c140498253057a 0x10c435a872f0e46 0xe3c4e689d10e72) (w 0xe5c03d409389ce 0x1ccc180839105b2 0x1f5c2c9859b0e6e 0x1ad439787230e0a)))))))) (q (q (q (q (q (q (q (w 0x14cc27389cd0862 0x108203dc9d10e72 0x19461a882df902e 0x188c1fc83011335) (w 0x1c9a03dc9cd00f6 0x2734049807b1256 0x24e29888ba80f7 0x188c23387e90e5a)) (q (w 0x154c18083f91256 0x164c2cd87370e66 0x22ee25c89d69103 0xfe431187e90af2) (w 0x1cdc39985530602 0xd5a4c5c5930b36 0x76c390835780e6 0x14cc4c5499b8a16))) (q (q (w 0x1ec39588810e4e 0x1ee4e689d10e72 0x220620185211289 0x142419e8073139d) (w 0x18124a2c4310d6a 0xb540dc811f0b8e 0x18ac20680a712c2 0x1a4431987db0c82)) (q (w 0x12ec2bc868b0d1a 0x1484201888b0a62 0x11cc39588830e5a 0x25142a7843d08fa) (w 0xe6c1c883970daa 0x166c39b87330aa6 0xe3c03d87250b26 0x1ce4397872309ce)))) (q (q (q (w 0x137203dc9cd13a2 0x1f6c10e856307da 0x12ec2bc868b0d1e 0x1cb42a985210a62) (w 0x1cdc39588830e66 0x10f423e848308e6 0x1c9c392892b0b26 0x10c435a836d06ee)) (q (w 0x6e64e689d10e72 0x1fa404988d50e59 0x154c1f785630cf2 0xfb634384dc85ab) (w 0x1cb41f7c4bb0126 0xb542a7843d08e6 0x255c0c942d58aa6 0x138c0b084c10986))) (q (q (w 0x1f6c10e80a709ba 0x139e2a9868b0d1e 0x13fc10981bf0e41 0x1a1420682490b6a) (w 0x25840b0815f0462 0x138c0c3819302ba 0x148439885df043a 0x1c8433b824889ff)) (q (w 0x1cc40ae81ff0462 0x14d43e7467783ea 0x29c33b883703da 0x17242ea84ff0d02) (w 0x1a7438284c10986 0x1cbc39584e70aa6 0x94c19d44ff8e46 0x18cc3ed83311056))))) (q (q (q (q (w 0x137429986550e4e 0xe5c27384ff0af2 0x115410f838f0722 0x148416a87250602) (w 0x1cbc391872b1106 0x1bc404a80f301c6 0x1ec07786d501d2 0x1ccc21886b50372)) (q (w 0x164c39b85530b36 0x2564e88739139a 0xcea16ac43d0a9d 0x94c39384e78662) (w 0x1c94149829504de 0xe3c16a854f08fa 0x1a44432862b07e6 0x1cb227fc0930d1a))) (q (q (w 0x1ec04b84ff11ea 0x154c21886b50372 0x1ccc04a85930e6e 0x274439c89cd0b36) (w 0xc044658724812f 0x27342cd8733012e 0x3bc36a899b012a 0x10c435a81b900f6)) (q (w 0x4040d0824880f7 0x25e0e5812b012b 0x37c05983891039 0x84c108823f0092) (w 0x22741da81b3012e 0x1bc4398810100ea 0x25e03d87390786 0x124003800d00a5)))) (q (q (q (w 0x7140e38211048a 0x1bc43988101012e 0x1d403d87390786 0x19d44c18724801b) (w 0x15ea04bc4310d6a 0x129c45d8837044e 0x29c2b4872b0952 0x189431187db0fd2)) (q (w 0x1b540b6839b012e 0x1cc40fa82130422 0xee439787230e0a 0x154c03d85350782) (w 0x25e43ef80968167 0x4bc39588830a42 0x1ccc2a980b30396 0x1ce42c9859b0e6e))) (q (q (w 0x3cc03a807b113a 0x10c435a800d0d3a 0x10c435a89cf0b16 0x3621886b513a6) (w 0x1ee3eb88451165 0x10c435a859d13a5 0x15ea006c00d0e52 0x10fc20640979186)) (q (w 0xcb44d740b38806 0x6e61c883b70257 0xcf211fc9590a95 0x3421c4c33b0026) (w 0xf0c34985c3045e 0xb442f44318fb2 0x175607783fa89ff 0xd0433bc0150395)))))) (q (q (q (q (q (w 0x1d6c49c87228d0f 0xc043af846d090a 0x92c126843d051e 0x1a7632183d904a2) (w 0x18b2378c4b913a9 0x77439d472d81d6 0x1f3e12f83428e5f 0x21a23efc1e30ec1)) (q (w 0x20ae125824d08be 0xa42441c1270395 0x784391429192ce 0x22ce07e809c913b) (w 0x22ee128824d1271 0x1d5247ac1250395 0xec42b949398662 0x255e0f186b8928b))) (q (q (w 0x18ea4acc4730eb5 0xba41b149618b6a 0x14ec1aa42e986c2 0xd824b3c24f049a) (w 0xb2419f49798a82 0x25ac19e498b867a 0x266e00480a292d7 0x114629c84511175)) (q (w 0x10824e6c89f0e45 0x14844a349cf9186 0x273c04949d18eb2 0x154c128824d0976) (w 0x274e2ce8760939f 0x211e4a388471175 0x137245dc33106b9 0x239a3e9c40b0fa6)))) (q (q (q (w 0x11cc3a983690d3a 0x1a7629d824f049a 0x1d7c3918521108d 0x11f424184890eb2) (w 0x104a423c763087a 0x164c3b148e784ba 0xef4049855313af 0xd640e8842893b3)) (q (w 0x276434686130c82 0x944127824d0976 0x1d7a214c3bd0a76 0xcc440f49d98b36) (w 0x276e079862c903f 0xcc441ec0691079 0x17fc338854a93bb 0xd0a415c82b08be))) (q (q (w 0x278603789df84ba 0x278e0f1810f0d71 0x12da4f2c47b1139 0x101420b49e782d6) (w 0x278c4e686b893d3 0x255a4e6c1e303c2 0x27364e6895780de 0x92c12682910a95)) (q (w 0xdbc4d187548523 0x43c051801d0522 0x1ae42cc87630a36 0x1d4c22f852f03c6) (w 0xa462cf875f139a 0xa424d1c06f0d71 0x1d6a148c72f12ae 0x211c4ac445188a2))))) (q (q (q (q (w 0x255e23a854e908f 0x274a4acc9d10ec5 0x273c3ad42918522 0x1d8c29d843d0d3a) (w 0x162c3b283bd0b26 0x1d6a34ec2910eae 0x1a742a7853f0852 0xa443ab858b0eca)) (q (w 0x119c22887228853 0x18cc422895908fe 0x10f44c885f90bee 0x10a43aa892b0ea6) (w 0x24ac3aa44518ac2 0x14e43ad45f98852 0x17e434ec84708e6 0x11462b084510bf3))) (q (q (w 0x114418085f90ea5 0x114614887570ac2 0x24aa2fcc54111a9 0x11444eb48478912) (w 0x2036406857e88a3 0x108246ac43d1255 0x12ec281864305aa 0x14e42c587650aa6)) (q (w 0x1504128824f049a 0x148c0d684290eaa 0x251a16ac5930ec6 0x18c42a788f7087a) (w 0x1d9429a85530b6e 0x1504128824f0b16 0x1d6c3b184290eaa 0x164c3b1852305aa)))) (q (q (q (w 0x164c34e42d5835a 0x10a43aa85410a9e 0x128429089ba8a07 0x7d42b7876312b2) (w 0x2424037838f0cee 0x115435c83310ffa 0x1d64281875306ee 0x10a43aa82910eae)) (q (w 0x140e16a873b08a2 0xcc434ec2671211 0xa443ab83770d72 0x1cec22884290eaa) (w 0x1d4a16ac50305aa 0x150428182d51196 0xb564ec84290eaa 0x16a214c0691039))) (q (q (w 0x1f7a01fc31b007e 0x97414f405b85aa 0x1bc10a88f48637 0x7840ee87230e76) (w 0x16c35c82d50ec2 0x140e036885c88a3 0x1d840ee88330e75 0x1dc02d86b905aa)) (q (w 0x1d840f08723005a 0x1d6e02d86b905aa 0x54a3efc3bf07e9 0x3f40ca82490382) (w 0x20b4046815b0466 0x154c2a58765087a 0x18443eb86030cce 0x1d741a2836b12ce))))))) (q (q (q (q (q (q (w 0xa443ab8251049e 0x146c02d86b90a5e 0x6cc0d582d50ec2 0x20b6142835c8ecb) (w 0x262c1d982af0706 0x84409c85171067 0x19dc4c182430296 0x244c051884d002a)) (q (w 0x197c28587650eaa 0x11443b182910eba 0x1cec3ad802d00de 0x1d840f0872303ba) (w 0x27c02d86b905aa 0x1c8c39d806f005a 0xb543b081e103ba 0x268a228c05b0d72))) (q (q (w 0xb40a9475b80b6 0x1f3c3a94765824e 0x114416a876108b2 0x1f3e02d86b900de) (w 0x49c426c9111131 0x1ae403787cf0eb2 0x1d623e7c43d00b6 0x119422d875313c2)) (q (w 0xb543b087cf0e46 0x1f3e228805b0d72 0x217616a889d0ec1 0x1a8442e81a90ec9) (w 0x27942ff828f0606 0x20ac2a5875f0ce2 0x9344f0875306ea 0x16c35c852f0496)))) (q (q (q (w 0xa443ab851b08a2 0x1ff2350c2d50ec2 0x1bc22881c70a2e 0x103c08c805b0d72) (w 0x92c12886690c66 0x14bc2a586a10eb2 0x1f3c16a87610a36 0x24e43fe424b8ec6)) (q (w 0xa443ab824b06d6 0x16c35c82d50ec2 0xb543b0872f08a2 0x7743ad873a80b7) (w 0x85447a82d50ec2 0x7840ee87230e76 0x16e16a876100b6 0x139a125c06f1039))) (q (q (w 0xcd41b0425184ba 0xb56036809e8523 0xea419d4361805e 0x8ee11d893288a3) (w 0x70e09381b30385 0x20da273c195104d 0x102a350c227045a 0x8fe28e84a1047e)) (q (w 0x246149809107f1 0xad2136c44904d9 0x117c3d546b98d8e 0xcd402b4723889a) (w 0x80442940578a8a 0x3ac1fc43358aa6 0xbb426b472f8606 0x205c1a841838306))))) (q (q (q (q (w 0x1092176c26f124a 0x45c089853704de 0x250c463856289af 0x108a3acc7110942) (w 0x1d432f475b8976 0x152c4b684228cbf 0x206c1a9475f8976 0x1c2c24187188ec7)) (q (w 0x44c21184d70976 0x71a3b2c43d022e 0x49c1f147cf8a2e 0x205e0f1871a8ffb) (w 0x53240dc1e30d65 0x70c0ad84e70272 0x111c3828713024e 0x12c4259871908c2))) (q (q (w 0x12c621e82150e2e 0x1c7a259c1df0e09 0xcc44cb48278b16 0x1c344c1870a9057) (w 0x220a429c36b06ea 0x1acc28e871100de 0x21760f0870503c6 0x2432429c8530a95)) (q (w 0x21c2441c1270902 0x1c5c0e581c50242 0x1c643af871a90e3 0x45c08985970b26) (w 0x4e403588708ebf 0x1f963f288f890e3 0xef42b9838f07e5 0x244c0e2870d0a22)))) (q (q (q (w 0x103c24f825300de 0x1c2c38889430602 0x45c088847708d6 0x1f942b9c5990e1e) (w 0x784359870510e2 0x3c431647e583c6 0x18cc25c87e4913b 0x854338862b0cd2)) (q (w 0x1c6c2a585970e32 0x1c7c3af87130b26 0xc1c34d47e58b12 0x231e0c381a509c2) (w 0x231c47ac1e10e09 0x15cc090814c918f 0x784359870510e2 0x18cc38b823103c6))) (q (q (w 0x854338862b0cd2 0x199c3f4893b0dde 0x165c38c87e5118e 0x1c6c2a5866f043a) (w 0x1c7c3af87130b26 0x15ce2cc870f0b12 0x15cc12480fd1035 0x1f9449d86ef118e)) (q (w 0x87410a85970e32 0x152c333866f0fd2 0x162438f85930e36 0x1c6a2b9c5990e1e) (w 0x15cc10a859310ba 0x1bbe29f89568ae7 0x1c2c38884b11105 0x118422f84530e0a)))))) (q (q (q (q (q (w 0x165c2c987190e36 0x1c42258c573042a 0x19da2b9c70b0ffa 0x244c125806f0ade) (w 0xdac1bc870d0d66 0x12c62cc870f0962 0x1c6a2c0c5810845 0x1c7a258c4b10b26)) (q (w 0x14bc29a871b0b0a 0x14d441344b18962 0x1d7e1c7824a8b0b 0x1d623f2c47f1255) (w 0x12ca3fec7110a42 0x1cc36944b388fe 0x1c741c7839b103a 0x1bc4e0485d8962))) (q (q (w 0x21743fe84b30d66 0x162c38f85530662 0x153c21e84b10e3a 0x12ce2a0859b0e32) (w 0x12ce259859d0e1d 0x209a42ec65d0e25 0x18c442287658eca 0x1c4429084a1081a)) (q (w 0x120c23e87130e32 0x1c7408b811108e6 0x12cc38685850962 0x17fc4424483887a) (w 0xda426b826f0c8a 0x1bc46d890890e3 0x18e42ff829504a6 0x1c4429084a1081a)))) (q (q (q (w 0x74438871308ce 0x12c438e81170222 0x12cc3868369087a 0x1acc2cd87190602) (w 0x1c2c2ce870f03be 0x43448148858906 0x195427181910d36 0x1484250840d0c66)) (q (w 0x1c7421e81170222 0x166c38c83010962 0x167438781df0d66 0x1a6e44284830e16) (w 0x194c27084bb104d 0x135c4388845028e 0x1a6c38884670e26 0x1c342cd87190602))) (q (q (w 0x10f42ce870f0966 0x135a34dc4830e16 0x1c4c250852111c2 0x11fc23a87190e22) (w 0x1c2c34d8705090a 0x45c088843d0906 0x12cc38684b10e3a 0x154c1de80928907)) (q (w 0x14f429f871f0e26 0x153a438c54f0d37 0x44c3ad48858906 0x1c7c42e88c7822e) (w 0x161434686410b16 0xef42bc45858906 0x1614438485d8aa6 0x1c7424184b30e1a))))) (q (q (q (q (w 0x12ce2ce870f0962 0x112421f85730e09 0x141c29f87130896 0x120e2598483110a) (w 0x120c259c59b0e31 0x15ce01680a28907 0x4e40a54585821e 0x28c0e582110486)) (q (w 0x1ac38b802d024a 0x1c5e241871b11ea 0x21c6387806f0b09 0x206a442c0ef0da5) (w 0x1c5e241871b0e2e 0x236e087806f113d 0x238638884a11285 0x1a720e1c2070385))) (q (q (w 0x49c03581c70a2e 0x23d4241871b1036 0x205a34ec4830e36 0x14bc42948178906) (w 0x1104258871d0a36 0x1c5c389869d0e22 0x1c1443884830e36 0x1acc241871b03c2)) (q (w 0x1924266481b902e 0x1c240aa85530aaa 0x250c25084ab0e2a 0x1c7428d86690c66) (w 0x109421182d70962 0x45c40d8667108a 0x1a7438884410a5e 0x120c38d87170e26)))) (q (q (q (w 0xcac48441558226 0x103c12981550c06 0x1acc40d86690c66 0x1a743888441102e) (w 0x14bc28d87170e26 0x12c438e84830e36 0x55608b8111022a 0x1a40df82010da5)) (q (w 0x148c088811500be 0x1c12212c1550e0e 0x216c19e448383b2 0x1c1c29184250fb6) (w 0x180c19585db02aa 0x45c0aa87070a46 0x77438344ab822a 0x41c47744b182aa))) (q (q (w 0x109425582010da6 0x148c301832b0bb6 0x45408b81550e0e 0x250c25087188957) (w 0x10f423f84850e22 0x13360aa87070a46 0x554383852311c1 0x1c3c34d87188bb7)) (q (w 0x76c35946498b36 0x12ae0aa87070956 0x209a34dc0e90fbd 0x12c438d469d8aa6) (w 0x12ae255869d0da7 0x14fc38f88c70e25 0x1d94389469d8a7a 0xcac19e470988e6))))))))) (q (q (q (q (q (q (q (q (w 0x154c3fe85b7071e 0x16d42c584250e3e 0x119c2ed863b0c62 0x1c2438584d70e26) (w 0x45c08a869d0a9e 0x18fc0aa87070a46 0x456258871b0956 0x12ca26bc53f1365)) (q (w 0x456258871b022a 0x1acc0aa81db0e0d 0x16743244115822a 0x1c6c08a843d0a9e) (w 0x456255868b0962 0x12ae165816b0969 0x45608a85930e39 0x1c6a1a0c50f0681))) (q (q (w 0x554383811503ba 0xe3c1c441158a76 0x45446a870c8963 0x454495870c8967) (w 0x1c3c4428674896b 0xcec228838f0762 0x1334207871d04a6 0x18fc32286330c56)) (q (w 0x1c7c25d85310846 0x1c2c38985250b16 0x11fc24484750e22 0x77c38284b3096a) (w 0x1c1c08b81110226 0xcc42cd871902aa 0x1d6a088c1150e1a 0x176c23387130a62)))) (q (q (q (w 0x17642ee88450bbe 0x166c38c81170226 0x11fc2414113887a 0x109419e838f0eb2) (w 0x162c38f85530226 0x10f42c9871d0a46 0x166c38c81550e0e 0x1acc08a870d0662)) (q (w 0x1c342a0854f0222 0x1b44b54111822a 0x45646180928227 0x279a088c1110da5) (w 0xcc44bc41178596 0xb2e220892282ab 0x24ea212c53f085d 0x112c46b442f8a6a))) (q (q (w 0x12ce21f89408907 0x24c219ac5230669 0x4c4df44b58572 0x1ee29b807a8027) (w 0x222211fc453047d 0xdd44d244cd8a42 0xb661e382d88bb7 0xc9a2eec5330ec5)) (q (w 0x10e2193c3290556 0x219a194c4350a0e 0x14c42594435888a 0x12ce299885c8873) (w 0xb622efc5231361 0xdc35542d985ea 0x14c42c042f58e6a 0x12ae25580ca8b03))))) (q (q (q (q (w 0xdc4197807906a9 0x108231dc53704de 0xcac069463f84de 0x199c3eb834f051e) (w 0xad2069c6710bfe 0x1e41a946498f3e 0x16ec2d183b7065a 0x1e608882570bda)) (q (w 0x168e2a5899507f5 0xf2e2e4861f0795 0x187e29b826f06a9 0x13b412a84a30815) (w 0x1ac48c469d89fa 0x84409c883280d7 0x90c159808d0296 0xe2404f896b01fa))) (q (q (w 0x854285802d0146 0x1bc09281cb0426 0x90e32f85170fda 0x1e2a32fc3030b45) (w 0x1c0a359c3c3077e 0x1ace35986f5077a 0x1b4e20684fd06a5 0x198c3d084590ee5)) (q (w 0x1c1626985828cc7 0x1c1e297853b0f0d 0x20c1e4822f1095 0x1c2e4dd80b28e13) (w 0x1a6634c80f10da1 0x1a6407380eb0d2d 0x10ec24c88c48d2f 0xc0c3b946998a86)))) (q (q (q (w 0x5dc270470d860e 0x8f445b416f82de 0x1c3e45f857e82ef 0x103415f84a5106d) (w 0x15e215fc111081e 0x20da388c559078a 0x1c4e08883c5078e 0x1c561fc82b907e9)) (q (w 0x22f2021c1110085 0x44446847178222 0x608880008e33 0x16a22d7c1110b5d) (w 0x4442d645a98222 0x173e08885ce8b5b 0x1742023c111008d 0x4442e545d18222))) (q (q (w 0x169e08885a68b97 0x18820abc11102ad 0x44441b46218222 0x44608886a08e37) (w 0x16022e6c5cd0c39 0x187620184bb087e 0x1382350c3c70afd 0x1e4c15a471d8602)) (q (w 0x1d662d782a88e3f 0x264a3adc36b10dd 0xb4426e476389da 0x199c3f484c10af2) (w 0x18123b2c66f043a 0x23623efc3bb076e 0x1b41a147fd8a66 0x17d413c481784be)))))) (q (q (q (q (q (w 0x7743a442798c0a 0x209e18385a29037 0x239a3f3c5530fcd 0x232a24bc49b092e) (w 0xcc441648338a82 0x12a438d482d8a82 0x214e1348438906f 0x222a42dc06d1351)) (q (w 0x1ed438f84a1077a 0xac4156859b0b3a 0x7643a4471f8566 0x219e137828e90bb) (w 0xd42438c8db0485 0x154c2b1488580fa 0x22de0f187b89113 0x1b94034899b0685))) (q (q (w 0x154c10f838f0736 0xacc32485210942 0x180a156c2b1055a 0x99c20c4649865e) (w 0x22fe03f8352917b 0x1142462c8ff0019 0xcc41c444518662 0x1c6a465c3a9118f)) (q (w 0x2c06348d182f2 0x9bc469400b8192 0x9d404286568193 0x47c2e385ca8caf) (w 0x234e043835e8b8f 0x3263eb88450191 0x159246ac92b0f05 0x19c4b548d78aa6)))) (q (q (q (w 0x153c03785090a16 0x1124048835080cf 0x2461b6830104de 0x1b9446cc10709fd) (w 0x1d240ec83350e62 0x12cc34587db00ce 0x1eec159892b0f06 0x10943d484bb0b26)) (q (w 0x126c24c859d0f26 0x162c3df859b0f6a 0xae403c40678d8e 0x102c2b1827504e6) (w 0x10fc201843907de 0x125c3cf85210942 0x14c42a9875d091e 0x1a2c3ed863306da))) (q (q (w 0x18ac04887710c82 0x1a3430988650d22 0x23541de84bb0966 0x1eec21287a900ce) (w 0x164c3df87930f6a 0x12642c5859d0b36 0x41c37240678936 0xef410f82ad0736)) (q (w 0x1284290840706d2 0x1e62a987710602 0x1fba035c10d00d5 0x1ac35381910ebe) (w 0x12240a0873080d7 0x19043b880b30846 0x1a2c34683010c66 0x2cc0a084228123))))) (q (q (q (q (w 0x1a3439886330c82 0x1e425984890d16 0x1484033843d0e3e 0x12ec25085310806) (w 0x162c3df859b0f6a 0xfbc1da882c8323 0x10f415887710602 0x12842a987a900ce)) (q (w 0x211431a817e84eb 0x100c33c867f0d02 0xe6c21486e482ff 0x1cc40bf8563071e) (w 0x6443c182750912 0x154c0338521087a 0x1ed425d84a10a62 0x1ea42c587bf0b36))) (q (q (w 0x12cc04883ee8323 0x19c21e871f077a 0x14c42a984030a42 0x166c3da84bb0942) (w 0x18fa048c58b0f7e 0x184c32087cd09fa 0x14c41de84b30d1a 0x10a62c587be855b)) (q (w 0x2172247c1df0d8d 0x10f403c878300d6 0x23143c983010e62 0x10a4239877108ea) (w 0x164c3dd84a10a42 0x11b43da84670f3e 0x11d4398848f00ce 0x166c3da406b80ce)))) (q (q (q (w 0x9d4048878280f3 0x1ea423f84890f3e 0x1e4c2c587bf00ce 0x2462c987bb0b3a) (w 0x9d607e80870c6d 0x1e0c15982b107ca 0x1e7c23e8771055a 0x12ec2ce87930322)) (q (w 0x1ea403c858b0f7e 0x10f42c987bb00d6 0xab43c1882d00ce 0x6443cf847d0ee2) (w 0x1e4c033843d0562 0x12ec2c987bb0b3a 0x1e43d4858b0f7e 0x244398848f00d6))) (q (q (w 0xfca033c06b00f2 0xc041b4806b877a 0x1294251871a80f3 0x14c443180928123) (w 0x13f4320863e8323 0x14c404981910d1a 0x23ca158c26f0976 0x19c45b42b384a6)) (q (w 0xef444243e58d8e 0xf0426285788853 0x125e2d38646891f 0x12662ab81f90ac9) (w 0x24a24dc4c30b95 0xe6c44a44a38aa6 0x161403783e48c7f 0x1ee440d88c507ca))))))) (q (q (q (q (q (q (w 0x241a2c2c79300ce 0x90c398464780ce 0xf9c1f287490c8e 0x2142d443e58b0a) (w 0x191e09b86568b0b 0x5d60ba81790845 0x19c3dc81dd07c9 0xf960b384e280cf)) (q (w 0x16ba32bc30107e5 0x4c421b46a7810a 0x3e408586f68d8f 0x1bde0b084e28dcb) (w 0x8a20a0c1411239 0x1fc1aa42298ab6 0x8ce03382328e3f 0x8c20adc06702b5))) (q (q (w 0x19c106423180ce 0x5a60338168841b 0x2322108c0670421 0x19c105473180ce) (w 0x83e033820e8417 0x68215ac0670569 0x19c4b941a180ce 0x25603380948e93)) (q (w 0x21f2273c06709cd 0x74c2db406780ce 0x1afc08186b08b6f 0x43c36e475d900a) (w 0x233c2b6475f820e 0x169c10247718d12 0x1c6c11283ca840b 0x1f6c3b842258222)))) (q (q (q (w 0xf2e250854b0cd2 0x1b9436e81030da1 0x7e00f82928207 0x1b4611884e70491) (w 0x1c12372c46b13d1 0x1042382c543047a 0x12402947718942 0x1e4e016809a8f07)) (q (w 0x19c382850d0d31 0x2bc368450d82b6 0x1a66124819f018e 0x70c24084e702a5) (w 0x130c26f46d1824e 0x196632c84e08e0b 0x5e43cfc1670409 0x1ed61da891e8f53))) (q (q (w 0x1d0a3dcc8c3084d 0x12ec2c047bb8942 0x15e437887448b03 0x48c44945798126) (w 0x56c24e823a8247 0xf4e1e9860c8477 0x922378c4bb11c9 0x183c43747bf8212)) (q (w 0x253c382480580f2 0x206e0af84de8e0b 0x25a242ec6310165 0x6c62ad81b1133e) (w 0x72c0d9812102b5 0x9cc44d4863838a 0x108a437c3bb05ee 0x20da43ec4bf026a))))) (q (q (q (q (w 0x13dc15f4837894e 0xa9c1708286910b 0x12e419448938546 0xf1c13986508653) (w 0x134414146518a66 0x4a4130841a912b 0x9c43ac441b8902 0x105e2838416916f)) (q (w 0x2472461c4f110ed 0x4640594097812e 0x53c0bd813c9193 0x364063414f82a6) (w 0x5ee23f854e81b3 0x1f3618088ab0f99 0x22ae26e8253138d 0xfea16fc4f705bd))) (q (q (w 0xca2467c0f3060e 0xef43cb432984d2 0x23562b088150b32 0x32a46dc0830dfd) (w 0xb7c1a748e183ea 0x14cc25d826f0322 0x20c430842e8323 0x1c6a16fc3bd0a76)) (q (w 0x130444248618986 0x8a42bf857d0986 0x1e8c22a87c08453 0x1d0c22d8720910b) (w 0x1d2c230872088b7 0x139c033814c88c3 0x10140e181270246 0x98409486e480cf)))) (q (q (q (w 0x1e84223879c8247 0x139e47180b28387 0x31a372c065111d 0xf840bb406580ca) (w 0x1c46299871082ef 0x262234ec4550d39 0x146c444488f8a52 0x1a6e1b6869a9113)) (q (w 0x1f9a471c51b1355 0xdb421447e78a62 0x22a629188a88853 0x229a247c531091d) (w 0x14843b848e58a3a 0x836106823a8ee3 0x21f211dc521114d 0xf0c396487d8a72))) (q (q (w 0x1c262998708914f 0x191a064c5370191 0x93413c46478a76 0x20de248883684f3) (w 0x19a048c4910121 0x1124158406788d6 0x1f361b487cc8563 0x6c20c8c4490321)) (q (w 0xda440241b1844e 0x139e21f84e6900b 0x1a620bfc44b02fd 0x394023469981f2) (w 0x39628e83ca808f 0xafa1e5c0f50f25 0x145c19e42bf892a 0x88403983b1038a)))))) (q (q (q (q (q (w 0x6c629a81b08443 0x28a072c45301c9 0xf341e94793820a 0x83e1078862879b) (w 0xf4e3a184410e89 0x110636084410d85 0x1d120e1c6650385 0x1dca332c74b088e)) (q (w 0x1db2431c6c90072 0xfe2473c773088e 0x441a146598cb2 0x257c27c875a91df) (w 0xb5c46842cf859e 0xec03880ca8eb7 0x384171805880e3 0x4a444c48d18096))) (q (q (w 0x15641c048f3880a 0x173a1c0c3c5065a 0x181247ac1f703fa 0xd4c310832d0d3a) (w 0x1f5c1de82d90d3b 0x241e1b989289207 0xa541498255116d 0x188416b864a852b)) (q (w 0x192e29983510bba 0x17741a98179046d 0x212a325c5330c96 0x1fa4325484b8a66) (w 0xeb415a464b8fae 0xc1400f43ad8746 0x24361968352803f 0xcbc45f4911878a)))) (q (q (q (w 0x132e2e884ca917f 0x31a2cac5950e81 0xa2c35d45d18762 0x213e01c884e923f) (w 0x382491c1db0d95 0x12446880dd0716 0xe2e0f186b681bb 0x1b3a468c1e3100d)) (q (w 0x784399492583c6 0x1aac01187749253 0x1b2c0ef87348047 0x24ce0ec800c9263) (w 0x24e6041807d0d61 0x1da249dc1db0d9d 0x7743a0494186de 0x79e0f386be9287))) (q (q (w 0x251e1b9836f0d75 0x1d624a7c1e10e51 0x1c8c4734957865a 0x239e1b589408e47) (w 0x250637080ef0d85 0x1aba4acc1e10019 0x257e1fa869b01ce 0xb3a4b3c0730d5d)) (q (w 0x6740ad42cf8a5a 0x1b243168694833b 0x1abc07886948c5b 0x934127834e92db) (w 0xac427c8190849b 0x2514287883c8323 0xec403481070956 0x17341cf424f8436))))) (q (q (q (q (w 0xec425589448563 0x93445f86a6873f 0x12f413987f88b9b 0xdac16783f88d4f) (w 0x18ac33387e90fae 0x6413c42cf8ce2 0xd0a00cc34f06a6 0x39c381427980d2)) (q (w 0x9ac34e49738dda 0xe424082a68d3b 0x165c3a5497984ba 0x147a4c9c2431323) (w 0x13644c949958486 0x267e1f3895903ba 0x16c06982710b5d 0x1d4416c82a900da))) (q (q (w 0x16c3a3874b0b12 0xe641c982430cce 0x18ac1f9838f07ce 0x93c36b45af8ce2) (w 0xc044c9424f8486 0x22fc4cf824f0b5e 0x26542a586670fae 0xdac1f3852d03ba)) (q (w 0x11ac479424f92b2 0x1d440c887450b5f 0x90c1f389930b12 0x25641b583e703ba) (w 0x16243a8424f849e 0x205c39e49938486 0x18ac1fa838f0486 0x25641b583e70ce2)))) (q (q (q (w 0x1cf24cfc1dd049e 0x20241fc49a38486 0x25e415182f104d2 0x268c12e80390902) (w 0x267c2a584ed132a 0xdac1f3852d03ba 0x227a404c24f12b2 0x7744d1899580da)) (q (w 0x93c40480e307ce 0x1fc2c2424f92b2 0xf9c0ee89928b0b 0x93e12783bd12b2) (w 0x1c7a12cc259051d 0x9c2dc8001065e 0x16c13786470526 0x93c2b088d08003))) (q (q (w 0x1d8c34640278aea 0x20c296870906a6 0x26d411b8018851f 0x4040d282490446) (w 0x1c5449b862d0602 0xb3c3f4862b07f2 0xdac29686670ce2 0xb3e36483bd0d8a)) (q (w 0x74403385810d85 0x14741a986c1039e 0xb3c2a584eb09da 0xdac296828f0d62) (w 0x77435b8215077a 0xdc36841d18d92 0xc0428e86bb0d82 0x199c1fc862d0a96)))))))) (q (q (q (q (q (q (q (w 0x1b240e887d70c46 0x1adc11086af0b2e 0x14b436783bd03ba 0x9c127895906d6) (w 0x1d4107402783c6 0x6943588249046a 0x884357896d01ce 0x25640ee86b7042a)) (q (w 0x78c01380e3049e 0x74628e854a804f 0x83e27e834b0841 0x1d42127c48107c5) (w 0x7743a5428f83ba 0xb3e0138597088e 0x1d12275c1dd0cc1 0x23cc275458183ba))) (q (q (w 0x16040138959087a 0x1b0a167c2cf0b2e 0x1fa442544eb8486 0x242c12745818fae) (w 0x70c3918127042a 0x19c41f41c3883a 0x78c0e184eb0486 0xb3c1f38959004e)) (q (w 0x111c36440278b2e 0x113439e40678d86 0x9c4a741c38e8a 0xccc1c642cf918a) (w 0x113641a86ce871b 0x1afc01382431285 0x78c2cc82cf004e 0x10e41a489b4804f)))) (q (q (q (w 0x109a167c8450fd2 0x13ae422807b03aa 0x4ee28585150275 0xd4228ac1a510f5) (w 0x4bc45e45b98d3a 0x1f0446a81908c5b 0x158440a87750f5a 0x1dd2323c5930b2e)) (q (w 0x164c34ec79706d2 0xef40c846478c8e 0x77c49986b68e3f 0x169c2e94763801a) (w 0x231401386468ba7 0x9c2b088148c8f 0x1fa441089029013 0x189431184f90c66))) (q (q (w 0xe3c1348079100a 0xef429986870276 0x1d8441888f90a2e 0x6dc01387a30f6e) (w 0x1f4481413b842a 0xfe431286230c66 0x1ba409d86cb01de 0x202429983bd0442)) (q (w 0xc043d187b70ec2 0x17ac01387970f82 0x1cd434e8647091a 0x4ee2cb80270eea) (w 0x8861b4836d0d75 0x2462114c8490451 0x4ea07dc0fb00da 0x12362c8813b8b26))))) (q (q (q (q (w 0x15f209dc8c50275 0x246a2adc55b044e 0x80443b459180ea 0x8b409a80968c8f) (w 0x142c0f940978a6a 0x7741c541f38a0a 0x15a4274856c8a0b 0xe361d2838c89d3)) (q (w 0x10322b4c44910cd 0x1a3431986410282 0x128c25d888b0d16 0x50625085210806) (w 0x1a1e34f80350e79 0x28c01780290d45 0x1cd6097884c8d47 0x1812402c2fd125d))) (q (q (w 0xb641a98621065a 0x87c31184a70fae 0xc042a9853300f2 0x20862aa88369013) (w 0x20c61cd894b0ace 0x1c7a410c5571041 0x263438d484986d2 0xf6c1ea82b4909b)) (q (w 0x21ee013873e90cf 0x9de13b85f50b95 0x9bc18083691135 0x7560ea860a91a3) (w 0x502305c2e10509 0x174c0c948d5888a 0x64e2eb81928ba7 0x25a20b9c17309b9)))) (q (q (q (w 0x6c21045d7844e 0xe444c2401b8846 0x45c47085648843 0x129c2b14117893e) (w 0xa2e145840a91c3 0x1452136c26d0e35 0x1c1438d45158472 0xe741ca81fb0406)) (q (w 0x13c427c8354873b 0x13c61bc88ce86ab 0x140a382c06d067d 0xe7405345038a26) (w 0x12842a988890eca 0x199c3f486690fb6 0xcfa1cec66f043a 0x145c0e58765802a))) (q (q (w 0x26e40e088dc919f 0x166c3e241c18ea2 0x23e6092875091bb 0x1b3c481c1df0e71) (w 0x23ba0e0c1c111f2 0x23ac39c48ef802a 0x1c05141b7836e 0x242e07f806d11f3)) (q (w 0x1d9248cc3bf11a1 0x246e2a7850900da 0xe3c30f860f07f5 0x1dc3c588ef06d2) (w 0x27c195833101c6 0xc0403687650146 0x121424487c50ef2 0x1c37787b11236)))))) (q (q (q (q (q (w 0x6dc3e4859d0f36 0xeec179889a813f 0x27e04f893a836f 0xcc400a8011067d) (w 0x27e04f81c08c1f 0x7062a38281079d 0x77436789130ea1 0xf3e04f801503c6)) (q (w 0x246e10184a909d1 0x197a497c1e3013d 0xa3a32fc51b0736 0x442b9428f8486) (w 0x1134046809c8023 0xa3c087890b03ba 0x24bc36783cf013e 0x197a04fc09f12b2))) (q (q (w 0x97c382428f81e2 0x113603486ec879f 0x173a32fc32f12ad 0xabc1d9490b92ea) (w 0x16343a8492f8556 0x1d2a4a1c3bd126f 0x11f418d494f8b1a 0xef44b8431b8e86)) (q (w 0x2566495873e92af 0x19924b4c27b0569 0x118633084610246 0xad24b8c9550e79) (w 0xb8e1c182e30586 0xe3c1cd88250679 0x87c2a98750930b 0xc041b489850b16)))) (q (q (q (w 0x87e28984a10a42 0xad24c9c3a10569 0x4ea18cc3190622 0x8ea4cfc73f102e) (w 0x268e2a987d10fd6 0x20224d2c58b0ea1 0x2694404c369077a 0x1cfc246874f0a42)) (q (w 0x1dc3a3873b115e 0x1d2c23387430dde 0x1974239873d08da 0x26a61c7859d0e82) (w 0x1fc432a84f712fd 0x25fe250852109ba 0x1bcc21d83bf043d 0xe0c2c1805502fa))) (q (q (w 0x14fc3a48321070e 0xcdc007800904ca 0x1dc29088090ea2 0x9434f873b0e8e) (w 0x12e439083690942 0x1bbc246874f12fe 0xc041c789a904a6 0x16743a084730e7a)) (q (w 0x119c3a1846d0e96 0x24ba02ac65d087a 0x1a7c00480550f26 0x1c841b484a1004a) (w 0x1bbc39f848d0e9e 0x11cc39e89a904a6 0x11b43a5859d0e82 0x15632e84670e86))))) (q (q (q (q (w 0x25ec17588a1125d 0x9434f80550506 0x12341b4874f0942 0x1c842ce87410e7e) (w 0x1d2c23387430dde 0x1974239873d08da 0x1564d4826504a6 0x160c3a883c31345)) (q (w 0x1d3c28c81b503de 0xd6c3a483a3070e 0x1d0c2158281085a 0x164c3a7417d871e) (w 0x1f543a889a3036b 0xd741da83830e92 0x15404386f302fa 0x14fc1c789a9066e))) (q (q (w 0x11b43a584670e86 0x16743a0865d08e6 0x1b940fa84cc80ab 0x1b5c31987db020a) (w 0x20241a9839b0c22 0x1d1c39d83bd0a66 0x2694250852106d2 0xda425080250d3e)) (q (w 0xcac39f82530e9e 0xcf440e8343133e 0x1d0c3a5873d00aa 0x10f4233846d08e6) (w 0x1d0437787210cba 0x1a7a012c0770b3a 0xc1c39e889f021a 0x5041f782ad0e42)))) (q (q (q (w 0x1d441de85530976 0x16743a084a10b16 0x1d1421f873f0a6e 0x21c3794055804a) (w 0x25dc2ac809282fb 0x7be2f985f50b92 0xed41e1817d02a9 0xc3c18b82b482ab)) (q (w 0x18d414587f882fb 0x100c33c867f108a 0x1484258899c843f 0x11fc3a2874310fe) (w 0x24ac19886ef087a 0xc040da83bd0e7e 0x16743a0859b0e96 0x1c7c4ac42658e9a))) (q (q (w 0x8ec2bc87428503 0x189431187db0fd2 0x6d42a980790507 0x19743a2428b8a66) (w 0x12841f742818502 0x11d423f87450e86 0x154c1328281087a 0x166c3a58301036a)) (q (w 0x9963a6859d0e82 0x11241f7847f10fd 0x1adc3a2892b02aa 0xda41bb86ef0e7e) (w 0x166c3a5830104ca 0x16743a081b50aa6 0x9963a689a50e9a 0x209408380250139))))))) (q (q (q (q (q (q (w 0x1d141cd86d70ec6 0x6d41b4871f0516 0x162c3a8859d0e82 0x1c12012c59b0e96) (w 0x51431a841104a6 0x261411d87ef0cfe 0x1d0c43f85210662 0x118c0da855311ee)) (q (w 0x183c45e409d8602 0x50c32084230802 0x23043a1868d093e 0x14c40a0809307de) (w 0x154c04e87450c9a 0x1d2c1808463036a 0x1c84012873f0ec6 0x1d042cd858b0ea2))) (q (q (w 0x5543b140258b3a 0x9404ec3bd0e7e 0x1d04132858b0ea2 0x18da012c74d0b3a) (w 0x14c40a0414381fa 0xf0c2fc87450283 0x115c0da81430de6 0x20cc3a1859b0e96)) (q (w 0xe3c40b41438e7a 0x1bcc1e189a3028b 0xb743904155810e 0x15043a181550286) (w 0x166c3a581b51066 0xa0c1fb41438e7a 0x1b5c34f839b060e 0x154c0718107021a)))) (q (q (q (w 0x154c1414155836a 0x23a436b4265836a 0xa0618383f701e2 0x1a1c141c06d0145) (w 0x14cc0aa82650502 0x1d2c0a1873f077a 0x1d0a140c73d0b36 0xe6c41289df00aa)) (q (w 0x55431b8281071e 0x50c39f83bd0a66 0x6d439e859b0e96 0xbc411d831a80ab) (w 0x6d42a9826507e6 0x55621f895a8287 0x94c12e87430942 0xcac0a1838f0676))) (q (q (w 0xd441a9826909da 0x1a3431987db0c26 0x166c3a580930d16 0x6d42a9880f0e8a) (w 0x15435b836d0a66 0x9439e859d0e82 0x15435b807d0e9a 0x1d34012859d0e82)) (q (w 0x1d2c0a0872080ab 0x166c16e8745087a 0x15040da880f1256 0x15439f88330e86) (w 0x1563a680250e7a 0x9a413f84390e89 0x150416e809c8283 0x1d0402a83bd0e7e))))) (q (q (q (q (w 0x1d34012873d0b3a 0xfca012c74d134a 0x20842b340558cf6 0x7d4398816d0ada) (w 0x89c1168204813b 0x6e0f7801a8287 0xa3a0f7c8450fd2 0x209404d420586ea)) (q (w 0x1194479872084cb 0x10f4140c73d0386 0x9fc171829e8517 0xc4151427f92aa) (w 0x106c2728152851f 0x974147829b0252 0xa3c4bc838a851f 0x1d14332844f0e42))) (q (q (w 0xa2c12e825104fe 0xe41c5427f887a 0x205c1c5428b88de 0x116c4aa828b05c6) (w 0x9fc336866107a6 0xa2e433850084ff 0x1a7a147c28500ad 0x842d4429b840a)) (q (w 0x1cf422f874a8043 0xab61d886d6853f 0x1adc175c8d30de5 0x93a187c0f301d6) (w 0x168c28f85030252 0x15242f5852f0e42 0xf3a127c38f0716 0xde435b83178662)))) (q (q (q (w 0x118434f830f049e 0xc24185830d0e82 0xb8443d82e305e2 0xdd44658740849f) (w 0x151c428430f90f6 0x70e21e81c30cda 0xbc42d180e70559 0x70c39e830f071e)) (q (w 0xb941d48741049e 0xd7c29780870de6 0x70e43d82e305c2 0x147c13383310e09) (w 0x78c35b887b0386 0xa0433641c3875a 0x10140b4424f887a 0x5a621e866104ba))) (q (q (w 0x54140c3330e09 0x1adc0d3803902a6 0x16c449b401583c6 0x540b442ad8de6) (w 0xb0c0e1843d049e 0xa06140838a802b 0x152400a85eb0e41 0xf4c12e8280802b)) (q (w 0x199200ac24f002a 0x5415a830b02d2 0x560e182c3049e 0x8e42c1850f06c9) (w 0xfcc1de87510a86 0x19c435b862b00d2 0x27142a580f30de6 0xecc34f836b0b46)))))) (q (q (q (q (q (w 0xb94184830d0e82 0xb0c1c782f1056a 0x540e1874f0a36 0xb8c4aa873f0a5a) (w 0x13744cb87ba82d3 0x8e42c184b900da 0xfcc1de87510a86 0x19bc35b862b043a)) (q (w 0x152c07786f30ce2 0x1b5c1b585a3138a 0xe841d283870e82 0x1cfc29681690666) (w 0xb8c1c782f112aa 0x70c3a780150a36 0x7044c941698e96 0xb0c4c942818662))) (q (q (w 0x62c0c7884c8617 0x138c27b85550aae 0x1f6c31984a111ca 0x63e337821d0cd2) (w 0x1cec0c785af0e85 0x1a7c16682f10e8e 0x14bc2a5430f8622 0xe3c18588c5061e)) (q (w 0x1d3c3a580150a36 0xc2e0b4873d0386 0x149c29688bb0e7d 0xec0d08052861f) (w 0x1bcc3a885430abe 0xe3c17889c500f2 0xb9c17287410e7a 0x24bc19381050052)))) (q (q (q (w 0xc3c2a586710c56 0x5a4185897b0642 0x54171838b0586 0x70c3a7851b0e96) (w 0x1cfc2a388ba8053 0xb8c185897b0052 0x1d02014c1690586 0xdbc1ba873f0502)) (q (w 0xb0c0b4873d0052 0x5a61d0817c8053 0x21c156417d8052 0x1b5c07786b70522) (w 0xa062a3838f074a 0xa0415a82e11175 0xe3c17885290b46 0x5428d82c305c6))) (q (q (w 0x1d3c0be87410052 0xa449b85470386 0x18ac4a183f28503 0x1cfc296854b0ce2) (w 0x146c1c782f10502 0x5f43a08029002a 0x1cfa014c1c30e9e 0xa41b5837512e2)) (q (w 0xa6171817d0e82 0xd4036810d0145 0xd615782c3064a 0x1cf20bec3c31075) (w 0xdd435b873f062e 0x22ea140c37906d6 0xdbc35b873f11e2 0xb84184873d06f6))))) (q (w 0xb0c17183a1056a 0xab6140874107fe 0x1d0c46282611031 0x141c4ce849f0942) (w 0x146c02b835d0ea2 0x130c74b0e8a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,32704913009177975154199383340368909285153749270544),(1,936845490254913678),(5,990895282853224602),(6,1376296),(8,92919806820505),(9,13221929113),(10,8154402231865909780532),(12,3813588059840263222847001787407899843604611144),(13,19185017531999678667649133965369652763422021286116640177061954),(15,812122821762932697843678453767),(16,14647043593583743614985),(17,9150485859658302169097),(18,12080578612),(19,16979533911),(20,8523391172482507415604),(26,72543814313638700561014937),(31,72845344589573134576918664),(33,47522051017481406482645614444041912337),(35,389300641935232441916208542080267184160785),(39,16040198287),(42,2535603292888472296343975930495036),(43,140202431144134),(45,67),(46,126033542186047456325828627),(50,8117414157133615939737),(51,8855473066865884733464),(53,106390158035981836896362576),(56,990895282853224593),(60,106390158108042179981795401),(61,1022571721747150195846537592854),(72,279807395833728110513388732462),(73,14093884496544566927454),(74,855787295776956561),(75,38387896273771601955954735),(78,7707783638177435263216175209365570),(79,17047003262),(83,14020088513050473963580),(88,66499000599473590939918484),(89,107598678099293235598630948),(94,314474553079768619037713752093),(100,1022569908321500267456127115302),(105,513182366088748094714532029421150827782214),(106,138000857333908),(108,544751350430150354575589302420),(109,99516809453716),(110,345764107516461582118808967110381446242440),(114,3671482606295977325805707260035160),(125,10671562897),(129,88517128732700),(136,314468809833471633322033012780),(137,9298167939327006572697),(138,13245334269153927553118),(139,517271073270058844266171789271034418380916),(141,2535603289261842429467073706270749),(143,1315079681447624741),(145,127008962584745),(149,2393564522011669845528404686012438),(157,1139536063473451095),(160,7261635013080055775785534513520692),(161,38387305766268417840873500),(162,13490135133),(167,1044961568729890952),(170,107598678099293235598630980),(171,1806001728584532012),(173,12483674284),(180,132506252452049),(183,13577312602188096593959),(185,111225344855152482161401903),(186,108203214755541699262930991),(187,9408771818932743168154),(189,136905708314793),(190,38388006895682650443612191),(191,7727890247903576009709022910128169),(193,131957436235919),(199,34438026290899751259488288150267465990332224126993),(200,38387564200847579227545673),(201,15089657353967874932752),(206,1085469776657350801),(208,12483698833),(216,4685995472758717956155),(218,136901278269492),(219,240186967199484588505170182166),(220,309520676712101926535528972310),(224,1040455223410835663),(225,9335047911725727686708),(232,13872496543862660833368),(234,299616552156283516154450272295),(243,1008889887535661109),(247,2531777676972748915800324392997263833619170441431098130498),(249,9113547359708362563741),(258,309521584181288440345229762577),(261,16980091054),(262,9408654724793481027741),(263,886400735498763035596999549011),(264,12685058222),(268,38388007003775639510253630),(270,3481969),(271,63306876910825187903366614014541570121),(272,900803494868099159),(274,17614218290707897049534109230584676396),(276,285878856063415881603858892392999180880836598174089247),(280,12819202207),(281,17114325164),(283,1720444882952806462),(285,14020088513050473963612),(287,309521584181328974942577557572),(289,123157450399897),(293,120960708944025),(294,12618104422856315822147),(295,900818889641631796),(296,125908847091913),(299,178125984563269),(300,6653432566578965880628686281580614),(301,120960038019220),(304,12053445396225293082276664797845651699112327606418481621893172),(306,5903647236802543517724),(310,32702415033070910310111986987623380248706257633324),(314,14429708441),(315,2150148367250544283765036835766278),(316,120959433679001),(319,968372884052189236),(320,810714459890458676),(321,10738671752),(325,1148536116573995158),(327,9408875425917119873224),(328,1108007568822427798),(330,29961965646353279914393993900064471596378527776776),(333,29910550881665117162165147605722890269),(335,8855337974270226407476),(340,15053020595190753755202),(342,8154402231865909649460),(344,307041169708493860410606764060),(345,9932873797),(346,14631420108),(351,3969690555134157295794631275832246199942234148),(357,13208413748962578186278),(359,1022576860013924958494261960766),(362,10268885128),(364,124826276857160326758129737),(365,178126320107589),(366,136905708085417),(367,38387453493358240603979807),(369,14967087313),(372,1108003719927685270),(373,67103315980375306837327902),(374,255046176938117856474140295190),(378,9150490359409638965264),(381,106389051217826615441072201),(395,14430052505),(396,123709689569425),(403,1080987069898621072),(404,1044962118283944007),(410,14020097521897922011165),(416,138003474841748),(424,12617996333166656798742),(426,12618126937555850543126),(427,12148162717),(431,122060220711062),(432,13490135190),(434,14094508180),(446,307042983687519092713074475045),(448,15495837029652341907482),(452,1802450),(453,98966248038452),(454,140202430685341),(462,513166913346809106055698241195081309110301),(463,626473226597592412882832957588),(470,16980353230),(485,6235715655576512020628),(486,9150598493085333971064),(487,14094508185),(492,3481929),(497,1044961022799585444),(498,111225344837124888237309997),(502,14130714927699797540944),(503,314473646385435442613838397520),(523,1112516666678870180),(528,14020088509751603503195),(530,1121527164670107874),(532,12618144956902162350105),(535,1720444884026662943),(536,38388006895649661806395414),(538,1612349146651205673),(540,13208440776058035019846),(544,8486529178192438960152),(550,1143998427991883804),(552,139103322169540),(577,13208440776058035019817),(583,14093884496543895789647),(586,13134604256868827963428),(587,1643872141999194156),(588,14020088509751603191861),(589,119688342123810798424244268),(590,140204578291884),(593,14093884498193834369118),(597,594282856124500891624589729940),(599,13429788193594314162220),(601,14093884498193632993367),(602,37783433336941040001228877),(603,1135039063399170220),(613,277332120402588641210264829996),(615,13503584176538181550126),(619,16712081639),(627,287236245327382478658266857508),(628,1711436585126035516),(629,8376927353406708660923870835425343),(632,106389936747113295466668049),(634,12617996333166656643094),(639,92919471251609),(642,12080840825),(646,631419243692872868752778403999),(650,1148521270415188113),(655,125356406153333),(685,1720444884563509307),(692,812122821726039217393512292420),(693,126035128849273411609174061),(697,92919471218836),(703,1720444884026638398),(704,124826276771591933837950998),(706,218258897125399),(712,15369412786),(714,1139543208956264500),(721,2454463750953809599533818548191264),(722,104464342556721),(723,1751958533056086060),(725,114852565098911131373248581),(726,222655533957126),(727,15504023721),(728,38388006895682650980876319),(729,15385147574505182036028),(730,3547445),(731,1022575349041176426090307510311),(732,3969998171224803875597914686913573309043458070),(733,14352044320389790793794),(734,3350805),(735,3547417),(737,3547423),(739,32038674276312695781523493),(741,1783483730447679532),(742,123625283160018689429528599),(743,1819512527466643500),(744,9334899265998446346388),(745,32038674262801896899411984),(746,106389051208817216625811481),(747,1720444884563640379),(749,299617157098894243277373513760),(750,945889557857576023181557948438),(751,314474553264218049226603929629),(752,3383607),(753,3547447),(754,3252537),(755,8117513251720191541405),(756,38388006967746293204910118),(757,16644472873),(759,3252549),(760,3318085),(765,38388007003775639376035900),(766,900799097895395409),(767,3514697),(768,14942340130748496445506),(769,126035018231867610875183154),(770,14610298737421724516418),(771,127243944051482240049889330),(772,38388006967746293205008422),(773,126457864585415),(774,1117012568181407864),(777,3449175),(779,3514711),(781,8486403092793753395252),(782,38387564200851427920691238),(783,103366958002694580072947734),(784,8052963399303364421297108674953238),(789,3514721),(790,129757741858997),(793,3416421),(794,3449189),(795,10738671766),(797,12618036865012607426579),(798,3121511),(799,106390084249006641569308697),(800,3449191),(801,3481959),(803,20771662175342365051649850820803166237),(804,1032478869355459468289835941907),(805,68623971425745345577512485867504549910),(806,8855473082259450224692),(808,2576138397908276708162469263695894),(811,106389641527148872808988745),(812,2292184663456931943283924251574304),(813,14094073993),(815,32039744327098153717743622),(816,8855464075059792781364),(817,1080989268317249641),(818,8855473082259047522356),(821,138553766912117),(826,106389641527147772021833753),(827,108314513285268),(830,8117414168678689382548),(836,126035128867289459990429732),(843,711654512695975969),(844,66497930688322263588249748),(845,12986944727638752878617),(846,9150593976835685163095),(848,14093884489945752133694),(849,720660062951505936),(851,886400735609443500039659511887),(857,1144031963700273247),(860,981897982155882520),(867,9076843046387410583591),(872,1031434827734524040),(873,3969998171224864727779392751712516402667880470),(882,8117414157133615931537),(887,16711999657),(888,886403456061535570322036416582),(891,111225344855152482161500205),(899,16644751479),(900,14094852773211552800799),(901,2535588436701712375976671587041316),(902,1080973868241920017),(903,314470926191642825358326612016),(904,1720444884026613847),(905,2576128491667288936085707345477676),(906,12986944728738331992096),(907,2150128559605231334346751075393563),(908,314470321470415540720478142508),(909,262470492037476332793191841836),(910,111225344864159682557190192),(913,1080990367828877417),(918,106389641527148872540086289),(919,106389051217824415410806801),(920,12685000861),(922,127558718234772),(940,32039854985043497655091206),(941,2251609936497299083896645445173292),(942,88517128732696),(943,88520954478620),(945,12080971928),(946,14094213268),(952,107599010140684363212816420),(961,53199193144132843315757192),(975,32947139568993738032529436),(980,274855635860932423614562992156),(986,9408965512751395758175),(988,115759001155155279460483110),(991,855787295105851537),(998,279805582297442758076450619465),(999,116010624778388),(1000,1720444885033271327),(1001,2353039321721917269672125079879748),(1002,1148536116574019782),(1003,3383639),(1004,1720444885033295903),(1005,3416445),(1006,3121505),(1007,119687567288493311217205314),(1008,2535603292888878138225496202870816),(1009,309521885785522518650746675232),(1010,136904567349417),(1011,14093884498193834369086),(1012,3383679),(1013,3137917),(1014,14094508213),(1015,2576175539736601708340870654853168),(1016,2535603292889062664220725840937040),(1017,138555176222816),(1018,16711123040),(1019,87421443293320),(1020,108203214782563847118823494),(1021,3137913),(1022,14093884482799195054142),(1023,1116981226327769118),(1024,16711139452),(1025,2271904730338006202848682145497134),(1026,111225344864159682825822285),(1027,83571340443672),(1029,3137889),(1030,314470019017617729175188652064),(1031,16711999689),(1032,111225640025578959729721392),(1033,139104864944248),(1034,8456732792),(1035,14765596825),(1036,8707894651363880632489),(1037,111225344864161882049978405),(1038,14765711508),(1039,139102650998985),(1040,37783470270965980770877486),(1041,2535603293493525574025291447631910),(1042,84122639171612),(1043,20106967047816328580752111692056625169),(1044,136905774579798),(1045,125908511432852),(1046,9187514498681872695496),(1047,3023207),(1048,517249969260299925194123394567616422330397),(1049,136904567349449),(1050,1143998427991883828),(1051,309519165997544756919495245870),(1052,139654620700759),(1054,139102315061401),(1055,8855464059666629992472),(1056,810736453881167924),(1057,3449209),(1058,3383655),(1059,136903627710633),(1060,4685981958111478079561),(1061,945889557857503962288917823510),(1063,1085478022457639065),(1065,13208765042928458195045),(1066,87971199090697),(1067,106389051217826614903808017),(1068,905311496300576913),(1069,15100747912),(1070,124523639573898044044517412),(1071,87971467567240),(1072,21103786620225480697445307646606786604),(1073,8855198339041673674776),(1074,3449161),(1076,812122821762973238486863757380),(1077,2535603292888472287334577115463712),(1078,11990861078954968186946),(1079,279805582297415733729370046486),(1080,110513066680473),(1081,2576168112700238546999185020272672),(1082,812122821762973238486863740936),(1083,2535603292888472296343975930331168),(1084,12654903335411828588576),(1085,1139528365549494324),(1086,13208377720715449483311),(1088,107599010140684363347304516),(1089,8707894637619112747177),(1090,9150666049822886010953),(1091,66497856896837421320347788),(1092,14020097521899533074524),(1093,314474553079800153585719427120),(1094,2292179711696774792755625400336416),(1095,14093884498194371297374),(1096,39881383643391652943156546327947608200),(1097,8560325195776761823368),(1098,9408915964910768816327),(1099,14093623317),(1100,127558718603428),(1101,240188780625143531241661005846),(1102,106389641527148872540069905),(1103,905316444572688532),(1105,720660062952030231),(1106,4868332964281059952614886513688712),(1107,106390158108042179712901137),(1108,14020088513050473570349),(1109,7464543298107294035887320063410245),(1110,103367696007569365969592390),(1111,14430011540),(1112,108203214782563847118676038),(1113,87421443293332),(1114,812122821762932697843678453768),(1115,2150158273491163044395282338430994),(1116,62871116277438485686788232),(1119,12618104422856315822099),(1120,2576175540341064627155384631164976),(1121,2535595865248236584062326535585824),(1122,1843368),(1123,1802455),(1124,107600485893726007131431013),(1125,16980386007),(1126,2576145825245727513675354702397462),(1127,103366241181844),(1128,279805582297442755326731616278),(1130,314474553264290111771061764137),(1131,14020097521899197530172),(1132,11342684313),(1133,1116979577060253719),(1134,139654687866992),(1135,1720444885033213983),(1136,114852565098911132782657613),(1137,113643639274794003492175945),(1139,1008916275814670423),(1140,110511657296025),(1141,139650057355305),(1142,123314603042287727034376258),(1143,1802405),(1146,14905446626656480772125),(1147,16711999717),(1148,90720447963284),(1149,136349642727448),(1150,16644243497),(1151,1843241),(1152,14093884498194169970750),(1153,139649252048921),(1154,8855401035659521876039),(1155,1117002664724062233),(1156,115461875736729),(1157,2576128492272046993798201285656620),(1158,103367511432040588549742614),(1159,812122821762932697843544236040),(1160,103367843581520306378563606),(1161,118210654806169),(1162,1080950779504418839),(1163,886400735498763035596462563366),(1164,279805582297411222430007156758),(1165,14020088508101261893661),(1166,108203214782563847118823462),(1167,7379382221162167181336),(1168,8117414159882596360340),(1169,136349643374645),(1170,139648178307193),(1171,8855121781692070961176),(1172,131952670613616),(1173,16712007895),(1174,135802303979668),(1175,1135030266232430748),(1176,136350717378680),(1177,1376309),(1178,2576175540340474259280834415018016),(1179,132503231774772),(1180,86871619854359),(1181,139648178307125),(1182,120960373399709),(1183,14765670581),(1184,8486204919017993150497),(1186,1139548160517439645),(1187,900803496478711895),(1188,14020097521898996146236),(1189,14020088509750529450013),(1190,9408965508355497582782),(1191,140199813054516),(1192,14093884494344268161071),(1193,307042983687519092713074475052),(1194,127008492937417),(1195,2576175539736011340464121482543136),(1198,120960709066900),(1199,7139794463720405264970357685280799),(1200,2924853),(1201,120960708944029),(1202,812120101421584151194838286344),(1203,815235105437220888),(1204,981902929958609095),(1205,9298167939327006572692),(1206,5756068777312087449624),(1207,9372080983420290474079),(1209,9371657643955940237345),(1210,122408425186410819356295234),(1212,1031438677367398553),(1213,8855446076609772716231),(1214,2576175539736417191355040100188240),(1216,13208337187768711561257),(1217,14430052533),(1219,2576168112700718175857000131002400),(1220,14093884498194169970782),(1221,14094540948),(1222,107599010100150317097787465),(1223,1117002665260949529),(1224,139100301426740),(1225,123709890871500),(1226,110512261300377),(1227,125908175888532),(1228,2535603292888878138225495933952025),(1229,108312634007700),(1230,2576175539736601708340871393149008),(1232,110513066606745),(1233,38388006967745193223880735),(1235,14056855885013754445856),(1238,103367696007569365969592342),(1239,2393564522011669832017055712542742),(1242,14093884491596093440062),(1243,106692315812007136153272408),(1244,12617949337),(1246,1482905),(1249,170160791926406762045179126039182974386198),(1250,2454458795566616722231602266636319),(1252,14093884498192559169598),(1253,103366958029716727928528918),(1258,136905171460325),(1261,106389641527148872540037137),(1262,139102650605721),(1263,125908846977172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c4099884f0e41 0x1d0c25082cb0e96 0x2114444849f0826 0x152c33486670fb6) (w 0xa2c14887510a0e 0x168a145c52b0a36 0xc7434f874101d6 0xa4628d82f1063e)) (q (w 0xa2c04386f3006a 0x25a414b8299070a 0xab417182c304d2 0x5401487450a56) (w 0xff40e1874f071e 0xad41c28260806b 0xa4416182f10612 0xd41af80870de6))) (q (q (w 0x1d1429582ad05c6 0x70c3a780150052 0xc3415a4261871e 0x3ac3a8869f00ae) (w 0x9843a085a30b62 0xd41af80870de6 0xb0c171838f05e2 0x540e1874f0a36)) (q (w 0xab401487450a56 0x15e1d282b4806b 0x3bc34f86d7061a 0xe3c17885a309e2) (w 0x18ac01a86b70586 0x543a5854b0ce2 0x70c3a7851b055a 0x98601487450a56)))) (q (q (q (w 0x9843a083091325 0x3cc2d142618586 0xc7c18e869f0e82 0xbc401a86b704c2) (w 0x70c3a7851b071e 0xa43a2852b002a 0xc4c02b4035855a 0x3bc07986d70d3e)) (q (w 0x1d1429585a30586 0x1d3c28d80150052 0xab41c782f10386 0x21c305835e80af) (w 0xb8c36b80e70de6 0xad41d280350052 0x14ac2d182c30626 0x146c00a80290e8a))) (q (q (w 0xe3c17881c30e9e 0x3ce02b86b7055a 0xc8c07582e105d5 0x15c35b80f30d3e) (w 0xe3c17883e70b46 0x1d3c28d82c305c6 0x1d1429580150386 0x15e01a82ad0052)) (q (w 0x15e02b83fd0e81 0x26743f381670285 0xcc43ea87510bf6 0xc844bd892f016e) (w 0xe3c178874707fa 0x1fa400a851b0586 0x15c3a588e30cce 0x14ac01a873d055a))))) (q (q (q (q (w 0x70c3a780290e8a 0x15e047808a806b 0x1adc04a88e9064d 0x2bc37980e300ae) (w 0x27411c80e101be 0xb3417380e30de6 0x1d0415a85a3138a 0xbc439d83ab074a)) (q (w 0x1cfc16182e3071e 0x19a43ed84d9006a 0x146c15680150a96 0x1d1429581c30e9e) (w 0xf3c35b40578052 0x24bc0f183850642 0xb0c02b83fd0766 0x15e4a781c309b2))) (q (q (w 0x129c270818b0e25 0x19344a5869f0126 0x5a436b83190e96 0x1ac3a083ab0742) (w 0x18ac10e888902ce 0x19c433787db0fd2 0x17ec2a586690cce 0x1cfc02b87510aa6)) (q (w 0x1d1429582ad006a 0x1d3c28d80150052 0xbc43a3873b0386 0x215a00ac025071e) (w 0x5440b4029860e 0x103c26d837c806b 0xe3c19d82530816 0xfe41fa871505a6)))) (q (q (q (w 0xcc413f86d701ce 0x147c3a1873b13ba 0x125a02bc74f10f6 0x22e4a984af0992) (w 0xadc1f984510e81 0x6d43a6887b057a 0x1d0204ac2530e9e 0x21ec12b84510602)) (q (w 0x94c3a781b50e9a 0x1c6c2f6815f09c6 0x24420580950b76 0x1cec11484c30982) (w 0x13dc2bf855b0e8e 0x18cc117857d0ab2 0x874338862b0cd2 0x6d43a6854b0cde))) (q (q (w 0x1ada04ec5350fa2 0x11443a081e300ae 0x15f42ac84f70afe 0x1d3443d822f0a6a) (w 0x18cc3e8874f036a 0x94c338862b0cd2 0x1f440da874d0a96 0x22a02bc4070a6a)) (q (w 0x15c205840f02ca 0x15fc2ad87470e76 0x8bc2be855909ee 0x1d342a586690c66) (w 0x27429a87d1036a 0xb041f9859480af 0x15c04a840b0576 0x13dc3a7809d0e96)))))) (q (q (q (q (q (w 0x19a4319822f0afa 0x1d342a586710c56 0x15e29a87d1036a 0x22e1eb83dd0569) (w 0x6d43a6827f10f5 0x5412840958ac2 0x15840da874d10f6 0x27600282a0802b)) (q (w 0x21ec13d882b04ba 0x542b081b50e9a 0x21ec1d68250802b 0x542b081b50e9a) (w 0xf0c07483f8802b 0x1d34198887a81c3 0xd7a079c561036a 0x15a0a1c0870116))) (q (q (w 0x2540e886670fd2 0x14a400a851f0e86 0xf0c2b081b50e9a 0x16643a085890ea2) (w 0xbc12f82a080af 0x15c1bc86b7006a 0x1d042b081b50e9a 0xeb440b40358b32)) (q (w 0xde435b803504f6 0x6d43a6887b00ae 0xd62cc87410ac2 0x21c40e80050fed) (w 0x152c1bc86b7075a 0x9ec0a088450cce 0x147c3a1809510f6 0x14a42cc8741002a)))) (q (q (q (w 0x6d43a685890ea2 0x15e01a86f30ac2 0x1d3443d881f0285 0xd43798561036a) (w 0xeb41c4405780ae 0x100c402801b059a 0x22c4aa87450c9a 0x21143f4821d103e)) (q (w 0xde40e886670cde 0xd437980570d6e 0x1cec2c487510a52 0xa2443d83450e8e) (w 0x136400a8743012a 0x1d342cc874101e6 0x564c88561036a 0x1fa42b187a9111d))) (q (q (w 0x19a433381ed0fb6 0x154c2a582190bf6 0x209444f40358a52 0x22e1e489a280af) (w 0x25635b81e30049 0x3ce198806d0cb5 0x1b40a0c1070145 0x21020afc0f30287)) (q (w 0x1b5c051810d0536 0x9fc297806d02be 0x1d420b3c0f3004a 0x1d2c1fa85870786) (w 0x168c33883010c56 0xdd4073851f0a96 0xcfc3a0838f04ce 0x277446586d70712))))) (q (q (q (q (w 0x1b419881670e9e 0x14bc13f80870de6 0x20bc26e4167804a 0x1cf412f88ae82d3) (w 0xb520b3c06d02ce 0x920b3c16701e6 0x59c1c540258a92 0x235a0b3c0250e9a)) (q (w 0x1cc4443418b8a36 0x25720cdc19b0342 0x8430241a184ce 0x6d63ee86748043) (w 0x191a0e1c5150b41 0x9462a9839b0a46 0xa1212bc0870fed 0x97e1748363053a))) (q (q (w 0x152a130c1fb0e35 0x1484210427b88b2 0xa2e097889884ff 0x1e1c4a3837b0ecd) (w 0x7b43cf4291920e 0x1d2c11f874e852f 0x5e44c4423f8e86 0xe9c30642999392)) (q (w 0x2bc06f429b8742 0xa76473869c81bf 0x1b92148c08f0521 0x14ec45f4105820a) (w 0xade03a8734855b 0x156a161c5230931 0x14d42eb42cb8a6a 0xb8e29b86a6859b)))) (q (q (q (w 0x742107c4f3041d 0x124414b41d188a6 0xb9e24984ca852f 0x1732174c4c50ca1) (w 0x9ac0db42eb8a76 0x66e084819a836f 0x13aa185c24d0c41 0xefc4af430d8a72)) (q (w 0x87e221821e861f 0xe72188c0730cf9 0x9342dc431388a6 0x629b8000849b) (w 0x2032114c4950451 0x8ea18cc3c3045e 0xb4c173431b8aa6 0xfcc38c817909b6))) (q (q (w 0x23820bcc219111e 0xb4444742e7857a 0x21243bb42d185a6 0xc2c2e542d38f5e) (w 0x7d408c870a8617 0xc7625081c5038e 0xfd42fd80b90069 0x18ac42183910702)) (q (w 0xd61de836b0ce2 0x138205cc3bd0531 0x19c431583f30f6a 0x152a18fc66f043a) (w 0xc8e3a286650a56 0x277c27e8253047d 0x1b5c412801904f2 0x1d1c1c7839b0722))))))) (q (q (q (q (q (q (w 0xbf4140874f0a5a 0x1d2c180873d05ee 0x13e42aa8018847f 0xbf417b823f0ac6) (w 0x14b43a384e30602 0x1f6c3a7874b0a36 0x87433387d70cd2 0x17aa00cc2810cde)) (q (w 0x43442c423f804a 0xc96129877084f3 0xb6e2e785f105b5 0x9fe250827f11d9) (w 0x672193c26b12c9 0x14457419d8346 0x1e00383e28347 0x1c8219bc4f90b65))) (q (q (w 0xa5c2b3423f847e 0xa5e2a9851b1112 0x175219dc4d30309 0xd6e180833f8736) (w 0xa0425987fb0645 0x1934012874d0a36 0xfcc15d856286bf 0x9bc26742bb872e)) (q (w 0x18042f7864f04b2 0xd8e1dd83b70fbe 0xe407e801102a5 0x1fa43ec86f3012a) (w 0x1d0400a874f047e 0xe0607e801086fb 0x178c30984f503ad 0x1f6411786930d1a)))) (q (q (q (w 0x4c403b83810de6 0xe4427836102a6 0xa0429781a70a0a 0x943a680150e9e) (w 0x1d040b3873f077a 0x621c0c23f090e 0x61c3a186610942 0x199c04a837d0246)) (q (w 0x11dc20e874b077a 0x543a7838106be 0x1cfc3a080250e9a 0x198200cc23f02ce) (w 0x642a5837d8246 0x59c39f838106be 0x1d0411f82810a5e 0x1d3400a874f0a36))) (q (q (w 0x1bdc0c54015804a 0x87415d88370222 0x8b43ed82d90c56 0x19c43378035044e) (w 0x238c10c86690cce 0x1d1c3a5829f0602 0x1cf4140852f0e76 0x1d342a9851b077a)) (q (w 0x7540644019804a 0x38c1cd82648193 0xc9c00e83f900d6 0xd4403b80950bfe) (w 0x1364064880304d6 0x1f6c15d80350032 0x154c338862b0cd2 0x86411687e90966))))) (q (q (q (q (w 0x5439e87470e76 0x14bc2a586670fae 0xef443d874f0a36 0x1d0414081670e7e) (w 0x200c17980250e9a 0x18ac15d84b30192 0xd411687db0fd2 0x86433486670ce2)) (q (w 0x14bc39d87470a96 0x146c1de873d0502 0x1d3c00c84d90aa6 0x1cfc012874d10f6) (w 0x93c3a0801502ce 0x5600a80250e9a 0x8fc191837d053d 0x199c28d852f0a96))) (q (q (w 0x943a687410502 0x1d3c00a87510b1a 0x943a6834510f6 0x75600a89368033) (w 0x152c1918123053d 0x189c4db88430e86 0x146c11f852f07e6 0xa041a2887b0e9e)) (q (w 0xbdc1dd80250e9a 0xc9a091c7410e96 0x1dc2ff809b003a 0x9ac47183510ce2) (w 0x41c44f873d053e 0x48c1cd86d7104a 0xa0429781d50e96 0xd1443d874f047e)))) (q (q (q (w 0x1d041dd80250e9a 0x1d3428280190fae 0x29c12c4019804a 0x143430d412386aa) (w 0x82403b812304d2 0x1a641e581f5042e 0x1f5c2ff86f30472 0x19c41da83bf0fb6)) (q (w 0xc042ed86690cce 0x15c39e829f11c6 0x14bc0ea874b020e 0x543a8823f0502) (w 0x209436b838f0a36 0x16ec2f680950736 0xe443a3873b072e 0xd1443d874f0e82))) (q (q (w 0x15e00c80250e9a 0x1cec1c88397116d 0x1f5c15687470032 0x21ec3a788e30cce) (w 0xa043a5852f068a 0x15c1f580250e9a 0xbac1a841238e82 0x238c33387d70246)) (q (w 0xe5c15482810a5e 0xd1443d874f0722 0x1cec3a380250e9a 0x1d0402b83eb0032) (w 0x227c39e41238e96 0x1d041cd8825047e 0x1d341a2887b0e9e 0x15c0718095004a)))))) (q (q (q (q (q (w 0x15c2c6812280af 0x26a02bc0150ea2 0xa4c00e812380da 0xa7c18083f3069a) (w 0x943a682810e7a 0x1dc31585ff0e96 0x20c37980fd06c2 0x75402b874100ee)) (q (w 0x2652104c671012a 0x85e04a823f01fa 0xd5425f82e706c5 0x1d1430d807b0ad2) (w 0x1d1c0c787430b5e 0xa2411f80190e76 0x1f6c22f851b0412 0x17fc33387d70cd2))) (q (q (w 0x238c338862b07e6 0xd1443d874f0a5e 0x7543a5830100ae 0x1d04012874d0502) (w 0x5c40eb407b802a 0x1544410831f02de 0x150c2b384e909f6 0x40e1874503ea)) (q (w 0x1bcc11c807b0d3e 0x18ac10e83f3077e 0x1f6c3eb88450bfe 0x19c433782090bc6) (w 0x117c33986690cce 0x14bc39d830111c6 0x146c00a87510502 0x1d341a2887b0e9e)))) (q (q (q (w 0x23c00c8741004a 0x4fc0ea874b00ae 0x232000c095047e 0x439e8361042e) (w 0x1cfa000c345012a 0x1412000c00102ce 0x56012874d00da 0x141442085731189)) (q (w 0x41f380250e9a 0x58c2e94001802a 0x84200ac4dd09c2 0x167c12140199172) (w 0x15e1088000804b 0x16aa03dc2150001 0x78c3664095857a 0x59e01389bd02c7))) (q (q (w 0x26f436681df0e6d 0x1cc40cd878282df 0x2c61d280b082e3 0x63e296836f0a95) (w 0x1bf2049c6f10125 0x166c3b9419b8b36 0x75611785de8387 0x41c0cd86e70786)) (q (w 0x16743ca853501fa 0x162c46e85930f86 0x4640a742098b36 0xcd434285b5037e) (w 0x84629181ad0402 0x17c10880690dcd 0x1224431880f113e 0x1e5404781d90e66))))) (q (q (q (q (w 0x23742c987c30b3a 0x70c2cd82090b16 0x8462ce87948413 0x70c10489a10001) (w 0x75c09981e8842b 0x18142b385e509de 0x10c402380ab0406 0xf0c2a9853500b6)) (q (w 0x5f417c82ff045e 0x1a4c2e185e30736 0x11e3ec868b0fb6 0x252c08d82771301) (w 0x10d42908403098e 0x20cc399843d0f42 0x2043c288471256 0x1f6c3208047122a))) (q (q (w 0x5f4345868d05f2 0x66c373839b0fb2 0x3f408387950d52 0x854071810f021a) (w 0x1eac2c987c30aa6 0x23c2a48209101e 0x23740e1859b0f66 0x77c39940478b16)) (q (w 0x1f8c3d04081908e 0x80c24f871b1106 0x131443b87e103ea 0x261c276822d044e) (w 0xe6c0dc89af10e6 0x154c29c87b301de 0x2ae1de836d00fa 0x142c05583570dcd)))) (q (q (q (w 0x1e140ef873305ba 0x1f1440787ab0102 0x8442c987c30b16 0x16c2cd87730d92) (w 0x1b22040c0470002 0x166c040804703b6 0x26bc27c88728103 0x7743e040ab877a)) (q (w 0xe9c12d410f8102 0x66e0f186c88237 0x24a20dcc0810f82 0x2043e081b910e2) (w 0x43e08780010ee6 0x19220dcc677115d 0x59c3c441af835e 0x70e4de86cc82cf))) (q (q (w 0x18ac44482bb02f1 0x19c401a87db0fd2 0x80c0fd86690cce 0x14a41b585fb0a96) (w 0xd61cd85530a36 0xc0423188ab10e9 0x119c20284250972 0x7a6172832082f3)) (q (w 0x1a3c432821d02f1 0x21e41a841798d1a 0x7a616381e88413 0xe6c35880f90d5d) (w 0x38c1fc83fb077e 0x85e0788250842b 0x1b3a113c3b71219 0x4c475423f83be)))))))) (q (q (q (q (q (q (q (w 0x1bbc39c81df0d9e 0x24bc12388908027 0x16742c980db0396 0x403980da8487) (w 0x93e377890281b7 0x441a87cf1211 0x1bbc367809f1266 0xd42009c013049e)) (q (w 0x152127c08504e2 0x202ac3910aaa 0x996499825b937a 0x9de377859d0d7e) (w 0x21ca0dcc1b90001 0x14d41e1822f01ce 0xa7e37782648503 0x712163c3bd12f9))) (q (q (w 0xb961098073119e 0x12cc460814702f1 0x12e41b4853b077a 0x1ad4231830113aa) (w 0x51e13b86ef053e 0x51e0a3858b0025 0x1b340a3859b0d91 0x1d8a0a3c29f0b26)) (q (w 0x9320bcc29f0dde 0x40435883bf0106 0x1f5c10e84e3124e 0x189431186290c66) (w 0xda429d86c5042a 0x1b24250830108ba 0x1abc1098310842b 0x4a173c38f0736)))) (q (q (q (w 0x854173858b058e 0x135c36483010942 0x4ec366852102f2 0x1bbc35a81470d82) (w 0x9dc1b48289053e 0xe6c4b3833c8277 0x51e35e8331071e 0x262c004800f0485)) (q (w 0x1d4457881d0eca 0x4c3f78187124e 0xc0414481470b16 0xcc4250852108c6) (w 0x9dc37786b50d92 0x1d8c14f813b0d7a 0x1b320a3c6ef053e 0x51e0a3829f0b26))) (q (q (w 0x119c09d892b0d79 0x166c14f81470d82 0x4ec40786ba8277 0x714000413b853e) (w 0x1be0378000828f 0x5e618a83090569 0x24fc03a88ef0f9d 0x8560ef8728838b)) (q (w 0x8520e2c1c50001 0x85609d86ef0b3a 0x1b5418d80ef0369 0x77c392872b0e66) (w 0x23dc00982e5042a 0x135c2c9858b02de 0x7141c786ef0276 0x2032009c001101e))))) (q (q (q (q (w 0xe5438d416f8982 0x85638686a8836b 0x4aa039c0730001 0x4a095c3b70726) (w 0x2522009c13b03b6 0x90e251813b8fd6 0xfbc0aa82c305b5 0x18cc25d84a1012e)) (q (w 0x1f6c2a988a90a46 0x55621f84a30d16 0x1fc433c82fd03dd 0x12ec250843f0476) (w 0x7be2a984030a62 0xe5c1f481690035 0x14c4251848f03de 0x12842a9843f0806))) (q (q (w 0x674001401b8976 0x5a610980008007 0x67625084a704b1 0x22020f7c9b90001) (w 0x1fac18d4213887e 0x20b200dc5210036 0xc6213bc92f0706 0xeec1f9429f8976)) (q (w 0x15744b542c785ee 0xb9604388b285b7 0xb9e252881b0819 0x82175c31d0001) (w 0xabc14740218c76 0x128c3f58334851f 0x486090800085e7 0x20e3c1c70001)))) (q (q (q (w 0x7240004207840e 0x72e0e580008393 0x203ac0750001 0x6cc0004125824a) (w 0x49e09380008367 0x2097c12f0001 0x244c00042f79212 0xbfe2f3800085f3)) (q (w 0x2184c7ed0001 0x260c000431192c6 0x92e1258000862b 0x218cc92d0001) (w 0x1b4400040e581ca 0x8361068000863b 0x218fc62d0001 0xa2c00042b7856e))) (q (q (w 0xc862c880008517 0x206ac0d50001 0x9400041c38386 0x59e0b38000804b) (w 0x200cc0190001 0xebc15a4001927a 0xb344854323874a 0x1fe2193c4bb0946)) (q (w 0xd2612184bb0692 0x1d41458513132d 0xe6c4d383348517 0xd9419c809c869b) (w 0xe84198817912d2 0x9ea04ec8c7074e 0x252c2e341798a3a 0x9ee25087db0d12)))))) (q (q (q (q (q (w 0x71a120c2410b05 0x4f40a641c78a16 0xbde13382f6827b 0xbde17b85170641) (w 0xc8623f84170a9d 0x1e1a09dc13b0fcd 0xe6c4ce43398b3a 0x1a43b386db0602)) (q (w 0x1e2c19c877b05ba 0x10fc25085210b16 0x166c3c280130efe 0x1e1c0bd877d0f0e) (w 0xd7e0bd878686af 0xc044ce82b30fa5 0x1e2c25d82dd0ece 0x1e14250843f0b16))) (q (q (w 0x1df420185210b36 0x4c3bf835706be 0xace3c383390ef6 0xacc1abc5930f11) (w 0x164c3c342b38f0e 0xb4008814e86bf 0xacc3c3854d0026 0xd8604686368023)) (q (w 0x5f401283070f09 0x96117839b0bbe 0x1acc012835f0f11 0x3f436d86a50dea) (w 0x440718107021a 0xacc29388290a7a 0x4619c877b0f0e 0xc9a012c38f0389)))) (q (q (q (w 0x267426f82fd031a 0x123c1dc82cd106e 0x1a043f4821d0946 0x1d543c085670cf2) (w 0x154c01283390ef6 0x1e2c25d835f0f12 0x1dfc00887270896 0x1df2012c7870026)) (q (w 0x1e14012852105ee 0x15c0b6858b0b36 0xd7c3c481ef03ea 0x4449940258f0e) (w 0x15c425b4011804a 0x10640b58016804b 0x25e44994017825a 0xc7c01281c8825b))) (q (q (w 0x277c00b812d025e 0x144c28b82ab00da 0x97401782a708f2 0xa9c2348331050e) (w 0x5e017825d0542 0xa8c16282e10569 0x144c12e84811032 0x24cc00b802f0666)) (q (w 0x265a00bc3cf05ee 0x1fa42ee4005800a 0x120449840258fae 0x12003c007002e) (w 0x248a002c0070a26 0xc744984007802e 0x1c002c005002e 0x2114458834e800f))))) (q (q (q (q (w 0xeec25e82730fae 0x1f5c1de85dc825b 0x12ec012412f8fd2 0xef401a416b877a) (w 0x16b416585ce806b 0x5d60ba826c82fb 0x7263ba89cb0f0d 0x10e20f7c1db0d79)) (q (w 0x166c3d54115822a 0xac006426d8026 0x1b0422c86ba8057 0x10cc44a8436850f) (w 0xc1c07883fa8543 0xa9e02682ee8547 0x15ea0f7c01103dd 0x11fc20a42ab87da))) (q (q (w 0x54e0a9800c8567 0x852093c1270019 0xef410c42158bfa 0x14440a342c586d6) (w 0xbbe2c687c085c3 0x26a17bc17b0019 0xe6c140431d811a 0xa062a986ff0dd2)) (q (w 0xe6c27482c71061 0xc7e00387a2858f 0xdbc1e382d101a5 0xd32069c6670fd2) (w 0x162c3cd42d18786 0x9d437c43278b3a 0x97c12b42758fca 0x95e2a08013010e)))) (q (q (q (w 0xfdc12fc38f118d 0xc0421786910c56 0x166c3e184bb0eee 0x162c4b787af0f96) (w 0xcc412b870101ce 0x24ac3f9815f0dd6 0x24ca0afc0130b26 0x15040af833385ba)) (q (w 0x14241e7415f84b6 0x1ddc13282dd85ba 0x442cd87c31092 0x1fcc00987af0a92) (w 0x164c0af858b0f96 0x41c034899a82bf 0x141c19a84130db2 0x1a2c0bd847f0fb6))) (q (q (w 0x96c42484b30ed6 0x128424f82dd0976 0x236436f435f82be 0x128c34587db066a) (w 0x443f282750786 0x12842a4825b06be 0x16743c6435f82be 0xd8a1b2c7e506c7)) (q (w 0x8921b1c15f0942 0x128c3888135078e 0x21143f484270fce 0x6fa112c4bb0a62) (w 0xdbe2918567112e 0x1d7c36e806911f1 0x19e42ec836f0402 0x9bc0d68119044a))))))) (q (q (q (q (q (q (w 0x14243b482b30892 0xd8c0bd859d0a0e 0x12a41af83650022 0x124424f84a1094e) (w 0x154c2a4825b00b6 0x1e32112c2dd02be 0x16743b584dd0602 0x84c2a7817b087a)) (q (w 0xd0c19e82530a12 0x167436e42b382be 0x1b6422484dd0602 0x8041c782b300d2) (w 0x18c432985650ac6 0x96c0af85230cf2 0x23c3ae85728567 0xcc4429835c8687))) (q (q (w 0xef4008854104ea 0x21142a4806d0686 0xacc3f484a3076a 0x154c25d82dd044a) (w 0x1fa43f3822f02be 0x154c16e82250566 0x89613284bb02be 0x3f4144806d0d45)) (q (w 0xa213ac0130df6 0x16743c742b38736 0x1f4413a82b305bb 0x19e434187e90c56) (w 0x57c12d82011292 0x4c11280170f3a 0x1b8408388e8802f 0x5e0098225002e)))) (q (q (q (w 0x9d600983c305b9 0x95e19882571255 0x1e3c1de82b38022 0x5c13a86fb0b3a) (w 0x5e11285490026 0x1f6403c82b30df5 0x19e434187e90c56 0x152412d83350736)) (q (w 0x4c00b876d02be 0x13fc4994017844a 0x5c370810704eb 0xb74112801304b6) (w 0x9b400bc013044a 0x1b9c10a834c844b 0x96c0718107021a 0x14c40ea825a842b))) (q (q (w 0x166c37e83c3044a 0x1b9a112c15f002e 0xf0c10a822504ea 0xa2412d859b0dfa) (w 0x8560af8017008e 0x85407e827504b5 0x1aa410b86e6844b 0x57c12d80fb044a)) (q (w 0x95c0088369077a 0x5c0238549042a 0x5c2cd82110b36 0x11e2c588dd002f) (w 0x12dc0ac819f0279 0xc842838263082a 0x4c132847f02f6 0x5c04f815f0ac2))))) (q (q (q (q (w 0x3ee02384d90b16 0x4f6100839b09d1 0xc9c09e88d90dd9 0x1e9c250868104b6) (w 0x11c2c5801701f6 0xe40a740fb82be 0x9920a7c7790912 0x1a442a40fb81f6)) (q (w 0xda407189730526 0x112419389190602 0x11c00987b104de 0x1c0c04180fb07b2) (w 0x4c0a780170b16 0x9942c58017013e 0x11e07e8282802f 0x5e1328017005a))) (q (q (w 0x262c08382770765 0x1b41e783890146 0xcc42ce815f0ac2 0x152400b801101e6) (w 0x77412d40178026 0x3ee0f186be81e7 0x53e12d81df0d7d 0x5661cd80ef10d5)) (q (w 0xb0c45481750fcd 0x194c3ed88450fd2 0x13741cb83910caa 0x148c2508403133a) (w 0x12ec29883010aa6 0x4c3bf415f8892 0x5ee29c870702eb 0x856224845f0f59)))) (q (q (q (w 0x201a0bdc53b02f5 0x4c416421784b6 0x95e21f82e2844b 0x6da131c53111a9) (w 0x14cc14c41b786d2 0x2e629980b884cb 0x200a04bc4c7012d 0x14dc096426d8926)) (q (w 0x9d62a182a0825b 0x2aa13bc5290625 0x91c00c40ab8a66 0x5c608081708033) (w 0xd22049c5310125 0x158408b42998a62 0xa8629082ea822f 0x32159c4850019))) (q (q (w 0x484006419f833e 0x6560ca800c8243 0x320d2c1a50019 0x11fc00641a7834e) (w 0xb76244800c8587 0x32171c47b0019 0x120400642eb88d6 0xc86238800c8627)) (q (w 0x32193c4770019 0x66400641a98352 0x65e0cb800c8333 0x32019c0330019) (w 0xe40064037806e 0xb6016800c8073 0x32092c1250019 0x4a400641398272)))))) (q (q (q (q (q (w 0xc6018800c8253 0x320a4c1490019 0x52c006414d829a 0x360a8800c8297) (w 0x9ea09fc13f0915 0x14b406941518a42 0x9ee159892a81a7 0xace0b483ab05fd)) (q (w 0xd0e00980170d85 0x24e34886450125 0x1dd435580231169 0x42e08582b28693) (w 0x1b32159c02d10b5 0xb416a434d804e 0xe841d386b885ab 0x1a401c814086bb))) (q (q (w 0xd7e161892a8283 0x1e5a1b1c2dd1255 0xb742a743658b16 0x5c079879686df) (w 0x1014094889881e7 0x79c3cb412985d6 0x79e3b483150b16 0x79a1bec1dd0629)) (q (w 0x1afc2c5879706f6 0xdcc1b241e781e6 0x3cc35f81e70ef6 0xd9623e828a83cf) (w 0x1dec49581df0585 0xdc61b2876906e2 0x1da2133c267115d 0x267428b821f0612)))) (q (q (q (w 0x7141c782a10636 0x1e6c25d853100ea 0x128421f852103ce 0x79e3fa83710f1a) (w 0x79c150c59b0f29 0xc260f1879683cf 0x4c18441e783ce 0x79e0ed81e70f1e)) (q (w 0x79c079c0f30d7d 0x2600481a283cf 0x11243f384bb0f71 0xc26190800c8347) (w 0xcf619e898b1325 0x7a4029437180ea 0x60c408818700b2 0x5841f240538972))) (q (q (w 0x12e02582b48307 0x9240cf81950419 0x25320f4c23901f2 0x65438e849d0972) (w 0x8361248187033e 0x15a414980950041 0x1f5c1378301025a 0x4b60d287be8043)) (q (w 0x25b434a852f104d 0x7a60b481e886e7 0x1aea1bdc02d0145 0x321c0c6c908be) (w 0x66619081990272 0x1cb200fc271003d 0x1a44514385877e 0x1240cb8184870f))))) (q (q (q (q (w 0x65e2698139047a 0x6e211ec25b0d81 0xe26125806f0ade 0x6e406180090145) (w 0x1bc14782c90766 0x160a004c2f90496 0x1a54015823900a6 0x72c3578205048e)) (q (w 0x22409281e901aa 0x1514142836700ea 0x15d410b87230662 0x1afc18086c30a56) (w 0x14e12d86bb0d92 0x6841cd80e50479 0x49406d892f0d5e 0x162435f805300ea))) (q (q (w 0x152c337821d0d92 0x146c12d86c30a56 0x1c8c2ba81dd042e 0x2292029c1e30b1e) (w 0xdf402940898212 0x1aec1c4800880a7 0x163c0f3837906ea 0x261be805303ba)) (q (w 0x14e1ba83790d75 0x49c4ae83250479 0x36c03983230232 0x832061c25b0d92) (w 0x1ac411c819700ae 0xdcc1fd80e301ce 0x1b2418086af0736 0x19bc10e86710c56)))) (q (q (q (w 0x85c28d852f0a96 0x96c35d83750aea 0x356004895503ba 0xb8426882330b05) (w 0x5a403980c30242 0x19a431980d501b6 0x146c29783750a96 0x96c10b86bf0d76)) (q (w 0x244aa85450aea 0xe6c33a40d583ba 0x3560f180d481cb 0x42619881c106e1) (w 0x42406a81290cc5 0x26004895503ba 0x2206ac1e30385 0x352004c1e10b1a))) (q (q (w 0xa0a06ac1dd0b12 0x42607186970066 0x65e198806f1315 0x39c31980c30d5d) (w 0x14bc47185db0cd2 0xed436486b10702 0x35428d828907be 0xf6c1ea82b5032e)) (q (w 0x78c0ee83750012 0x65c07d40c38b1a 0xf6c1ea82b503ba 0x784061800907a2) (w 0x65c18a86ba8187 0xf6c1ea82b503ba 0x260f180c30012 0x3dc01f804b00b1))))))))) (q (q (q (q (q (q (q (q (w 0x92201fc0330352 0xf040b7404b8436 0x1aaa02cc80d10c2 0xfe1788303007e) (w 0x85421f831f0ee9 0x113436740c38f5a 0x14c425d82aa81ab 0x57e0af86c081ef)) (q (w 0x1c401d802b02e1 0x474114403b81f2 0x170c31987e90086 0xfdc31786250c46) (w 0x14941e18535045e 0x28c08686ab102a 0x221416a802d00ee 0x1bfc08482670f46))) (q (q (w 0x1edc12f806d05ca 0x1dd418086e90ec2 0x1e5c49185610f82 0xb43fb404383b2) (w 0xa3c0894071810e 0x902043c1290662 0xb403680a305b6 0x13741fb84b9076a)) (q (w 0x1a04341821d0c56 0x1e8c44284a1027a 0xb443e48545010e 0xcc403886ff0212) (w 0xc04374892304be 0x1f043cb87c70eea 0x248c18b81d90086 0x23fc15989228087)))) (q (q (q (w 0x165c021c04300db 0x1f6403886fe810f 0x1f1c19a86790fd2 0x248c2c687c9010e) (w 0x7643cb80430dd2 0xdea021c0430b3e 0x248c021810700d2 0x57c366404383b2)) (q (w 0x1b1436186c90d9e 0x164c17b81db00b6 0x1c602185410026 0x1c6038858b0085) (w 0x21e22484550f39 0x10a038c1d900e1 0xbdc3b540a38b26 0x1de405187770036))) (q (q (w 0x1d4c2a0825f068a 0x10c009876d0ede 0x10c2c580710ee6 0x1c603886bb03ca) (w 0x12ec298821f1339 0x1e34084c4a10636 0x21c2ce878f0f36 0x1fcc291835f0026)) (q (w 0x1c4051858b0422 0x1da2043c04304be 0x1c402180870b3a 0x1afa051c1e5010f) (w 0x21c03880a311fe 0x1c400b804280e3 0x1c60ec804306c6 0x10c03881d904f5))))) (q (q (q (q (w 0x8c07680988087 0xae43e940718d56 0xf1c08a4087857a 0x21a04cc55304e6) (w 0x185c45640878582 0x922049c093022a 0x1e8a051c0f90e62 0x1e1c3db8129049a)) (q (w 0x1f5c076c7c10086 0xfe431286230c66 0x20e442483bd0f5a 0xc041f3829d0f92) (w 0x1dd402187870f82 0x44e0ec87c70b12 0x1eb208ac3bd1025 0x1e1c0afc8490252))) (q (q (w 0xc2a0b7c7c10086 0x258415f4171823a 0x130c27e8171037e 0x9448883530596) (w 0x14940d687d70fd2 0x2ec1bf80ac82e3 0x17042d6832f00ba 0x1c3a02ec1570b9e)) (q (w 0x174261822d12a2 0x184430b86910596 0x6fc03c811d049a 0x5c42ec86230c62) (w 0x5bc3d188850a4a 0x1f0418087b70ec2 0x162441c87c9022a 0x9ac0d680cd0f8e)))) (q (q (q (w 0x176021878704e2 0x2fc0c3804b0dd1 0x18ac32a807909c6 0x88c15f86390c66) (w 0xb2c261809109fa 0x9448883531096 0xc043b087d70fd2 0x3c1a0404b81c6)) (q (w 0x86c25580cb128a 0x1e41c780bf0dd2 0x1e8c442804b0c46 0x17c0dd81bd0252) (w 0xf9c14e826b00ba 0x1eb441c811501c6 0x1f1c2c487c91092 0x1dd43e080430f0e))) (q (q (w 0x16240af87c88097 0x1f0402187870f8e 0x1442e9405d8eea 0x102426e84e30986) (w 0x86c1cf40ad823a 0x17c05f83410dd2 0x21a412980ad037e 0x1e8c44285250526)) (q (w 0x1e4165838f00ba 0xf6410e86230d22 0x18543eb86170b6a 0x6b402583510c32) (w 0xc041f3829d0f6e 0x45407187c10eea 0x44c2c487c90f0e 0x412025c7c70086)))))) (q (q (q (q (q (w 0x1ba4355821b0762 0x12c37f80e701d6 0x76408987c71246 0x1c6c05482b08097) (w 0x4d42e1832d01a2 0x18c432982df05ce 0x12ec30e869305fa 0x26d414f886f02d6)) (q (w 0x1d843d680c30806 0x17611780ab0f6e 0x229c355808d04f1 0x1e1c08a85810c46) (w 0xe402386ff045e 0x86c2e8405f8f8e 0x1c5c3748069020e 0xb9c0688257014a))) (q (q (w 0x194c2e18641100a 0x1a4c34681350c62 0x26d425d861d059e 0x1d843d680c30806) (w 0xd62054c22f0f6e 0x8dc2bf81310652 0x17843eb87e903ae 0x1aac0a280288157)) (q (w 0x454083810d0dd2 0x10c3c389230f8e 0x2ac31183610053 0x1e1c08a87c1064e) (w 0x1bfc117817b035a 0x1f1c0258039008e 0x1ba2056c9230086 0xb7c073832b107a)))) (q (q (q (w 0x1eb425d87c700ba 0x3ac0d8801480bb 0x174054834707e2 0x4d4320821d0872) (w 0x12ec30e868d0d1e 0x1eb40618403136a 0x1f043db822f015a 0x45400387a30a4a)) (q (w 0xe402386ff0f0e 0x248c02187c70096 0x1f1c2cb81d9102a 0x3f40838280802b) (w 0xcd43ee86568097 0x15d42d0405d8736 0x248a056c3e70ac2 0x4e419d40bb805a))) (q (q (w 0x67c0ad40bf832a 0x2bc05f80a3019b 0x248a051c23901ae 0x1e1c1df86ff008e) (w 0x21b205dc0bb0086 0x138c270819d097a 0x1aac01d808c817f 0x1a404d80bf00a2)) (q (w 0xe3c1cb839b0dd2 0x188c14983f3003a 0x18543eb83d9043a 0x234413781c901c6) (w 0x1edc3b087ad0186 0xf9c14e80551246 0x1e1c3e087750602 0x159a00ec5230086))))) (q (q (q (q (w 0x188c3ed87d7135a 0x1832028c6570c4a 0x314398804102ee 0x2e07e80a30016) (w 0x2c020c02d0135 0x248c03480fd071a 0x41c034831c8017 0x1441cd86e90137)) (q (w 0x1e1c29187c10e0e 0x1052051c9230086 0xbac20282750292 0x13e405381170f46) (w 0x188c3ed87d706a6 0xcc355872f0c4a 0x2c08386ff0146 0xe3c1cd86e900d2))) (q (q (w 0x248c00e870700a2 0xa743ba87c10a46 0x1f241f380430f0e 0x7600a80bb015a) (w 0xe6c09e8307134d 0x41c08686e90d56 0x282028c92301c6 0xefc028808d811a)) (q (w 0x11c3d186ff0942 0x10c3c38923000e 0x543e0801d0072 0xbec136401d9246) (w 0xd44488826505ae 0x1fa4097862b0392 0xcd433c86830fae 0xa743ba87610736)))) (q (q (q (w 0x1f241de883907ce 0x6ba028c0430f0e 0x6fc0318259083e 0x12b40b285bd0bde) (w 0x123c08882a90c0a 0x1a442b289c91312 0x185c2da87db07b2 0x72430c86110c2a)) (q (w 0x23c3db876104de 0xa743ba85231246 0x10c3c383bd07ce 0x2482031c1ad0aa6) (w 0xc840cc81530e62 0x1aac18180630f5a 0xe3c1c883970076 0x1e1c41c87c90eea))) (q (q (w 0x14437480690086 0x3f426c81a70b1a 0x724325403b9246 0xec2b386790fae) (w 0xa743ba85230ec2 0x10c3c383bd07ce 0x13642c687c90aa6 0x14201dc923005a)) (q (w 0x9b2028c4d90b1a 0x9bc3f4812f04ca 0x6dc44d8623072e 0x3ac397805510d6) (w 0x18e2a983bf0606 0x18c35580330135 0x144374858d0f92 0x1dd414e803b0dfe))))))) (q (q (q (q (q (q (w 0x248c02187870ec2 0xee26c852307ce 0x1f241df81d50dd1 0x50c02187871072) (w 0xec01c80470dfe 0x230c4e1403b9246 0x742c6803a80a3 0x11a00ac1d9002a)) (q (w 0x16243e3401d805e 0xee01980dc805f 0x24414a828d0815 0x1ff4165834f09ee) (w 0xb6443282370afa 0x73c31987d70fd2 0x227431286230c4e 0x82c0b6803b0d56))) (q (q (w 0x1dc3db87610492 0x1f1c08a83e7053a 0xc0401788390f92 0x1bfc07e807f0eea) (w 0x248c02187870106 0x12942e7403b8a4a 0x87426185ad09c6 0x3c40f586290cb2)) (q (w 0x67c355815b113a 0x1d840c381a5032a 0x10c3c3829d0f6e 0x18e3ba830107ce) (w 0x5f2048c0330245 0x188c40687e90986 0x244355889d01e2 0xec111823102ba)))) (q (q (q (w 0x1edc3b086e900c6 0x1fc1808115053a 0x22143d180fd010a 0x1eb404186ff0252) (w 0xbc3e087c91092 0xf9c03b87c70f0e 0xee3ba80431246 0xec020c0690081)) (q (w 0x1e1c04186ff01fa 0x165c02180771246 0x189201dc0150f8e 0xc041f987cd066e) (w 0xe6c02086e880ff 0x1812020c92301fa 0x129c1a7826b0b0a 0x1f5c2b384e909f2))) (q (q (w 0xfcc31286230fb6 0x1f0418080bb00aa 0xa743ba87b70ec2 0xec020852307ce) (w 0x1e1c00a817b00ee 0x73c4e440558086 0x154c2b386790fd2 0x1542c687c9077a)) (q (w 0x10429180430f0e 0x236c00a80770076 0xee00a80430f0e 0x10c3c3804711b5) (w 0xec023c9230072 0x188a00ac1d9002a 0xe4c1fc860105b2 0xef406088f50732))))) (q (q (q (q (w 0x8b402c403b8602 0xec06083990726 0xc041de81f703fa 0x3c1a0839e8077) (w 0x222007c0cb0252 0x56c05a8181055e 0x694096803d03e2 0x1a4007403d8066)) (q (w 0xec3748107001f 0x248c3db8761071e 0xf9c14e801503ea 0x1e1c3e088490f5a) (w 0xee3ba87c90086 0x1f0442480ed0f59 0xf9c14e83bd0eea 0x1563eb80430f0e))) (q (q (w 0x88c2bf85850935 0x1d8437480630492 0x93c15681f50f6e 0x1e8c07e83bd0596) (w 0x15409488850306 0x1bfc41c86250c66 0x1f5c14e87e90e12 0xf9c42487ad0c46)) (q (w 0x87400a83011246 0x1f0401d80790c52 0x10c3c387c90eea 0x1541d8800e80ab) (w 0x1fa438486ff01fa 0xec03c86230fae 0xa7400a81f51246 0x1f0442487ad07ce)))) (q (q (q (w 0x1dd43e480430f0e 0x102007c3e70b42 0xfc035838f01b2 0x80437480690162) (w 0x88c4e486910c56 0xf9c14e804b0492 0x540fa81a71246 0x3c2cb87c7077a)) (q (w 0x10c3c387c90eea 0x1eb401983088077 0x75c0e486ab0262 0xec37f80830e5e) (w 0x1a442f186130c56 0x88c4e486930d1a 0x165c3e3804b0492 0x248c0d6800f034e))) (q (q (w 0xa743ba801503ea 0x1f241de883907ce 0x3e0ec80430f0e 0xce00785751029) (w 0x41c0fa838f00c9 0x248c00a82010dd2 0x160c02780de8077 0x1eb4191800a807f)) (q (w 0x1f5c1c380430392 0xed41f086570c46 0x7cc016803b007e 0x67c24e815b015e) (w 0x8e4124812d032a 0xf9c14e877503ea 0x8043748107001e 0x10c3c380150066)))))) (q (q (q (q (q (w 0x114067400b9246 0x6dc317871b0b86 0xf435580eb070a 0x1a406380cb014a) (w 0x1d841c78391072e 0xf9c14e87750f6e 0x1bfc1df87c1020e 0x101436381d6805b)) (q (w 0x20dc3d1822b05d6 0x9ac2a185630476 0xd443d684f904d2 0x1f5c0e4822706a6) (w 0x189431185e30fb6 0x20c01686570c5e 0x7d43b08707035a 0x3c1f3829d0eea))) (q (q (w 0x1ba40ff81f90a46 0x248c00a80330402 0x1f0400586ff077e 0x16340ec80430f0e) (w 0x7cc01f400b801e 0x80424e815b0dd2 0x1f1c0d28195033e 0x3f40fa85890492)) (q (w 0x1bfc0ec82391246 0x1e1c1de87c9077e 0x3e00a83b50086 0x76005801d1245) (w 0xc9c01480ab0c45 0x6b4117805f0152 0x7437f800f0f82 0x1f1c00387a30a4a)))) (q (q (q (w 0x10c3c388390f92 0x2340058923008e 0x7437f86ab01d6 0x2c49180390086) (w 0x1c0868360800f 0x7640218923003a 0xe442f4007805e 0x2c0ec8140801f)) (q (w 0x5400382010dd2 0x3c00540079246 0x2e10086e9020e 0x1e3e38597000d) (w 0x1c491800b0029 0x23343d6400783b2 0x54c0a582eb0262 0x1c03687968017))) (q (q (w 0x8041cd886a800f 0x212436c400f8a46 0x5637386e10dda 0x1d9a00ec1db01e5) (w 0x1e143c586db00ba 0x1f1403f87788053 0x8041cd82510f62 0x4c0218029002a)) (q (w 0x3a016c523000e 0x1e1436d87670602 0x1e2401483bd0aa6 0xb4c3e1400f8f16) (w 0x1c00983bd005a 0xa649d8043001e 0x8843b383770d79 0xa60218029005b))))) (q (q (q (q (w 0x3a017c593000d 0xb436d86bd01de 0xa60178028801f 0x1b2435d88490d9d) (w 0x5401480ef1282 0x1c0098043001e 0x1a007c01d005e 0x7ba007c00f002e)) (q (w 0x162c00340158086 0x5c364400f801e 0xb600b86ae8053 0x1b12019c0170d9d) (w 0x5c3664039802e 0xbe0ed8007005e 0xbca01dc0170d81 0x76c1a18033077a))) (q (q (w 0xf429e8332807b 0x3c1448007021e 0x1a007c015005e 0x7400781db005a) (w 0x5600886bc801f 0x3e007859d000d 0x12ec3f4830d0fcd 0x245c0e687e6803b)) (q (w 0x12ec29b88450fd2 0xf62c987ae805b 0xdea01fc5930f85 0x254436404181ea) (w 0x154c2b484dd033a 0xf14224826f0976 0x17dc33c8191078e 0xc444940458ca6)))) (q (q (q (w 0x11e16e801304ba 0x1c0a025c58b0065 0x2dc36780d50082 0x12e424804a8083) (w 0x5c35d404f8686 0x54003804f002f 0x13e02181db01e6 0xef42a7853d0081)) (q (w 0x5416e80f3077e 0x10c007804f03b6 0x554019400f800e 0xd0c01d836f0a7a) (w 0x11c14481db0072 0x10c003802f009e 0x1a007c1d9001e 0x16740ed800f0052))) (q (q (w 0xdb40f3400f800e 0x3c2cd8006805f 0x654066400783ba 0xee2cc86cc801f) (w 0x1df2020c0270f31 0x1b6a021c7a70012 0xa62023c6ed0012 0x13e250818b0c7a)) (q (w 0xe44136826b01a5 0x1c12d4055871e 0x1c17182b680b3 0x17e02c816280bb) (w 0x72a031c0070629 0x1c03d812700ea 0x17e02f81e100cb 0xdba034c07504cd)))))))) (q (q (q (q (q (q (w 0xb0c093825d082e 0x77c032406b800e 0x17c02c86cb0f8e 0x212402e87c280bf) (w 0xd7c03583570eee 0x17c00987af0fe6 0x19602c86cd03be 0x1943e5858b00bd)) (q (w 0xa2a02fc05f0b26 0x152032c0070626 0xaec357829700e6 0xb1401a80b90966) (w 0x146c3628553077a 0x199c3f486690fb6 0x15600386710c56 0x199a034c00700d1))) (q (q (w 0x19435d818f005a 0x1b2409486c300ce 0x78403486bd00ba 0x17c02c86cb0a36) (w 0x15c0b682c680cb 0x8e4080824903ea 0x1f6c315830f0d62 0xdcc3348671034a)) (q (w 0x16c1b5839b0a96 0x1abc00486bd0a36 0x163c35f406b800e 0x36c364806700d6) (w 0x14bc093805d0252 0x16436586cf03c2 0x196003805f00ca 0x1d62033c00701b5)))) (q (q (q (w 0x64124406180c2 0x1140d182f10446 0x2c0a584ed0262 0x1bfc3ff81a50056) (w 0x6442fb83c90692 0x1f4016826f1092 0x17c03487870522 0x85409387b700b6)) (q (w 0x14e400287750f82 0x77c02e81290f5a 0x2e003806503c6 0x187c1aa84ed0041) (w 0x189c3ed87d710ca 0x4ac07286250c46 0x163c3cb402184de 0x1dd43db8021005b))) (q (q (w 0x84077802c8043 0x1a43c3829100fa 0x1ba429c800b0f92 0x19c3e082150f5a) (w 0x1dd4093805d0252 0x1940f181df000a 0x16003805f00b6 0x1c00282c3056d)) (q (w 0x86003810a8017 0x1c0028365002d 0x15240348014802f 0x5600581df000a) (w 0xa2022c59b0009 0xd0c02280170096 0x2a002c015000a 0x53a002c00503be))))) (q (q (q (q (w 0x1c002800b11fe 0x1c12d86bc800b 0x5600381468017 0x72a00bc007040d) (w 0x1c0394045800e 0x17600380748097 0x6ca02fc007023d 0x1c03d4065800e)) (q (w 0x15e003805680d3 0xc42036c00705fd 0x1c18c4073800e 0x1de00381c280eb) (w 0x6203cc00702cd 0x1c01a4019800e 0x60038000806b 0x712037c00700dd))) (q (q (w 0x1c0b4407b800e 0x20e003815080ff 0x492042c007038d 0x1c0904089800e) (w 0x24600381e8811b 0x52003c0070479 0x1fcc3e3401580fe 0x6340c485ce812b)) (q (w 0x2862ce87ac8137 0x922051c1750f0d 0x29603f80f90462 0x112053c08900cd) (w 0x1a4022c05d0112 0x14a044c07700d3 0x112029c05900c6 0xa1c2fd80a983ea)))) (q (q (q (w 0x2241cd805300c6 0x1402c80a70d5e 0x16840d380a480a7 0x78c0294089811a) (w 0x226044806680a7 0x3ea00ac04b0029 0x14e0f0805900a6 0x14c005c1e30015)) (q (w 0x1b2c031898e80a7 0x14c3c3879700b2 0x24d41c780728157 0x1b2c07483c3045e) (w 0x1bfa039c53500b2 0x1e5c2ba80730112 0x12400140738f8e 0xbc418186ab0202))) (q (q (w 0x7d402b801702b2 0x154c0318775008a 0x1b2c14087a30a42 0x1e5c03986e900b2) (w 0xe3e080050f8e 0x15d400184d90b41 0x1b2c3c380ab03be 0x77c034805900a6)) (q (w 0xe02c80530d96 0x5e463892f0449 0x231c1c1805d12d5 0xc1b180170662) (w 0x5e0018593014e 0x5c001859b0f09 0x142400086da80a7 0x6c1b7838f0736)))))) (q (q (q (w 0x28c3aa83570ece 0x143c0877d0a92 0x18cc46480668003 0x13741cd86550db6) (w 0x128400083010212 0x1484029843f0976 0xd5c051877d0ef6 0x140018549002e)) (q (w 0x5e04080028003 0xa24495859b027d 0x40018013002e 0x25d404d4017800a) (w 0x164c03b82630bd2 0x194c3478805059a 0x12ec09988450c86 0xd0c01c84450906))) (w 0x140ef805b000e 0x6e00b80010006 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123153825841192),(1,136354475270230),(2,229),(3,15301640216),(4,17114521721),(5,14362288214),(6,1044931881714384936),(7,12483698728),(8,117658012811350),(9,2040039),(10,1458333),(11,1008924522554720342),(12,936852637013385352),(13,1008924522554597462),(14,8376949640861219667228851228565574),(15,812122821762932705540461174791),(16,15101214877),(17,9150485859658302169097),(18,124826276843652826478075926),(19,16979533911),(20,136905304703000),(21,9731907624),(22,140204376522848),(23,123151275712537),(24,13490004008),(25,139654687866904),(26,2576175541247500710423878053675037),(27,110510650499112),(29,123705259687960),(30,136904633712742),(31,136905304801392),(32,1008874494372872279),(33,1026889992394014806),(34,1540136),(35,702630819223224348),(37,1286293),(39,21104030033901641440003763912651235388),(40,20771540433842114880613154476613959702),(42,282118777725982329858071358520209339473189296644046872),(43,1548462),(44,153),(45,67),(46,149),(47,160531650773029),(48,2150158270771006118225883240243206),(49,1761481),(50,1532083),(51,1343645),(52,2072616),(53,347113937288510819931398957234653015375896),(54,990907379360202909),(55,1253525),(56,46528010385273302637171533040167600148),(58,16577429652),(59,16912449560),(60,138552827412601),(61,220),(63,1548445),(64,16711024712),(65,567611759503734256304188192345529577177117),(66,16577233044),(67,287236245327364463160044789837),(69,38388006967745193089622047),(70,11611185192),(72,140198404137000),(73,21103888037224655129748079772831506502),(74,138546787582048),(75,4686022491058282995759),(76,38388006967746293205229647),(78,15101255881),(79,17047003262),(80,126458937671782),(82,96768567271581),(83,1286184),(84,499752),(86,1117024657507065953),(89,107598678099293235598630948),(94,314474553079768619037713752093),(100,68623849741191848776764721270425722943),(112,106390158035979637335777305),(114,871547570758171720647228760089),(121,15033171992),(123,314473646385435442613838282814),(129,88517128732700),(132,2576175539736601690325922993635401),(135,16107044936),(141,123708817088660),(149,292183169080179185646930468886),(156,127005338427432),(157,38388006967746293205024828),(166,1044931881714614312),(181,1022576860013924956295171596310),(185,111225344855152482161401903),(188,13872496543862459400265),(191,7727890247903576009709022910128169),(201,15089657353967874932752),(202,11879702568),(204,1085494515534463016),(205,131951596871792),(210,11879456808),(218,20771337599837721755952508793843449885),(224,1040455223410835663),(232,13872496543863264813144),(243,15033172057),(260,240188780772721991279255486486),(263,108202919607636519708975187),(265,13134644792563942072388),(268,38388007003775639510253630),(270,3481969),(287,139648178307113),(289,38388006967746293205286972),(294,484618917385840316845448570179879554326550),(303,1761373),(304,20771337592410081520240228793716146205),(305,38388006967746293205286953),(315,7646782895130054720405976321114141),(319,8276163990502839726534314276036674),(323,8412616101108034379800),(333,1117016417478754424),(336,136904230961248),(337,106389641527147773028442129),(339,71939277558301698171461791),(366,136904835670056),(371,7464808182514804135206361469042733),(372,314468205850267250514920595478),(374,255046176938117856474140295190),(375,140204376522864),(378,9150490359409638965264),(397,14020097521898996146268),(403,128108608430120),(412,123709420404822),(414,123709152673940),(415,106390084249003342497554457),(417,16710942744),(422,684615321202122776),(429,871547570758171728896317431833),(430,1013431426018902040),(439,136905708085288),(445,87971199090728),(486,9150598493085333971064),(503,314473646385435442613838397520),(532,12618144956902162350105),(540,13208440776058035019846),(544,8486529178192438960152),(602,37783433336941040001228877),(627,287236245327382478658266857508),(628,1711436585126035516),(693,126035128849273411609174061),(721,2454463750953809599533818548191264),(722,104464342556721),(723,1751958533056086060),(731,1022575349041176426090307510311),(735,3547417),(756,38388006967746293204910118),(769,126035018231867610875183154),(771,127243944051482240049889330),(772,38388006967746293205008422),(793,3416421),(794,3449189),(799,106390084249006641569308697),(800,3449191),(815,32039744327098153717743622),(821,138553766912117),(845,12986944727638752878617),(848,14093884489945752133694),(873,3969998171224864727779392751712516402667880470),(899,16644751479),(941,2251609936497299083896645445173292),(942,88517128732696),(1003,3383639),(1004,1720444885033295903),(1005,3416445),(1009,309521885785522518650746675232),(1011,14093884498193834369086),(1012,3383679),(1017,138555176222816),(1018,16711123040),(1023,1116981226327769118),(1024,16711139452),(1029,3137889),(1034,8456732792),(1041,2535603293493525574025291447631910),(1055,8855464059666629992472),(1058,3383655),(1060,4685981958111478079561),(1070,124523639573898044044517412),(1074,3449161),(1086,13208377720715449483311),(1090,9150666049822886010953),(1093,314474553079800153585719427120),(1094,2292179711696774792755625400336416),(1135,1720444885033213983),(1143,1802405),(1149,136349642727448),(1150,16644243497),(1151,1843241),(1152,14093884498194169970750),(1154,8855401035659521876039),(1155,1117002664724062233),(1159,812122821762932697843544236040),(1165,14020088508101261893661),(1166,108203214782563847118823462),(1167,7379382221162167181336),(1170,139648178307193),(1178,2576175540340474259280834415018016),(1180,86871619854359),(1187,900803496478711895),(1188,14020097521898996146236),(1195,2576175539736011340464121482543136),(1206,5756068777312087449624),(1219,2576168112700718175857000131002400),(1222,107599010100150317097787465),(1228,2535603292888878138225495933952025),(1252,14093884498192559169598),(1261,106389641527148872540037137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x12840bf825f0635 0x12ec2c987f30a42 0x6c3c6878f0a62 0x40018013002e) (w 0x77c35e4017800a 0x152400080170022 0xd3436540018006 0x4603c87c68007)) (q (w 0x4401385970f81 0x25b200bc001068a 0x15c4ab8199006e 0xd4220804503ea) (w 0x1b1405386af0736 0x1428d836b00b2 0x86406486668037 0x1aec143817900aa))) (q (q (w 0x1b241b5851b0036 0xef429986cb000e 0x6e002805b00b2 0x8240f682030eb5) (w 0x1443f18935130e 0x14cc077839b0256 0xd62908553077a 0x1e8c01a80a70dd1)) (q (w 0xbc03e81e30f6e 0x5c000805b0036 0x16447d4017800a 0x5c0ef80170037) (w 0xa62cd8028802f 0xe600b859b007d 0x18cc301898d0cbd 0x4dc00a86110356)))) (q (q (q (w 0xbb4373842905d2 0x148448284030886 0x1ecc3d087ab006a 0xa241de8533068a) (w 0x154c02d807d06d2 0x204009859b000a 0x400b80390052 0x10fc2998092802f)) (q (w 0xd1403480108053 0x164c03b40358002 0x1bac07783f88073 0x142c152801505e2) (w 0xdbc16e803704d2 0x1e943bb86ad0052 0xef401c89db1092 0x5ac3118593000a))) (q (q (w 0x4c01e803900fa 0x401a8039005e 0xc014c1df002e 0xe2001c00100b2) (w 0x2b2001c0030052 0xa600b800309b2 0xd0c13180a90485 0xd600283bd000e)) (q (w 0x18fc28580150dbd 0x5ac3b5862306de 0x4c1de879d1092 0x64a01bc005006a) (w 0x19e4183827f02c2 0x25c0b583ef1116 0x1b8c3708243087e 0x128402d8553077a))))) (q (q (q (q (w 0xf60b5885c8073 0xc043ec880b01c1 0x29401e876d0df6 0x1d4032836f001e) (w 0x12c00a8119011a 0x266401c807f00ce 0xef401b85210942 0xd403e80130aa6)) (q (w 0xd4017803503be 0x5c00080030052 0x1043fa87968007 0x3ca007c0030002) (w 0xc3cb801783c6 0xa400182a08053 0xbe00180168053 0x24743f3834b0b6d))) (q (q (w 0x21143f4801d004a 0x14842a981e70a66 0x10fc25d8403001e 0xbc3cb80130f1e) (w 0x3cc03e80290f1a 0x7600280010006 0x19c36e839504c1 0x2cc17380870232)) (q (w 0x18c4329831b1292 0x1d5c04b801d0cf2 0x128429085530f22 0x100c00780010132) (w 0x4c3c7843f0976 0xc3c6802f0f2e 0x274000c0050052 0x78c00280068007)))) (q (q (q (w 0x70402e833c801f 0x167c000401d8662 0xa602c86ca804b 0xbe01280590335) (w 0x94017859d0f81 0x1bc1bd40258002 0x145c036402f81fe 0xde02c86b0806b)) (q (w 0x25201cc0590d89 0xd400a403d8b32 0x201ac07f0756 0x171402f403f8b3a) (w 0x16743d140418b4e 0xe3c03d404b800a 0x148404e87750212 0x94000804b087e))) (q (q (w 0x2025c0010b3a 0x7602580a1003a 0x402c81e30075 0x41f3803d0077) (w 0x17a43ae85a4807b 0x88c0e6822f1046 0x12ec2a9800107ce 0xc48f404b804a)) (q (w 0x18cc32082130872 0x3dc3f3868b0d1a 0x14a42a981e30096 0x111c01e84a100b2) (w 0x1ea001c00f004a 0x419881c106ba 0xc02c81e30d86 0xe000803d003a)))))) (q (q (q (q (q (w 0x400183390016 0x9426086a08007 0x40c01a400b8006 0x16413b88df0d5e) (w 0xc00083e70072 0x1fa4012805b0076 0x145c010401d8cce 0x3040454015802a)) (q (w 0x860018025017a 0xd600088ff0151 0xe600088ff0089 0x91409c80310019) (w 0x1b0c193803900ae 0x237c01b802f128e 0x252402786790fd2 0x78c00e80350a96))) (q (q (w 0xec28d80030a66 0x3c229800111fe 0x104273400d804a 0x20a007c0250976) (w 0x3dc34584b5036a 0x61c12482230fce 0x7ec10187ff001e 0x41f381f50042)) (q (w 0x128429087b700b6 0x25c20180030132 0x154c01287a3087e 0x3e002800d007a) (w 0x74c422820f0c0d 0x90c30486790cfe 0x100c00789490276 0x14cc01284bb087e)))) (q (q (q (w 0x1e8c29085530006 0x3e002803d001a 0x7619388ef0299 0x1c400f825500c1) (w 0x1dd44838023121e 0x134355829b003a 0x12e41e281850092 0x448089c90016)) (q (w 0x1edc01280030a66 0x1409c800d0f46 0x9f426a82a68017 0x741e683fd0536) (w 0x4e400680010236 0x15dc126401d80ba 0x1e8c3db8533004a 0xc483800d0eea))) (q (q (w 0xac00c401f800a 0x137417883050d56 0x2c00e8775003e 0x12840228057046a) (w 0x5437480250f46 0x2e002800d0002 0x2c0ca80570089 0x15c122801c8017)) (q (w 0x2c22a8775008a 0x18d410e88df0dfe 0x16fc3eb87e910ca 0x1a1433c867f0d02) (w 0x3c3d680a91292 0x9400080150dd2 0x1f43d1803d00b6 0x1400680030052))))) (q (q (q (q (w 0x600088ff007e 0x435e80090d9d 0x1f2402c89248007 0x43c2c6800b8002) (w 0x1640f18002801b 0x4641df86d2801f 0x18cc3eb80371272 0x19a4333809100ce)) (q (w 0x20fc0e884a100d6 0xdac02c84d9000e 0x2401380790cd6 0x3c003c1e3000a) (w 0x3400580090e0e 0x560008814801f 0xe6c3ed80a909d1 0x64124401d8942))) (q (q (w 0x1bfc0d281010472 0x1a6c17886ab05ea 0xdb4005833f0546 0x189200cc39b0052) (w 0x29c3748019003a 0x1dd40318787002a 0x14006800f0f46 0x1642c686c8801b)) (q (w 0x2c177800b03c6 0xe6c2c48010801f 0x11c28e80ef0b46 0x16400480430006) (w 0x29c00380050002 0x241ba845f0e0e 0x3400783010016 0x8740b980828007)))) (q (q (q (w 0x223431286290ad6 0x54250835b0736 0xddc05386e901de 0x1edc3d18029110a) (w 0x3c26c83010006 0x20a001c005001a 0x5a003c7db1236 0xb4005858f0006)) (q (w 0x212001c00b0006 0x162c04f836f00ba 0xa004c0010006 0x2004001400b8b36) (w 0x211443e400d8002 0x3943128623000e 0x2c3e2800d0736 0x1e9c22184030f7a))) (q (q (w 0x1bb407780130f62 0xc019809f00ce 0x1e6c3bc80050002 0xc2c580010012) (w 0x6c001c0030b3a 0x402c823e800b 0x23c47e40018006 0x42c58003000a)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h64 h66 h91 h96 h106 h108 h122 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1519,Z2488,Z3661⟩,⟨(R u27 Z529 27),Z1808,Z2689,Z3877⟩,⟨(R u96 Z811 96),Z2028,(R u57 Z2928 57),Z3979⟩,⟨(R u85 Z1169 85),Z2299,(R Z3236 u64 64),Z4127⟩⟩,⟨⟨Z150,Z1545,Z2615,Z3756⟩,⟨(R (R Z616 u92 92) u108 108),(R Z1866 u108 108),Z2764,Z3904⟩,⟨Z920,Z2058,(R u57 Z2951 57),Z4017⟩,⟨(R u96 Z1222 96),(R u106 Z2356 106),(R u128 Z3311 128),Z4144⟩⟩,⟨⟨(R u66 Z291 66),(R u128 (R u96 Z1642 96) 128),Z2649,Z3787⟩,⟨Z687,(R u37 Z1913 37),Z2814,Z3932⟩,⟨Z990,(R (R u106 Z2168 106) u122 122),(R u121 Z3028 121),Z4041⟩,⟨Z1319,Z2390,Z3446,Z4162⟩⟩,⟨⟨Z460,(R u66 Z1754 66),Z2665,Z3837⟩,⟨Z775,(R u101 Z1985 101),(R Z2884 u64 64),Z3954⟩,⟨(R u21 Z1078 21),(R Z2219 u108 108),Z3158,Z4097⟩,⟨(R u28 (R u27 Z1403 27) 28),Z2428,Z3572,(R u28 (R u27 Z1403 27) 28)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R u96 Z1529 96),Z2560,Z3668⟩,⟨(R (R (R Z559 u67 67) u73 73) u91 91),Z1818,Z2693,Z3881⟩,⟨(R u96 Z817 96),Z2042,(R u121 Z2937 121),Z3989⟩,⟨Z1189,(R u101 Z2311 101),(R u128 (R u96 Z3294 96) 128),Z4131⟩⟩,⟨⟨(R u66 Z178 66),Z1569,Z2620,Z3761⟩,⟨Z621,(R u37 (R Z1888 u5 5) 37),Z2768,Z3914⟩,⟨(R u66 Z925 66),Z2063,(R u57 Z3000 57),Z4025⟩,⟨Z1227,(R u106 Z2367 106),Z3321,Z4149⟩⟩,⟨⟨Z334,(R u96 (R Z1653 u92 92) 96),Z2653,Z3820⟩,⟨Z721,(R u101 Z1936 101),Z2826,Z3936⟩,⟨Z1018,Z2175,Z3052,Z4045⟩,⟨(R Z1339 u122 122),Z2401,Z3517,Z4166⟩⟩,⟨⟨(R u106 Z498 106),Z1765,Z2676,Z3859⟩,⟨Z784,(R u101 Z1995 101),(R u57 Z2915 57),Z3958⟩,⟨(R u85 Z1109 85),Z2228,(R Z3182 u64 64),Z4105⟩,⟨(R (R u28 Z1420 28) u32 32),Z2437,Z3613,(R (R u28 Z1420 28) u32 32)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R u96 Z1537 96),Z2567,Z3718⟩,⟨Z570,Z1842,(R u37 (R u21 Z2710 21) 37),Z3885⟩,⟨(R u21 (R u1 Z836 1) 21),Z2046,(R u121 Z2941 121),Z4001⟩,⟨Z1201,Z2332,(R u128 Z3302 128),Z4135⟩⟩,⟨⟨(R u66 Z183 66),(R u96 Z1582 96),Z2641,Z3775⟩,⟨Z648,(R u101 Z1896 101),Z2790,Z3919⟩,⟨Z936,(R u121 (R u106 Z2093 106) 121),(R u57 Z3010 57),Z4029⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u106 Z2374 106),Z3328,Z4153⟩⟩,⟨⟨Z370,(R u37 (R u1 Z1678 1) 37),Z2657,Z3825⟩,⟨Z747,(R u37 Z1960 37),Z2849,Z3940⟩,⟨(R Z1040 u92 92),Z2192,Z3105,Z4049⟩,⟨(R u28 (R u27 Z1349 27) 28),Z2414,Z3525,(R u28 (R u27 Z1349 27) 28)⟩⟩,⟨⟨(R u106 (R u66 Z503 66) 106),Z1774,Z2680,Z3863⟩,⟨Z792,Z2011,(R u57 Z2919 57),Z3963⟩,⟨(R u21 Z1131 21),Z2232,Z3204,Z4109⟩,⟨(R u85 Z1487 85),Z2453,Z3639,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 Z1541 96),(R Z2592 u122 122),Z3724⟩,⟨Z587,Z1850,(R u101 (R u85 Z2742 85) 101),Z3897⟩,⟨Z883,Z2052,(R (R u121 Z2945 121) u122 122),Z4009⟩,⟨Z1215,Z2344,(R u128 (R u96 Z3306 96) 128),Z4139⟩⟩,⟨⟨Z187,(R u96 Z1589 96),Z2645,Z3782⟩,⟨Z674,(R u37 Z1907 37),Z2806,Z3926⟩,⟨Z969,(R u106 Z2161 106),(R u57 (R u27 Z3014 27) 57),Z4033⟩,⟨(R u28 Z1299 28),Z2385,Z3352,Z4157⟩⟩,⟨⟨Z404,(R (R Z1737 u2 2) u42 42),Z2661,Z3829⟩,⟨Z762,(R u37 Z1971 37),Z2859,Z3949⟩,⟨(R u85 Z1060 85),Z2196,(R u57 Z3117 57),Z4087⟩,⟨(R u28 (R u27 Z1396 27) 28),Z2424,Z3563,(R u28 (R u27 Z1396 27) 28)⟩⟩,⟨⟨Z516,Z1788,Z2685,Z3873⟩,⟨(R u96 Z806 96),Z2020,(R u57 Z2924 57),Z3973⟩,⟨(R u21 Z1144 21),Z2242,(R Z3232 u64 64),Z4113⟩,⟨Z1507,(R Z2460 u64 64),Z3653,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z1520,(R u57 Z2490 57),Z3663⟩,⟨(R u27 Z531 27),(R (R Z1813 u67 67) u97 97),Z2690,Z3878⟩,⟨(R u96 Z813 96),Z2029,(R u57 Z2929 57),Z3980⟩,⟨(R u85 Z1171 85),(R u101 Z2304 101),Z3263,Z4128⟩⟩,⟨⟨Z159,Z1553,Z2616,Z3758⟩,⟨(R (R Z617 u92 92) u108 108),(R Z1868 u108 108),Z2765,Z3906⟩,⟨Z922,Z2059,(R u57 Z2953 57),Z4020⟩,⟨Z1224,(R u106 Z2361 106),Z3317,Z4145⟩⟩,⟨⟨Z305,(R u96 Z1646 96),Z2650,Z3789⟩,⟨Z713,(R u101 Z1933 101),Z2815,Z3933⟩,⟨(R u28 Z994 28),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z3036 121),Z4042⟩,⟨(R (R Z1336 u92 92) u122 122),Z2392,Z3467,Z4163⟩⟩,⟨⟨(R (R Z481 u2 2) u42 42),(R u106 Z1755 106),Z2666,Z3839⟩,⟨Z777,(R u101 Z1986 101),(R Z2885 u64 64),Z3955⟩,⟨(R u21 Z1080 21),(R Z2220 u108 108),(R Z3179 u64 64),Z4099⟩,⟨(R u28 (R u27 Z1404 27) 28),Z2429,Z3579,(R u28 (R u27 Z1404 27) 28)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R u96 Z1530 96),Z2562,Z3670⟩,⟨(R (R (R Z562 u67 67) u73 73) u91 91),Z1819,Z2696,Z3882⟩,⟨(R u96 Z819 96),Z2043,(R u121 Z2938 121),Z3993⟩,⟨Z1192,(R u101 Z2317 101),(R u128 (R u96 Z3297 96) 128),Z4132⟩⟩,⟨⟨(R u66 Z179 66),(R u27 Z1570 27),Z2623,Z3762⟩,⟨Z622,(R u101 Z1889 101),Z2770,Z3915⟩,⟨(R u66 Z926 66),Z2064,(R u57 Z3001 57),Z4026⟩,⟨Z1235,(R u106 Z2368 106),Z3322,Z4150⟩⟩,⟨⟨Z335,(R u37 (R u1 Z1666 1) 37),Z2654,Z3821⟩,⟨Z723,(R u101 Z1941 101),Z2829,Z3937⟩,⟨(R Z1036 u92 92),Z2181,(R Z3073 u64 64),Z4046⟩,⟨(R (R Z1340 u92 92) u122 122),Z2406,Z3521,Z4167⟩⟩,⟨⟨(R u66 Z499 66),Z1770,Z2677,Z3860⟩,⟨Z786,(R u101 Z1997 101),(R u57 Z2916 57),Z3959⟩,⟨(R u85 Z1112 85),Z2229,Z3183,Z4106⟩,⟨Z1447,Z2439,Z3620,Z1447⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R u96 Z1538 96),(R Z2588 u122 122),Z3719⟩,⟨(R u28 Z573 28),Z1843,(R u37 (R u21 Z2716 21) 37),Z3886⟩,⟨(R u21 (R u1 Z842 1) 21),Z2047,(R u121 Z2942 121),Z4003⟩,⟨(R Z1203 u32 32),Z2333,(R u128 (R u96 Z3303 96) 128),Z4136⟩⟩,⟨⟨Z184,(R u96 Z1583 96),Z2642,Z3776⟩,⟨(R (R Z669 u69 69) u73 73),(R u101 Z1901 101),Z2797,Z3920⟩,⟨(R u27 Z945 27),(R u121 (R u106 Z2096 106) 121),(R u57 Z3011 57),Z4030⟩,⟨(R u121 Z1268 121),Z2379,Z3331,Z4154⟩⟩,⟨⟨Z400,Z1712,Z2658,Z3826⟩,⟨Z749,(R u37 Z1961 37),Z2850,Z3941⟩,⟨(R Z1041 u92 92),Z2193,(R u57 Z3106 57),Z4079⟩,⟨(R u27 Z1352 27),Z2417,Z3545,(R u27 Z1352 27)⟩⟩,⟨⟨(R u106 Z504 106),Z1782,Z2681,Z3864⟩,⟨Z795,Z2016,(R u57 Z2921 57),Z3964⟩,⟨(R u21 Z1133 21),Z2233,(R Z3209 u122 122),Z4110⟩,⟨Z1496,(R Z2456 u64 64),Z3644,Z1496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u96 Z1542 96),(R Z2593 u122 122),Z3737⟩,⟨(R Z612 u92 92),Z1851,(R u101 (R u85 Z2745 85) 101),Z3898⟩,⟨Z896,Z2053,(R u57 Z2947 57),Z4011⟩,⟨(R u96 Z1216 96),Z2345,(R u128 (R u96 Z3308 96) 128),Z4140⟩⟩,⟨⟨(R u66 Z284 66),Z1595,Z2646,Z3783⟩,⟨Z675,(R u37 Z1908 37),Z2811,Z3928⟩,⟨(R (R (R Z983 u67 67) u81 81) u91 91),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 (R u27 Z3015 27) 57),Z4036⟩,⟨(R u28 Z1302 28),Z2387,Z3403,Z4159⟩⟩,⟨⟨Z405,(R u106 Z1749 106),Z2662,Z3830⟩,⟨Z767,(R u37 Z1972 37),Z2862,Z3951⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2214,(R u57 Z3118 57),Z4089⟩,⟨(R u28 (R u27 Z1397 27) 28),Z2425,Z3564,(R u28 (R u27 Z1397 27) 28)⟩⟩,⟨⟨Z521,Z1796,Z2686,Z3874⟩,⟨Z808,Z2022,(R u57 Z2925 57),Z3974⟩,⟨(R u85 Z1156 85),Z2243,(R Z3233 u64 64),Z4124⟩,⟨Z1510,(R Z2461 u64 64),Z3654,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z1521 u32 32),(R u121 Z2516 121),Z3665⟩,⟨(R u27 Z532 27),(R (R Z1814 u67 67) u97 97),Z2691,Z3879⟩,⟨Z814,Z2030,(R u121 Z2935 121),Z3981⟩,⟨Z1180,(R u101 Z2307 101),(R u128 Z3291 128),Z4129⟩⟩,⟨⟨Z160,(R u27 Z1565 27),Z2618,Z3759⟩,⟨Z618,(R Z1869 u108 108),Z2766,Z3908⟩,⟨(R u66 Z923 66),Z2061,(R u57 Z2955 57),Z4022⟩,⟨(R u96 Z1225 96),(R u106 Z2362 106),Z3318,Z4146⟩⟩,⟨⟨Z308,(R u128 (R u96 Z1647 96) 128),Z2651,Z3791⟩,⟨Z719,(R u101 Z1934 101),Z2823,Z3934⟩,⟨(R u28 Z1000 28),Z2170,(R u121 Z3037 121),Z4043⟩,⟨(R (R Z1337 u92 92) u122 122),Z2394,Z3488,Z4164⟩⟩,⟨⟨(R u66 Z496 66),(R u106 (R u66 Z1756 66) 106),Z2667,Z3854⟩,⟨Z779,(R u101 Z1987 101),Z2901,Z3956⟩,⟨(R u21 Z1083 21),(R Z2221 u108 108),(R Z3180 u64 64),Z4101⟩,⟨(R u28 Z1408 28),Z2432,Z3583,(R u28 Z1408 28)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z1532,Z2563,Z3680⟩,⟨(R (R (R Z564 u67 67) u73 73) u91 91),Z1822,Z2699,Z3883⟩,⟨(R u96 Z820 96),Z2044,(R u121 Z2939 121),Z3997⟩,⟨Z1195,Z2325,(R u128 (R u96 Z3299 96) 128),Z4133⟩⟩,⟨⟨(R u66 Z181 66),(R u27 Z1571 27),Z2626,Z3763⟩,⟨(R Z642 u5 5),(R u101 Z1892 101),Z2771,Z3916⟩,⟨(R u66 Z928 66),(R u57 Z2076 57),(R u57 Z3002 57),Z4027⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u106 Z2372 106),Z3325,Z4151⟩⟩,⟨⟨Z346,(R u37 (R u1 Z1672 1) 37),Z2655,Z3823⟩,⟨Z724,Z1958,Z2830,Z3938⟩,⟨(R Z1037 u92 92),Z2188,(R u128 Z3083 128),Z4047⟩,⟨(R u28 (R u27 Z1346 27) 28),Z2412,Z3522,(R u28 (R u27 Z1346 27) 28)⟩⟩,⟨⟨(R u106 (R u66 Z500 66) 106),Z1771,Z2678,Z3861⟩,⟨Z788,(R u101 Z2000 101),(R u57 Z2917 57),Z3960⟩,⟨Z1129,Z2230,(R Z3184 u64 64),Z4107⟩,⟨(R u21 Z1449 21),Z2446,Z3632,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u96 Z1539 96),(R Z2589 u122 122),Z3721⟩,⟨(R u28 Z577 28),Z1844,(R u37 (R u21 Z2719 21) 37),Z3895⟩,⟨(R u21 (R u1 Z847 1) 21),Z2048,(R u121 Z2943 121),Z4005⟩,⟨(R u96 Z1213 96),Z2339,(R u128 Z3304 128),Z4137⟩⟩,⟨⟨Z185,(R u96 Z1587 96),Z2643,Z3778⟩,⟨(R (R Z670 u69 69) u73 73),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2802,Z3922⟩,⟨(R u27 Z954 27),(R u121 Z2102 121),(R u57 (R u27 Z3012 27) 57),Z4031⟩,⟨(R (R (R Z1282 u73 73) u81 81) u91 91),Z2382,Z3339,Z4155⟩⟩,⟨⟨Z401,Z1724,Z2659,Z3827⟩,⟨Z756,(R u37 Z1969 37),Z2851,Z3943⟩,⟨(R u21 Z1049 21),Z2194,(R u57 Z3111 57),Z4083⟩,⟨(R u27 Z1358 27),Z2420,Z3546,(R u27 Z1358 27)⟩⟩,⟨⟨(R u106 (R u66 Z505 66) 106),Z1785,Z2682,Z3866⟩,⟨Z804,Z2017,(R u57 Z2922 57),Z3971⟩,⟨(R u21 Z1140 21),Z2240,Z3211,Z4111⟩,⟨Z1500,(R Z2458 u64 64),Z3645,Z1500⟩⟩⟩,⟨⟨⟨Z141,Z1543,Z2594,Z3746⟩,⟨(R (R Z614 u92 92) u108 108),Z1854,(R u101 (R u85 Z2746 85) 101),Z3900⟩,⟨Z901,Z2054,(R u57 Z2948 57),Z4013⟩,⟨Z1218,Z2349,(R u128 (R u96 Z3309 96) 128),Z4141⟩⟩,⟨⟨Z287,Z1599,Z2647,Z3784⟩,⟨Z681,(R u37 Z1910 37),Z2812,Z3930⟩,⟨(R (R (R Z988 u67 67) u81 81) u91 91),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z3026 121),Z4038⟩,⟨(R u28 Z1304 28),Z2388,Z3420,Z4160⟩⟩,⟨⟨Z429,(R u106 Z1752 106),Z2663,Z3833⟩,⟨Z771,(R u37 Z1974 37),(R Z2880 u64 64),Z3952⟩,⟨Z1076,(R Z2217 u108 108),(R u121 Z3143 121),Z4092⟩,⟨(R u28 (R u27 Z1398 27) 28),Z2426,Z3568,(R u28 (R u27 Z1398 27) 28)⟩⟩,⟨⟨(R u27 Z522 27),Z1797,Z2687,Z3875⟩,⟨(R u96 Z809 96),Z2025,(R u57 Z2926 57),Z3977⟩,⟨(R u85 Z1166 85),(R u37 Z2281 37),(R Z3234 u64 64),Z4125⟩,⟨Z1517,(R u128 Z2475 128),Z3656,Z1517⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R u96 Z1527 96),Z2541,Z3666⟩,⟨Z545,(R (R Z1817 u67 67) u97 97),Z2692,Z3880⟩,⟨(R u96 Z815 96),Z2031,(R u121 Z2936 121),Z3983⟩,⟨Z1182,(R u101 Z2310 101),(R u128 Z3292 128),Z4130⟩⟩,⟨⟨(R Z162 u2 2),(R u27 Z1566 27),Z2619,Z3760⟩,⟨Z619,(R Z1870 u108 108),Z2767,Z3913⟩,⟨Z924,Z2062,Z2999,Z4024⟩,⟨(R u96 Z1226 96),(R u106 Z2366 106),Z3319,Z4147⟩⟩,⟨⟨Z309,(R u128 (R u96 Z1648 96) 128),Z2652,Z3810⟩,⟨Z720,(R u101 Z1935 101),Z2824,Z3935⟩,⟨(R u28 Z1006 28),Z2172,(R u121 Z3039 121),Z4044⟩,⟨(R (R Z1338 u92 92) u122 122),Z2399,Z3491,Z4165⟩⟩,⟨⟨Z497,(R u106 (R u66 Z1758 66) 106),Z2675,Z3858⟩,⟨Z781,(R u101 Z1988 101),(R u57 Z2914 57),Z3957⟩,⟨(R u21 Z1085 21),Z2222,(R Z3181 u64 64),Z4104⟩,⟨(R u28 Z1410 28),Z2435,Z3598,(R u28 Z1410 28)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z1533,Z2565,Z3716⟩,⟨Z565,Z1839,Z2700,Z3884⟩,⟨(R u96 Z822 96),Z2045,(R u121 Z2940 121),Z3999⟩,⟨Z1198,Z2329,(R u128 (R u96 Z3300 96) 128),Z4134⟩⟩,⟨⟨(R u66 Z182 66),(R u27 Z1572 27),Z2630,Z3764⟩,⟨Z647,(R u101 Z1895 101),Z2777,Z3918⟩,⟨(R u66 Z929 66),(R u57 Z2080 57),(R u57 (R u27 Z3003 27) 57),Z4028⟩,⟨(R u57 Z1245 57),(R u106 Z2373 106),Z3327,Z4152⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u37 (R u1 Z1677 1) 37),Z2656,Z3824⟩,⟨Z746,(R u37 Z1959 37),Z2832,Z3939⟩,⟨(R Z1039 u92 92),Z2191,(R (R (R Z3102 u92 92) u108 108) u122 122),Z4048⟩,⟨(R u28 (R u27 Z1347 27) 28),Z2413,Z3524,(R u28 (R u27 Z1347 27) 28)⟩⟩,⟨⟨(R u106 Z501 106),Z1773,Z2679,Z3862⟩,⟨Z790,Z2009,(R u57 Z2918 57),Z3961⟩,⟨(R u21 Z1130 21),Z2231,(R u128 Z3200 128),Z4108⟩,⟨(R u85 Z1484 85),Z2450,Z3635,(R u85 Z1484 85)⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R u96 Z1540 96),(R Z2591 u122 122),Z3722⟩,⟨(R u28 Z582 28),Z1845,(R u101 (R u85 Z2736 85) 101),Z3896⟩,⟨(R u21 (R u1 Z849 1) 21),Z2051,(R u121 Z2944 121),Z4006⟩,⟨Z1214,Z2343,(R u128 (R u96 Z3305 96) 128),Z4138⟩⟩,⟨⟨Z186,(R u96 Z1588 96),Z2644,Z3780⟩,⟨Z671,(R u37 Z1906 37),Z2803,Z3923⟩,⟨(R u27 Z956 27),(R u106 Z2148 106),(R u57 Z3013 57),Z4032⟩,⟨Z1288,Z2383,Z3341,Z4156⟩⟩,⟨⟨Z403,(R (R Z1734 u2 2) u42 42),Z2660,Z3828⟩,⟨Z761,(R u37 Z1970 37),Z2855,Z3944⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2195,(R u57 Z3112 57),Z4085⟩,⟨(R u27 Z1367 27),Z2421,Z3551,(R u27 Z1367 27)⟩⟩,⟨⟨Z512,Z1787,Z2683,Z3868⟩,⟨Z805,Z2019,(R u57 Z2923 57),Z3972⟩,⟨(R u21 Z1142 21),Z2241,Z3231,Z4112⟩,⟨Z1506,(R Z2459 u64 64),Z3652,Z1506⟩⟩⟩,⟨⟨⟨Z148,Z1544,Z2595,Z3752⟩,⟨(R (R Z615 u92 92) u108 108),(R Z1865 u108 108),Z2753,Z3901⟩,⟨(R Z904 u2 2),Z2056,(R u57 Z2950 57),Z4015⟩,⟨(R u96 Z1219 96),(R Z2354 u42 42),(R u128 (R u96 Z3310 96) 128),Z4143⟩⟩,⟨⟨Z288,(R u128 (R u96 Z1636 96) 128),Z2648,Z3786⟩,⟨Z684,(R u37 Z1911 37),Z2813,Z3931⟩,⟨Z989,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3027 121),Z4040⟩,⟨Z1313,Z2389,Z3439,Z4161⟩⟩,⟨⟨Z459,(R u106 (R u66 Z1753 66) 106),Z2664,Z3835⟩,⟨Z774,Z1983,(R Z2881 u64 64),Z3953⟩,⟨(R u21 Z1077 21),(R Z2218 u108 108),(R u121 Z3144 121),Z4095⟩,⟨(R u28 (R u27 Z1402 27) 28),Z2427,Z3570,(R u28 (R u27 Z1402 27) 28)⟩⟩,⟨⟨(R u27 Z528 27),Z1799,Z2688,Z3876⟩,⟨Z810,Z2026,(R u57 Z2927 57),Z3978⟩,⟨(R u85 Z1168 85),(R u37 Z2285 37),(R Z3235 u64 64),Z4126⟩,⟨Z1518,Z2476,Z3658,Z1518⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
