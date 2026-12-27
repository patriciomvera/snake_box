import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2691951 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3441009) (lf 548869) (lf 548869)) (lf 1044931881915957412) (lf 7449731143) (lf 1076488969238724782)) (node (node (lf 918828892453732493) (lf 123155503644696) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030833297) (lf 794697) (lf 16980549861)) (node (node (lf 118208171532423) (lf 1925155) (lf 118208171532423) (lf 118208171532423)) (lf 68723839311931) (lf 6510338129) (lf 3195139)) (node (node (lf 303139) (lf 14362001475) (lf 303139) (lf 303139)) (lf 1630403) (lf 66528037642313) (lf 3391803))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (lf 3288703013) (lf 62128917192777) (lf 141303419347121)) (node (node (lf 10403111059) (lf 117658213859356) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 16846119067) (lf 140754200477928)) (node (node (lf 10404369013426366930962) (lf 125355600674856) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115557138589) (lf 107598678076773038304280644) (lf 3227927)) (node (node (lf 55528894275589) (lf 16913031292) (lf 55528894275589) (lf 55528894275589)) (lf 56630687899719) (lf 1080992019110461608) (lf 3490121))) (node (node (node (lf 2617319431) (lf 83572547584016) (lf 2617319431) (lf 2617319431)) (lf 1433647) (lf 5839151123) (lf 679987)) (node (node (lf 86321931657363) (lf 13087522846) (lf 86321931657363) (lf 86321931657363)) (lf 11437260579116744491030) (lf 139103322218715) (lf 14020088513050675216444)) (node (node (lf 14832345229) (lf 12080472116) (lf 14832345229) (lf 14832345229)) (lf 4362592287) (lf 61029808136231) (lf 3260709)) (node (node (lf 30239321546759) (lf 136353804124246) (lf 30239321546759) (lf 30239321546759)) (lf 647235) (lf 62129722466349) (lf 3490135))) (node (node (node (lf 22541666164741) (lf 15771762704) (lf 22541666164741) (lf 22541666164741)) (lf 1450033) (lf 12617996332616565440534) (lf 1728691)) (node (node (lf 30238650327047) (lf 12215148598) (lf 30238650327047) (lf 30238650327047)) (lf 4228358203) (lf 6376087583) (lf 210014909087838)) (node (node (lf 15100797081) (lf 136351656640566) (lf 15100797081) (lf 15100797081)) (lf 1441187619047702576) (lf 62129454243941) (lf 3326251)) (node (node (lf 6715398561535624495238) (lf 15772467302) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7315529805) (lf 9298226494919463764140) (lf 3539301)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (lf 385069) (lf 16040730831) (lf 62129856913457)) (node (node (lf 9961593105863934074886) (lf 15771828248) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1466419) (lf 598041) (lf 16712130775)) (node (node (lf 7895918115861830975622) (lf 16643981347) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35738221977629) (lf 141302345490641) (lf 3293443)) (node (node (lf 1351843) (lf 15301640259) (lf 1351843) (lf 1351843)) (lf 5167980613) (lf 108807751488355205487820872) (lf 3440961))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (lf 7315234853) (lf 101553310987325458780586000) (lf 8892402629997261095088)) (node (node (lf 7748434236364146507923) (lf 10469859356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11363716796102272647188) (lf 8389369947) (lf 8389615707)) (node (node (lf 120407060603027) (lf 131952670539816) (lf 120407060603027) (lf 120407060603027)) (lf 139100905971885) (lf 107598678076773038304034852) (lf 3490073)) (node (node (lf 99517145063557) (lf 15435874376) (lf 99517145063557) (lf 99517145063557)) (lf 98530627489893313900199942) (lf 876643) (lf 3244363))) (node (node (node (lf 4764917767) (lf 10939924496) (lf 4764917767) (lf 4764917767)) (lf 4228243495) (lf 981902380672499858) (lf 2007267)) (node (node (lf 99516339658901) (lf 125354929586206) (lf 99516339658901) (lf 99516339658901)) (lf 1396149973036613654) (lf 123709890863261) (lf 139105067180221)) (node (node (lf 10551960982613777399830) (lf 138550545711156) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 4228309023) (lf 13208337187768711561254) (lf 3309863)) (node (node (lf 56628540137479) (lf 15033262176) (lf 56628540137479) (lf 56628540137479)) (lf 1679555) (lf 110016824881924623630434348) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 85772107743256) (lf 40134926082057) (lf 40134926082057)) (lf 35737416605737) (lf 1108003719927611542) (lf 8121131109)) (node (node (lf 100615582834835) (lf 1597475) (lf 100615582834835) (lf 100615582834835)) (lf 94905178124558541550665754) (lf 105784551419033653416149022) (lf 1720442135247568958)) (node (node (lf 10537345169) (lf 12885491776) (lf 10537345169) (lf 10537345169)) (lf 175926223028272) (lf 66528037642343) (lf 3391797)) (node (node (lf 1384489) (lf 16107044971) (lf 1384489) (lf 1384489)) (lf 7315628109) (lf 62129856897071) (lf 3457383)))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 16040714383) (lf 111225344864161882050265136)) (node (node (lf 783713206245908614) (lf 86871887822876) (lf 783713206245908614) (lf 783713206245908614)) (lf 3959873587) (lf 8255168603) (lf 16577650871)) (node (node (lf 1261021641035644936) (lf 98967321215016) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723839311901) (lf 17248821457) (lf 3416479)) (node (node (lf 1351717) (lf 876611) (lf 1351717) (lf 1351717)) (lf 6778626117) (lf 128108608659625) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (lf 11879686309) (lf 132506252353741) (lf 1007733)) (node (node (lf 29139004497941) (lf 138548935098396) (lf 29139004497941) (lf 29139004497941)) (lf 846776247694688404) (lf 8389402717) (lf 8255135803)) (node (node (lf 981871590655615122) (lf 105565196386356) (lf 981871590655615122) (lf 981871590655615122)) (lf 9298010295745849426076) (lf 8707908163813707907236) (lf 3391773)) (node (node (lf 125906229436549) (lf 16643981384) (lf 125906229436549) (lf 125906229436549)) (lf 127008023044231) (lf 1925347) (lf 3375445))) (node (node (node (lf 13355786375) (lf 105562780467216) (lf 13355786375) (lf 13355786375)) (lf 11879702695) (lf 761877) (lf 2023651)) (node (node (lf 810733704834072708) (lf 131951999451166) (lf 810733704834072708) (lf 810733704834072708)) (lf 105015642742935) (lf 1135028616763637916) (lf 139104127525053)) (node (node (lf 10671579279) (lf 12214403126) (lf 10671579279) (lf 10671579279)) (lf 106115691372703) (lf 131407143297191) (lf 3457321)) (node (node (lf 96218610196615) (lf 138553498501216) (lf 96218610196615) (lf 96218610196615)) (lf 1794255) (lf 132507057823917) (lf 3490145))) (node (node (node (lf 84122371432581) (lf 92369177608216) (lf 84122371432581) (lf 84122371432581)) (lf 62126769446953) (lf 712777) (lf 1024117)) (node (node (lf 118208171548823) (lf 14362001443) (lf 118208171548823) (lf 118208171548823)) (lf 12819325083) (lf 123710025162911) (lf 141304224686305)) (node (node (lf 15101075613) (lf 126456722931776) (lf 15101075613) (lf 15101075613)) (lf 17248559281) (lf 66527500754985) (lf 3522869)) (node (node (lf 10920940892388331929636) (lf 16912449643) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 15906480325) (lf 7449927727) (lf 3178861)))) (node (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (lf 1925295) (lf 62128917192783) (lf 141303419363565)) (node (node (lf 10134659219) (lf 100066027552796) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 14967087323) (lf 1153058410315284712)) (node (node (lf 1269787) (lf 13087604776) (lf 1269787) (lf 1269787)) (lf 106115557187765) (lf 15504023779) (lf 3383707)) (node (node (lf 29139809902597) (lf 16107724912) (lf 29139809902597) (lf 29139809902597)) (lf 125358017388738) (lf 136905372803301) (lf 3227975))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 1728595) (lf 1007699)) (node (node (lf 29139004465157) (lf 98966650126366) (lf 29139004465157) (lf 29139004465157)) (lf 9002857884217955877012) (lf 8389369933) (lf 1135045110511911098)) (node (node (lf 1286173) (lf 117659824472116) (lf 1286173) (lf 1286173)) (lf 35738356211759) (lf 1892455) (lf 3359007)) (node (node (lf 8412526040113556504708) (lf 126458199326806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4899528773) (lf 62129722662989) (lf 3490133))) (node (node (node (lf 13356032135) (lf 117657408552976) (lf 13356032135) (lf 13356032135)) (lf 11745419407) (lf 1761367) (lf 2056403)) (node (node (lf 30238247673863) (lf 11275624488) (lf 30238247673863) (lf 30238247673863)) (lf 1107986125593821334) (lf 6510338127) (lf 9445872513899808129212)) (node (node (lf 10671595673) (lf 126456051843126) (lf 10671595673) (lf 10671595673)) (lf 864796144299262110) (lf 9076843046387410583718) (lf 3195179)) (node (node (lf 127004935774343) (lf 131956697071716) (lf 127004935774343) (lf 127004935774343)) (lf 1053962173398220994) (lf 139104127590605) (lf 3391845))) (node (node (node (lf 24740957921293) (lf 10201096216) (lf 24740957921293) (lf 24740957921293)) (lf 97318524493969) (lf 6510272537) (lf 958517)) (node (node (lf 100615985488019) (lf 15301640227) (lf 100615985488019) (lf 100615985488019)) (lf 9224227824150620029082) (lf 1004422578034032798) (lf 1157563658807279808)) (node (node (lf 15101075601) (lf 136352327729216) (lf 15101075601) (lf 15101075601)) (lf 581699) (lf 62129454227497) (lf 3473719)) (node (node (lf 97318121824421) (lf 138555109113976) (lf 97318121824421) (lf 97318121824421)) (lf 5436465223) (lf 132507191861423) (lf 3285391))))) (node (node (node (node (node (lf 548871) (lf 3457393) (lf 548871) (lf 548871)) (lf 1044928033423917192) (lf 7449862223) (lf 1974385)) (node (node (lf 918828892453707908) (lf 125354526933016) (lf 918828892453707908) (lf 918828892453707908)) (lf 7084346957107568115856) (lf 991329) (lf 16980549813)) (node (node (lf 118209782210711) (lf 1335403) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860085) (lf 6510321745) (lf 3227907)) (node (node (lf 319523) (lf 14362894422) (lf 319523) (lf 319523)) (lf 1728707) (lf 66528037642281) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (lf 4094042157) (lf 53331750363153) (lf 132507057660081)) (node (node (lf 14161207443) (lf 123155772080156) (lf 14161207443) (lf 14161207443)) (lf 11363464594523139899412) (lf 9224371956933029675162) (lf 140754200461544)) (node (node (lf 10404369013426501148690) (lf 126455112319016) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139101174472885) (lf 107598678076773038304280612) (lf 3277079)) (node (node (lf 88255274378863047984037892) (lf 14362001480) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 56629748359175) (lf 1925227) (lf 3539273))) (node (node (node (lf 4764803079) (lf 85771570872336) (lf 4764803079) (lf 4764803079)) (lf 3288719399) (lf 14698602707) (lf 13651140117477859147826)) (node (node (lf 99516071190675) (lf 10603790366) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973036711974) (lf 123709890977949) (lf 14020088513050138345532)) (node (node (lf 8117414155484147122316) (lf 15772057652) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4228341815) (lf 13208364209916567371846) (lf 3309861)) (node (node (lf 56628540153895) (lf 138552827412566) (lf 56628540153895) (lf 56628540153895)) (lf 745539) (lf 68726792429645) (lf 3539287))) (node (node (node (lf 40134925950981) (lf 131951059927056) (lf 40134925950981) (lf 40134925950981)) (lf 35737416622121) (lf 1108007568553951430) (lf 9224480056518695862450)) (node (node (lf 47832447049751) (lf 12885426211) (lf 47832447049751) (lf 47832447049751)) (lf 4094124083) (lf 6376054863) (lf 210014909087806)) (node (node (lf 12953313425) (lf 138550679928886) (lf 12953313425) (lf 12953313425)) (lf 1441187619047702576) (lf 66527500755045) (lf 3457325)) (node (node (lf 8486322024707362447522) (lf 131956831289446) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 6241755205) (lf 1957999) (lf 3359079)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (lf 10994736881380318609442) (lf 14966972615) (lf 62129722499121)) (node (node (lf 113809185431687) (lf 131951596797976) (lf 113809185431687) (lf 113809185431687)) (lf 3691421747) (lf 991257) (lf 16712130743)) (node (node (lf 7896026205551422750854) (lf 16644333688) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723839311925) (lf 15101321425) (lf 3326211)) (node (node (lf 1368227) (lf 15302418532) (lf 1368227) (lf 1368227)) (lf 55530505183301) (lf 108807751488355205487591464) (lf 3473729))) (node (node (node (lf 78582687194285503361908741) (lf 3441021) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7315365933) (lf 132506252353743) (lf 9445818464107209818288)) (node (node (lf 1220629) (lf 15771861020) (lf 1220629) (lf 1220629)) (lf 93091568025196665124454420) (lf 6241869853) (lf 8389615675)) (node (node (lf 120409073885339) (lf 136350717116456) (lf 120409073885339) (lf 120409073885339)) (lf 139100905971869) (lf 130307766132901) (lf 3244315)) (node (node (lf 125906229469349) (lf 876616) (lf 125906229469349) (lf 125906229469349)) (lf 98531217821735768159698950) (lf 1007723) (lf 3293515))) (node (node (node (lf 4765048839) (lf 92368640737296) (lf 4765048839) (lf 4765048839)) (lf 7449468967) (lf 761939) (lf 2007251)) (node (node (lf 99516071190661) (lf 126454441230366) (lf 99516071190661) (lf 99516071190661)) (lf 11437260579116744491030) (lf 139103322218653) (lf 141304224719037)) (node (node (lf 10551960982613777399822) (lf 105565330604086) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 4228243487) (lf 13208364209916567142438) (lf 3375401)) (node (node (lf 88858040197222780681601030) (lf 15772418144) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1794253) (lf 110016824868412175078228012) (lf 3375457))) (node (node (node (lf 79791760533807327459983364) (lf 86871619387416) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62125695672361) (lf 1108007568553853078) (lf 991349)) (node (node (lf 118207768879251) (lf 1335363) (lf 118207768879251) (lf 118207768879251)) (lf 12819341499) (lf 123710025195735) (lf 141304224751857)) (node (node (lf 12953297049) (lf 117660629778496) (lf 12953297049) (lf 12953297049)) (lf 175926223011888) (lf 62129454243913) (lf 3424565)) (node (node (lf 26940786663461) (lf 16108052592) (lf 26940786663461) (lf 26940786663461)) (lf 14027432133) (lf 7584211023) (lf 3539303)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (lf 1925293) (lf 8781650092566125265038) (lf 13577312605488242360368)) (node (node (lf 7674638247921714299016) (lf 10469269532) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691405331) (lf 6376087579) (lf 2039929)) (node (node (lf 10268893333) (lf 100066832859176) (lf 10268893333) (lf 10268893333)) (lf 68723570810925) (lf 1153045214564942032) (lf 3449251)) (node (node (lf 29140078370853) (lf 1925187) (lf 29140078370853) (lf 29140078370853)) (lf 6778560517) (lf 136905372803303) (lf 3178821))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (lf 12685025453) (lf 123709085556881) (lf 958563)) (node (node (lf 1946361877) (lf 10603487262) (lf 1946361877) (lf 1946361877)) (lf 1098981675319574692) (lf 6510321693) (lf 16980599003)) (node (node (lf 981886983952629915) (lf 12080144436) (lf 981886983952629915) (lf 981886983952629915)) (lf 1564735) (lf 9003056068993060733092) (lf 3440925)) (node (node (lf 6641602578041397330052) (lf 16912449608) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 963883583311200390) (lf 2056427) (lf 3391829))) (node (node (node (lf 13355835527) (lf 9664225296) (lf 13355835527) (lf 13355835527)) (lf 12819243183) (lf 565269) (lf 2023635)) (node (node (lf 1237015) (lf 136350046027806) (lf 1237015) (lf 1237015)) (lf 855784546461073558) (lf 1826911) (lf 9445872513900345131228)) (node (node (lf 12819095707) (lf 117659958689846) (lf 12819095707) (lf 12819095707)) (lf 105015911309471) (lf 9076870068535266394310) (lf 3506473)) (node (node (lf 127005338443943) (lf 126459138850916) (lf 127005338443943) (lf 127005338443943)) (lf 1925327) (lf 139104396091597) (lf 3514795))) (node (node (node (lf 92919001325701) (lf 98966247473176) (lf 92919001325701) (lf 92919001325701)) (lf 62125695639569) (lf 991319) (lf 8389566517)) (node (node (lf 100615582834823) (lf 14362632278) (lf 100615582834823) (lf 100615582834823)) (lf 16845889723) (lf 122610245099679) (lf 141303956250849)) (node (node (lf 12953264273) (lf 12885778496) (lf 12953264273) (lf 12953264273)) (lf 1153027620231151792) (lf 57731273269289) (lf 3359031)) (node (node (lf 10920940888539839889416) (lf 16913358972) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 15906611405) (lf 110620845065368920025317422) (lf 3309933)))) (node (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532067) (lf 62127843418185) (lf 132507192107217)) (node (node (lf 10403094675) (lf 105563585773596) (lf 10403094675) (lf 10403094675)) (lf 12550856883) (lf 14967070931) (lf 1153058410315284712)) (node (node (lf 17044376608787) (lf 11274879016) (lf 17044376608787) (lf 17044376608787)) (lf 103916399665309) (lf 1876069) (lf 3211529)) (node (node (lf 55528894308389) (lf 16643981379) (lf 55528894308389) (lf 55528894308389)) (lf 112163408068740) (lf 132506789388457) (lf 3293511))) (node (node (node (lf 7231862348606289805445) (lf 3473791) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218149) (lf 712787) (lf 1007667)) (node (node (lf 1946329093) (lf 100066161770526) (lf 1946329093) (lf 1946329093)) (lf 1098981675319459988) (lf 6241755165) (lf 2072701)) (node (node (lf 10478164998020038606868) (lf 123157382692916) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 35738356211743) (lf 61029942616163) (lf 3490079)) (node (node (lf 1368103) (lf 14362173526) (lf 1368103) (lf 1368103)) (lf 5436416071) (lf 62129722662957) (lf 3539285))) (node (node (node (lf 1122313) (lf 123154966773776) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 6376054855) (lf 2056371)) (node (node (lf 47832447000599) (lf 12080021539) (lf 47832447000599) (lf 47832447000599)) (lf 1107989974220062870) (lf 53332689936415) (lf 9335178535360133824700)) (node (node (lf 15100797085) (lf 12214689846) (lf 15100797085) (lf 15100797085)) (lf 864796144030826654) (lf 9076870068535266164902) (lf 3244331)) (node (node (lf 100617059360903) (lf 136354743648356) (lf 100617059360903) (lf 100617059360903)) (lf 1679437) (lf 139104127590573) (lf 3424613))) (node (node (node (lf 42333143965709) (lf 13087473688) (lf 42333143965709) (lf 42333143965709)) (lf 132503030849705) (lf 8120885321) (lf 16980582645)) (node (node (lf 118208171532435) (lf 15302156388) (lf 118208171532435) (lf 118208171532435)) (lf 1548349) (lf 1843297) (lf 1157561459784024256)) (node (node (lf 864778000343957648) (lf 138551351017536) (lf 864778000343957648) (lf 864778000343957648)) (lf 680003) (lf 66527500738633) (lf 3506487)) (node (lf 128104984289447) (lf 6376005711) (lf 131407143362735) (lf 3342703))))) (node (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (lf 1044931881915957384) (lf 14027448519) (lf 62129856946281)) (node (node (lf 17043571204103) (lf 126454038577176) (lf 17043571204103) (lf 17043571204103)) (lf 8855301943827497320616) (lf 794649) (lf 16443547829)) (node (node (lf 118209782145159) (lf 16107044899) (lf 118209782145159) (lf 118209782145159)) (lf 68723570860061) (lf 1585320401457348688) (lf 3252619)) (node (node (lf 417827) (lf 15033172035) (lf 417827) (lf 417827)) (lf 1859779) (lf 62129453998121) (lf 3375425))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (lf 7315267629) (lf 62127843385361) (lf 141303419314353)) (node (node (lf 12013756563) (lf 125354795368476) (lf 12013756563) (lf 12013756563)) (lf 11363716799950764785700) (lf 1810525) (lf 2056315)) (node (node (lf 87421711769747) (lf 11275165736) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472861) (lf 107598382910851810972958756) (lf 3408153)) (node (node (lf 88255274414894044026257412) (lf 15033172040) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 56630687948871) (lf 893035) (lf 3162443))) (node (node (node (lf 1543626759) (lf 86871082516496) (lf 1543626759) (lf 1543626759)) (lf 4228259887) (lf 14430134419) (lf 2023669)) (node (node (lf 99516339626131) (lf 117658348077086) (lf 99516339626131) (lf 99516339626131)) (lf 1396149973036711958) (lf 139103053766813) (lf 114852565098911132447113276)) (node (node (lf 1302559) (lf 131953475846196) (lf 1302559) (lf 1302559)) (lf 4228341791) (lf 13208364209916567371814) (lf 3211559)) (node (node (lf 56627600613383) (lf 125359358771296) (lf 56627600613383) (lf 56627600613383)) (lf 12175328519692063703106) (lf 68726792429613) (lf 3391835))) (node (node (node (lf 22541666230281) (lf 136349106503696) (lf 22541666230281) (lf 22541666230281)) (lf 62125695688745) (lf 999917328870719638) (lf 2007157)) (node (node (lf 84023517438318590189256710) (lf 12886237248) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4228341787) (lf 6376054815) (lf 210014908956734)) (node (node (lf 15100797073) (lf 12885450816) (lf 15100797073) (lf 15100797073)) (lf 175926223028284) (lf 57731273498697) (lf 3178801)) (node (node (lf 8486285992611741450374) (lf 136354877866086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7315497029) (lf 7584211047) (lf 3408231)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (lf 1433773) (lf 16040714439) (lf 13577312605488510992464)) (node (node (lf 113810124972175) (lf 136349643374616) (lf 113810124972175) (lf 113810124972175)) (lf 3959857203) (lf 6510157849) (lf 16577781975)) (node (node (lf 1253401) (lf 16912449571) (lf 1253401) (lf 1253401)) (lf 35738221912093) (lf 17248821471) (lf 3350935)) (node (node (lf 1466531) (lf 15435874371) (lf 1466531) (lf 1466531)) (lf 6778593349) (lf 132506789404901) (lf 3506497))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (lf 7315234829) (lf 123709085573265) (lf 9445818464106941382832)) (node (node (lf 29139004465171) (lf 131951865233436) (lf 29139004465171) (lf 29139004465171)) (lf 11363716799950764670996) (lf 68725718605853) (lf 1007707)) (node (node (lf 120409073901723) (lf 138549740404776) (lf 120409073901723) (lf 120409073901723)) (lf 7084401006900703232156) (lf 9003074085041039229124) (lf 3277083)) (node (node (lf 125905424130181) (lf 1925192) (lf 125905424130181) (lf 125905424130181)) (lf 127008023109831) (lf 1941739) (lf 3342667))) (node (node (node (lf 10134560903) (lf 98965710602256) (lf 10134560903) (lf 10134560903)) (lf 7449600047) (lf 679957) (lf 2007219)) (node (node (lf 99516339626117) (lf 10604077086) (lf 99516339626117) (lf 99516339626117)) (lf 105015642841255) (lf 139103053652125) (lf 141304224653501)) (node (node (lf 10551960982613777367054) (lf 12214362166) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 106115691405495) (lf 128108608643239) (lf 3408169)) (node (node (lf 88859811084653856798556166) (lf 131956428636256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1925325) (lf 139104396091621) (lf 3408225))) (node (node (node (lf 84122371432583) (lf 10200834072) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446957) (lf 9076798001593970114710) (lf 8121131061)) (node (node (lf 87421443301511) (lf 589859) (lf 87421443301511) (lf 87421443301511)) (lf 12685107355) (lf 123710025195679) (lf 141304224751841)) (node (node (lf 15100780697) (lf 123158187999296) (lf 15100780697) (lf 15100780697)) (lf 17248559295) (lf 62129454243881) (lf 3473717)) (node (node (lf 22542605918217) (lf 16643981419) (lf 22542605918217) (lf 22542605918217)) (lf 15906513101) (lf 7584210991) (lf 3260777)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (lf 1433763) (lf 1712209) (lf 13577312604388730732592)) (node (node (lf 1543675923) (lf 92369446043676) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 8255135771) (lf 206716307144808)) (node (node (lf 10268893321) (lf 105564391079976) (lf 10268893321) (lf 10268893321)) (lf 68723570810909) (lf 1859683) (lf 3514795)) (node (node (lf 24741763391493) (lf 1597547) (lf 24741763391493) (lf 24741763391493)) (lf 97926681079912863791333380) (lf 132506789404841) (lf 3162439))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 132506252353681) (lf 958515)) (node (node (lf 29138736029701) (lf 10940039198) (lf 29138736029701) (lf 29138736029701)) (lf 1098981675319574676) (lf 68725987057741) (lf 16980598971)) (node (node (lf 981886983818403986) (lf 13087703092) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738356244535) (lf 9003074083391570215076) (lf 3490077)) (node (node (lf 8412526040113757855906) (lf 123159664394326) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1035941177349128326) (lf 1941613) (lf 3424597))) (node (node (node (lf 11208417415) (lf 13087408144) (lf 11208417415) (lf 11208417415)) (lf 16040468655) (lf 6241689621) (lf 2023603)) (node (node (lf 30238247673875) (lf 138549069316126) (lf 30238247673875) (lf 30238247673875)) (lf 1107989974220161190) (lf 6510338139) (lf 9445872513900345131196)) (node (node (lf 14966579355) (lf 123157516910646) (lf 14966579355) (lf 14966579355)) (lf 105015642808479) (lf 9076870068535266394278) (lf 3522857)) (node (node (lf 100616656707719) (lf 15301697636) (lf 100616656707719) (lf 100616656707719)) (lf 1794243) (lf 139104396091565) (lf 3539297))) (node (node (node (lf 92919001391241) (lf 100065759117336) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446929) (lf 712729) (lf 958565)) (node (node (lf 118207768879239) (lf 15033172003) (lf 118207768879239) (lf 118207768879239)) (lf 12550824091) (lf 122609976598687) (lf 141303956250817)) (node (node (lf 15100747921) (lf 15772155968) (lf 15100747921) (lf 15100747921)) (lf 1597507) (lf 66528037642341) (lf 3408183)) (node (node (lf 10920940892388331929608) (lf 136355548954736) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 15906480269) (lf 132507192058063) (lf 3342701)))) (node (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (lf 1925307) (lf 62128917192781) (lf 141303419363505)) (node (node (lf 12013707411) (lf 10469531676) (lf 12013707411) (lf 12013707411)) (lf 12282388627) (lf 14967070875) (lf 140754200477940)) (node (node (lf 32437673631771) (lf 117659019165736) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021045) (lf 57731139264549) (lf 3293453)) (node (node (lf 55528088969221) (lf 16644595832) (lf 55528088969221) (lf 55528088969221)) (lf 1630279) (lf 136904835899561) (lf 3375433))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 745555) (lf 811091)) (node (node (lf 3557007381) (lf 105563719991326) (lf 3557007381) (lf 3557007381)) (lf 1499191) (lf 8389369885) (lf 14020088513050675347548)) (node (node (lf 10478164998020038557708) (lf 125356405981236) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 4362592311) (lf 61029942616103) (lf 3522847)) (node (node (lf 30239724216359) (lf 15772336214) (lf 30239724216359) (lf 30239724216359)) (lf 5436416009) (lf 68727060930637) (lf 3424599))) (node (node (node (lf 22541666164743) (lf 125353990062096) (lf 22541666164743) (lf 22541666164743)) (lf 16040583343) (lf 6376054807) (lf 1859795)) (node (node (lf 30238650327059) (lf 12080930868) (lf 30238650327059) (lf 30238650327059)) (lf 9076653868811560468630) (lf 6510338079) (lf 9445872510601273245884)) (node (node (lf 10671562897) (lf 15772074038) (lf 10671562897) (lf 10671562897)) (lf 1581121) (lf 9076870067985174806694) (lf 3260715)) (node (node (lf 127005875364007) (lf 138553766936676) (lf 127005875364007) (lf 127005875364007)) (lf 5436448837) (lf 8855504637150434525356) (lf 3457381))) (node (node (node (lf 24740957888517) (lf 10201137176) (lf 24740957888517) (lf 24740957888517)) (lf 132503030849681) (lf 5839069209) (lf 16712114405)) (node (node (lf 118209782145171) (lf 15435874339) (lf 118209782145171) (lf 118209782145171)) (lf 35738222026805) (lf 6510338141) (lf 3162371)) (node (node (lf 1008911880251736208) (lf 589891) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 811075) (lf 66527500738601) (lf 3522871)) (node (lf 128104447385737) (lf 7449747535) (lf 1080995317913796814) (lf 3375473))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539313) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915941000) (lf 14966989007) (lf 62129856946225)) (node (node (lf 25840603766799) (lf 10201423896) (lf 25840603766799) (lf 25840603766799)) (lf 8855301943827497320592) (lf 991305) (lf 16712130791)) (node (node (lf 6715326495144419672198) (lf 16107462768) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35738221977645) (lf 15101321437) (lf 3260675)) (node (node (lf 811043) (lf 15033983072) (lf 811043) (lf 811043)) (lf 1613893) (lf 66527500509225) (lf 3408193))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (lf 4094009381) (lf 62128917192721) (lf 9445818464107210014928)) (node (node (lf 14161240211) (lf 126454307012636) (lf 14161240211) (lf 14161240211)) (lf 11363716799950764785684) (lf 6510321755) (lf 1024123)) (node (node (lf 102814874558611) (lf 15771959336) (lf 102814874558611) (lf 102814874558611)) (lf 103915996946589) (lf 107598678058756990325784612) (lf 3424537)) (node (node (lf 99517413531813) (lf 15301640264) (lf 99517413531813) (lf 99517413531813)) (lf 56630687883271) (lf 909419) (lf 3195211))) (node (node (node (lf 2617434119) (lf 9663963152) (lf 2617434119) (lf 2617434119)) (lf 7449485359) (lf 14698569875) (lf 2056437)) (node (node (lf 86321931657349) (lf 123155906297886) (lf 86321931657349) (lf 86321931657349)) (lf 1396146124410372118) (lf 139103322218701) (lf 14020088509751603462204)) (node (node (lf 10551816850382935736334) (lf 136351522422836) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 4228309039) (lf 108202919607636519910162470) (lf 3227943)) (node (node (lf 56628540203047) (lf 126458870415456) (lf 56628540203047) (lf 56628540203047)) (lf 1695949) (lf 110016382146554406048989228) (lf 3211615))) (node (node (node (lf 40134926016521) (lf 138548129792016) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446959) (lf 1108007568553951382) (lf 8389599349)) (node (node (lf 87421443301523) (lf 548899) (lf 87421443301523) (lf 87421443301523)) (lf 8254873627) (lf 6375989279) (lf 210014103650366)) (node (node (lf 15101075615) (lf 13087801408) (lf 15101075615) (lf 15101075615)) (lf 1441187619047702576) (lf 57731273498665) (lf 3375413)) (node (node (lf 8486322024707295297670) (lf 138553901154406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5167947789) (lf 62129856897103) (lf 3424615)))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 1597573) (lf 1597573)) (lf 1417379) (lf 16040845519) (lf 13577312605488510992432)) (node (node (lf 113811198713999) (lf 138548666662936) (lf 113811198713999) (lf 113811198713999)) (lf 3557187603) (lf 6376104027) (lf 16577781943)) (node (node (lf 1677910025) (lf 16912769148) (lf 1677910025) (lf 1677910025)) (lf 68723839311917) (lf 17248821469) (lf 3391749)) (node (node (lf 1859747) (lf 15436636262) (lf 1859747) (lf 1859747)) (lf 4899512325) (lf 136904835916005) (lf 3522881))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (lf 90673421238059478307602444) (lf 132505178595473) (lf 9445818463007429755056)) (node (node (lf 3556941843) (lf 136349911810076) (lf 3556941843) (lf 3556941843)) (lf 103915996881045) (lf 6510321741) (lf 1007675)) (node (node (lf 837756402579759250) (lf 100067638165556) (lf 837756402579759250) (lf 837756402579759250)) (lf 9298023808194401632412) (lf 9003074085041039229092) (lf 3326235)) (node (node (lf 125906229502117) (lf 16107044936) (lf 125906229502117) (lf 125906229502117)) (lf 118211393151111) (lf 1958123) (lf 3178833))) (node (node (node (lf 11208302727) (lf 100065222246416) (lf 11208302727) (lf 11208302727)) (lf 7449468943) (lf 761925) (lf 2056439)) (node (node (lf 702645114753925252) (lf 15771877406) (lf 702645114753925252) (lf 702645114753925252)) (lf 100617327796375) (lf 1008927827197264028) (lf 141304224522429)) (node (node (lf 10671579287) (lf 13087719478) (lf 10671579287) (lf 10671579287)) (lf 106115691372719) (lf 128108608413863) (lf 3424553)) (node (node (lf 100617059377319) (lf 136354475212896) (lf 100617059377319) (lf 100617059377319)) (lf 1695939) (lf 132507057823949) (lf 3473761))) (node (node (node (lf 92919001325703) (lf 10939990040) (lf 92919001325703) (lf 92919001325703)) (lf 35737416572945) (lf 794711) (lf 8389566565)) (node (node (lf 100615985504407) (lf 1335368) (lf 100615985504407) (lf 100615985504407)) (lf 16845873339) (lf 123710025162959) (lf 141304224751809)) (node (node (lf 15100780689) (lf 125357211287616) (lf 15100780689) (lf 15100780689)) (lf 17248559293) (lf 66527500755017) (lf 3506485)) (node (node (lf 10920688686960707141640) (lf 16644923512) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 14832738501) (lf 7449927759) (lf 3309929)))) (node (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (lf 1532079) (lf 62127843434569) (lf 132507192107241)) (node (node (lf 1812111379) (lf 98966515908636) (lf 1812111379) (lf 1812111379)) (lf 12550840499) (lf 104576584825608357357961242) (lf 141303956300009)) (node (node (lf 84122707067016) (lf 11274838056) (lf 84122707067016) (lf 84122707067016)) (lf 68723570745373) (lf 6913040483) (lf 3547567)) (node (node (lf 55528357437477) (lf 16107044931) (lf 55528357437477) (lf 55528357437477)) (lf 125907840311429) (lf 136904835915945) (lf 3211591))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (lf 12684992677) (lf 1080978823360118928) (lf 1007715)) (node (node (lf 3556974613) (lf 92369580261406) (lf 3556974613) (lf 3556974613)) (lf 1098977826827436180) (lf 68725987057693) (lf 16846119099)) (node (node (lf 981886983952621714) (lf 12080185396) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362592315) (lf 9003074085041038983332) (lf 3522845)) (node (node (lf 8412490009117514285188) (lf 125358687682646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 44535120453701) (lf 68727060930661) (lf 3473749))) (node (node (node (lf 13355901063) (lf 9664266256) (lf 13355901063) (lf 13355901063)) (lf 12819226791) (lf 12544308438262308438036) (lf 2056419)) (node (node (lf 30238650343447) (lf 11274616867) (lf 30238650343447) (lf 30238650343447)) (lf 1107989974220161174) (lf 6510338135) (lf 9445872513900345000124)) (node (node (lf 14966841503) (lf 125356540198966) (lf 14966841503) (lf 14966841503)) (lf 864796144299327646) (lf 8781695141208057757862) (lf 3162411)) (node (node (lf 127005875314855) (lf 15772450916) (lf 127005875314855) (lf 127005875314855)) (lf 1925339) (lf 132507057627309) (lf 3375461))) (node (node (node (lf 756683911430455428) (lf 105563317338136) (lf 756683911430455428) (lf 756683911430455428)) (lf 91882494649641645491191824) (lf 6510272585) (lf 7852564533)) (node (node (lf 118209782161559) (lf 15033720928) (lf 118209782161559) (lf 118209782161559)) (lf 16845856923) (lf 1008928926708908190) (lf 141303956119745)) (node (node (lf 15101075609) (lf 131954281152576) (lf 15101075609) (lf 15101075609)) (lf 565315) (lf 62129454227529) (lf 3424567)) (node (node (lf 10920940892388331913224) (lf 138554572243056) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1695823) (lf 132507192058031) (lf 3211631)))) (node (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (lf 1053944579064430754) (lf 53331750395921) (lf 132507057856721)) (node (node (lf 14161191059) (lf 10469572636) (lf 14161191059) (lf 14161191059)) (lf 6863008549520194945170) (lf 14698569883) (lf 136905708437736)) (node (node (lf 50029859676187) (lf 123156577386536) (lf 50029859676187) (lf 50029859676187)) (lf 106115557138605) (lf 55531981545509) (lf 3211535)) (node (node (lf 55528894341157) (lf 16912449603) (lf 55528894341157) (lf 55528894341157)) (lf 56630151028807) (lf 136905372803241) (lf 3424585))) (node (node (node (lf 1543577607) (lf 3539327) (lf 1543577607) (lf 1543577607)) (lf 15906218125) (lf 679955) (lf 811059)) (node (node (lf 3556941829) (lf 10603749406) (lf 3556941829) (lf 3556941829)) (lf 34638307680295) (lf 68725718491165) (lf 14020088513050675347516)) (node (node (lf 12684861595) (lf 126455917625396) (lf 12684861595) (lf 12684861595)) (lf 4362592303) (lf 61029808365639) (lf 3227941)) (node (node (lf 56628003282983) (lf 131955757547606) (lf 56628003282983) (lf 56628003282983)) (lf 99135754491495030974873608) (lf 68727060930605) (lf 3473751))) (node (node (node (lf 40134925950983) (lf 126453501706256) (lf 40134925950983) (lf 40134925950983)) (lf 8781505959783715618958) (lf 52232641372183) (lf 1859763)) (node (node (lf 47832446984211) (lf 12214255651) (lf 47832446984211) (lf 47832446984211)) (lf 1531963) (lf 6376087639) (lf 7449862207)) (node (node (lf 12953313433) (lf 131953610063926) (lf 12953313433) (lf 12953313433)) (lf 35738356260913) (lf 1908841) (lf 3309867)) (node (node (lf 127005875298439) (lf 15435915366) (lf 127005875298439) (lf 127005875298439)) (lf 6241787981) (lf 9298240007368015970476) (lf 3506533))) (node (node (node (lf 9887797121270329483268) (lf 117657945423896) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030833321) (lf 8120885273) (lf 16712114357)) (node (node (lf 100615985488007) (lf 15436374118) (lf 100615985488007) (lf 100615985488007)) (lf 35738222026781) (lf 53332690051153) (lf 3187075)) (node (node (lf 1335331) (lf 1597512) (lf 1335331) (lf 1335331)) (lf 1614019) (lf 57731139051561) (lf 3359035)) (node (lf 792726454291169416) (lf 6375989319) (lf 1080995317913600174) (lf 3408241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb6a4fdc33b06c9 0xaea169c2d30caa 0xb5a158c2b10c9a 0x6a415842bb852a) (w 0x27f635386e485b7 0x20a43ec49ff8692 0x1b62500c7ff0fb3 0xa9a36cc6dd0c8e)) (q (w 0xa2c33c86dd816e 0xc8619082b49407 0x27fa502c8350ee5 0x20a44134a0789ba) (w 0x14da3e6c7cd1413 0x1b8a298c5310c92 0x22c04945378bca 0xb12045c3d90106))) (q (q (w 0x1dec3728a0b8c76 0x1f0438987151072 0xa2c162477b8f7a 0xed2506c0e30f7b) (w 0x283e23284670d1a 0x2094508c8351065 0x285636086e51427 0x6a50bc6a709ca)) (q (w 0x11aa50cc0e701da 0x442232c4650ca6 0x28243ff446b8166 0x287630686bd1437) (w 0x1b9a50fc0b1054d 0x27e2510c7191066 0x25b2511c67f0d06 0x25ea512c6ef0dda)))) (q (q (q (w 0x289651289d10dee 0x150a513c64f0da5 0x20d440a4a298a2e 0x28843c24a2b9066) (w 0x206c3994a2186c2 0x20a43c347338ed6 0x1a82398c731145b 0x1e9a350c6a30c8a)) (q (w 0x57c46346a39046 0x20243214a2f82ee 0x1a1c34f48098e32 0x1c6441986e49463) (w 0x206c3b54a338f0a 0x28de2b48612946b 0x22f251cca2f12d9 0x28e40bb8a3b82c2))) (q (q (w 0x28f650287669473 0x1f423d9c8290f65 0x28b43b447d18fa6 0xa8c520c361147f) (w 0x20f43e885049487 0x12541738122948b 0xb9e34882d68247 0xaa224ac6a70dc1)) (q (w 0x19ec34e4a47803e 0x1ed640d87b49493 0x1b8a525c4f108cd 0x1e1c1b54a4d8d4e) (w 0x6ac4eb821e949f 0x1b92528c189034e 0x29563538a53867a 0x115a52bc8350f09))))) (q (q (q (q (w 0x1e141b44a598cd6 0x2976419871914b7 0x5ac4484a5f8dc6 0x298e41a882494c3) (w 0xab2532ca050f09 0xd8431a8789146a 0x195415a4a439486 0x29a619e836894cf)) (q (w 0xaa2535c7730585 0x18d41514a6d8516 0x20d43fe42a3855a 0x2522537c7e3055b) (w 0x1a7a538c67f0cf6 0x173436c4a738d16 0x1c5638a873494eb 0xf143af87c90f55))) (q (q (w 0x1a2434e47358416 0x26c453cc9a314ef 0x1a0c33d894694f7 0x29fe345869c94fb) (w 0x2a064d8867f126d 0x1d82541c2990569 0x11a23b0c20b0e1a 0x20a440b4a858c96)) (q (w 0x18fc2934a878ed2 0xcac34186d69513 0x1c8640987209517 0xb62546c5e50dcd) (w 0x56445b4a8f8c9a 0x2a4e118821e9523 0x6a54ac8290ed1 0x1b624cec90b133a)))) (q (q (q (w 0x13362668a978ba6 0x2a663dc87d30edd 0x2a6e44585751105 0x20ca54ec32b0569) (w 0x29743734a5794ae 0xdaa550c5e5153f 0x190422b4aa3947e 0x1f4c3dc4aa58556)) (q (w 0x2a9e258888e8f73 0x2aa649d81771261 0x26d4555c17712d5 0x2abe3308468955b) (w 0x2ac60b6816b12d9 0x231a559c50d0dad 0x1b6255ac16d02b2 0x206c40c4ab78b6a))) (q (q (w 0x1a5455dc7891573 0x119255fc369157b 0x20d43f14ac189e2 0x1b92562c7d71587) (w 0x198416c4ac78d5a 0x18ec3724ac98ca6 0x2b1656285489597 0x144a566c6b30945)) (q (w 0x2b462188acf898e 0x20ca3afc75f0415 0x2b4e37182ad855a 0x1b4a56ac4cb1515) (w 0x4a42514ad78c9a 0x178c3734129888e 0x1c643f18542888f 0x14da56cc5170bca)))))) (q (q (q (q (q (w 0x1c443ba4adb94ba 0x29b41458769058a 0x230400d4a6d8cda 0x3d407588b5916a) (w 0x286446248c181e2 0x230646088f31306 0x238450cc69105b1 0x2a7256ec18b031a)) (q (w 0xd9254ec2950d06 0x28d44154adf94ca 0x2b8640d882a946b 0xa8c571ca350d81) (w 0x9c455182a295cb 0xcf41b24aa38336 0x1da4388878715cf 0x1b02574c28b054e))) (q (q (w 0x20ac3604aeb896e 0x2bb63b587130d4e 0xaa2577c6a70d81 0x148c294863f08a6) (w 0x2bce35386be95e3 0x26ca57ac4811345 0x120449b4af78902 0x27ec53282c095f3)) (q (w 0x281441242c18676 0x2bf63c2836495f7 0x2bfe19e8adf0585 0x2bec1614b018616) (w 0x2bee353833d0d82 0x12044a84b038616 0x2c1e240887c960b 0xccc26986a71429)))) (q (q (q (w 0x283e07b82d7141e 0x283c582828b15f5 0x283e18581bb0962 0x1dcc50ac33d0585) (w 0x283c5834b098e32 0x19ec33f8af715f2 0x1a7c325864d0cca 0x2bc2507c0590702)) (q (w 0x20ac389876b0fb6 0x26bc2db85790d7a 0x269c4b4819b0dea 0x19f433284810962) (w 0x19fc57c867b15ee 0x1c4e33d8af70d4e 0x1a7a3b5c48112d1 0xeb450786870e26))) (q (q (w 0x1a1c2a7848515ea 0x283e240891a8e27 0xd94516ca2d104d 0x2c0e1458b0295e3) (w 0x20cc503815f1185 0x16dc35e88250e32 0x25a435386f5135e 0x120425889a71606)) (q (w 0x2be450781d7160a 0x19ec33f867d15ee 0x1c4c583869f0cca 0x1a1c2a784850376) (w 0x1d32389c54f0d42 0x1e22581c7691052 0x177a585c74f1036 0x11bc3894b0d87e2))))) (q (q (q (q (w 0x2c2658487848e27 0x1adc3314b0f94d2 0x12dc57182a48d6f 0x1fda588c673062a) (w 0x17cc589c3c50d46 0x1e7e40d879e962b 0x1dde41c881b0eed 0x210258bc6e50586)) (q (w 0x204c3814b1980ce 0x2c76003875b1637 0x14b4299823b0bbd 0x2c86194821e963f) (w 0x2c823a7c81b0e9d 0x2c6c3d44b21863a 0x1b0258dc3c5000e 0xa92591c711104e))) (q (q (w 0x209c35f4b258516 0x2ca614a82b6964f 0xb0a38cc71914d5 0xa2c1614a6b8c7e) (w 0x2cb60cd85269657 0x2c32385c70d0e15 0x81c29982350c42 0x1482310c1ab0a5e)) (q (w 0x8dc10f470d8c7a 0xaec15b82b506a6 0x31400d4b0d852a 0x21a414a82b5019a) (w 0xbec185831110e6 0x1f063e987c0965f 0x7c2541c0c51505 0x2cce2bc8b318336)))) (q (q (q (w 0x2caa59ac6a70d79 0xcf458b4b37867a 0x2cee35986629673 0x1a9c26e8349162d) (w 0x66c2bf8526967b 0x25bc1c68968967f 0x2d0e33e86989683 0x2d164ab85b712bd)) (q (w 0xd925a3caf10d81 0x2d2e1538b49947e 0x178431682350c4d 0x28b435f45e18c4e) (w 0xc2c339836b0c5b 0x2d3e2df86be969b 0x1e82593c711164d 0x181c35f47a18fa6))) (q (q (w 0x9c42db8b4c96a3 0x2d4e0598896969b 0x20aa5aac67f0d35 0x1c0c0034b578f6a) (w 0x19f429647038e0a 0x269c2db89ae8e0b 0x135c26e88c496b3 0x2d7606982c896b7)) (q (w 0x254235bc4430d6d 0x1af25afc957071a 0xa541594b6187ca 0x1d5638b875496c7) (w 0xb0c5b2c7170ef9 0x2da619986e296cf 0x82a38bc7170ee1 0x6bc5b14b1d963a))))))) (q (q (q (q (q (q (w 0x1d6e3ad820a96d7 0x2db648d81d712a1 0x27625b7c6370a41 0x1ea41e24b718afe) (w 0x2dce18c821e8f53 0x2dd6193831b043d 0x200a5bbca2d0d8d 0x9c45994803900a)) (q (w 0x2ce059889e96f3 0xad25bdc7d90e99 0x8dc15a4b7d806a 0x19e405b82a896ff) (w 0x2d4e05b8b529703 0x215a5c1c63b14a5 0x2bfa5c2c421084e 0x176c2974b8785f6))) (q (q (w 0x2e2e06b82c89713 0x1bf637f86fd000d 0x1d4237fc3491715 0x6145c04751900a) (w 0x209c5774b8d8302 0x2e463c38b8f8e22 0x206c3934ae795ce 0x2e4e19d82c88e4f)) (q (w 0x2d1a5cac4b31131 0x1a9c57f833d0c6a 0x2e5e32682d6968f 0x2e660cd857f03e5) (w 0x2e6e06984d308cd 0x2e76153863b0d81 0x1c463888769104e 0x1b0a3b4c28905ad)))) (q (q (q (w 0x1dbc5ce46c38d4e 0x2ce2413c673105e 0x20d43a5482f8516 0x2caa3b9c7731673) (w 0x2d241524b9f8676 0x2e8e2db86bc9743 0xbd617b82f50cc5 0xbde2df83130d7d)) (q (w 0x1a8e1e286a30f8d 0x1a7a3e3c26f06d5 0xc7c5b94ba58cfe 0x1b84156860e96e7) (w 0x2ea651e82a6974f 0xda45d5ca650591 0x14cc1f8852e975b 0x2ec641a87d6975f))) (q (q (w 0x2ece27283410dc9 0x148a5dac0ef05ad 0x2ee61548bb78c7e 0x1e4440d87710fb6) (w 0x7d23b8c8311056 0x2b4c3074bbb80d2 0x1b5429582b295a7 0x1a8434e864f0caa)) (q (w 0x8c4159452b8cfe 0x8c611a86d50cb6 0x1cd211ac5e50dc1 0x20ca5dec11d023e) (w 0xab430948339762 0x2efe40d88389763 0x164c5e0c6f30d35 0x8441ac4bc38d0e))))) (q (q (q (q (w 0x14642ac4bc5841a 0x29da5e3c6870b1e 0x2f2e33f8bc98dee 0x1afc5e6cae10fb5) (w 0x118a5e8c529179f 0x5c41984bd389de 0xa545be8b628663 0x110c275846296fb)) (q (w 0x3f4222846897ab 0x3f44ce4bd78d22 0x1a4032885697b3 0x1afc53187e297b7) (w 0x19bc28b85b70a8a 0xa5c0db82b294c7 0x16416c4bdd8422 0x6441584bdf80ae))) (q (q (w 0x1346268851297c3 0x1cd25f1c40d0bfd 0x15525f2c5ef0be2 0x206c4004be78a32) (w 0x792400c7e70c1e 0x2b2416b8be984ae 0x137c39a4beb8cc2 0xf842df8343068e)) (q (w 0x183c37186e107f6 0x206c3fe88390c26 0x152c3f187e7106a 0x2fb62f286a70386) (w 0x20062db88010a89 0xb6416b8bdf17d1 0x298a5f4c0f708d2 0x2002531c6a70bca)))) (q (q (q (w 0x27fa400c5170bca 0x19042304bef89ca 0x1efe3bc87bf0596 0x1de4374863b0595) (w 0x1fa440d88051072 0x28043074bf18fce 0x2fd62f2854297e7 0x2f418a84bd1549)) (q (w 0x2fde2f2860e954b 0x1efa5fcc6370a85 0x1efe1a480e309ca 0x1e4431f877d0595) (w 0x2fbc5f8883f0a8a 0x1df61a480e309ca 0x1b125f7cbf10a89 0x1f6a5f8c45716ae))) (q (q (w 0x2f3429147db9036 0x19bc2e281970d8a 0x2efe5df87e697f7 0x2fea3f4c8050fd1) (w 0x3dc56e4bfb862e 0x1f8a5f4cbe917fb 0x21c58e47e39672 0x53408e811b010a)) (q (w 0x16dc35f40858292 0x2ce62388938810f 0x2f461c685b717a1 0x2ffe4e184e511a9) (w 0x1ede3db876d1549 0xb6254cca9908ad 0x3dc600c4690a9e 0x6ec06982d89807)))))) (q (q (q (q (q (w 0x1f7640287dc980b 0x163c603c67d0d3d 0x164c3504c098d0e 0xac2606c6f31817) (w 0x77416a4c0f8192 0x206657088189823 0x2b86016802f0561 0x304e2c385711351)) (q (w 0x151260ac5cd0da9 0x94c5494c178bca 0x1af450d86149527 0x192432f82b29833) (w 0x1c2e38580068cbf 0x4ec09e80791779 0x30663538c189837 0x30762c1857d13b1))) (q (q (w 0x1df260fc1df05b1 0xbac1ac477d8bca 0x285e1a08a169843 0xcba611c4bd0d81) (w 0x6c415b4c25842e 0x96c16a4c278d0a 0xaec12b82d89853 0x17945104c2b852a)) (q (w 0x30b628b85449443 0xaea617c68f1821 0x30ac6104c318d1e 0x2dfc15b4c338576) (w 0x2c004810a96ff 0x20f43e084608217 0x8ec26385dc986b 0x193c36a86d70a56)))) (q (q (q (w 0x19fc34e86550566 0x13941a08a20986f 0x6ec19982d29443 0x2f8617d8be09873) (w 0x30ee138826f10c5 0x285a61ec2ef0cc5 0xc4461fc4bd0ce2 0x19bc2db862c9883)) (q (w 0x12f41888a169887 0x1e3e3c8878e942f 0x311e41f8c4586ce 0x1522624c4250c29) (w 0x30ca625c3a10a2e 0xa5415a8c2b161a 0x19fc37b8a7e989b 0x314623e89b0989f))) (q (q (w 0x314e0088009019d 0x2f4262ac05505a9 0x2efc3734bd18ce2 0xe842f2854b18af) (w 0x1f9e40d87e698b3 0x25da62dc5190aa5 0x2eca428c85104e6 0x31761a086a7188e)) (q (w 0x1cf25e8c6a717a1 0x1a9c5d9473d8f22 0x258c18888989767 0x279c18888a698bf) (w 0x26cc188889e98c3 0x2ecc1a08a5c98c7 0x161c2c189ae98cb 0x26cc1c689dc98cf))))) (q (q (q (q (w 0xcc11c81b698d3 0x62c0f140338312 0xa7e0c6829e83c7 0x180235cc5b30d71) (w 0x16bc2fe46018b5e 0xed61c083b48bfb 0xe621d9c3810765 0xe0c224439986fe)) (q (w 0xe6e1bf839a8893 0x79a0f0c18b03c1 0x62c0f241e78316 0x17fe2d785fe83cb) (w 0x177a2eec5ad0bb9 0x6240db45df8b5a 0x6ce0c481b2836f 0x6d20dcc1890371))) (q (q (w 0x19fc5b141b58312 0x31b634582ba98d7 0x2d52594c67f1651 0x6245494c6f8d16) (w 0x2f8e2d78be29527 0x172a190c0c90641 0x16942e445cb8b4a 0x171e2d285c68b93)) (q (w 0x7320e5c1830395 0xddc1ca41cd8306 0xea61bc83a8872b 0x17ca1d5c3790755) (w 0x6040d145f38b4e 0x6960c081a48347 0x2ed25c4c6811711 0x1a2c5cb4bb58d16)))) (q (q (q (w 0x312e2b28c4a972f 0x1eda59fc677167d 0xca411847b78ce2 0x1dc633b87708463) (w 0x2a925eec21b17b9 0x15844004aa58ce6 0x298e2b08a629003 0x2faa5e8c57717a1)) (q (w 0x1a346014beb8ca6 0x31662b58c589807 0x2c325f2c5a717c9 0x19fc3104b0d9856) (w 0x2cbe43d8b2e8c43 0x22a5f4c2bd17d1 0x15b45f6408b802a 0x1c26384800697db))) (q (q (w 0x1a380c701000d 0x1c3c01540078e0e 0x1c1e3ab820a8057 0x82a387c7590415) (w 0x1d8c117420b8eba 0x1d5e3bf82e8845f 0xf12174c78105d1 0x1e9c1e247598f4a)) (q (w 0x1d8e3d583c48ebb 0x125a1e2c7ad0789 0x202c32144978f8a 0x1e0640686428eff) (w 0x190a3d2c8110c85 0x20d439c4643901e 0x1d5e41a87568e73 0xba2015c8290055)))))))) (q (q (q (q (q (q (q (w 0x20a424b42e99052 0x1dfe414877e892f 0x1e02117c805045d 0x1f4c39447819036) (w 0x1cee3e9873a8e53 0x1e5239bc7910e6d 0x208438347919042 0x1d6641087588e0f)) (q (w 0x1c3a380c8230e01 0x208c3ae470f9046 0x1cfe409873e8ebb 0x1e623a3c8130e8d) (w 0x1fe43a047959026 0x1e663fc87ec8e83 0x82a003c7f9000d 0x1f2438e420b8ff2))) (q (q (w 0x1e6e3e4879a8e3b 0x1d8a384c7c90e11 0x1e0c39747638f92 0xf3e1e7801a8e5f) (w 0x6a1c1c3830035 0x23a400d437f86fe 0x1e9e4ca801a8f07 0x6a1bac3750035)) (q (w 0xe1400d43818702 0xf261e4801a870b 0x6a1eac3d50035 0x262c00d47ab9232) (w 0x1f164bf801a8f5b 0x6a3e4c9670035 0x266400d47d39342 0x1fe64c1801a8fdb)))) (q (q (q (w 0x6a402c94f0035 0x21ec00d480b931e 0x203e4c3801a901b 0x6a408c9350035) (w 0x641ec401b90aa 0x3e00783d88033 0x1e0a00ac01507b1 0x240c3d343d982fe)) (q (w 0xdd647583748f07 0x2df21c2c18f0709 0x23643d547a78cfe 0x1eb647d87ac8f57) (w 0x1f22409c8ef0f89 0x243c3e947c991ca 0x1fb648387ec8fa7 0x20123fcc8f30ff1))) (q (q (w 0x23fc405480591c2 0x2036437880c9017 0x2042407c8f7101d 0x212400d481191ba) (w 0x8c634182308037 0x2cba310c59d0c41 0x1a445f4481b90de 0x22e004808a9043)) (q (w 0x14a2411c19b1771 0x2a2415248298336 0xd0455f48358336 0xc2418588b09093) (w 0x161c2be89a690ab 0xa3c1468b1c90f7 0x2dfc01781b691c3 0x1f6441a48e5856e))))) (q (q (q (q (w 0x267241ac677152a 0x27bc00780150032 0x1e1c3ec852291d3 0x16dc5a6836b0c6e) (w 0x240e2bc86770336 0x12f41b587110f0d 0x246605e86790612 0x24d607980e91339)) (q (w 0x1c5c3ed8bb70549 0x16dc35f88311056 0x253e339819b0af2 0x1562043c66f010d) (w 0x25fe0eb89678d1e 0x20fc4c1cb650589 0x177411e86d6930f 0x263e12982869317))) (q (q (w 0x265634a8abb06c9 0x16dc62449998682 0xf9439a49a184ea 0x148c29385a5044a) (w 0x24dc1d0893e9513 0x25142f2893e9577 0x2d3613a8abe965f 0x230a55ecabd13f5)) (q (w 0x269a5bec8c90af6 0x25425dcc5750b02 0x225a5f4c9570af6 0x1b4a624c30b0622) (w 0x19a44ee498b9316 0x10ac2894c718cce 0x230c19d895098e7 0x27742bd89b298eb)))) (q (q (q (w 0x3cc074881098ef 0x31ee0eb855498f3 0x18dc3b687dd0a45 0x19dc2bc894f054a) (w 0x240a63ec5b70336 0x31f2481c2710616 0x7c24a7c94f0c76 0x178c3714c7d9616)) (q (w 0x320601a82b298ff 0x2c6e21f843d1635 0xacc1f9823b0bb9 0x193c32a86d50dae) (w 0x6fc0e28b1c9907 0x321606a8702838b 0x145c2f281c30a89 0x2b1e26a8ac6990f))) (q (q (w 0x30b2644c65908d1 0x9c41b54c8b8386 0x60c0c081f0991b 0x1d8c3f985ca991f) (w 0x324e14982c49923 0x40c64ac35105ad 0x276a64bc691052a 0x1b5a64cc5830af2)) (q (w 0x17946164c9b8d6a 0x327e26986e4993b 0x1522650c4670d4a 0x145c5fa4ca38386) (w 0x5400c87c8994b 0x18ec1614ca7801e 0x61c29188f89953 0x3646424cab8302)))))) (q (q (q (q (q (w 0x32b606b82c4990b 0x267c657c5b70a41 0x32c61bb837d1312 0x16942d586bf13e1) (w 0x32d635380869967 0x1b0265bc4f508c9 0x16dc59a4cb98d56 0x4145ec4cbb8cde)) (q (w 0x91412386e297b3 0x32fe0818468997b 0x16943ac87f10b91 0x9dc38387648eb3) (w 0x172611285c884ef 0x148a3b2c2950569 0x96c5904cc18b52 0x1522661c18b0b5e))) (q (q (w 0x6040f94cc58c7e 0xc0465c4cc78306 0x332602485489973 0x332e12382431859) (w 0x3322666c7dd1039 0x145c2904cc9808e 0xae432d86d6999f 0x16ac2d386e099a3)) (q (w 0x335635786e499a7 0x18fc2904cd7866e 0x33463418cd099b3 0x330266dc2fb06c9) (w 0xcdc1b24cc18b4a 0x337e5b786be99bb 0x6da670c03906fd 0x940f94ce38baa)))) (q (q (q (w 0x6400a87ac99cb 0x1840fb4ce7801e 0x6246704ce9833a 0x33ae069846499c3) (w 0x1192676c10305b9 0x25d46534cef89a6 0x33be1ce8cee994f 0x1c0438781bd1299)) (q (w 0x16942d4852099e3 0x33d635786e299e7 0x104a67bc7e91039 0x23421785f5075a) (w 0x1fcc2e3408d89ea 0x1fec2f9442f8ec6 0x33e63ca87a88ff7 0x1d7a66ec30119b9))) (q (q (w 0x155267dc26304d2 0x1fe267ec5f703ba 0x26f400c800f002a 0xda458581f499ff) (w 0x340e3c783649a03 0x234a682ca3306c9 0x2e0c1624d078206 0x1e145c1ca051422)) (q (w 0x1f8c0fa4d0986d2 0x148c31b86c48fc7 0x149c5bd81f29a17 0x1482686c5170386) (w 0xf7435e8d0f979a 0x15221eec66f0b86 0x145c2b38c8b0802 0xe742324d118386))))) (q (q (q (q (w 0x2bba68ac0d31a27 0x1ad436a4af195e2 0x2d8c3d381b69a2f 0x175436a4d198cfe) (w 0x346268dc21f1642 0x31b46198d19978a 0x34765b287ea9867 0x18b41b24d1f8586)) (q (w 0x136426a87a88c5b 0x1496319852489ab 0xd8238cc7190e95 0xcac2664d219616) (w 0x1f8c2a444cd8dd6 0x348e2b385170386 0x2dc2692c7290221 0x6ec6804b718b0a))) (q (q (w 0x11b432e85589a4f 0x34a6258896288db 0x34ae3c28a050589 0xc3c2df8b7706d5) (w 0x34b6516836a96ef 0x7825c1c33d1705 0x34be2ac855304b6 0x2a7a684c33d1a11)) (q (w 0x2eb2698c34109ba 0x70c6804d338386 0x320664082b49a6b 0x2b6a69bcb5d08c9) (w 0x11141c14adb8d4e 0x30461aa8c109a73 0x1e2269dc48d1345 0x338c1594d3d8fce)))) (q (q (q (w 0x193c32a86d51902 0x34fe3458ba499c7 0x14826a0c6ef0d39 0x350e337838b0b86) (w 0x35163ad87470399 0x351e06b833b0589 0xb0a6a4c04b0751 0x150a6a5c339038e)) (q (w 0x2e4a6a6c3fd07f2 0xc2c35f4b9381ae 0x354637a86a09a9f 0x354e2f286a71439) (w 0x2e9a6aac77f106d 0x29225d3c5e50d4e 0x28240434a498dda 0xd5c10b835a9aaf))) (q (q (w 0x16dc3538ad286af 0x141e2838ab286b7 0x2922559c6f10da5 0x17343694ad38d16) (w 0x356e60088209ab3 0x184a60fc68f183d 0x1c3422b4d5d9006 0x1c3641587b50fb6)) (q (w 0x2fc25abcb5708ad 0x1b125f8c6370c7a 0x1ee441684570c72 0x357e29087df0fba) (w 0x1f7c6b0c7b908ad 0x2fc436285210c72 0x1441da4d638cde 0x119c23484ef1acb))))))) (q (q (q (q (q (q (w 0x35a60788a4a9acf 0x1412298c5cf0a61 0x13c08b47cd8f9a 0x343c3634d6b85b2) (w 0x1b1e33b830b0b6e 0x1482687c7e91949 0x3dc2334d6d8b6a 0x24842ba89289adf)) (q (w 0x1a9c59188369ae3 0x350633d8d409647 0x35ce33d86eb0d39 0x35d607b8ac908d1) (w 0x119c6bbc40b0769 0x1a242228d7988d2 0x179c1cf85429af7 0xd0426e8a8c873f))) (q (q (w 0x16c06981169afb 0x246c2b789229aff 0x32c57081169b03 0x338e6718c8295c3) (w 0x6da6c1c36f0561 0x14ba6c2c2b716fe 0x1a6a6c3c5d1035e 0x164c34d4d898d0e)) (q (w 0x1c4c2aa4d8b8d0e 0x14642974d8d8aa6 0x163c28c87049b1f 0x30a612e8c288e0b) (w 0xa543458c5518d9 0x163c28c8d8c98ab 0x163c34d4d918d0e 0x19bc6574d938d0e)))) (q (q (q (w 0xab43064caf8a2e 0x36562f28235055b 0x13426cbcbbf0dc5 0xc9c5b544d182e2) (w 0x36660668c26864f 0x41423284f11865 0x366e345829517be 0x367628b85610a45)) (q (w 0x367e0c181850585 0x25f26d0c6a7133d 0xcf41624da38902 0x369e244897c9b4b) (w 0x41a6d4c4851309 0x119c050810d029e 0x36ae24f8689093a 0x12f419d831115e1))) (q (q (w 0x36be33888bf1b5b 0x36bc6d8c16d1139 0x29244cf817712ca 0x36ce6d189849b5f) (w 0x36ac43c80f11b5e 0x127424f894d08ce 0x165c1da4dab8d12 0x36d619d83689b5f)) (q (w 0x1dee272877b08c1 0x1b8a6dbc4751301 0x20941b18b5196a2 0x1dfc4048787106e) (w 0xdf41bd828b0616 0x26126dcc33d0d4e 0x139461a4dbb88de 0xdec1bc80e31766))))) (q (q (q (q (w 0x11d40b08878986b 0x5226dec46f130a 0x139423087c30e7a 0xde46de88bf01c6) (w 0x36f619e811906f6 0x36ea6dfc47d10f1 0x259423a887902ee 0x25346d589811b7a)) (q (w 0x36f606583749b57 0x266c6e0c48712f9 0x14826d5cdab1b87 0x19a42ba8695199a) (w 0x2bf2666c37d06ee 0xdec353833d1012 0x2bf6185828b06fa 0x371618884bd15e1))) (q (q (w 0x4c26e3c16d113a 0x1dea6e4c16d02c2 0x1dee071837b06f2 0xdd26e5c4731301) (w 0x10ac1bac019001e 0x1a545c788169b9b 0x373e05e82a6971f 0x4c26e8c15f0265)) (q (w 0x11a26e9c16b02be 0xd2445f4dd58d1a 0xdf41bc8ca29baf 0x37362188dcc9bb3) (w 0x1f0a6dec09b1b79 0x176436d47c39306 0xdf41bb8b2c9307 0x376e53b8980965b)))) (q (q (q (w 0xbb409b815b0269 0x37760ad8136826b 0x19ec26586d70d6a 0x21e209ac1350dda) (w 0x369c43c4ddf8912 0x4d409881611bc3 0x266c6d58da3130a 0x1bb456a41359b82)) (q (w 0x378e3278d4095ab 0xaa46f2c7170fc1 0x119c20584689bcf 0x369c0bb88789bd3) (w 0x49e1f98127099e 0x37a26e8c16b1ba1 0x21e423a89810d12 0xfcc00c81271ba2))) (q (q (w 0x264c37786d70daa 0x49e05080a70cf6 0x29c4c98de90031 0x36ca1f9c6890142) (w 0x374633d86d70dda 0x3744263815509ed 0x1a2405080a708ce 0x36ea1f9c3f3078e)) (q (w 0x4ea6e8c6d70dda 0x19e405e82a70e66 0xad4499828b0612 0x11bc4c284cb113a) (w 0x26c0528119094a 0x260433d8dd10cf6 0x49e093896507e6 0x2f44048767054d)))))) (q (q (q (q (q (w 0xdec14583090cf2 0xad449943f386fa 0x1cce33d83f387e6 0x2274092877b117d) (w 0xcf404d80a50e66 0x374641985208e67 0x17644c486e50cea 0x6426386d90b6a)) (q (w 0x1a6426984ef0abe 0x1bb4399898108ce 0x19ec1be83771326 0x1cce19e80a1014e) (w 0x119c234840b09ed 0x37ae45f877b1302 0x37ac09283f31139 0x26c33d833d0e66))) (q (q (w 0x26e05280a1014e 0x1a9404d8de312c9 0xa2c656409b8c9e 0xfce33d8a76814b) (w 0x26c09347338dde 0x49e0b08dba8137 0x19e405e8a99054d 0x4ca54cc37706f6)) (q (w 0x49e1768127027e 0x1a2423381550265 0x260409f80a1014e 0x49e04d82ed024e) (w 0x1a240998a4b1b51 0x52439d876e82ab 0x24cc19d80d71406 0x554092832b117e)))) (q (q (q (w 0x29c08c846709a6 0x1a2417682fb0142 0x12cc54c41259b6e 0x26043448a4b130a) (w 0x4cc499828b08ea 0x25941928323113a 0xbb40938879024a 0x29c050809b05f6)) (q (w 0x266c6d5894d026a 0x20c4577409b9b82 0x4962b98dd8814f 0xd92093c28b1011) (w 0x9bc1b441339a56 0x55633f82b4826b 0x2bf2192c9931b99 0x15ac4be473b8ce6))) (q (q (w 0x2e944cb8687131a 0x1cec35089330de6 0x1a82501c55f133e 0x280c4b24afd8dee) (w 0x2952501c55f15fa 0xdec26986a71aaa 0x32b6339828b06fa 0x2dfc176816d065d)) (q (w 0x19fc34e8655056a 0x14dc5df85429aab 0x36ae1be83790bca 0xd8c14482fb0569) (w 0x1f843eb878f1012 0x19bc48b8cb104e2 0x302434f89890b2e 0x265c6d5898d0d0e))))) (q (q (q (q (w 0x19fc6de8d550de6 0x1a9c19e873b1266 0xd741be837b1406 0x266c04d899f1b66) (w 0x32c239dc94d1b82 0x3024501c9890cde 0x267c3538dab131a 0x36de18580869aab)) (q (w 0x30245d289891266 0x49c3eb4dbb8d0e 0x19fc33e8cb11266 0x49e1be837b0cca) (w 0x26046dec47112f9 0x378e37b8a771b9b 0x263448b87e51bb1 0xa2c606859f0efe))) (q (q (w 0x19fc0938933132e 0x157c3538de30cca 0xdec39d896515fa 0x37044cd894d06fa) (w 0x26e6d9809b133e 0x22fc23e84f11301 0x70c3f58b650dfe 0x167c4be89171bb2)) (q (w 0x263237fc6f30d42 0x260237fc6ff181a 0xda239dca7708fa 0x32c43f08de38f1e) (w 0x37ae4cf89890cde 0x118204dc09b1bc1 0x11861bd837901b6 0x22fc052c3490149)))) (q (q (q (w 0x2d94230898109e2 0x19cc32187a50f82 0x1a9c1be837b0516 0x1bcc350464389a6) (w 0x2cb40cd8de68f83 0x118c02b8466965b 0x37843258a769bc3 0x49c53b4de78d12)) (q (w 0x157c6f386ff132e 0x263237fc99f0d4e 0x9c46d58deb0b1e 0x1bcc4b28997067a) (w 0x26c35386ff0dee 0x36a44a6899f0abe 0x32c456c87d68dff 0x26244c689970cde))) (q (q (w 0x245c2ce85970b3e 0x267c2af83790dfe 0x12046e489848dff 0x446f0844312fa) (w 0x446e44ad98d12 0x2b6656c8db3093a 0x21e26d4c4811309 0x1bfe04d86ff15b2)) (q (w 0x52a56cc0f51bbd 0x6f438f80670112 0x2e7c19d8cf103ee 0x5ac4b2830704e2) (w 0x44c888e70782 0xa944a680050006 0x2d943aa873d0e2e 0xa2c59f819b0fc2))))))))) (q (q (q (q (q (q (q (q (w 0x122443c8bdd1266 0x4dc09882df05da 0x25341be8377117e 0x26c00480110232) (w 0x265c37f867b0abe 0x25f42cb89170b26 0x4662c789890cea 0x134c08c84f11b51)) (q (w 0x2b64232411992fa 0x25f404d83b10232 0x127c24e8de08233 0x466344809b0232) (w 0x377a09bc3af08c9 0x110c4be80111b92 0xb7e24089851bc2 0x29221d7c68912fa))) (q (q (w 0xcf4546449f8d12 0x35046b98965132e 0xebc26986890e7b 0x245c6ec87e91076) (w 0x20ec39e43af8abe 0xde42698d0f0d12 0x265c2ce89890abe 0xebc4be82df0b3e)) (q (w 0x253437f8119131a 0x1a7a08cc6890136 0x36e44b242df8d12 0x261437986f7132e) (w 0x36aa1d7c671090a 0x192c34f46ff8ada 0x24ca39ec6891bc2 0x1cf43448ba5195a)))) (q (q (q (w 0x2f760088dd295b3 0x1a7c33f83af1265 0x2f7443c86890d42 0x1cf424e8ad912ca) (w 0x127662b8542875f 0x1a7a39ec33d1b55 0x25341d7899f0cf6 0x26e08c86890136)) (q (w 0x1a7a08cc6891781 0x173429743af8c92 0x2f061cd853295b3 0x18325eec05508d1) (w 0x36e2678c5211402 0x36840934d0f8ce6 0x1a8434e855f0cf6 0x26e04d8dcc824f))) (q (q (w 0x2594353856b0e79 0x1bcc37b899f132e 0x11c44c0473d8dda 0x1fac5b28a149b43) (w 0xa2c33982a69b67 0x372618482a69b73 0x37826acc6811ab1 0x1a526ecc64f0cb2)) (q (w 0x377e19e85370c62 0x370a6f3c28b054d 0x54192409b8136 0x37b640a8694864b) (w 0x30c14c84450151 0x541ba4def81d6 0x345e2e68d1686eb 0xc9621589930649))))) (q (q (q (q (w 0x4da1bac99306e9 0x37c6277813781ea 0x3052566c4eb1599 0x13bc1ba4c158d02) (w 0xcf41b14df389d6 0x37de3bf87749beb 0x227454cc3151531 0x131c264899f1bf3)) (q (w 0x157c6aa4dfb894a 0x1a243c38ba50fb2 0xc44499898106ce 0xcf46878c3504ea) (w 0x265c45f8853113a 0x5d40b68965133e 0x5dc37686f302c2 0x1f6c6584c358a26))) (q (q (w 0x2bbc5d2882b0abe 0x263418886871812 0x1bdc39e899712ca 0x22fa6fec99f0de6) (w 0x5844c08965142e 0x19fc6fe8a7702ee 0x267c3388c35094a 0x24cc1458a98942f)) (q (w 0x13244cf889d142e 0x25f461a84a5098e 0x285e0b084f88993 0x19fc1e583c714ee) (w 0x263439e897c9533 0x28246aa855f1b76 0x1a9c52a88370fb2 0x1bcc4cb84d3133e)))) (q (q (q (w 0x2a6437b8965067a 0x132454c86ed0992 0x265c68789648e7b 0x1bb437986f7133e) (w 0x267c1f984f89533 0x5dc0b08965195a 0x132439e89331532 0x1f0a264c3cb078e)) (q (w 0x1186145846101b6 0x2a6443c833d1bb6 0x134c4a68dc11336 0x1cf654c8a7689f3) (w 0x134c39e84611301 0x25940b388bf0692 0x19ec263851309f2 0x266c54c84c910f2))) (q (q (w 0x2532230c94d1b82 0x37ec289899f0c86 0x21e41458a9908c2 0x25346e0899b0992) (w 0x13e623a8dda88c3 0x9d444e816f10a5 0x267c4fd83690622 0xcf437989970dda)) (q (w 0x266c37b8965129a 0x9c46a246439b82 0xc4c888e704da 0x51c6e281208e7b) (w 0x82c38f872d0112 0x264447383c10e1e 0x161e180050006 0x7da044c30f169d)))))) (q (q (q (q (q (w 0x1af42db8605034a 0x734032811108a2 0x1d6c002873f0e8e 0xa44125873d0112) (w 0x2e4c29b86e30c6a 0x28243a787271a8e 0x1e2439c8a051422 0x35c32187850f0e)) (q (w 0xc000899111ce 0x1a9c19e86f3132e 0x1bdc4b286ed133e 0x64a68dc11336) (w 0x15540dd84bd168d 0x262434385190b1e 0x1b8c043898d0bc6 0x1e1c5088a090a6e))) (q (q (w 0x227418883650f0a 0x1a9c00088bf02b6 0x267c4cb8965067a 0x21e437686f30dee) (w 0x37044cd84610992 0x24cc33f84f9129a 0x2534264887908c2 0x266a000cdc11336)) (q (w 0x3292001cdc10d3a 0x164c48ac306f2 0x369c05e8db110f1 0x26342cb8917165a) (w 0x24cc4c4828b000a 0xc332867f0cfa 0x157c6e0899b129a 0x1a1c5fa898c8007)))) (q (q (q (w 0xdf41bc855f0006 0xe5618dc11336 0x3292002c28b1b49 0x130c6fc41478ac2) (w 0xc35041a5894a 0x266a001cdc11336 0x26221e0cdc10d42 0x19ec33e8cb10ac2)) (q (w 0x109430943c38cca 0x214c4b2846184ea 0x1cec43c817502ee 0x266c1e185e512fa) (w 0xc3fe87d71b82 0x1a721e1c3c10abe 0x2cfc49984c38cfe 0x165c4be8989122e))) (q (q (w 0xf0c4c686870b1e 0xddc00187d70782 0xe6e0899b06fa 0x134c2768dd70dd1) (w 0x1e0441c81a50a26 0x178c2fa83750d4e 0x24cc4cf85e10516 0x199433f867b0cfa)) (q (w 0x264c34385930d32 0x36fa1e0c37d06f6 0x26043df88bf02c2 0x2cfc499867f14ee) (w 0x70c3f287e90fb2 0x25f44c48917024a 0x263435085990b3e 0xde400189970782))))) (q (q (q (q (w 0x266c4a6837d06ee 0x177a001c0011b82 0x14bc15983c1847a 0x6ac34f86510caa) (w 0x157c2b089171312 0x1a9c4cb8dab0dfe 0x37aa1e1c67f133e 0x163c2cb891704e2)) (q (w 0x1a1c4cb8ba50abe 0x24cc19e83c3131a 0x1bcc37b89651532 0xc376894d0002) (w 0x3782000cdc11336 0xcf46e340038886 0x5dc4b28671129a 0xf0e4be848910f2))) (q (q (w 0x692264c6891b99 0x118c6d041a58516 0x6ec4c6855d0cba 0x1d5456181f5024a) (w 0x19c1df87a30f3a 0x265c4be885304e6 0xc942168409080a 0xddc1bc84c106ea)) (q (w 0x19ec34c855f082a 0x195c4c544f98dda 0x6ec4c68bc70aba 0x1d5456181f5024a) (w 0x19c1df87a30f3a 0x265c4be885304e6 0xc942168409080a 0x10541bb837906ea)))) (q (q (q (w 0x10da302c6ed0cf6 0x260423a887902ea 0x128c36984430c3e 0x13e430283d10d66) (w 0x26c4a686990abe 0x267c376867b0002 0x13e66e0899b0786 0x17940928a6f0c21)) (q (w 0x25f4429858504e6 0xdd4192842d132e 0x253436984a30b6a 0x1bb433d84150136) (w 0x1f8a302cdc11336 0x1614139812500ce 0x10b44cb897d10a6 0x18142608375064a))) (q (q (w 0x194c343898d0386 0xf0c4cf84f90c9e 0x46e0899b129a 0x22fc1a4877a824b) (w 0x101c4c0837509da 0x44a681251be6 0x49c2cf8996824b 0x267a1bac5090d42)) (q (w 0x19ec49984a3034a 0x1a645aa86470c96 0x26c4a686f30b3e 0x354a0d2cdc11336) (w 0x262425185b7094a 0x192c332899f131a 0x157c2cb859d0c8e 0x26c350869d1492))))))) (q (q (q (q (q (q (w 0xdd40d28997082a 0x25346e0899b0002 0x1a7a04dc125122e 0x144404d41258b2e) (w 0x1444093409b8002 0x253404d8325132e 0x26e0008dc11336 0x26a0d2c6891b41)) (q (w 0x26e6e0899b0992 0x49a192c59f0d41 0x37044cd894d034a 0x26c218899712fa) (w 0x280c4cf409b8002 0x4288809a824f 0x1a1c34e40019b52 0x69613886128137))) (q (q (w 0x25f21bac30b0549 0x6ec10040018002 0x13261da84628787 0x266a276c44308cd) (w 0x1a4460384f9890e 0x14266e5897d0002 0x266c288c68b180d 0x35aa284c0010a12)) (q (w 0x9c4550460581e6 0xb4c199836d12ca 0x134c20583b500b2 0x263448b846908ce) (w 0x1272308c00101ee 0x119419984d30bca 0x2fac3308bdf05ae 0x36f44c080f70c22)))) (q (q (q (w 0x302434e8997131a 0x1a2c33e85990b3a 0x41be88eb06f2 0x25f427c85090abe) (w 0x13e63788a74893b 0x142633d86eb0d35 0x2f7c619815708c9 0x1a442d081e50dea)) (q (w 0x184612b82cd01ee 0x119c321c50d0d41 0x368c4c2864b0c8f 0x1bfe00080f70d16) (w 0x2f7c37f8daf1ab5 0x1934233846909de 0x368c4c2868b0c96 0x313237fc00101ee))) (q (q (w 0xc44499889d0192 0x1f7441680870616 0x265c4b286a7024e 0x1a7c37986f70abe) (w 0x23ac07b86ff0d3a 0x1a2c24e89891326 0x368c4c28ad3133e 0xb5a093cdcd0002)) (q (w 0x49c6e1449d8cc2 0x1bfe1848998824f 0x45a38fc1d705b1 0x35d2018c031006e) (w 0x1cee348804f00a2 0x142239ec3cb09ed 0x1a1415b477b8b26 0x9bc1b0479d852a))))) (q (q (q (q (w 0x6ac06182b68f47 0xde45fa47bf8d0a 0x11c44e1437986fa 0x34e23f1c9b30f87) (w 0x1a3423284670762 0xcd404a8b1c90a7 0x239e1618d4b058e 0x25363488599180d)) (q (w 0xb5212ac2550bfd 0x1a341d949658d1e 0xf124c4c5550aae 0x6ca4c8c3e9091e) (w 0x15ac1cf4a038072 0x2a6631a82c4873f 0x1c2a550c67f14ed 0x2032596c0af017e))) (q (q (w 0x222400780150032 0x13042218acc969f 0x15bc2c089e2959b 0x9438589909727) (w 0xa9436082a70d7e 0x238647082a697d7 0x2bae353831515d5 0xdd25fac0f708c9)) (q (w 0x237a1bac181030a 0x3c407b88b3167a 0x23b261ac1850306 0x1d92652c8f108ee) (w 0x22cc59e88df06de 0x2c4446d818302be 0x614353816b1126 0x2c4446d867f0302)))) (q (q (q (w 0x2434353816b1126 0x61437b86ef11ea 0x19fc6264cad8302 0x5fe345890102fe) (w 0x19cc1858b4906e9 0x2cf446f817f11b6 0x238c0c281830682 0x236c58888929693)) (q (w 0x6040c2817f02b2 0x10e4338877e82ff 0x135c478868908ce 0xcf43ba8b1709a6) (w 0x60c0bf88df142a 0x1a9c4718187030a 0x236a0bfcb491166 0xc2419988df18da))) (q (q (w 0x2d941b58369142a 0x2c460c281830f1e 0x9c4423807511ad 0xd046804b4984ea) (w 0x57403a88b311ae 0x1412658c05b0306 0x201c22886130dbe 0x34043a987550fa2)) (q (w 0x7be0c0818303de 0x1bc0398d7b07b1 0x7bc46b46df8b2e 0x32c442384270dbe) (w 0x19ec344869f0abe 0x2ac08b8b4900b6 0x24343758905194a 0x2ac65688e302fe)))))) (q (q (q (q (q (w 0x23e460488fc82ff 0x20c441f80870a6e 0x22cc1888b110682 0x2d240b681611126) (w 0x241448686a7022e 0x5fc47a86f30dda 0x5fe0558cad11c6 0x237a0f7c78506c5)) (q (w 0xdd236fc8f101ee 0x58447a43758ce6 0x1d4e07888f108de 0x24140b48275108d) (w 0x243418486eb1126 0x1e141ba836906ca 0xb243ba8a05152a 0x23f2588c1830676))) (q (q (w 0x60c2cb88ed18b2 0xda45858c8e9693 0xd045a488d704e2 0x23d4482855f09ba) (w 0x19ec37686eb0d3e 0x1d9c5088bb29617 0x23c4585890d06ea 0x2c4446f868b01ee)) (q (w 0x238c06987531166 0x2e1c46f4b11995a 0x60c32a868b02aa 0xb6c46b4b49830a) (w 0x342457f827105f6 0x3d407588df07b2 0x2d2458588f101ee 0x1bac47a890509ba)))) (q (q (q (w 0x238c0c281830dda 0x1d4c45980d3195a 0x243216dcb1111b6 0x5521ecc2db186a) (w 0x20fc14a878f19b6 0xd0459e8bb311be 0x6140c183d911e2 0x1d4c4598cad11c6)) (q (w 0xb6c4868b1111b6 0xb0463286de87b3 0x224c423831104ea 0x1bcc0b68175120a) (w 0x6140c183d911ea 0x22cc0698cad11c6 0x5fc16d890d0ea6 0x1a2c6a0417f8156))) (q (q (w 0x23c423e88ec8583 0xf6624088ec85b7 0x1a2c52486df91ea 0x2c2e2f288fc8ea7) (w 0x1522588c48911d9 0x2cf60c381830742 0x22cc5a4c3331769 0x20ec5d986e3170f)) (q (w 0x60c2f285450fd2 0x32aa61ac6a7030e 0x19bc2db8c8f16f6 0x163c46b88f904e2) (w 0x31b262cc55f0b2e 0x1fa407b883b16d2 0x179461a854511e2 0x1bcc4828c5911fa))))) (q (q (q (q (w 0x313c34e855f11c6 0xa540c38183174a 0x2c44436868b0cfe 0x2da63a9890d0d4e) (w 0x8d437184dd170d 0x17942a287e91076 0x149a5c3c1870306 0x6043ec8c35871a)) (q (w 0x18446364cad830e 0xe7453b80f71aea 0x1f9459e854911e2 0x23e4476866f195a) (w 0x2e1c482859f0b32 0xa540c381830abe 0x2c44436868b0cfe 0x23d43a9890d0d4e))) (q (q (w 0x19fc34f88fd16d2 0x12dc35e46118d16 0x1f74190882d1126 0x16dc34e8cab0df2) (w 0x163c48288f90cde 0x184469f855f0b26 0x21b43538b6911ea 0x1a2c3a9890d1622)) (q (w 0x1af2308c2950cfe 0x23e42db8cab179a 0x2c4607b84688ea7 0x23f25b4cc031041) (w 0x122c4844b87982e 0x305e18889949807 0x32c60c381811869 0x1a52684c273191d)))) (q (q (q (w 0x122c4364d398cd6 0x1a5467b85449a7f 0x2f9e0ee8be699ef 0x3516484848711d9) (w 0x1bb453b46118c22 0x161c4764d559212 0x17346c74d5b91ae 0x15bc47c88fd0356)) (q (w 0x23b42af86830af6 0x60c50a4d5b9ab6 0x28146f64d6b830a 0x19ac6ad8d6b1b43) (w 0x184446f817711c6 0x1a542c088ec9ab7 0x60c50a8a05102a 0x19ac30888df030a))) (q (q (w 0x5dc4718d5b120a 0x35563418d551ab7 0x368e2af8b3d11d9 0x23e447686751961) (w 0x238a6d3c55f0b32 0x369c61b8323142a 0x1fac3f28b650fb2 0x1a8434388fd1b46)) (q (w 0x6140c186ed1492 0x237c6aa88f11202 0x198415b49018c22 0x24046ad8908986f) (w 0x21b43768c029203 0x240469f4c039202 0x242453b82da9a7f 0x24044368c031a7e)))))))) (q (q (q (q (q (q (q (w 0x368c47e42db8d06 0x242662b85449203 0x241216dc2db0dbd 0x1b8a36fc59318b2) (w 0x2854601c33d0eee 0x237c0c281830d4e 0x315e16d890d0c22 0x32b262cc3f10735)) (q (w 0x166447c88ed0cde 0x1a7434f86f90abe 0xb6c48686890cfe 0x28543ba835d09f6) (w 0x60c0c2861111be 0x1b7c5858904995b 0x23d453b869f0de6 0xb6c4868c57195a))) (q (q (w 0x1d4a585c6890cfe 0x8d23a9c8f90cde 0x2f2447a4c5789a6 0x19fc58588e307b2) (w 0x61421d880887b3 0x362447e4b0b830e 0x1f5c2918d9d0abe 0x60433785b71616)) (q (w 0x58c4594b0b830e 0xb1c68480e3108e 0x2cf43f58b650eaa 0x163c46b88fd11da) (w 0x157c0c281830b3a 0x237c1ec88f115fa 0x1a9c58548478c22 0xb6c486884711f2)))) (q (q (q (w 0x1bdc1ec88f10cfe 0x1a40bb886c908f 0x235c3f58755198e 0x2bf42af859f167a) (w 0x24145e188ed11fa 0xf64478867f108e 0x18446b588de908f 0x2402459c84711c6)) (q (w 0x28c447e46df8dbe 0x1a8437989050bca 0x1b7c353833d0dc6 0x1de45b287e9107e) (w 0x237c42388e31166 0x19fc16d890d0c22 0x1dfa16dc3d911e2 0xf6465246118876))) (q (q (w 0xb6e6a282db11ea 0xf6647c85b71955 0x1b7e2ab84051311 0x211e2aa840d0765) (w 0x22ce16d837511b5 0xb6c46d867307b1 0x23f623888ec87b3 0xdca480c2fb156d)) (q (w 0x32c447c498985f6 0x9844c44ab791da 0x367c64782a50666 0x6145b287550e2e) (w 0x262616d88db0302 0x2e34154817f10d9 0x236c33c8181030a 0xd041b2417f85b6))))) (q (q (q (q (w 0x2c2e3478be6830b 0x23b46588de51165 0x19f447c86650abe 0x32c259ec67b121a) (w 0x2cf43504be78afe 0x20c438b88b2967b 0x1bcc47a84b10d82 0x243418586a7167a)) (q (w 0xb6c46d86650cf6 0x23f453b88f09167 0x29a459c8b3167b 0x23d438b830b0962) (w 0x1bac379817f121a 0xb6c46d86791166 0xc9637a83249167 0x238a652c8b311c6))) (q (q (w 0x236a655c8b31aa2 0x20825c6c2db171a 0x29dc410c64b0c9a 0x262446f8b8d10da) (w 0x23b45f387e10e2e 0x157c2cc859311f2 0xb6c46d86791956 0x238c37a88fd11e2)) (q (w 0x22ce65288d71166 0x1f741ec858f170d 0x60c3b3876d1586 0x157c4598905030e) (w 0x323c2c288ec830f 0x1d44459890504e2 0x2cdc46f49898eda 0xb6c46d818314e6)))) (q (q (q (w 0x16dc1858af28307 0x19f433d88f9121a 0x19e445989050306 0x1d9c50282db11b6) (w 0x2ada0c1c7171062 0x236c33c855f0b3a 0x235c0c188df85b6 0x60e3b687dd1312)) (q (w 0x1af42db8c0711f1 0x243447a86a70962 0x1a844c4c6ef0dee 0x23f4478868911be) (w 0x236c33c88b3120a 0x20c43b687dd05b6 0x237e0c188e30e2e 0x23f447886891311))) (q (q (w 0x236c33c88b3120a 0x238c38b883105b6 0x15e41ec49898306 0x19f433d88f9121a) (w 0x1db43ee88b3120a 0x1a6246bc8df11ae 0x23f447886891312 0x235c59e48df91ae)) (q (w 0x1bbc0c3890c91af 0x60c47188df11ae 0x23c20bfc17f0307 0x61e0bf88fd07e6) (w 0x61c1bac3751219 0x61e0c182db11b6 0xe34552816b1125 0xb6c46d818111da)))))) (q (q (q (q (q (w 0x1f7c3dc88f90306 0x5fc53b867d07b2 0x24342af88b3120a 0x1a240c388e31a82) (w 0x21b20c0c8fd11e2 0x6060c18181171a 0x1a9c3a9857711d9 0x23d433e84b111f2)) (q (w 0x350457e869f121a 0x241447e88f10d12 0xdd20c3c1811166 0x238c0bf86990cf6) (w 0x1a240c18181030e 0x23f447882db11b6 0x1274233417f9a8a 0x60e01c839a8303))) (q (q (w 0x61e2e984310c5d 0x21e216dc5690d29 0x1a1c6c64127824e 0xf663478c1086eb) (w 0x292a193c685064d 0x1a0468b449d8d12 0x21b62d289908ea7 0x20a243cc56d190d)) (q (w 0x15dc4d048298cee 0x22ce3488d749127 0x2baa46bc0111af5 0x191464148db8ce6) (w 0x238e2d28c9091bf 0x338a1eec3df07b9 0x18cc5f848ed8c8a 0x23c62b48dde8c67)))) (q (q (q (w 0x3002411c6771045 0x1a0c68d48f58d1e 0x23f63378cde91f3 0x2dda482c5671a19) (w 0x313c6cd490d84da 0x155c328855a9313 0x156e14c87be8aaf 0x30ca3dfc5671915)) (q (w 0x12bc1e249918d16 0x19dc29349a1894e 0x3602525c5170336 0x2c6443e4aa59826) (w 0x332458e4ab797b6 0xa9412282e1012a 0x2cac16381f10552 0xa2c5b287550e2e))) (q (q (w 0xa92122c17f0386 0x1c5c12281f10446 0x9160e1828b0eaa 0x332c126871903e1) (w 0x9363df81c30ace 0x9c66480950e11 0x28141548527058e 0x1d343a58a950fb2)) (q (w 0xaf4000828b0cee 0x70c2b3819b0a2e 0x291c122471982fe 0xaf4000828b0e2e) (w 0x1aa421f87a4848b 0xf9430385c90e12 0x149c2918a890042 0x7c402182450fc2))))) (q (q (q (q (w 0x1c1c3f8871903e6 0xaf400086770ebe 0x70c2b385491a22 0x66c145824d0a2e) (w 0x9360bf87bf0b4e 0x1d643558b1b0f49 0x1e922e4c17f07ca 0x9342e486b1087a)) (q (w 0x149c2918607044a 0x433b82450fc2 0x1efc2d38d11057a 0x15240f9804303e2) (w 0x91628b81c30ace 0x6dc0a1800b1bb9 0x131454540338066 0x12244b441438d66))) (q (q (w 0x17262428876898b 0x21da358c48910ed 0xfbc0c1471988ea 0x3564296852f07df) (w 0x1bac33d864f0ca2 0x19ec2cc86990b9a 0x379429347598dd6 0xb0a3d2c6770552)) (q (w 0x1512171c2e105c6 0xe842a14a4794d6 0x339a544c51714d7 0xca436c4a8b93ae) (w 0x1040e54aeb8baa 0x4400480d08083 0x2c662dc852081a3 0xb1a58ecc4306d5)))) (q (q (q (w 0x26ba59ec0df0526 0x2dde5dc89d90af6 0x108e2138423135d 0x1c7e32686450e3d) (w 0x184a580c28b1601 0x208a5c3c2430496 0x34ac1b14b8d8fb2 0x3925edc33d0516)) (q (w 0x2f9e16282c3008e 0x2fc602a805908c9 0x3006026805108c9 0x27fc515ca2b0d29) (w 0x2ec65d886e69823 0x148c1f285bb0e69 0xb221f2c17f0a4e 0x1b82619c34901c6))) (q (q (w 0x1cd2621c6ad09be 0x137e0bf84df09c6 0x1b72622cc451061 0x1a2428446dd851a) (w 0x2160bf80849907 0x306a5dec17f1779 0x5fc5f64c1b82fe 0x2f960bf8be497db)) (q (w 0x1bf20e2c17f0389 0x5fc00346fd82fe 0x1c060bf8700800f 0x1c2a58dc17f1635) (w 0x5fc381470b82fe 0x1c260bf87088e07 0x1d823afc17f0ebd 0x5fc3ad476182fe))))))) (q (q (q (q (q (q (w 0x1c1e0bf87068eb7 0x82a387c17f0e1d 0x5fc39a420b82fe 0x321e0bf8cfa8e6b) (w 0x321213bc17f04ed 0x5fc4734c8582fe 0x23860bf88e091cf 0x2cb25f5c17f17d5)) (q (w 0x1a246b9417f82fe 0x322e24089b0965b 0x29cc34f868712b1 0x1cd41c58520991f) (w 0x18c45658b4a8717 0x32461a084dd0dca 0x1d2638487490399 0x52a652c4831915))) (q (q (w 0x484022c149008a 0x120c495414b82fe 0x32b6384875e9957 0x1a7c596859d13b1) (w 0x26fa658c67b0d12 0x283c65889b70eb2 0x25404b81489963 0x68c2c481f4812f)) (q (w 0x66c2c585208293 0x8242f882470292 0x67c0c98cb08293 0x52401f814c8b13) (w 0x1e64105824b049e 0x114090872d0e82 0x1ac0a4403f8b4e 0x1d0c3f7871b0496)))) (q (q (q (w 0x1c0c38487010eb6 0xf8420f8589007e 0x1a4c2d384dd083a 0xf14397814a807f) (w 0x2f428283fd007e 0x1204237845108a6 0x18dc31885a715ee 0x1b9435780b7004a)) (q (w 0x25c37389fd158e 0x49c1a084dd0e72 0x1f643a787d1016e 0x1e143c387890f1a) (w 0x3294648834106ca 0x1b943188acb1742 0x152201fc34109ba 0x165c53940458746))) (q (q (w 0x3dc04bc71f00d7 0x26dc0cd891c8243 0x1d603a81fe8293 0x32720a5c1bb03fd) (w 0x340c41f414d8376 0xfe1a0803f0417 0x93e0d187090e85 0xff63ad87470395)) (q (w 0x184a20fc4211761 0x167428844538842 0x3c00a880e8b13 0xf122c5c9cb0032) (w 0x18fc2a247018e16 0x1c6e56182c70e17 0x111434880fd08cd 0x1cb60cd82a88e3f))))) (q (q (q (q (w 0x1cbe102802f0401 0x246a3a0c65b15ad 0x9412747438912 0x1832127c2a5054e) (w 0x28442f586e107f6 0x1e6640e8803102a 0x1fbe10682170659 0x1a340ec83b10ab1)) (q (w 0x2b5e12385f283b3 0x2a5425e80bd1739 0x32c6134b9d9412 0x20611f80809923) (w 0x8fe33c83091b9d 0x327623984871345 0x1c02658c4871359 0x6ec2ae47018712))) (q (q (w 0x332e241858a998f 0x7da63dc68f18f5 0x1642a94cdf8336 0x3dc16c4ce38aaa) (w 0x33ee65889ee99cf 0x27ba681c4711359 0x340c4de4d0988e6 0x12f42db8d5e9a1b)) (q (w 0x1b52688c679062a 0x70c5954d178cf6 0x2e2e0e18b8a9a37 0x2844695c6a70a6d) (w 0x35162f2835a9a7f 0x345e2d685b31a2d 0x1f646a8c38d1495 0x35560cd81f70e9a)))) (q (q (q (w 0x1b8c4fe84e117c9 0x357e53b8cfe9ab7 0x152a6b5c5990d41 0x16fc39a4d139a26) (w 0xf346818d5e9aeb 0xb526afc3d707a6 0x8ac1264d7b83ca 0xa2c68d82a50686)) (q (w 0x1d2c5618a05152a 0x66c3a687d90a46 0x35ea126c5670a2e 0x35ee3458c55052a) (w 0x357a0f8c24d03e1 0x1cd26afc67b0dde 0x11bc4de4d81891e 0x366e24489ac9b1b))) (q (q (w 0xf5c1e983cd169e 0x14bc501852c879b 0x367e07983b29407 0x26b424081771395) (w 0x11c44de43cd879a 0x120437b89ca9b47 0x36a64d6869d1b4f 0x36ae4fe86671455)) (q (w 0x2cac1858d570ee9 0x19fc4f586a71286 0x303419e89f313ae 0x2924604869f12ba) (w 0xdd40dd81d71396 0x16c42d785970aaa 0x33ec34383cd12ea 0x1bcc21a86269aaf)))))) (q (q (q (q (q (w 0xa142c983751396 0x84c67d8d570506 0x16c42d682190b5e 0x9846fa4d57879a) (w 0x275c528852e9b63 0x16c42d6821d0432 0x16c42d78c7a94a3 0x284456582c298f7)) (q (w 0x36ee40f881516ca 0x119a6dec34106d1 0x1a145284dbf9592 0x117c1644a5193ae) (w 0x89c115852288bf 0x370608182d2844f 0x370e17e83070ec1 0x27cc6a2c5611a89))) (q (q (w 0x371e37986ed13d6 0x7242f7817f10d9 0x294c15386bf15de 0x2a545048b2b0dc6) (w 0x1e143c38a051422 0x19e419e828b06c6 0xd620bfc30b0d4e 0x193416a82d901de)) (q (w 0x87410c868b14e6 0x372e0bf89f290db 0xacc15b80c9065d 0x37363448d0c865f) (w 0x27bc33f8dcf8d3e 0x14046ae4dd79962 0x272c1b48a9f0f16 0x26f434486990dda)))) (q (q (q (w 0x27842f2826108ea 0xf344ba867b1aae 0x272c5ad8a9e8a03 0x1a7c376868902ba) (w 0x19ec28088890d42 0x35142b0828713e6 0x86410986030bca 0x355c4f0897504c2)) (q (w 0xa1e1e68cb113de 0x1a844ae86eb1b95 0x25d4130899310da 0x32c44f78d5713c2) (w 0x14066eb8943079a 0x1bcc436c4851395 0x140444486a116b7 0x32c44f7828713d6))) (q (q (w 0x140632682d4850f 0xcf44ae868b14e6 0x1bb44e54d5d8666 0x26f40bf846f13e6) (w 0x2574350869f0d12 0xa1c4eb867d14e6 0x27bc6eb89431aba 0x25d413089931962)) (q (w 0xa1e6ab89e1079a 0x70c0cd867703e1 0xa3c0e241f18ace 0x10d44364dcb851a) (w 0x3784264486d8c4e 0x70c6628a149baf 0x2054561881f16ca 0x37066e0895c998b))))) (q (q (q (q (w 0x1a526edc0c91155 0x12a435e4ddd8cd2 0x12044d64ddf8d52 0x272c0ba82829bd7) (w 0xf3410c82131bd6 0x27841308d549bdb 0x16644eb855f1aae 0x249c6f6888900d2)) (q (w 0xf341098285135a 0x250a034c2870432 0x26f434480690986 0x84c14286251a06) (w 0x1a614383cd0432 0x35562298de3100d 0x35144f98a491396 0x16744eb855f04c2))) (q (q (w 0x17941e68975135a 0xa1c034859f13d6 0x1a63448d5713c2 0xd0419e8dc1119d) (w 0x25d40348dc18666 0x1a668189bd079a 0x340e32286550565 0x1a5431a8631162d)) (q (w 0x36fa6f6c4d31b76 0x9841b44df38d22 0xf3440f878f12ea 0x1a541e689751b82) (w 0x27bc33582870abe 0x1a4684428780d2 0x272a034c287137a 0x2d9422f428788de)))) (q (q (q (w 0x2f7602c8bdc88bf 0x16b40fd81f90a5d 0xed20fcc0690b62 0x17a439a4d0980b2) (w 0x86453981e69bf3 0x32c44f7867f1aae 0x36326fdc06903f6 0x19fc6c6c69f0d12)) (q (w 0x32c44f7806903f6 0x32c435089ee9bfb 0x371c6ffc06903f6 0xf344ba8261067a) (w 0x7ec5288cb113de 0x1a46fd81d512ba 0x272a6e3cd5713c2 0x29a26e3cdc71bfa))) (q (q (w 0x37ee1e6897504c2 0x25d403481bb1611 0x371c4a1828b079a 0x55c1ac4b099bf6) (w 0x29cc3258b9708ce 0x8641e6821d01ee 0x2574345806903f6 0x37ee65889ef1612)) (q (w 0x26b41b38d3d1895 0x27841308b970666 0x355c6fd89bd0376 0x27cc185858913ae) (w 0x1a40fd8a730cf6 0x32c44f78b0912ba 0xf344ba8dc71286 0x3bc62e88ce9a7b)))))))))) (q (q (w 0x19ec4f9830b1a7a 0xf344ba826114e6 0x371c4a1806903f6 0x32c44f78b0912ba) (w 0x7e2584cdfb137a 0x7e665889ef0cfa 0x1a7c34484751379 0x1a40fd8cb113de)) (w 0xfdcb091112 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,1108007568822427783),(2,1396151622304178198),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(21,126033025614159698469126149),(24,108312164221061),(25,310374907631947240924395466014091417723028),(31,436884902009806879),(32,10846928735012546469897),(34,108202698242201285311119367),(52,15772033190),(53,1121530463137489065),(58,6494015113553259995281),(64,1067465272343003277),(66,389300641935207681905832873525591345864708),(67,14020088513050473963580),(68,114852565098911132782436397),(69,38884340957047103400135936313234882695),(70,8892371093253319286929),(75,1121523313090568342),(77,140754200461543),(82,1396146124611641369),(83,1945623766286172220),(89,85766739009557),(104,98966516703367),(133,963870386419851397),(140,9187577559523157352663),(144,9187518998431061581977),(145,1270082716897075218),(146,1121531563521925289),(147,548888),(148,9224371956933029240979),(153,2398355985748178911254),(154,1441187619047546897),(155,999917328669024391),(161,1153060607526084765),(163,1612350795918647366),(164,8412679160296561352741),(165,792726454156722215),(166,13208620920043196964965),(170,1121499673456427156),(191,37782732189509659102978096),(192,9076798001592627814550),(193,13691822245),(194,175926223011871),(195,77380587593332632860598448),(209,10773348923201055662084),(210,111225344864159681416273961),(217,810742502202318980),(218,1026919682631073957),(219,1026915284316102788),(220,1026919682631049348),(226,2150190453584585897409895756611588),(229,10846928735012546469894),(230,10847144907794660253702),(236,8560329705974398263431),(240,819750800968704134),(241,1035927981531660455),(242,1035923583082487942),(243,1035927981531652230),(247,1855518784765788208),(248,3800484172986658979881),(252,129207985643689),(253,134156190621865),(261,210560839303228),(275,107598678058756990325727277),(279,128452353101016640017170444),(280,1153060604975915181),(282,1720442135448969310),(287,1387144422915194909),(290,59488956659663841706005026728650768388),(294,89767022214937607485693993),(295,419247151880939454853230208444748456411142),(298,131957436039345),(315,277330607695589446404865884176),(323,15772418135),(335,837769598330101906),(337,1387141674136010772),(342,14130714927699797540944),(344,103366241058964),(349,1107989974220185750),(352,139104932602039),(361,104465886920854),(365,1693419988130340967),(367,136905574121687),(369,1396149423549374502),(371,968378385771675798),(372,126035017979635242799349786),(378,9076897086833086128283),(379,114852565098911132782338093),(400,9002880402216092672153),(402,136905372475561),(403,1031424932129906845),(407,5111771392894694557955879068795033),(408,76170628539853451719770284),(427,105565935550622),(429,37783101322570960462135344),(442,9187550532977523703905),(444,1612350795985772611),(447,887298196832829572),(448,896305396087570564),(449,950348591616016516),(450,124804368744580),(453,266401423530833523479219857332663364526229284976967724),(458,11953940561512800755716),(460,15302492357),(461,13691822212),(463,13208377720165357969481),(468,12027664488512367419398),(469,12027736550504854511622),(471,136905708339427),(473,117661570228358),(474,126457663250566),(480,1135039063399170237),(481,1044931881915940903),(482,15053020595190753755202),(484,923326993851793540),(486,1925313),(487,932334193106534532),(490,986377388634980484),(492,1040432131183337631),(494,37783433336941040001228877),(498,32519705027659348935003224510071125509804759826468),(503,14832672933),(505,140754468937943),(510,262460819745340580137078677510),(527,279807698175895012606894129200),(529,131947905556497),(535,2271899778577775274351287710793772),(547,210022760693822),(548,119861130453138),(553,111225344864159682557190192),(559,130869725246509817381969958),(560,111225344864159680946511889),(562,122060220711062),(565,1261023840260243464),(566,609136625549340423124380074134),(586,210015110414430),(587,126035018123768025208995866),(590,9187491976835109216406),(591,139104932864215),(609,140754200477877),(610,12885426201),(612,74357424408490929508958342),(614,9335174030109158318237),(616,633901470742785174533660311745),(618,14610298741271156064322),(623,262472003526792244406432153644),(630,1108007568822427798),(636,9335137994716412084412),(640,1108020211259728038),(643,9335178535359395651772),(644,1139547611433148648),(648,136904768790711),(658,107598714970261185723138084),(661,9445872513349582291125),(664,8892375604549394137252),(667,1720442135448969278),(683,1071984270166769830),(685,1031423831812808851),(708,136904567087273),(709,1008926177124515936),(739,13429734148748914294828),(740,105563317608512),(741,13429788191944442740780),(750,1080994217999302828),(751,1135039063399170220),(752,5192920853161189796119410466488524),(761,13503521126143398363182),(766,131957436235982),(767,131957436039342),(768,131407076245678),(770,9076622340863711936647),(776,15385134060406557040690),(784,5213203265182545509298726564601992),(790,37783433390988081605623868),(793,37782916805584028181168148),(801,136904768757983),(803,75264709114053754263060630),(815,124807187701924),(848,17181909224),(849,12950091770787864870978),(856,105563317411904),(859,74357940935341591244529842),(860,138555311210682),(865,1711436585126035516),(867,2535581006341135292622127065735221),(876,1153060608667254972),(878,11363716799951167463449),(879,71939646596776409890603142),(894,1751936540138848260),(895,36574286156377732082294813),(896,2150158270770895451292580360273924),(897,1787965337157812228),(898,1121526065091354820),(899,1751958533056086060),(900,1823994134176776196),(901,13208364209916566986790),(902,943345372769193743533220593684),(903,1769972931565568044),(904,126035128903311657187844116),(905,1121523314164293729),(906,3514653),(907,3547445),(908,105563317526592),(909,1022632168259496368033604354070),(910,3318029),(911,122060220588179),(912,3252503),(915,3449113),(916,3514649),(918,93091568209844249846685716),(919,1044931881915957381),(920,2629917),(921,139104932782273),(922,262470492037476332793191841836),(923,3547421),(924,3383583),(925,968374535467376775),(926,1008928925903593630),(927,3252517),(928,1153060608667254963),(929,11274616857),(931,3252519),(932,252559716987521837668862312452),(935,3449129),(936,3481897),(937,9445872508951535780027),(938,3547433),(939,124826092160020613624643610),(940,139104932995301),(941,1783483730447679532),(942,14499618272979467206722),(943,1819512527466643500),(944,1842030525603495980),(945,14942340130748496445506),(946,1098981675453816980),(948,1107989974219931699),(949,12885696576),(952,115154169283443240294711316),(953,2548009),(955,3137847),(957,1139547611433148647),(958,309519165813135867924619509791),(959,15385134060406556999730),(960,15532708012996233412658),(961,80273342496875),(967,3547457),(968,3187015),(970,3252551),(972,13909394532861196697679),(973,3318087),(974,1031424932129833108),(975,3449161),(976,3514697),(977,11806208975238779445265),(978,257522057164172478927826354196),(979,1121499673590669445),(980,14610298737421724516418),(981,756685010740740136),(982,1026900988382969956),(985,3416405),(986,3449173),(987,15643401961846073491485),(988,3514709),(990,1396149973036736534),(991,13208364209366676987945),(992,136905372795105),(993,138552827412553),(994,729663412976517192),(995,1441187618913329169),(996,864771401797632064),(998,1715924790651093072),(1000,3514721),(1001,1134987379439861884),(1004,3416421),(1005,3449189),(1006,3481957),(1009,16913186940),(1011,3449191),(1012,3481959),(1014,1080944183911415920),(1015,864795044384989340),(1020,963850593599782998),(1021,15053047628335000698926),(1024,4612194981816907989030),(1025,3481969),(1026,819735405523927094),(1028,15237560107816880586802),(1029,1035908187637710950),(1030,684627416702812184),(1031,1008886589873487968),(1032,810728206269186100),(1033,80273342496840),(1036,3121529),(1037,604170053135926692917126078488),(1040,9039940542241757790361),(1041,881506399244266231986032812052),(1043,15790975927630359339028),(1044,107598382910851808959569961),(1047,4501428928087922745382),(1049,3137893),(1050,126034354072493372836585513),(1059,609136625549358436973200851078),(1060,4464634540573453582367),(1064,8855301925678172479529),(1065,8523395679379461947524),(1066,1134992872366907445),(1078,633898146676459639962120364057),(1084,13208377720165559099433),(1085,125352446599209),(1097,111225787599526599590420497),(1113,968382783818088601),(1114,711649014467035166),(1120,689133764974657566),(1131,1121522765482082451),(1133,1711436584387518493),(1135,77380587620358628872519861),(1136,419247152002633912475140212974032112369668),(1137,307042076661112988414421516332),(1138,73752887527039391577047177),(1139,3456759802610970310560007358970267057571020804),(1140,1117012568181407864),(1142,77380587620352029118341288),(1144,115466288269738199998799927),(1146,70428452356703584127434902),(1148,5192923331761462141452026243301538),(1150,940942028867007175288410374204),(1152,1153060607592603709),(1153,4612194980714980483113),(1154,287233222680611878381157646344),(1156,33249297426094277888819238),(1158,4612208498112744398893),(1164,562985691106377757),(1178,9150409303414520447096),(1190,1121528813736091831),(1191,4612194980714644938793),(1202,1040435979809603750),(1203,8560329705973257527462),(1215,8560329705973257527465),(1217,76473782561666368001384636),(1219,1724912745834758166),(1220,616563056637840618469367021703),(1221,633901773896676373164203933900),(1223,8855301951524280041616),(1224,616563055420211393316076634262),(1226,4464634540573453697084),(1228,4464634540573453680671),(1230,1116972980930379896),(1232,15053020599040051101762),(1277,1441187618913443871),(1278,210015110283326),(1279,1720443783440949279),(1280,3023205),(1281,604186074354943536044875022504),(1282,3383607),(1283,1720443783642275871),(1284,3416445),(1285,1396183508611162134),(1286,11437373172956055117855),(1287,11275083816),(1288,3383679),(1289,3137917),(1290,1396151622304153638),(1291,8302039255747332259993),(1292,968374537145335958),(1293,3121521),(1294,2535603292889062664220725840937040),(1295,93091568025196665124397081),(1296,34155954825241364089143327),(1297,134702322122872),(1298,1157562001754161216),(1299,9445872512251077689564),(1300,13208364209916567396422),(1301,210564597842024),(1302,3121473),(1303,106113140523038),(1304,136905574121703),(1305,176479804309566),(1306,3121461),(1307,111225640025578959729721392),(1308,84119082500126),(1309,1013415479542808606),(1310,2548021),(1311,2629941),(1312,1391648023146627120),(1313,19647332235247981995261972),(1314,1724931989905834064),(1315,886458763938104537795170590758),(1316,139104933036257),(1317,107598235332395619655786537),(1318,210015110414398),(1319,228702781145136),(1320,1058473467928977508),(1321,1720442134173589559),(1322,1720443783441031223),(1323,3137857),(1324,12544330956260445290516),(1325,226503757905968),(1326,210560839303216),(1327,549499632041312304),(1328,869281599769002012),(1329,4612194981816908087334),(1330,2629943),(1331,1112523260997050516),(1332,175926222970928),(1333,108202919607636519910301769),(1334,36572293687334791498874900),(1335,3023207),(1336,136905640345652),(1337,136905574121655),(1338,9445872508951536042172),(1339,140754200461527),(1340,1153058410179772488),(1341,1153055653079203912),(1342,139104663568436),(1343,140754200461495),(1344,134698228056116),(1345,1098981675319402643),(1346,1108020212937572502),(1347,3088693),(1348,108202919607636520111628361),(1349,1026940575633997924),(1350,1720437186975481918),(1351,1108020210789826710),(1352,756691059329007646),(1353,1053947328648847525),(1354,3416373),(1355,9445872508950931939516),(1356,1396180210076278806),(1357,8855464059666629992472),(1358,1139511323186667668),(1359,495447640419844144),(1360,140754200223925),(1361,34155880939183128199897108),(1362,126455112474729),(1363,1134990675491397656),(1364,810732052009189428),(1365,1013427574170894400),(1366,963854439339966528),(1367,1108003719122149526),(1368,86321931223104),(1369,76473782561672966145056988),(1370,86321931223070),(1371,83572547723273),(1372,3449209),(1373,1035926876180766772),(1374,36574286156377732552253471),(1375,4464634540573453697072),(1376,1013428126947205270),(1377,3383655),(1378,13171443699621292458022),(1379,210013231210558),(1380,116010759012502),(1381,210013029646387),(1382,1139534415481462938),(1383,9445872500154973159629),(1384,9445872508951267623117),(1385,139104932864183),(1386,9335178538108174377117),(1387,13503521126143398363185),(1388,76473561187228334476247204),(1389,4612194981814492184624),(1390,118208439959606),(1391,170978420703292),(1392,846776246016852101),(1393,11400650854583918886972),(1394,309521886338902304169849552916),(1395,4612208486566060326967),(1396,4279937392065435312148),(1397,9445872508950931742893),(1398,1391681012119601212),(1399,1711436585662906428),(1400,4612208486566060343356),(1401,1711436585663037500),(1402,14362091606),(1403,16912449633),(1404,12080390196),(1405,309520072064607569498224345126),(1406,136904768757953),(1407,292766964819312678),(1408,562985691240636454),(1409,2531625),(1410,12214607926),(1411,10201341976),(1412,129204495917209),(1413,8781695141208258961583),(1414,4990076947966394960892562672631956),(1415,292764215704682534),(1416,9076766473646994022553),(1417,13540387581146570522690),(1418,2271904730338006202848682145497134),(1419,4501428926438655279142),(1420,881448370989392170525762625604),(1421,32039596730626465721270276),(1422,37783433377473434432798768),(1423,5111771407403575510474127448834244),(1424,9335106447525834768546),(1425,1724947384545017916),(1426,11363716799950899028004),(1427,15385147574505182167100),(1428,1121496924677243028),(1429,1396149973036736550),(1430,139104932995287),(1431,1080990366486618164),(1432,89464348029142593159110694),(1433,89464680070535919931039782),(1434,1711436585663037532),(1435,1396151622304178214),(1436,117659824365620),(1437,76473634987712128990462130),(1438,1396163716931960851),(1439,107598124629397786098835497),(1440,125357211033664),(1441,1153058410315186405),(1442,8855464076159572877366),(1443,4612100385331260874790),(1444,9187302805306371940415),(1445,35061247124809994111172628),(1446,36574286196931570010931217),(1447,981897982155882520),(1448,7748821340808228381947603509018673),(1449,98966515687445),(1450,1153058410315186357),(1451,14056941452306491670548),(1452,1080989263283986504),(1453,1157562009607036953),(1454,1396198901773951014),(1455,125356539945014),(1456,114852565098911131373248581),(1457,1098981675453816996),(1458,3547447),(1459,1950092727203282982),(1460,70427862038360383542329497),(1461,9003042535651304448173),(1462,1040423327975784488),(1463,107598936367221066481573956),(1464,1080989261941514281),(1465,8633945525140149616802),(1466,8633927506343123763357),(1467,131956697145449),(1468,89464680070542517336350758),(1469,2924841),(1470,1026907584580100126),(1471,1098977826827509908),(1472,1387137825643986969),(1473,1860038327513047062),(1474,79172421296209),(1475,13577312602188096593959),(1476,9335097462319832473764),(1477,93695551328666361425813529),(1478,1032535084037082625523725967380),(1479,4612231017760954220604),(1480,1445724207648047164),(1481,1080990362527146057),(1482,819740900598718518),(1483,1121531010141839510),(1484,89464237222577360865640456),(1485,1108003719926767639),(1486,15385147571202888736797),(1487,11437274089915827929119),(1488,35061247124809994111172644),(1489,114852565098911132782731356),(1490,136905708339381),(1491,37783101313563761341874224),(1492,11474397264393022095380),(1493,1445689568937689110),(1494,2398355982998929981462),(1495,9003056068993060806820),(1496,34156213156235533949059120),(1497,1720443782971269151),(1498,9187334333253817720985),(1499,107598678076773038303895588),(1500,125352446664809),(1501,89464347903039054343880729),(1502,2150128559605231334346751075393563),(1503,3137895),(1504,73753035317191154062360708),(1505,1121530463808970977),(1506,105565935476894),(1507,1121523316177813670),(1508,1121530462735098049),(1509,1121520016703365301),(1510,3121509),(1511,13171538285660035973180),(1512,4612194980715517411364),(1513,9076811512392852299974),(1514,1108009218089869510),(1515,118210789040275),(1516,9150553435095270719608),(1517,2398346975800010866710),(1518,1108003719927357575),(1519,1107994922022486151),(1520,99515734925349),(1521,131957435981998),(1522,33551491928950896100589612),(1523,6288235297788053268561628361850898),(1524,1026920778719633462),(1525,284377893859581743626061815833913518716677039432286214),(1526,20771479608898944531284343423091736617),(1527,2231322579063310946018978504687638),(1528,122060220457095),(1529,13171484235866900856880),(1530,999917328065290393),(1531,13577312604388730921008),(1532,13208422760010325221446),(1533,2535603289261842429467073706270749),(1534,968374536138596406),(1535,1135024764445753439),(1536,122060220211335),(1537,1400686561704026167),(1538,1107986125592780823),(1539,136905708339429),(1540,16711999717),(1541,140754200436967),(1542,136905372786913),(1543,846776246755106969),(1544,37783396497497737109364767),(1545,126451958226985),(1546,9445872513900143747260),(1547,37783396497497735163265053),(1548,309520072839564499569741529136),(1549,3166850113202627131669033295454382120826470417),(1550,1080989263015518249),(1551,1040432131183132807),(1552,864796144500588702),(1553,14020088513050674954269),(1554,9298023808193663434908),(1555,1031423832416747653),(1556,1108016912255041711),(1557,1107986125795221654),(1558,13208364209916567396390),(1559,1040435979809603759),(1560,1040435979809628310),(1561,1396163716931960863),(1562,107598678058756990325825572),(1563,1098994319703179412),(1564,100615380787239),(1565,1080943079768596521),(1566,74357940935336641697374386),(1567,4612077867333123825693),(1568,562997786539450397),(1569,210014103625815),(1570,1715907196317302832),(1571,1724914395572043824),(1572,810733703222796349),(1573,13208332683068834390054),(1574,4990076947966727011303534261092500),(1575,1121520015226888373),(1576,136347495620633),(1577,85772108734599),(1578,1121500773102297223),(1579,1720497661390233703),(1580,15906414724),(1581,9076870068535266418886),(1582,4612077867333123964959),(1583,9297978754048064987190),(1584,9298194926832661831741),(1585,1134992872836702269),(1586,562997786539589663),(1587,131949516365865),(1588,138553766936645),(1589,1121499673590669476),(1590,1121500773102297238),(1591,1153058409375260853),(1592,138553766912117),(1593,9445818456959444811983),(1594,819741998432395327),(1595,1135032458745421929),(1596,6752319063033396625460),(1597,1058473471284535465),(1598,11843278096073809510436),(1599,210022760923198),(1600,1098981675319574661),(1601,1139547611097530583),(1602,14647012062339038109700),(1603,14905446628855839596585),(1604,1130538760830238870),(1605,16643981409),(1606,1441214007528095785),(1607,1121530463203934262),(1608,1031423832416788613),(1609,1396149973036482579),(1610,9076667379610442522774),(1611,968380035039142047),(1612,1117018059497611305),(1613,9445872510600199241915),(1614,1753209),(1615,210021687181374),(1616,115461677146725808306569278),(1617,108202698242201285109932073),(1618,2031713),(1619,981897982156210240),(1620,1396183508611162150),(1621,136350716928040),(1622,262463237744553761983627837444),(1623,107599010140684363347304516),(1624,1925241),(1625,1711506404651393084),(1626,1711436585461653564),(1627,968387732626989206),(1628,14020088509750529499195),(1629,1711436585461653596),(1630,210014908588079),(1631,9076766473646994022559),(1632,13134604256868827963428),(1633,1139542110049312935),(1634,113945095885355380191453225),(1635,9076870067985174806567),(1636,13208337187768711176199),(1637,1008926177124515961),(1638,544997684567384131),(1639,107598678076773038438522948),(1640,77380587498732848476881044),(1641,25636462686),(1642,210013029646395),(1643,210013029670971),(1644,107598678076773038304034867),(1645,175934544551998),(1646,175930249584699),(1647,89464348029142593159110664),(1648,108312969494662),(1649,9076870068535266394247),(1650,89464347758918367367462917),(1651,9076766458802244731033),(1652,89464348029139843910148101),(1653,122060220710935),(1654,74356870862035935812698271),(1655,118207567093831),(1656,2353039321721917269672125079879748),(1657,13134604256868827963460),(1658,210014103388219),(1659,36574286183420773679251494),(1660,12064648055249806393410),(1661,2031851),(1662,74357830281905344559374511),(1663,981902380337037398),(1664,31434469665959508711882760),(1665,135802303979684),(1666,549490835948290108),(1667,9150553435095270621214),(1668,126457663250599),(1669,63145550647122476612680803369643114532),(1670,1925334),(1671,4612194962023282827317),(1672,2535581006341135292608931919274004),(1673,886432171444096440866301599782),(1674,122060219670551),(1675,1153060609539793084),(1676,5050884550002666913483924413153438),(1677,11437445230550093045801),(1678,2941239),(1679,1616826354777866278),(1680,1337604827618181168),(1681,31133566412661804285370376),(1682,1932057985513848840),(1683,50476490184446163491823624),(1684,1135007168165814326),(1685,1720443784716410942),(1686,209461327659056),(1687,609136625549358428175966994566),(1688,495449289687171103),(1689,31132238211059700178690070),(1690,257522660409570156879196528648),(1691,93699942342885263777652774),(1692,25233924200),(1693,117654254436377),(1695,1860055373164896318),(1696,139104933036225),(1697,107599010100150317097787465),(1698,4612194981816908103728),(1699,11437274089915626545177),(1700,12027664488512367419431),(1701,11437445232199360462895),(1702,13208337187768711651407),(1703,114852565098911132446892085),(1704,107598235332395619991330857),(1705,309520072839564499570479824976),(1706,279807698175895001061485166640),(1707,15772475569),(1708,9445872513900143747292),(1709,63473172402018691619650015179443634207),(1710,9187537022174278197311),(1711,139104932946113),(1712,15827828883382608625684),(1713,7707625167042290613445144036737044),(1714,126457663250569),(1715,74357424422001728390611081),(1716,9076811512392851906713),(1717,140754200436965),(1718,107603142224867673034735684),(1719,9076798001593969991833),(1720,8855464068462723014696),(1721,139104933036273),(1722,20771479616327491572077834781940203566),(1723,126458804101254),(1724,9076834030390988685446),(1725,75264118629069119181668520),(1726,14093821435703349223455),(1727,84122571825161),(1728,2150170654704944627616125928456236),(1729,1157531219254345876),(1730,73752887527039391577047172),(1731,73753367372096930460377261),(1732,1153058410180968679),(1733,1153058410181042407),(1734,1121530463406325857),(1735,9003074085041173471396),(1736,1121527164602982497),(1737,1153058410180960485),(1738,36876406948852789460844624),(1739,197370525368382),(1740,1031423832416821381),(1741,1925145),(1742,107598678099293235598630948),(1743,7896134314484615553175),(1744,170982179242088),(1745,15772336201),(1746,1396151622304153622),(1747,1157562009204039753),(1748,1121531563521958081),(1749,563016480854884414),(1750,4612208471721982025757),(1751,9187528000683587739782),(1752,1441249191900184631),(1753,1616828004045307942),(1754,1441187618577842207),(1755,114852565098909482709688373),(1756,11363757332347545362452),(1757,1697908740726382630),(1758,175926222913567),(1759,9076798001592157913238),(1760,1058464121072656447),(1761,15089914069593136472110),(1762,563013729458307101),(1764,93091568047714663261249556),(1765,2150190453584401461496005454520324),(1766,16712130795),(1767,136905574146280),(1768,115758927359171785233547332),(1769,981890832041975954),(1770,1040449725517054102),(1771,9076834034239615418574),(1772,138003609215111),(1773,1058445428503257116),(1774,206716307046501),(1775,1711436585663037531),(1776,1108007568553951367),(1777,238048629997616),(1778,2924853),(1779,11363716799950899027988),(1780,1108003719927685270),(1781,1925217),(1782,8227792849608137695270),(1783,968373436022988947),(1784,1013428127551135879),(1785,999917327058518166),(1786,1441187618913443888),(1787,11474424316780132057138),(1788,18777597050402363529304283675741339692),(1791,140753260388521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691951,get4 s2691951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x272c379880113d5 0x7ec33d89f3090a 0x22246ff81f913ae 0x355c4f082611612) (w 0x32c44f780690376 0x35445bd8b3083f3 0x157c2cc89ad13ae 0x6ec6ab89e104c2)) (q (w 0x249c65889ef00d2 0x7e410c8213050a 0x16bc43641fb879a 0xf3414282830b5a) (w 0x7ec10981f90432 0xa1465889ef16b6 0x8641e6821303f2 0xfc0ae88ce9003))) (q (q (w 0xc2c14186f31396 0x84c142850913e6 0x8640fc81e30d16 0x32c44f78d5700d2) (w 0x222435083cd12ea 0x32c44f781fb1002 0x198c53b844883f7 0x1a2c2d885b3052a)) (q (w 0x7ec4a1867f03c6 0x7940088cb113de 0x355c034821903f2 0x189434f43d787ae) (w 0x7ec4a1867f07ae 0x1a2c1e68213050a 0x1a410c81f903c6 0x1a665889ef1aae)))) (q (q (q (w 0x26f435086f7050d 0x10844d641e385be 0x16dc2b084b1143a 0x78c332867d13ae) (w 0x179437789f30d4e 0x1bdc4e5837513c2 0x1bd44f585b10b5e 0x19ec6c641e38d42)) (q (w 0x7e635086ed1396 0x2c020fdc271124d 0x25412742878386 0xa2c68d82a7058a) (w 0x2cdc04480870392 0x2d9435386730616 0x20dc504883f0e2e 0x7ea1e6c33d1a56))) (q (q (w 0x7ee043836314a2 0xbec1888ddb02a9 0x25741e689430caa 0x27ac34389e10d16) (w 0x27cc6f589cb0de6 0x1a840f1897503f2 0xf344a181fb1326 0x20fc41b878f1412)) (q (w 0x27844ae833d1a56 0x25d44c986870d16 0x1a9c37989eb03c6 0x27cc3508deb1396) (w 0x6ec59b41fb83f2 0x16bc63d855512ba 0x6ec6ae43d78b62 0xf5c4f08a631a56))))) (q (q (q (q (w 0x2094508883116ca 0x250c18586a7010e 0x78c4ba81fb174a 0x37ac4e586f313d6) (w 0x16c635081f913e6 0x27ac2d8894f124d 0x250c18586a10de6 0x37ac4e581fb174a)) (q (w 0x78c4ba81f913e6 0x16c460389d68b63 0xf0c53141fb83f6 0xf5c15189e10322) (w 0x249c4188b650e2e 0x16dc4a786a70d7e 0x2dc4e586f313d6 0x250c4eb830b090a))) (q (q (w 0x1914332867f0cfa 0x25d435080691b9e 0x22240fc89f303c6 0xccc69541e383f6) (w 0x1edc0b888aa83f3 0xe342db85290fba 0x249c4d689eb0336 0x78c2af85970b26)) (q (w 0x272c6af89f30cde 0x36a433f89431bd6 0x222445989bc83f7 0xe741d081bb12ba) (w 0xefc5cc89050912 0x1f7c03387550f42 0x292c0cd88610fc2 0xe344938415086a)))) (q (q (q (w 0x27ac4d6859f0c56 0x157c03485ad0b5e 0xe840a343c383c6 0x1f5c50881f887af) (w 0x19bc2db838d0a42 0xcc41b941f98a2e 0x1a6034821d0426 0x26b2109cd3f0fad)) (q (w 0x27841e1806903f2 0x36a433f894303f6 0x157c6f589cb0dee 0x357c4f9866f03c6) (w 0x19f434e40699b9a 0x21820fcc06913ae 0x2fb4467827302c6 0x26f40e183a10efa))) (q (q (w 0x7e4345868912ba 0x27cc2af89930b46 0x27ac2ce89271abe 0x26b42c789e10b32) (w 0x1a60f1806913ae 0x272a0b1cd091b7d 0x369c03441f98902 0x29dc4de4069935a)) (q (w 0x7ee4d6867b08e2 0x21c307835f0a6d 0x1fa450487fd1076 0x17942db87e51586) (w 0xe346e8421d8d4e 0x26f40dd8dc11a56 0xcc610e8a89185a 0x27cc33785b70bca)))))) (q (q (q (q (q (w 0x1a44ba855f03f6 0x145c2cf89eb135a 0x165c4f0859d13ae 0x1bb40fc41fb83c6) (w 0x7ee49381fb135a 0x27cc33785b70661 0x27ac28b85e503f6 0x167c4f089d7135a)) (q (w 0x157c49385970b3a 0x7ee034897503c6 0x29dc33f83c31285 0x343433a8deb1396) (w 0x16644eb859313c2 0x7e2198c1e313d6 0x27ac4d683310de6 0xcc62698bf083f3))) (q (q (w 0xf0e2dd85b90e69 0x1a9c1b58a570469 0x29244a189f30616 0xcf44ae868b1af6) (w 0x8642f28a9f0666 0x1a44ba81f904e2 0x7ec0f48deb1396 0x297452a421993c2)) (q (w 0x5844c845ad867a 0x250c6cd888901ee 0x37ac4e589d71206 0x25d40fd81f903d2) (w 0x106c30a45af80d2 0xc0418788030e6a 0x168c1b48b1d0f16 0x233c27085b71326)))) (q (q (q (w 0xd6c2f685eb02c2 0x16bc4ae833d0b5a 0x9c40f1855f135a 0x275c3538d9b1112) (w 0x7ec0fc8deb1396 0xd8a2d6c06912ea 0x237c3c785af85f6 0x35144a187eb13e6)) (q (w 0x257419e81f110f2 0x1a1c34b868b13c2 0x7e4138860303c6 0x275c0fd806912ea) (w 0x27cc2d68d0c8b63 0x37ac4e585b11492 0x78c2c782188b5b 0xcf456d42198b5a))) (q (q (w 0x58c5fa45b184e2 0x134c2d8895d01ee 0x1a44ba83d30432 0x163c4f081fb03f2) (w 0x29244f981e30b5a 0x37ac4e58d9b1112 0x345a0b1c9ad1b46 0x1fac4f9878f0b5e)) (q (w 0x70c1d0854b17da 0x1a244ae89bd067a 0x17940b186970d16 0x16b42c789e1135a) (w 0x78c2af89930b46 0x1a44ba81f904e2 0x19dc152406983f6 0xcf469a41638336))))) (q (q (q (q (w 0x7e6622808683c7 0x14d20fdcc471a55 0xa3415242198322 0x168e14882c287a7) (w 0x16b626c85ef0dc1 0x149a2d7c7070fe1 0x33d2293c19d0726 0x17ac30945b3866e)) (q (w 0x70438143fb87f6 0xd8a34bc75b0c4b 0x123c35e46e184e2 0x18438146ef8d52) (w 0x1e860e182c88e0f 0x1f7e35583030d7d 0x32143f8c5ed0eb5 0x218611187349003))) (q (q (w 0xd8a436c6a70469 0x1d1243cc30f04da 0xf7c30647458e1e 0x205c50485bd0d7a) (w 0x7321efc81d1006 0xcdc3af41cd8e8a 0x2fe429b4745867e 0x1a60348cfa9113)) (q (w 0x152a455c64b1ad1 0x18dc2a248cf8376 0x250e2f28235124f 0xd8c59581eb0549) (w 0x25763c78b650e2e 0x1e5f380070e45 0x1c0a391c6810a5d 0x65c3af4975817e)))) (q (q (q (w 0x12a465c49938ec6 0x1afa4d6c7a90eb6 0x1940fb49bd8b8a 0x1aae35586be9397) (w 0x1b8a4ebc60d13d1 0x9d430a49e1867a 0x66c18482a293d7 0xc1c0cf82a293df)) (q (w 0x26f618789bc93e7 0x155a528c0c91539 0xc043554447888e 0x250c61c8a8c94bb) (w 0x2c260ef8558953b 0xd341a7818b043d 0x2c7603482d705b2 0x18325adc01f19c9))) (q (q (w 0xa8a200c3f90802 0x33525bdc193060e 0x9943ad4be78686 0xfa42e5426584d6) (w 0x12e425487a884d7 0x2694265889e9873 0xf4e18183d2988f 0xd8a63dc1611121)) (q (w 0x7142a24cb1860e 0x6340c582d499ab 0x33ee146880899cb 0x14b2686c1c30a95) (w 0x37c6494d178b1a 0x324e2ed81b281bf 0x87a68bc5191a2d 0x1a4045421f80d2))))))) (q (q (q (q (q (q (w 0x2c360348b0c8117 0x2dd2310c0690c41 0x1a458f4b7580d2 0x2dce0348b72963f) (w 0x2a4a2f0c0690bc1 0x1a45904a9380d2 0x31360348c4c9643 0x52007c069001d)) (q (w 0x1a400c401580d2 0x1a603488f88033 0x28bc440816710d5 0x5ac0bb88a291f3) (w 0x34f619c875e9a6b 0x34d26abc0190fa5 0x643d54d5d817a 0x57c5304d5f801e))) (q (q (w 0x35ee28b852294c3 0x22e2533c64514cd 0x355a6c6c86b016e 0xd8a6abc00f002a) (w 0x93e152824f0442 0x366e17e83070ebd 0x24ea6d1c3111129 0xada6d3c881016e)) (q (w 0x25126d4c18d0312 0x21ca6dfc88b016e 0x37065a98869017a 0x228a6e3c0b71105) (w 0x210a55acab518f6 0x211263dc15902ba 0x224663d889102d2 0x14a2548ca911129)))) (q (q (q (w 0x31c4074c7b8b6e 0x5b444d40c18182 0x6ac5b14dcd82ee 0xd4c10f4dcf8d0a) (w 0x8dc36c435386aa 0x1a0c59086d686ab 0x314066880c9ba3 0x67c1524ddb90d2)) (q (w 0x5d44214deb860e 0x546af484382da 0xd3c1a6821e9abf 0x37f65908b629bf7) (w 0x1b8a1c7c38f0e01 0x18dc29b47018bda 0x8a41524a6b94d6 0x1b8c56b83629bff))) (q (q (w 0x380665e836295af 0x32b2701c5ed0c1d 0x802656c0af017e 0x204a702c72f0372) (w 0x3e44ce4e0780de 0x211c2ac40f981fe 0x2f8c2aa48478b2e 0x3a456987d29c13)) (q (w 0x9745f14e0b81e6 0x2dfc58e8c4c9c1b 0x11cc4d84b1d852a 0x72c3a389ac9c1f) (w 0x90c13683dd1412 0x21b45d38d95106e 0x30b422d83a5074e 0x2d642f2821d028e))))) (q (q (q (q (w 0x2b4c4b487e30d4e 0x26944d78517189e 0x165c2ce89a71352 0x1a2c33f869f0b3e) (w 0xaf40f484591c1e 0x11d4093847108de 0x269a0e5c471126e 0x26c4345869f0b3a)) (q (w 0x19d4332847308e2 0x286c04341cb8396 0x26b62fb855487bb 0x356250dc5f90c55) (w 0x17945fc4e0f8de2 0x303e1958c0e97f3 0x11cc708c4711361 0x39e07388049c27))) (q (q (w 0x2e8a70ac59f0f81 0xfc42ef4b6f96de 0x14ba70bc5330a5e 0xac270cc53318b2) (w 0x188270dc0c916ea 0x16745d286a10ca2 0xfb450b85129c3b 0x262c36983c70796)) (q (w 0x387e3c78806942f 0x215a710c5e30aa9 0x98413a81bb00ea 0xcf410e835b185a) (w 0x1bdc4d489690bca 0x19fc5d2869d0b2e 0x34aa03ace15135e 0x284440482bf857e)))) (q (q (q (w 0x145c0438a63104a 0x1a1c68189a905f6 0x1a9c70a89af00ea 0x1f5c508853680eb) (w 0x26a44b48d9d067a 0x2e9434e85970dee 0x388e70a89af0cfe 0x202415fc2bf1859)) (q (w 0x36743eb8ac31422 0x1a1c4d485170bca 0x2d6403a81911c46 0x1a9c70a89af134e) (w 0x38740398e0680eb 0x254433880750ab6 0x10ec22c87e3134a 0x230a03ac47108de))) (q (q (w 0x9d45104e0782c2 0x5d40b088571186 0x237c17d832312d2 0x26bc343859d1352) (w 0x1bb470a8a490d42 0x11c403a8323934a 0x1d670981cb08de 0x380a0e5c7811055)) (q (w 0x1bac3504e1d997a 0x492712c59f1c47 0xdc62c41258d0e 0xadc62cc5330a5e) (w 0x30b2713c6510caa 0x71c2a24e299a3a 0x16f46ba4e2b8bd2 0x38b6238887c9aeb)))))) (q (q (q (q (q (w 0x1d603a8e2f88ea 0x1d4718c471126d 0x38ce23a888c80eb 0x380258fc39b163d) (w 0x99c7014e01867e 0x1e3c38b824e9c07 0x38de0eb88469c6b 0x38e632286510a65)) (q (w 0x26a2073c0ed01cd 0x365c6164e3b8b2e 0x38fe5ef83809c7b 0x2f92720c25103cd) (w 0x12a439a4e43860e 0x16746034e458972 0x16be2d785c6980f 0x38da723c80308c1))) (q (q (w 0x2a5411f4e378d16 0x392e2cb86a09c93 0x25a2726c0e905b1 0x18cc6884e4f88e2) (w 0x2f425e83151ca3 0x6240c582009ca7 0x211e34388469cab 0x1a8272bcafd1389)) (q (w 0x396e4d38e598b3a 0x184a724ce490ee9 0x9d41b44427884e 0xaa418381a29cbb) (w 0x9d45ed41a3854e 0x130426388e89cbf 0x34f619a8d3c9cc3 0x26ba731c3411519)))) (q (q (q (w 0x2b4c4e34e659c4a 0x193c50b4e6792b2 0x1a744d28c470a36 0x254250bc67b1cb6) (w 0x36244d44e5b94fe 0x2b0c1224d899c76 0x1e943b383931c77 0x66c28b824d0552)) (q (w 0x257a734c28b0cf2 0x38ea735c9570b32 0x148c3f087d70eaa 0x38ee14585170336) (w 0xe3a736c09905b1 0x2404411437786ee 0x59c45b438f8546 0x14b464985329047))) (q (q (w 0x1542ac49018d02 0x2b663408ad89927 0x91260ecc1d1ae1 0x1f643a887e90a4e) (w 0x145c33a87750ef2 0x250a6b8c28b0336 0x306a4a1cac31422 0x156260dc13d00f6)) (q (w 0x544094e099c12 0x346a737c019001e 0x39c619e85671ae2 0x39ce4d389a912a2) (w 0x8fc51eca3d1a35 0x35ea73ac28b067a 0x17e43134e778ace 0x39e652b8aca8bf3))))) (q (q (q (q (w 0x39ee19e8aff06ca 0x8de50182370a5d 0x39a26c7c58d1b1d 0x5b443e4e698ace) (w 0x367273fc0b71cfb 0x20cc6604bf397e6 0x1dcc5954cd399a6 0xce619c81bd16f2)) (q (w 0x262a3b9c3411175 0xbac196498b87da 0x262e4c586d2865b 0x2c480c39b1201) (w 0x176c1aa8b8896f3 0x176e145823e86ab 0x37e26cdc2671b35 0x64c1524df98bce))) (q (q (w 0x39e673c8b4a9d03 0x284454a8acb054d 0x3a0e1b187850f0e 0xcf4742ca41054d) (w 0xfd40404e878516 0xfd614a8c908103 0x364a073c0ef01cd 0x159c5254c918cfa)) (q (w 0x61e37881869497 0x379a59ac6671669 0x1a3c67e4d938cda 0x2c6e1bd8b1a99fb) (w 0x1b726f3c56917ed 0x158410e46dd8cf2 0x35462bf8d50843b 0x149a236c68d08d9)))) (q (q (q (w 0x19cc17b45278cea 0x37ae33b8dea85ef 0x353a63dc66f18f5 0x19bc5d14d4f8ce6) (w 0x2c366d48b0c9747 0x389a5cec6731739 0x16946ba4e278c8a 0xf0e2d283c29aeb)) (q (w 0x31326fcc5a71bf1 0x19b46084c4d9b52 0x344605e8d109823 0x2fca71dc5671c75) (w 0x66c1224bf38ac2 0xf9666083e4848b 0x2a0a5f5c67317d5 0x2a22541c6830656))) (q (q (w 0xc545ce4a898aca 0x93633b824c973b 0x38ea660c5671ae1 0x1a1c3bd4d718cee) (w 0x20fc31f8b668ef7 0x2d9e2f28a8d1212 0x38ee2c2857313c5 0x1d2744c42d1abd)) (q (w 0x13947314e8b8ac2 0x3a3e23889a49d1b 0x1ddc7464e9188de 0x1e1c1b44a0d941a) (w 0x26bc54a82711d1b 0x362c19e828b0552 0x24dc73989510336 0x146c33a8ad31236)))))))) (q (q (q (q (q (q (q (w 0x3a4437684710cf6 0x39ce0b6889e9b17 0x346c3ba8a95047e 0xa2c19e8c911352) (w 0x246c49b8951134e 0x1bb46c5887d15a6 0x362e23a84711d22 0x3a4e56187510489)) (q (w 0x25a274ac47510f9 0x26947178e9782ee 0x362e23784711b16 0x58446184e51cf5) (w 0x246c0e188ed05f6 0x2b0c6864e9988e2 0x2d9c1b1845b0f0a 0x26bc17d85e504e2))) (q (q (w 0x70c74c87590a56 0x246c4a889a9067a 0x29243438ad308e2 0x3a4437686a10abe) (w 0x362c7178e911d2e 0xcf4506445b88e2 0x36247328e971c0e 0x24dc74886ed1cb6)) (q (w 0x116c238867b1c5e 0xc8e191887c8a57 0x11d4237845b0a56 0x8ac307445b88e2) (w 0x283668e85488a57 0x3842398c7310275 0x39e41b2445b88b6 0x52e130814a9a1b)))) (q (q (q (w 0xca6c4c6ad0e69 0x1b6466886b50476 0x132c56a832b0286 0x58408540338dda) (w 0xadc5bf8117036e 0x2b4c524865511ca 0x2cc43e41438cf6 0x70c63e83688167)) (q (w 0x246c4d789a904e2 0x39fc49b423b867a 0x2f444c4c7d88e2 0x2f449b4cd1925e) (w 0x2f44534d8b913e 0x31f42388d8a9cb7 0x2ca63ece9108b6 0x31f4019814308e2))) (q (q (w 0x116c74880ab08b2 0x25a40c8823a8067 0x5dc2af8951056e 0x292435087590caa) (w 0x324463e8a7f10fa 0x19ec23a84710066 0x3a4422d80ab0dda 0x2ce2f68a9e8067)) (q (w 0x45a019c0331c21 0xf0c290414391ca 0x31f649385368477 0x2f450b86ed1d21) (w 0x11bc2388e25126e 0xcc22d84591c5e 0x11bc238832288b7 0x3844019845b08ea))))) (q (q (q (q (w 0xc8e1f5839a8067 0x87a1cdc4730065 0xfae3418b211936 0x116e2bd85631351) (w 0x116c4d3856f13a5 0x195c32486d688b7 0x326e0b680d0942f 0x26a2712c0d30009)) (q (w 0xe3a717c9af0ad2 0xe3e0cd8a950fb2 0xc1c3a280b30ebd 0x68447040b385fa) (w 0x27ce33b89f30546 0x2e32059cd9b0165 0x1c743af4b8d952a 0x6340c582d88e3b))) (q (q (w 0xa9c19987689ccb 0x39e60ee821e8ed3 0x366e1b28d9b06d1 0x165c71b805712fd) (w 0x94e129821e80af 0x38de1c2838112fd 0xa9a73fc3411a19 0x19dc3964e99851a)) (q (w 0x3a6e23e89a48e5b 0x3a76183826d1d0d 0x7da23fc47f18a1 0x6ec5dd4c5184de) (w 0x26bc2bc89a69777 0x17043f84b7196e2 0x99420d86150c26 0x6f459545c18f52)))) (q (q (q (w 0x9d442547a9868e 0x2f144c747f184e2 0x1fee3b087fa931f 0x2c0e0fb8b030545) (w 0x58a74fc6811b1d 0xa2c0b14a419482 0x1cb405c82449d43 0x1de454a87510fd2)) (q (w 0x18aa751c28b0eea 0x1cb2752c5d50466 0x1f843aa871716b6 0x159c0cd8d711cee) (w 0x35c60e1828b0cee 0xa8a753c6571829 0x70c6254ea99bca 0x2e4e5c98e2e9897))) (q (q (w 0x38be61d8ab703ed 0x38ec4d7856d1351 0x246c2b589229c77 0x25c2755ce3b1252) (w 0x3ab64bb89690ad6 0xda21f5caeb07d5 0x19c6284aeb84c6 0x2bae19f8aea98a3)) (q (w 0x2592757c27d043d 0xe94514496583be 0x9a41b543a58bce 0x169c4eb45e7861a) (w 0x16044a849d78b4a 0x15a44454eb192be 0x15ec4b44eb3910a 0x15ec4524eb592de)))))) (q (q (q (q (q (w 0x227c2c088ac9d6f 0x25c42b789689d73 0x25dc2b489709d77 0x25dc2ba896e9d7b) (w 0x208e41189149d7f 0x2e0a760c30906c9 0x29aa761c4e501c6 0x29ae2f28ac31422)) (q (w 0x9b41838dff1bcd 0x272e13989ca9bcf 0x37fe10d821707d5 0x21f211bc6cd046d) (w 0x28fc0b1447988f2 0x11e20b1c30906d6 0x11dc409447988ee 0x3b1e19e89129d8b))) (q (q (w 0x275a527c835149d 0x18b24ebc9e90842 0x2a145394ec98616 0x12c44e44ecb8d22) (w 0x206640c86949d9b 0x353c767c3151b99 0x26aa768c5ab0b4a 0x16a42d385450ade)) (q (w 0x157c4eb89aa9da7 0xccc26986e693af 0x119276ac2d31be6 0x14dc26989df0a9e) (w 0x3b5e2d385ab0dce 0x11a427a87131a11 0xb5c466866108ce 0x3b5476b83330682)))) (q (q (q (w 0x27a44eb87fd1422 0x2cb44e48a7312e6 0x169c569867b1a82 0xed24ebc0f70d22) (w 0x11a45ee840b0a9e 0x19343308a7308ce 0x3b5e07b869105ae 0x19bc679c38d19e5)) (q (w 0x277c60489d51356 0x1f642d4855f1212 0x3b662d386e7106e 0x2e8c766ced11d99) (w 0x27a2768c5ab010e 0x353c4b98ed10dea 0x14445d289d51282 0x1b9c41b8a091db2))) (q (q (w 0x1a442d385ab0b4a 0x27c476b83330376 0x365c2a349e993ae 0x29cc2af854f13be) (w 0x1194233839d0c96 0x169c2d589e909a6 0x6ec07b86910b52 0x36ba2a3ced70666)) (q (w 0x119c2348bdd0816 0x29dc350864b16d2 0x1a4476b82cd0a8e 0x3b3435e42cd81ee) (w 0x3b5441b8a091966 0xb6414a89410ce6 0x16944eb89f1059a 0x3dc34885a70b56))))) (q (q (q (q (w 0x169c2b88cf6859b 0x2b843c145478b52 0x16a617582f11bde 0x27240b0817706b1) (w 0x277c0ef85a90906 0x1b8c41c87e71da6 0xaec16c83330376 0x169c2d582951856)) (q (w 0xb344f680f70d22 0x3b0452b86e28b53 0x5b446688a90682 0x1e0e2d385ab02c2) (w 0x25ca466c4451acd 0x27223c1c1770f06 0x16a44a087830906 0xb364ad82cd13da))) (q (q (w 0xb3444384891355 0x17d462d42cd9376 0x1e0e32584628b53 0x3b224adc67f14fd) (w 0xe3468849d78682 0x136e26d850493d3 0x2a7a34bc1bd0d2d 0x1c0c61c4ae18bc6)) (q (w 0x1bcc4fb4bdd824e 0x181c6a74c5b93a2 0x1c5c50888310dc6 0xa2c1538e870ece) (w 0x2d2a67bc6a70ce6 0x3dc16e4d11817a 0x11a427a83b49acf 0x71c71e44f588ce)))) (q (q (q (w 0x1640f041c7868e 0x1b121a3c5550aa6 0x2f425e82a7146a 0x14a2362c3150ce6) (w 0x4fc0974e3d8af2 0x3b260a780a105da 0x2234766c4891361 0x21fa769c1611da3)) (q (w 0x320c76bc9a30912 0xf2c1e884370c3e 0x1acc260867b0da6 0x5842898ed30066) (w 0x21fa769c4c102ca 0x4c10f4ed98916 0x1a3468483b504be 0x32741e884ed08ca))) (q (q (w 0x54421b86230c36 0xf44096814f02a6 0x144c0b28ed30796 0x130436986d7047a) (w 0x2b3476c412d8d66 0x584769839b025a 0x53c2338ed8825b 0x4b4322864b0946)) (q (w 0x1acc0b08ed30736 0x441da412d8982 0xbb4764812f08ca 0x5466f083b4829f) (w 0x53c36b86451bad 0x362c5368936829f 0x121c4b48c7516da 0x1b7c01d81e90322))))))) (q (q (q (q (q (q (w 0x187c30d83d5068e 0x86c10b8dff0102 0x4540978a170db2 0x28476480f70226) (w 0x1a342768de101a6 0x4b42218acd029e 0x383c1cc816d02ee 0xf442898175086e)) (q (w 0x32741e584c10d66 0x33f40c5821e8103 0x378408383b50dbe 0x187c30d84ed08c6) (w 0x1b5c36c86450baa 0x2b34095813f142e 0x4b428983d10886 0x45626086b30252))) (q (q (w 0x122c094c48710f9 0xd3431183728257 0x3b24083812f0db2 0x1a342768de10142) (w 0xf442218acd029e 0x5c409685130d66 0x204095413f8982 0x10d409f817a8103)) (q (w 0x1b6410886810bba 0x284764812f0dae 0xf440a7868d09da 0x130428986b30796) (w 0x2865668443025a 0x2840b78115086d 0x130428983cb07a2 0x1b4c30f86a08143)))) (q (q (q (w 0x1acc26081158cf6 0x201c3c78184825f 0x26e42b585e50c1a 0x26fc0bc8c9112d6) (w 0x8f409784370bba 0x1b5c36982fb0b6a 0x270446289a30cf6 0x1acc1e583d10142)) (q (w 0x4b42608513082a 0x2702050c0810736 0x39240024115822a 0x4fe4b0812f8516) (w 0x303453e8979115e 0x34c76480f70dae 0x2b340a7868d09da 0x5d421b81150886))) (q (q (w 0x204050817702da 0x1acc1e583d10736 0x20609684c10a26 0x20203fc71d00fd) (w 0xe6c49c408189d6 0x45632285008143 0x23ca019c0331381 0x1f64667412d8736)) (q (w 0x54e2458ecc829f 0xe346674211893e 0xd36095888c85db 0x39e2108c49f0422) (w 0xe6628c855d0316 0x33fa21bc6911621 0x32744e044a38736 0x118c32e855c8a03))))) (q (q (q (q (w 0x541da45d58d1a 0x121c4a8461b880a 0x24da311c9610c3f 0x191451346b3890e) (w 0x1c7632287828dbf 0x1e0e0bb848b1019 0x1b4a50bc64f1911 0x289e50b86df150a)) (q (w 0x1194234849b09ed 0x13642f586e68937 0x14642c7855294db 0xc4c7404a7d8d0e) (w 0x193c32c8ca0950b 0x10e0218548959b 0x111414e80fd0151 0x2045688e6e8153))) (q (q (w 0x1954330846295a3 0xe041c184629623 0x32262698daa96db 0x7e619e86a703f1) (w 0x172a650c47312d5 0x30c22e5c7610fea 0x1bcc4ad4cfd81de 0x375e184803e9b17)) (q (w 0x30626ffc315129d 0x1c4c5474c19896e 0x383e185803e951f 0x9bc0338d2103ed) (w 0x79464d86049a43 0x193416b82d904ae 0x1a2c3798e1514fe 0x392618583628c0b)))) (q (q (q (w 0x42273cc27103f5 0x1bd453f4e818132 0x86610c82a29d93 0x3b4e0c5818f0ab1) (w 0x3952096c49f0259 0x16645a14e558b3e 0x83c33f832e9687 0xcbe10d8189031a)) (q (w 0x23ec33e858f1c2d 0x62410786bb1206 0x1eb2107c907031e 0x385433e87ab1ce2) (w 0x23ac1e687ed0232 0x4c3448ba51022 0x382270bc017001a 0x201470b88ff181a))) (q (q (w 0xd6401f8d6711ee 0x63c0c5818d116a 0x2044185821b042a 0x5c3e48689174a) (w 0x1d220c6c013001a 0x90c0238095004a 0x1459282a703d6 0x1e3c5b2871706c6)) (q (w 0xa2c5808c7f107e 0x19cc35388eb067a 0x62c47f85550616 0x5fa0f5c689031e) (w 0x70c46c8e5504c2 0x7ac1e687ed1602 0x20440c680f115ba 0x5c3e488eb174a)))))) (q (q (q (q (q (w 0x6363448013001a 0x7ae19e8a3d1649 0x3400b8bfd1009 0x66c0f547498026) (w 0x16642cf87ad0f56 0x3400b83cd0fda 0xc2c33988eb0026 0x165c10787aa83d7)) (q (w 0x5c0f588ff0b26 0x23720f5c013001a 0x1aec0c681eb065e 0x4c00680170f92) (w 0x120447b418d8e92 0x340098813093e 0x6360c6890f002e 0x7ae68d8d1d1895))) (q (q (w 0x236470a847711ed 0xd620f5c33d03d6 0x1a2c6728e6501ce 0x4c0068017100a) (w 0x23ba10ac21b042a 0xe6c19741eb83d6 0x85210dc18d11e6 0x63447987c903d6)) (q (w 0x34009821b1022 0x17d41d941eb802e 0x164c2ac832f8aaa 0x62c0f588ff0d0e) (w 0x4c485818d031e 0x1a1c1978bc683d7 0x63c2cc818b0026 0x346c0e4824e865f)))) (q (q (q (w 0x2d9438b8b3701be 0xa2c35f88310f1e 0x202c10a833d0d4e 0x243c339830b065e) (w 0x166429785b50b9a 0x6240f588fb0cfa 0x23cc3e488eb031e 0x242c10d8811031a)) (q (w 0x37e00b800d0026 0x23cc0968ec511ed 0x8541e6890f031a 0x86c40888eb0f92) (w 0x5c00680131216 0x4b643780df120e 0x63c0c58013108d 0x83c1cd890e83d7))) (q (q (w 0x4b447f81eb0f56 0x23cc10d881101be 0x1f24437890b031a 0x37e009800d002e) (w 0x204a096c5cd1d3d 0x5c006818d890e 0xcf440241eb8026 0x85651586e2841f)) (q (w 0x13a210dc6670d4e 0x7ac06f424f8d46 0x7ae2ec853481bf 0x1a197c5ef049d) (w 0x13a614580af017e 0x37a29ac0af12e9 0x23ba351c86f02ee 0x1a8e35188f70902))))) (q (q (q (q (w 0x2eba3a4c66b1455 0x1e120c7c18f0312 0xd0c67a48479a7e 0x23662f28d3090df) (w 0x23ae2a28d490a85 0x23de40b8a091669 0xa2c3b38e930ed9 0x204c24486a291f7)) (q (w 0x23fe00b8013001a 0x37a483c4891025 0x183a485c8130912 0x15842f286a707ba) (w 0x122c4ce43dd8b6e 0x25d6239899c921f 0x37d251eca091969 0x199c353833d16a2))) (q (q (w 0x2d460c6899c95bb 0x2b025d7c68908c5 0x179410d4ac181e2 0x1a441074bfd8ad2) (w 0x312e25486c0841f 0x31fe145830b0265 0xf5427d84f716d9 0x339634488ff079e)) (q (w 0x15744098b711775 0x202c2f1874f14fa 0xda456d8a9f0f12 0xe041c2860304e2) (w 0x165c71b438591fe 0x2eee1db852094fb 0x19bc0a385171b2a 0x167440987ad0b6e)))) (q (q (q (w 0x204269fc6a70abe 0x19f433f87ad1b6e 0x28243f38d3f0d3e 0x398c41b88390fb2) (w 0xe143d58a7d1016 0x134c24f87d30d4e 0xd04672858b175e 0xf3c1c083d5116a)) (q (w 0x1a2447f83830792 0x23fc1c18381197e 0x134c5b643858d12 0x118c278858a94fb) (w 0x11a40868107091a 0xf541c28e6f0d12 0xe0c1e483cf0702 0x6a083c90f11fe))) (q (q (w 0x1e141b4827502ea 0x3dc27b88051706 0xe0423480d301e2 0xf240838b4f0706) (w 0x134c47f83d5079e 0x15a43a48a8c8037 0x1a24346899d1016 0xb1200dc4d30036)) (q (w 0x207c31d8b6519d6 0x15a43a488f10a6e 0xe1600d88ff0702 0x202c1c2868911d1) (w 0x2db4348868d100a 0xf541e783c90036 0x2304234401b91fe 0x2d3c00d820f0682))))))))) (q (q (q (q (q (q (q (q (w 0xf3c1c083d5020e 0x116447f83830792 0x41e1cf87348037 0x3dc46083491009) (w 0x2b04665420f88b2 0x20144ce8349116a 0xe0423486910d12 0xf241ea83cf0706)) (q (w 0x17fa107c20f11fe 0x96e2ac855304b6 0x83c1c2c9071019 0x99402e8706841f) (w 0x2cc40f9828f051a 0x1f4a02ec19b0e5a 0x1e5447547079a82 0x2036242880c8e93))) (q (q (w 0xe0423480f70709 0x22d634488ff0706 0x20444fe828b130d 0x34c1f98aa10fa6) (w 0x2ebc37b84d308d2 0x6c65383830702 0x23fc1e483d5079e 0x22d44028689041e)) (q (w 0x1c1e4fe87069183 0x167440587a10f55 0x1a7c5d18a8b1812 0x1ef4408867f0962) (w 0x28246a087d30d4e 0x1c1c41f883716ca 0xe0c1c0846901a6 0x1a24107801b194e)))) (q (q (q (w 0x23042c588b5100a 0x23fc1ea83c9079e 0x83e47f868914fa 0xf3c00d8783194d) (w 0x267447f83c907aa 0x83c4ce8ccb041e 0x23fc1ea83cf0792 0xe3425e8e508037)) (q (w 0x1a52107c5b70aee 0x11c467f470791ee 0xf541e483cf0036 0x1cd23c1c81311fe) (w 0x12b418283171c3a 0x13ac6f047a1897e 0x11fe23f89c08f57 0x2cd43cc87a1010d))) (q (q (w 0x205c50485b70d4e 0x207440188151422 0x30c06587f88f43 0x3a407987f8916b) (w 0x1c403687f89183 0x1bc03987f891e3 0x241e5168c8c91ef 0x261e188890f8d86)) (q (w 0xc5c25684bf0e69 0xeb42d44305860a 0x16a637a8b42862f 0x2e8253ec4f309d9) (w 0x3552545c6730616 0x392259ac2710b0a 0x18ec0434b4384e2 0x1c5c41682a51743))))) (q (q (q (q (w 0x16dc6ce87e10fba 0x103c2314baf8ce6 0x1192653c68d0aa6 0x34ba65fc40d081e) (w 0xeb45e94c939926 0x14644b34bd38d1a 0x2c418a82a29997 0x33ae199811499cb)) (q (w 0x35aa69fc31106d5 0x13ac2764d498de6 0x10ac37985129acf 0xd404e83809ad7) (w 0xa2c0588b4a813b 0x295420186e29b6f 0x2b40238a1117ba 0x2d2c0998785004a))) (q (q (w 0x2bfc57383651516 0xcf46db86a70516 0x3a0a012c3110ce6 0x19e44588855017a) (w 0x243e624890e9517 0x7ea57fc0eb08d1 0x22ac53b4bdd867a 0x22ae49b8b390d12)) (q (w 0x2c8e6248b2314a9 0x30ca59cce311271 0x46449c8bb30eee 0x70c45585991172) (w 0x29fc4978e591222 0x37d6648893f0cfa 0x24bc72c85b11221 0x324449f867d14fe)))) (q (q (q (w 0x13ec5548599128a 0x25241f980a08b63 0x385e050894887e7 0x20fa2d8c5b107e5) (w 0x34ac5b38bed08be 0x37d44a2856d04e2 0x24440e189411266 0x24e4648893f1cb2)) (q (w 0x24bc19e86990d12 0x2bf4498867d14fe 0x1a643448e170b62 0x285222fc67d0b62) (w 0x17940e1856d0e16 0x24e44a080748b63 0x24442ce869f0d12 0x2d9441c87e70b62))) (q (q (w 0x252419e8d2b107e 0x251437b89310dda 0x2fb633e845f0de6 0x25145f6856b126d) (w 0x2b6a5f6c45f0de6 0x3bc45c4df584e2 0x37d4199834105a6 0xcdc6ba4df58376)) (q (w 0x34ac6218417067e 0x1ff441d81a50c1e 0x37d42a58ac30fd2 0x179429c89331576) (w 0x35a2499c271126e 0xb5c45c8abb8cc2 0x2b6c07b83330682 0x244413889331272)))))) (q (q (q (q (q (w 0x1a2c539855f0b3a 0x251433e8bed125e 0x252437b89310de6 0x24fa22fc45f0dda) (w 0x312222fc45f1812 0x2fb6538893382da 0x284449c8bb31171 0x24bc41280f701de)) (q (w 0x9c45f681f90d7e 0x117c49e85b70cca 0x24da077ca710d4e 0x25064a080750aee) (w 0x22e4497833b06cd 0x250449c816101ee 0x2fb60ba884c9283 0x1e3c4a04df584ea))) (q (q (w 0x1a9c2db86bf1062 0x3bc48889331bea 0x2bf4498845f127a 0x3be5188a710cca) (w 0x3be0778c0d1289 0x312449c827518b9 0x5b4233884d1172 0x1a84286817502c2)) (q (w 0x192c3438afd1262 0x25140778a3114e2 0x365c3df40ef981a 0xd6c6758a72909b) (w 0x6ec0e18271125e 0x2bf4498821d185a 0x1a8437989450ac2 0x2fca499c45f127a)))) (q (q (q (w 0x1cc6fa82030322 0x30b40dd89331222 0x2cbc2db8561043a 0x19bc35086f3128a) (w 0x2bf4498845f127a 0x282077c0ef127e 0x29c437686990d12 0xfca050c0ef1292)) (q (w 0x2bc2077c9490dda 0x24ce62483f38682 0x1a9c4ff8a131745 0x12f44878aa89283) (w 0x16dc27d816d112e 0x243e077845f127a 0x24bc19e821305d9 0xf5c1ce893917ea))) (q (q (w 0x5dc498821d028e 0x16dc49b866f0abe 0x24fc077845f127a 0x243c48880a10b2e) (w 0x36542128bec8427 0x24fc353821309a6 0x16dc48789110b2e 0x2842af845f127a)) (q (w 0xfca050c93701de 0x2aa4109c4bd0622 0x19bc27d816d112e 0x22e422f893d01de) (w 0x251437983d79156 0x23d41da40a18142 0x20442228bd7053a 0x2da2455cc790e76))))) (q (q (q (q (w 0x193406884691b5e 0x45c2868a7f0c96 0x28463c868b1156 0x24cc49848ab89de) (w 0x13c445c88ab15fa 0x24bc22f893d0cde 0x2c8c55448ab9672 0x19bc26984fb1156)) (q (w 0x22ae0b6845f127a 0x22ac0b684bd112d 0xc041878e44912f 0xd6c0fc88ab8bd6) (w 0x22e62bc833d04e2 0x319247ac5eb1c89 0x3034302490f84de 0x225e44b80ee8c0b))) (q (q (w 0x2d72408c0eb1021 0xe743a58465140a 0x2042488cd2303ea 0x8740a3481181ea) (w 0x214c1ce893f125f 0x2ce446e881108ca 0x1bdc49886ed1292 0x225c1eb86f3128a)) (q (w 0x28622f893d0142 0xa4c59e84411bed 0x1354356823487af 0x11063cb87950eba) (w 0x6ec1ce8aaf05b9 0x1d6a22fc5450a86 0x32a442644d58e92 0x1efc3f58b650386)))) (q (q (q (w 0xcf40e18b668e93 0xcf43a447978ada 0x40407d8b6c9023 0x1f9c52340fb90a6) (w 0x3bc49d410196ca 0x122443940ef95f2 0x12f44c340a18142 0x21ce1a08ada909b)) (q (w 0x28a2050c0a1126d 0x20ac56187db1776 0x1a5a44bc517104a 0x40441c48dd8522) (w 0xdd2080c6e3107e 0x302a1d7c687075e 0x40c0c049318dea 0x834702418186a2))) (q (q (w 0x110622088ea86a3 0x24ea499cac31422 0x2864a38af90142 0xbd433184a10d71) (w 0xc5e346831685eb 0x35ba250c5cf1a2d 0x3c427645cf8d22 0x1acc05046b98d12)) (q (w 0x2b0c50888888143 0x199c5c746b38bca 0x24e65158a8c9113 0x18f4231839d0a85) (w 0x282c4f0493b8872 0x1cf61e3873c927b 0x375218bc58d062d 0x3f416c493f8762))))))) (q (q (q (q (q (q (w 0x1ffa4a2c691053a 0x224c2db814f829e 0x18324a3c66f0aca 0x1584514494994de) (w 0x199c5794987843a 0x24c0b480829417 0x1f6450488fc8107 0x97612e85fe91fb)) (q (w 0x17942b0814f0c1d 0x28ae2bb8460829f 0x28c67318bbf028d 0x10a41d487910f5d) (w 0x2e9c02583f904ea 0x8742a289871b2a 0x1a9c28b85e50ac2 0xfa43b144298b6e))) (q (q (w 0x1afc36084e30e8a 0x20c462184950dc6 0x1a9c3b387171422 0xbac119825289c7) (w 0x37a46b284688467 0x7d42f18cc684a7 0x33b23c8c271034a 0x1194330839d119e)) (q (w 0x38623d7c10308ce 0x233e3428519035e 0x30c24c3c2eb0ec9 0x1a1404f89870146) (w 0x1d9404c8c30813f 0x27c33182ef05e6 0x1a1414a85190d1e 0x774467821e813f)))) (q (q (q (w 0x28e04f80170016 0x1a3c05182951cd9 0x14bc11e82b885e7 0x87a11ec685035e) (w 0x1554179823d1852 0x1a3c00b809f0146 0x309a04fc2950a32 0x28e34281b118b2)) (q (w 0xae410f84491879 0xecc62c85d107a2 0x1a1400481b10a5e 0x230c620889e85e7) (w 0xc7410f43b392d2 0xe5c11e82b90bbe 0xbcc299852f18b2 0x62c0ef83810362))) (q (q (w 0x1a3c2aa85531616 0x27c34282950a32 0x6bc62c823c8317 0x8f634282950a32) (w 0x1a3c0ef8bdf12cd 0x25d2179c2950a32 0x96c296861918de 0xe041e787f906fe)) (q (w 0x1a1428c868f05e6 0x1464051818b013e 0x361a051c8ff052a 0x1e0c3f6418b8d0a) (w 0x1a3c1d88b0885e7 0xc742fa85de8893 0xe5c15c852f001e 0x14641bf803719c2))))) (q (q (q (q (w 0x31bc5a8437f8d0a 0x6c400d87ed0c32 0x1adc1bf85330a5a 0x3b4c0ee823d043e) (w 0xa5434785590aa6 0x28c224809f0d0a 0x1b242ef437f8a32 0x87c33181dd135a)) (q (w 0xae400786b70886 0x14cc2978c59072e 0x1a3c11e83810362 0x112404f8685052a) (w 0x28c1bf83ad0a32 0x6240c78bc0813f 0x1a1428c809f001a 0x163c24389f4813f))) (q (q (w 0x28e04f858d135e 0x2cea0c7c487135d 0xe5c0f5423d8886 0x7ae34281b1001e) (w 0x163c1bfc12b1da1 0x12f435e4553813e 0x6a2acc88f1bb6 0x28c2a983f5128a)) (q (w 0x6e04f854f0762 0xa541fa8e4d1c7d 0x163c64e8ed08147 0x27c47f854f0146) (w 0x270200dc01b0d1e 0x30a41cc40a39c66 0x2dfc18c8b730733 0x1a1414a868f0eca)))) (q (q (q (w 0x230a2a7c01b11fe 0x154e4d989a31766 0x1a146fd8b7316d5 0x177e2728a9e8ba3) (w 0x1742331c0f3183d 0x23fc14a89651852 0x146434781df0aba 0x30ac2e846b78036)) (q (w 0x1b2647f868f1862 0xc645b9831f0731 0x1b2404c82f31902 0xa54347854f0d6e) (w 0x27c2c688ff0d0a 0xbd405443198036 0x198c17940a9888a 0x27c2c6829507ea))) (q (q (w 0x157412e82dc85eb 0xb7617d8c8c84bb 0x268c05482f50255 0xa5428c868f090e) (w 0x246a054c4730d0a 0x3f464e4399890e 0xbd606182f48a9f 0x25a2054c0a90256)) (q (w 0x33417946b7890e 0xbd462646c9818a 0x1a1434783f5126a 0x3b4418c809f0b1e) (w 0x27c2c780a905eb 0x27c2c782f48153 0x1d960ee8dfc85eb 0x15742fd8b210565)))))) (q (q (q (q (q (w 0xbcc0d881eb0eca 0x1464347823d020a 0x163447f8685052a 0x17ee054801b013e) (w 0x24723b2c39b10fd 0x17ec64e47ed8736 0x153e17a854f05ea 0x6c17a8bd71939)) (q (w 0xbcc0ef825c8bf7 0x153c64e823d03d6 0x27c2c6801b05ea 0x146414a86850152) (w 0x214212ec5fb0d1e 0x214655b81f51876 0x153c64e84ef08c9 0x233e12e801b05ea))) (q (q (w 0x133c0d886c90571 0x77c5908dd105e6 0x285c65f855d03ba 0x9741e388cf0df6) (w 0x153c64e823d11fe 0x163c00d831905ea 0x1a14054809f0b1a 0x17ec3478519052a)) (q (w 0xdec1be8cfa8037 0x17cc3fb875d0e1e 0x91c30483e9044a 0x353c6598403091e) (w 0x1b8c1b1869515de 0x1e1c40b88310dca 0x1d9c54a87171422 0xc2c35386670d76)))) (q (q (q (w 0x100c2478b14813f 0x1b9437182470c0e 0x284440f878f06c6 0xfa435d8cb3102a) (w 0xc2c57786a71a9e 0x2a640b8a090cce 0x34fa123c29b1525 0xfbc096425d84de)) (q (w 0x285217ac5cd1a2e 0xc6631d86311b42 0x1afc56b83e91625 0x123c35386671112) (w 0x207c3c786a70d82 0x205450888171412 0x36ac20186670d2a 0x89435f437b8436))) (q (q (w 0xd8a1bec30f06c6 0xfbe19e83111722 0x2e92019c67b0065 0x3dc460454f8d12) (w 0x2760c4809c8abb 0x33ca0c4c4f30d71 0x19cc3ef44f38cea 0x17ee3458c948be7)) (q (w 0x1eaa35cc0f71d95 0x111457f46fb8886 0x1d763488cec8e1f 0x377a2e8c34f0ba1) (w 0x343c1e647ab8ce2 0xbb633a82ec879b 0x30d22e5c5a50b95 0x19cc54247df8cea))))) (q (q (q (q (w 0x22261d68ca68fef 0x1fea07dc68d01f5 0xa2c12247fb8b4e 0x23066d48b1c848b) (w 0x8da467c56b14d5 0x1bc456842378d96 0x225e2b288968d97 0x1e824b2c67313ad)) (q (w 0x1a4422f47a18aea 0x17062c285c088bf 0x279a274c12709d1 0x25624b3c9b30ade) (w 0x36324bac9510ade 0xd1a4c3cdc102b6 0x946314855504a2 0x104a28ec51d1011))) (q (q (w 0x15bc45346298856 0x3c17949d7913e 0x29be24189a494d7 0x2012542c20d1849) (w 0x10de1c08383086e 0x20162cf86f516a9 0x2a4e354848f0d81 0x25e2554cdfb05a9)) (q (w 0xc5450f4aaf9942 0x3d44074a1f8ce6 0x32c1584ad181d6 0x8400f87a495af) (w 0x93459281f311f6 0x66c28b828b0386 0x30e45fd889e803f 0x1c2438183210ebe)))) (q (q (q (w 0x15242a983a712d2 0x1fa441f85270522 0x17bc2f887d90efe 0x2fbc3ba877916ca) (w 0xd2407184e51866 0x1a9c0b083d71186 0x145c1cd843b1366 0x70c32a855f0cea)) (q (w 0x1a7453d86a1134e 0x1bcc6a4891b1542 0x1a4c4be89ab1c2a 0x26ac03a40e38cfe) (w 0x157c33f869314f6 0x26ca190c9370d42 0x246c0e1877d0736 0x29ec350855f0642))) (q (q (w 0x38c4d7867f0d26 0xc0472240e3926e 0x200c65a8ba30802 0x20dc41d826d1412) (w 0x31d44f081c71a8a 0x6ec4598ac112a2 0x8744978c2d073a 0x153c2ce89a716b2)) (q (w 0x25f44d580751346 0x26cc35386f712d2 0x4944d485e50dda 0x1bcc4d789370cfe) (w 0x269c0d58e2680eb 0x1d42af85610d3e 0x4944d486f3135e 0x318a03ac9370cfe)))))))) (q (q (q (q (q (q (q (w 0x1bb437b896902da 0xd0467e88c28643 0x25443c783630666 0x2d6435f81f91062) (w 0x1a9c4d78c09134e 0x230c1fa80e6874f 0xd044a889a718da 0x7ec5ee83dd0666)) (q (w 0x19c419083a71352 0x26bc03a891b04e2 0x1bb437989691366 0x381a03ac9370dee) (w 0x254434389a901c6 0x19fc03a895b0d3a 0x82c4f04075926e 0xc8c12840e3867a))) (q (q (w 0x146434681b10356 0x1a142c68d171b1e 0x9462cc811881cf 0x26a2190c8b91975) (w 0xe9e4f28323890e 0x26a21ebc39b1371 0x127c1eb443b8912 0xf1c6ec84c887af)) (q (w 0x612264c6590c9e 0xe9a2a4c3411466 0xd042ef43a787ae 0x316c1848e5e87af) (w 0x1a722efc4fb144a 0x12244d9470994e2 0x1dfe692876e8efb 0x94c1da8c9b022d)))) (q (q (q (w 0x19143f184691bd2 0x165c3498a230c96 0x3442129c77d111e 0x5b44bd88b110aa) (w 0xd2445cc28b02ee 0x3dc46a893792c6 0x199432586451ad2 0x94c3be888f14e2)) (q (w 0x54438e42538fc6 0x219c2ef896282a3 0x5b40ba80f71162 0x1a845388489111e) (w 0x24b412989b30fc6 0x2bc623889b29467 0x191423382530c85 0x1f8c519864b125a))) (q (q (w 0x1f8c06986469467 0x28cc322864b04a6 0x12441e14253925a 0x235471589e11cc6) (w 0xe744598ac112c6 0x51c1cf85b30376 0x53c5618a11185a 0x267c23082750ffa)) (q (w 0x219a0a3c5170bca 0x31a433a814702ea 0x279c4ee877d111e 0x28944d9855f0b3a) (w 0x29dc34f812513ee 0x13ec3f186891c2a 0x4620a3c253125a 0x9d453444918b3e))))) (q (q (q (q (w 0x28ce2bf8cde8c8f 0x2bce2aa85e313c1 0x358257cc7d90fbd 0x2da449b4aff8c7a) (w 0x1c24325864d0cca 0x51c0f4868914ee 0x1f0c350816111aa 0x34844d947c39366)) (q (w 0xadc2af82fb0322 0x270c144854f056a 0x1e145028ec3058a 0x1f0c5128341026a) (w 0x8ba49bc14709f6 0x277417d85bb00f2 0xfd46408191010a 0xa545948bff003a))) (q (q (w 0x24dc4b180f71c16 0x4d43c2878b0e72 0x22c446a88670682 0x5b40b081750226) (w 0x267c4f880ef14e2 0x1f0c5128c5b04e2 0x216069814709f6 0x258c54580f717fd)) (q (w 0x235443385df0682 0x5b40b081751162 0x1f0c5128c5b04e2 0x214069814709f6) (w 0x289419e88b8810b 0x8be33c84fb0f86 0x177e1a0816111a9 0x219c6f980671a4d)))) (q (q (q (w 0x5840ba8a8b17fe 0x16142ef850d02da 0x9c411789631366 0x13ec3e18a2518b6) (w 0x270a117c085028e 0x23545f885e507ae 0x77c0b0850d13ce 0xb6406180cb0fa6)) (q (w 0x1bdc3458295189a 0x1f0c5128c5b04e2 0x29c4042814709f6 0xefa1ebc22f01de) (w 0x26cc6348067084a 0x1194604855f073a 0x16c44e189e70a9e 0x28145618ec30f3e))) (q (q (w 0x235443387850f12 0x14340b0817506d2 0x2140a38c5b04e2 0x258c19e822f01de) (w 0x1f0c27d8a2507ae 0x3be2f28748810b 0x51e0e185e50201 0x2a5439680b50489)) (q (w 0x1de43f487510eea 0x2143be888e816b 0x8be2b68bf6810b 0x2c7a1ebc4871365) (w 0x96c69783c70012 0x9bc68045b18a32 0x1ce617d89948bbf 0x1df607a80eb0fa5)))))) (q (q (q (q (q (w 0xa5406580c31c7d 0x22e63258c368f87 0x21449bcaf713a1 0x28624cfc3d713f2) (w 0x65c3ef4a19852a 0x2a2e37c8aa094e3 0x1aaa584c2751a7d 0x1aae1808337188a)) (q (w 0x6fe2f481bf0a89 0x17a618082910265 0x1782140c2811d5d 0x19f412845e1881a) (w 0x546325815084a3 0xfbe33884bd07dd 0x2b9a585ce450d79 0x34b44de4b13897a))) (q (q (w 0x2c76337830f04d2 0xeb458fc4ef17e9 0x331468a82c89647 0x2d9419e81c30ae2) (w 0x13c0f34b25903e 0x2cbe19d8b4c83cf 0x2ce614c80c302a9 0x2cee4d184811369)) (q (w 0x2cf605e83151b25 0x3a125aacb730141 0x2d7605e828b0612 0x2d9e26084c719fd) (w 0x4021f1c3e316c1 0xc6619e81c30632 0x62a5b0c4891345 0xba20c5c5190b1a)))) (q (q (q (w 0xba635782910686 0x31321a1c6f1159d 0x10ba329c64b0ca6 0x1b8c20187350e02) (w 0x12244d346af93fa 0x2dae49f82f2959f 0x23725bfcbf90469 0x5dc4d248dd8526)) (q (w 0x3b2441089a308de 0x1bd4350859f1262 0x3a8c44f4821935e 0xdcc199816b1656) (w 0x19dc130801f05f6 0xdce48d81c303e2 0xdcc5408e9114f5 0x24c44d4869302ee))) (q (q (w 0x16644d3859f0abe 0x20844a886f50d42 0x1e6c1d44373935e 0x55408982ba9043) (w 0x256c14a836d06de 0x30c1794b8f8d16 0x12144e64b919b0a 0x21f423a8a7a974f)) (q (w 0x2eee37a867f0d26 0x2f2c5e0c475137d 0x2eec44580a1174e 0x9da5d3c3730142) (w 0x8943d482e300ca 0x2d400f81f30b4a 0x159c6b881f1049a 0x1960e1828b0336))))) (q (q (q (q (w 0x19205ac0b71cd1 0x16644d489a70cee 0x121443e40658b26 0x9de1b98e9483e3) (w 0xb8e48d819b19c9 0xd7453f806512a1 0x1bd435083251236 0x7cc60281109777)) (q (w 0x1db43b787510e52 0x5e444f8ab705c6 0xb8e48d819b02e2 0x254417184851349) (w 0x191432680b71cd2 0x157c2cc89a71776 0x1bd449886a11352 0xb8e1b983251236))) (q (q (w 0x2c450f80d70efd 0x5e444f88c3156e 0x59e145817102ce 0x246c1ae80651905) (w 0xb8c4d984751346 0xb044a84065864a 0x19617189b300ca 0x21f20bcc4751239)) (q (w 0x29e2032c37300ca 0x28413b86f50cfe 0x9de4d7806580ca 0x296052877713fd) (w 0x2cf418a84bd15c5 0x122c44542c18cda 0x41407e82f285c7 0x206640c8a0a8eff)))) (q (q (q (w 0xb4a53cc4731141 0x4aa026c04f009a 0x13744614ae382ee 0x1a603480a0967b) (w 0x282c5ddc2290545 0xd2c39a4a0b8626 0xe6c4da4bdd868a 0x2fb6241888097bf)) (q (w 0x26945f7c4711369 0x2fe6244895097ef 0x1a1c1a38be30b61 0x1bcc2c785190cfa) (w 0x28b46a743479922 0x2c144aa45b19c92 0x17fc1068a0297f7 0x30162468b0697ff))) (q (q (w 0x202605cd3b10fd 0x12244d24c258dda 0x30c61cb800e9853 0x2592619c08513a1) (w 0x38342aa4c358d4e 0x1ac324811512fe 0x1ae0eb85970d0e 0x1ac72586f717f5)) (q (w 0x25fe33d8124822b 0x21d261bc06b17f5 0x224c427817517f2 0xc2c65a882d1006) (w 0x292433f82530142 0x7a43438539191e 0x30244ab89510b2e 0x257c08a894b186e))))))) (q (q (q (q (w 0x132c36c406b80d6 0x30de5d280a0822b 0x226261ec47112a1 0x311625e8c4382da) (w 0x15e4622870d1975 0x258c2db86751226 0x31ea386c957093e 0x1e3c3ed836317c2)) (q (w 0x311465d88311056 0x2f2c4a5834104e2 0x258c4ab89130af2 0x2f8638680ab093e) (w 0x28466889031561 0x258c45d870d17c2 0x255c27d849f02c2 0x2fe443a891312be))) (q (q (w 0x1ac61e895316be 0xa9a386cbfb1812 0x20ac38b87db19b2 0x246c65a838d1062) (w 0x19bc2db8a730abe 0x2fee238891a97c3 0x2d2445b4c45923a 0x16dc3538c650b62)) (q (w 0x240c1858be10c9a 0x2da432185ce9693 0x5d43f88b49123a 0x1ac5f0864b0c9a) (w 0x190e386830b1206 0x190c05e816d1129 0x190e035890310e2 0x21f25a4cbd100e9)))) (q (q (q (w 0x64417d8b4917a2 0xa5433f8b29056a 0x307c3c14b498142 0xa5406580c30aba) (w 0x1f6c319852097c3 0x206c6ed882b097a 0xe3435389890ab2 0x1aec5f0887d10fe)) (q (w 0x2ac33f866f0b6e 0x262618787608ab3 0x32c06186630f05 0x157c5a485591c5a) (w 0x28433f82950d3e 0x1ac60486870c86 0x5dc72745598e1a 0x2d26238889e8c87))) (q (q (w 0x190e71685590c85 0x66c41487dd0f6d 0x31244c880a09893 0x58407b8b411b9a) (w 0x245443b896b0af2 0x190c2db806b1812 0x21a22acc70d0ab2 0xe34624864382e2)) (q (w 0x157c0bb887110fa 0x1bdc62786a10142 0x1ac38685b70ab2 0x2da423889b68ab3) (w 0x1a744d3864b0c9a 0x13ec3438e570dee 0x5b44524c5b9106 0x18bb))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,1108007568822427783),(2,1396151622304178198),(3,421964425521710937570674693505602948218884),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,127008962437301),(15,287233524986002379870711488553),(18,4612163435725708501021),(21,126033025614159698469126149),(24,108312164221061),(25,139104664338552),(31,436884902009806879),(32,10846928735012546469897),(33,108202698242201282962071559),(34,108202698242201285311119367),(38,104465886683271),(43,75264155684703895750516887),(46,3434717673673645988339221014867557638708862996),(50,1121528811319328840),(52,633901773896662832674883518516),(53,1121528264114118710),(58,1121520012541624372),(63,262466260059102798556430442500),(64,1153060607929049303),(65,4219246330294658315468693994274948),(66,138555177050236),(67,14020088513050473963580),(68,114852565098911132782436397),(69,4422080338314117699579800034803847),(70,8892371093253319286929),(75,1121523313090568342),(77,140754200461543),(78,896314743211597958),(79,93394131796240165501386805),(80,1474612),(81,136353804386424),(82,4612109387032487518233),(83,1945623766286172220),(84,933444573017611153723598815285),(89,122105677222671446914342965),(90,3800484172986658922521),(96,8264848494286016135264),(104,98966516703367),(111,12886237208),(113,549499632041295927),(115,596759038729724023150615118005),(119,4169428086949476229161),(124,9150409306713055330424),(125,8523395679379462021252),(128,36876296250373396186456102),(131,3991987215781190081523141789265487285484634156),(133,963870386419851397),(138,9445872506202488275101),(140,9187577559523157352663),(144,9187518998431061581977),(145,1270082716897075218),(146,136905574113449),(147,548888),(148,10201538584),(149,1245305),(150,1139543212379906212),(151,292764215905853462),(153,2398355985748178911254),(154,1441187619047546897),(155,999917328669024391),(159,74960115971417532077940758),(161,604183654621506695799506124948),(163,36876406930837838443765801),(164,8412679160296561352741),(165,761198506106298407),(166,13208620920043196964965),(167,35063018219430295808540720),(168,9076901592632542290126),(169,2031641),(170,1121499673456427156),(177,30527775260717240165933085),(179,4564020051620583157837991925587993),(188,117659018788889),(191,37782732189509659102978096),(192,9076798001592829141151),(193,13691822245),(194,175926223011871),(195,9335137996365679403184),(196,1121516718168203417),(197,1085494519158710445),(198,80273342496889),(199,16107118704),(209,51181200588555842052574401777100816388),(210,111225344864159681416273961),(217,810742502202318980),(218,1026919682631073957),(219,1026915284316102788),(220,1026919682631049348),(223,108203030288100962167283753),(226,2150190453584585897409895756611588),(227,36876296250373398803701807),(229,14056968487099469283378),(230,262474118076930293647676858374),(236,8560329705974398263431),(240,819750800968704134),(241,31435871632023758280400904),(242,1035923583082487942),(243,1035927981531652233),(245,76473007717344430653874309),(247,1855518784765788208),(248,10201342024),(252,37783101282017120587538480),(253,37783101291024319976538160),(261,210560839303228),(263,309519165702320280649999818772),(264,139103322169496),(265,563013729458053149),(266,4501550553319099662398),(268,6247586343998958740120056403238932),(269,563016481257619518),(270,13245325257006199382081),(271,102266259734690),(275,107598678058756990325727277),(279,13577312604388663361577),(280,1153060604975915181),(281,105016045478050),(282,1720442135448969310),(283,636377653311096785366848798888),(285,3969690555134157295794631275832247299990831150),(286,76473634987712128990503090),(287,1387144422915194909),(290,886454532439467932373360123908),(291,860288146155643045),(294,10957829906074121445417),(295,2150173131189928875084353894891550),(296,1121528813736173783),(297,9298280544162104180776),(298,131957436039345),(301,74357793388417197140459718),(302,11806479192864413949969),(306,14610330271413866733609),(309,13429788191944442880044),(315,136902150586440),(320,1085469776657268881),(323,4612149924926826389545),(335,837769598330101906),(337,1387141674136010772),(342,14130714927699797540944),(344,103366241058964),(349,1107989974220185750),(351,63477898210887006263669869452288516147),(352,4612235524106072006685),(358,7181353014),(361,104465886920854),(365,1693419988130340967),(366,1441255792191217705),(367,136905574121687),(369,131951596871792),(371,968378385771675798),(372,1878034033922203674),(374,13134568226422474448969),(377,131951194325124),(378,9335151512112766689501),(379,14020088513050473570349),(386,309517049787010571166800003101),(395,1085494519158989007),(396,36574064795469739094106153),(400,63140865380790449560989134772614053929),(401,15436030054),(402,136905372475561),(403,1031424932129906845),(406,7084410015749225414812),(407,18445188631978360631351094354817597470),(408,118208708272223),(412,34155880939180379420876841),(417,9335137992517187403981),(419,623997043955529879291038122152),(422,16644243480),(424,70126110063690805383864486),(425,860288145685758111),(426,77380587552798587014054061),(427,105565935550622),(429,37783101322570960462135344),(441,1121502420355907656),(442,9187550532977523703905),(443,32039854985041848588976134),(444,1612350795985772611),(445,20771641883031961537770422966644359228),(446,940931148534693700615275003949),(447,2031768),(448,896305396087570564),(449,950348591616016516),(450,83572682702980),(453,266401423530833523479219857332663364526229284976967724),(455,8458398706495535807934369781587988),(458,11953940561512800755716),(460,11275280424),(461,2072663),(463,13208377720165357969481),(466,108203030288100962368938063),(467,139103657795686),(468,12027664488512367419398),(469,12027736550504854511622),(471,1121527164670107745),(473,7084261378815888646216),(474,126457663250566),(480,1135039063399170237),(481,279807395833728110513388732462),(482,15053020595190753755202),(484,923326993851793540),(486,4612194981814492127285),(487,932334193106534532),(489,11363757363134139375652),(490,986377388634980484),(491,16912449657),(492,1040432131183337631),(494,4612194981816908087344),(495,933444573054567718107344601165),(497,14020088513050675093573),(498,3969690555134157295794631275832246199942234148),(501,77380587593326032837787810),(503,562985691240595485),(505,4612208486566060326943),(506,1031424932129742981),(509,13577312602189103489072),(510,262460819745340580137078677510),(512,13577312604388730724423),(527,279807698175895012606894129200),(529,131947905556497),(531,111225344864159682556985361),(532,20771479601470700164811745173464219713),(535,2271899778577775274351287710793772),(539,64985740238497216365363254),(541,15435874329),(544,285879038595004440879550291984990936304984975586426946),(547,115460976102887664130965566),(548,8560329705974398378119),(553,111225344864159682557190192),(557,126459139006569),(559,7261635009754919340917610303512674),(560,111225344864159680946511889),(562,122060220711062),(565,1261023840260243464),(566,70126220933327874010955926),(572,10201342039),(575,136353804124185),(584,9187577559522687508649),(586,210015110414430),(587,126035018123768025208995866),(589,74357203016031898994720918),(590,9187491976835109216406),(591,139104932864215),(592,9003096602489420095684),(593,1139530566855147724),(609,140754200477877),(610,12885426201),(612,1130529965207118029),(614,9335174030109158318237),(616,633901470742785174533660311745),(618,3991983132392807325053002493891056829720805420),(621,12986944727638283509791),(623,262472003526792244406432153644),(625,51343966925628170535061760270892761132),(628,6287759921559154501413065342492678),(630,1108007568822427798),(633,1603340298196131913),(634,74357424376962979915284614),(636,9335137994716412084412),(640,16644751446),(643,9335178535359395651772),(644,1139547611433148648),(648,136904768790711),(654,1022575348967339911848835563557),(658,107598714970261185723138084),(659,13134550210374361489413),(661,111225344864159680141066285),(664,8892375604549394137252),(666,1787965339506745350),(667,1720442135448969278),(675,4464634542225271103526),(676,549490835948273695),(679,136904768676021),(681,14094447497078542762049),(683,1071984270166769830),(684,5050914272351890598684903894073368),(685,1031423831812808851),(686,824242854582845526),(708,136904567087273),(709,1008926177124515936),(721,1396149973305188390),(724,1121531563320582337),(726,1720442134777831503),(727,277331515939669825596911108140),(728,37783433354935644885262384),(729,210014103412795),(736,65804249997893968256935446047940362281),(739,13429734148748914294828),(740,105563317608512),(741,37480722248663321169739820),(743,999917328870596761),(744,8449478085502700003490),(746,8781690632659889864870),(749,1387144423049437213),(750,1080994217999302828),(751,31434469665955660219686920),(752,5192920853160968408155732638793927),(755,1441187617906696221),(756,4611978786491987320854),(761,1711436585125765173),(764,77380144848956864553672879),(765,9187347844052699832470),(766,131957436235982),(767,131957436039342),(768,131407076245678),(770,75264524615064727682490518),(776,15385134060406557040690),(781,1035947775090065607),(783,12214804534),(784,636377351706831180215142916232),(785,16644489270),(786,119988322814690197361541124),(788,72846562295392469364818062),(790,37783433390988081605623868),(793,37782916805584028181168148),(801,1013416029231218712),(803,1441214007528054801),(809,7785390790851347792020),(815,124807187701924),(817,1040432131183157383),(843,2150098843603716459575852614696964),(848,17181909224),(849,1335320),(853,4612208495362153340976),(855,4259612494375747470105333765986047986839797804),(856,105563317411904),(857,15237519568823499931710),(859,12885893184),(860,9187523502031695700121),(865,1711436585126035516),(866,4612235516959112183837),(867,2535581006341135292622127065735221),(868,1080963426908545158),(869,76473450434700799683182664),(876,1153060608667254972),(878,1387141674538803225),(879,1153060609405583580),(880,11806425149670295044137),(887,14020088509751603486811),(893,1108009218089869447),(894,1751936540138848260),(895,36574286156377732082294813),(896,1720442135448633391),(897,1787965337157812228),(898,1121526065091354820),(899,4612231017761222754396),(900,1153058410314301492),(901,13208364209916566986790),(902,1121528264114225206),(903,1108003719121936531),(904,126035128903311657187844116),(905,1121523314164293729),(906,3514653),(907,3547445),(908,105563317526592),(909,1022632168259496368033604354070),(910,134705074331846),(911,122060220588179),(912,3252503),(913,9335115478367811158180),(915,3449113),(916,3514649),(918,11363649242107862130708),(919,1044931881915957381),(920,11843224059474545426452),(921,139104932782273),(922,262470492037476332793191841836),(923,3547421),(924,6973414259195776606270),(925,968374535467376775),(926,123160269267102),(927,3252517),(928,1153060608667254963),(929,11274616857),(930,1819512527936544812),(931,3252519),(932,4058747622507218919465),(935,3449129),(936,3481897),(937,9445872508951535780027),(938,3547433),(939,124826092160020613624643610),(940,139104932995301),(941,1783483730447679532),(942,7932955736241568268447),(943,1819512527466643500),(944,1842030525603495980),(945,14942340130748496445506),(946,139102583455768),(948,6247591279737933690714596791722004),(949,12885696576),(952,115154169283443240294711316),(953,819741997962616886),(955,3137847),(957,139104932995303),(958,9298127371192272715900),(959,1080982120351064196),(960,15532708012996233412658),(961,80273342496881),(967,3547457),(968,4103740051730515715796663179857884052315250696),(970,3252551),(971,4169428083101386858537),(972,13909394532861196697679),(973,3318087),(974,1031424932129833108),(975,3449161),(976,933444573017660715312148398109),(977,11806208975238779445265),(978,257522057164172478927826354196),(979,1121499673590669445),(980,1396146124611772457),(981,208915598770267),(982,1026900988382969956),(983,59487942833847847839469779504709042279),(985,3416405),(986,3449173),(987,15643401961846073491485),(988,3514709),(990,1396149973036736534),(991,13208364209366676987945),(992,136905372795105),(993,74356280534699279129976981),(994,729663412976517192),(995,1441187618913329169),(996,864771401797632064),(998,1715924790651093072),(1000,3514721),(1001,1134987379439861884),(1004,3416421),(1005,3449189),(1006,3481957),(1007,13134550210374361751588),(1009,16913186940),(1011,3449191),(1012,3481959),(1014,139102583586856),(1015,864795044384989340),(1016,756683909819277361),(1019,11363757328498919055401),(1020,963850593599782998),(1021,33854018585804027250196524),(1024,18777597050391179784777627252096688132),(1025,3481969),(1026,9187586566719794487465),(1028,15237560107816880586802),(1029,1035908187637710950),(1030,684627416702812257),(1031,1008886589873487968),(1032,4058747622507420246057),(1033,80273342496840),(1036,4612231017761222754364),(1037,604170053135926692917126078488),(1040,14942250052158476574726),(1041,1013402279430389790),(1043,15790975927630359339028),(1044,107598382910851808959569961),(1047,4501428928087922745382),(1049,3137893),(1050,126034354072493372836585513),(1057,123705326010384),(1059,1445724207446810686),(1060,4464634540573453582367),(1062,4612194984563271082013),(1064,732933045890356351110408904742),(1065,8523395679379461947524),(1066,1134992872366907445),(1072,2150158270771006118243477641109550),(1078,1720443784716410974),(1079,210014103363639),(1081,4612194981814492069919),(1084,11806479219254303899693),(1085,125352446599209),(1092,8560329705974398599375),(1096,84114653020176),(1097,111225787599526599590420497),(1099,943345372842998735326683996233),(1109,2535581008456939921856173227614254),(1113,968382783818088601),(1114,7896021699202881994838),(1116,116010624778388),(1120,9076897063191639670932),(1126,74357424422001724364054665),(1127,15237519568272670400574),(1131,1121522765482082451),(1132,4169428084750654242847),(1133,1711436584387518493),(1134,262463237633895815541051154436),(1135,77380587620358628872519861),(1136,419247152002633912475140212974032112369668),(1137,307042076661112988414421516332),(1138,73752887527039391577047177),(1139,3456759802610970310560007358970267057571020804),(1140,1117012568181407864),(1141,7261909808262209505806627541467208),(1142,77380587620352029118341288),(1144,7895895594564756512854),(1146,2535581008456939921856172757729324),(1147,7895967656007152246870),(1148,106109314777112),(1149,93393320049403090404974596),(1150,126035128867289459990233148),(1151,163),(1152,626467786025566779028117192836),(1153,4612194980714980483113),(1154,287233222680611878381157646344),(1155,1715933584797696041),(1156,33249297426094277888819238),(1157,864780748451790980),(1158,4612208498112744398893),(1159,4612077867331848757265),(1160,302206466937805720125092042900195741319176),(1164,562985691106377757),(1171,13208422760010325221414),(1175,4612194981816908169281),(1176,136905372786881),(1177,37726271155449504382122829621900411479132369125442),(1178,9150409303414520447096),(1179,16913268860),(1180,36574286196931572561330238),(1181,886439425257561279649062641747),(1182,115463853249954483406299158),(1183,1040449725516660871),(1184,37783101282033065653624863),(1185,15237519568823500128294),(1186,118209782268051),(1187,309519165776233364882236907537),(1188,13245271212161739063376),(1190,1121528813736091831),(1191,4612194980714644938793),(1197,140754199961781),(1198,8782570580117619737042018246213673),(1202,4612235516959917514783),(1203,1135033558257049705),(1210,1035927977974374454),(1215,139104932913321),(1217,76473782561666368001384636),(1219,1013408882405654549),(1220,123617277219031559224901678),(1221,633901773896676373164203933905),(1223,8855301951524279926928),(1224,616563055420211393316076634262),(1225,17614319690372888063741565640026431525),(1226,4464634540573453697084),(1228,4464634540573453680671),(1230,1116972980930379896),(1231,2064508),(1232,15053020599040051101762),(1238,74357830281905344559308966),(1246,114852565098911131977130029),(1253,89464680084040120937947153),(1259,1035913684323213340),(1264,1720442135247331383),(1268,309519165813126866773886803997),(1269,111225344855152482161532945),(1271,93091014645392451370721300),(1273,51177428023221085793878941840464576518),(1277,1441187618913443871),(1278,210015110283326),(1279,1720443783440949279),(1280,3023205),(1281,604186074354943536044875022504),(1282,3383607),(1283,1720443783642275871),(1284,3416445),(1285,114859316620755654112813076),(1286,11474343244840013709350),(1287,11275083816),(1288,3383679),(1289,3137917),(1290,1396151622304153638),(1291,138003139313814),(1292,968374537346662550),(1293,77380144848943670346776751),(1294,2535603292889062664220725840937040),(1295,11363757328498918924313),(1296,34155954825241364089143327),(1297,134702322122872),(1298,1157562001754161216),(1299,77380587570808036982833302),(1300,13208364209916567396422),(1301,111225344864158031679070225),(1302,3121473),(1303,106113140523038),(1304,34155954888307702462160927),(1305,89464237222577361335427080),(1306,3121461),(1307,111225640025578959729721392),(1308,84119082500126),(1309,1013415479542808606),(1310,1878069771674361916),(1311,2629941),(1312,250083535267882063511752671273),(1313,19647332235247981995261972),(1314,1724931989905834064),(1315,886458763938104537795170590758),(1316,139104933036257),(1317,13134545706772720951337),(1318,210015110414398),(1319,257522056057354327554863267881),(1320,1139511323186667673),(1321,1720442134173589559),(1322,1720443783441031223),(1323,3137857),(1324,12544330956260445290516),(1325,226503757905968),(1326,14020088509751603241019),(1327,549499632041312304),(1328,106113139982364),(1329,4612194981816908087334),(1330,2629943),(1331,135802303979668),(1332,175926222970928),(1333,8855419053362740609158),(1334,1720437186572705854),(1335,15033376840),(1336,107598235323386771469082665),(1337,136905574121655),(1338,9445872508951536042172),(1339,140754200461527),(1340,117658214146076),(1341,1153055653079203912),(1342,1108005919286091926),(1343,140754200461495),(1344,134698228056116),(1345,139100368904339),(1346,1135012671898640540),(1347,3088693),(1348,13208364209366677250121),(1349,76171514195257415664402613),(1350,1720437186975481918),(1351,616568497541970713639300284513),(1352,756688852722368540),(1353,14020088509750731038780),(1354,3416373),(1355,9445872508950931939516),(1356,1396180210076278806),(1357,8855464059666629992472),(1358,945894395627069972385255710814),(1359,495447640419844144),(1360,140754200223925),(1361,34155880939183128199897108),(1362,126455112474729),(1363,1134990675491397656),(1364,74356059173768746019111074),(1365,1013427574170894400),(1366,963854439339966528),(1367,136353804714048),(1368,86321931223104),(1369,76473782561672966145056988),(1370,84119082221596),(1371,83572547723273),(1372,3449209),(1373,9076811512390771531929),(1374,36574286156377732552253471),(1375,4464634540573453697072),(1376,1013428126947205273),(1377,3383655),(1378,13171443699621292458022),(1379,210013231210558),(1380,116010759012502),(1381,210013029646387),(1382,1720513060794449982),(1383,15301640217),(1384,8265109703064537825376),(1385,139104932864183),(1386,9335178538108174377117),(1387,846776246755074181),(1388,9335137996365948010660),(1389,4612194981814492184624),(1390,7748821399743472791143216371433527),(1391,170978420703292),(1392,1076411992350638128),(1393,15101075577),(1394,309521886338902304169849552916),(1395,4612208486566060326967),(1396,4279937392065435312148),(1397,175926222905385),(1398,1391681012119601212),(1399,1711436585662906428),(1400,16912449623),(1401,7748489605220487460358429744832567),(1402,14362091606),(1403,16912449633),(1404,15385052987366927048740),(1405,309520072064607569498224345126),(1406,136904768757953),(1407,15827828887231570411540),(1408,562985691240636454),(1409,257509664014224383754369138696),(1410,12214607926),(1411,10201341976),(1412,11806479219254303629329),(1413,517249969382001810154369715882618668826668),(1414,74357940741665912788271252),(1415,292764215704682534),(1416,122060220711091),(1417,4612208471722317766685),(1418,2271904730338006202848682145497134),(1419,4501428926438655279142),(1420,881448370989392170525762625604),(1421,3911083585281550499844),(1422,4612235513111626752041),(1423,8302003220901925413017),(1424,1139514621721690274),(1425,8523409190181364228249),(1426,933473892936810283072366239785),(1427,15385147574505182167100),(1428,1121496924677243028),(1429,1396149973036736550),(1430,139104932995287),(1431,299616552525263421529078882321),(1432,89464348029142593159110694),(1433,89464680070535919931039782),(1434,34156213124698790678741033),(1435,1396151622304178214),(1436,1121499673456222355),(1437,15034138710),(1438,86867928932424),(1439,107598124629397786098835497),(1440,125357211033664),(1441,96718677764131257546350633),(1442,8855464076159572877366),(1443,4612100385331260874790),(1444,10469695516),(1445,35061247124809994111172628),(1446,36574286196931570010931217),(1447,981897982155882520),(1448,136349240836228),(1449,98966515687445),(1450,869298643609600052),(1451,14056941452306491670548),(1452,1080989263283986504),(1453,10920940888539839766533),(1454,35061247124807245332086813),(1455,125356539945014),(1456,14362001433),(1457,1098981675453816996),(1458,3547447),(1459,9335065932723589333078),(1460,70427862038360383542329497),(1461,72544072541029182968316036),(1462,74357129229031411410845828),(1463,63145550647122476797166260155119796292),(1464,131956697014313),(1465,869298644079460514),(1466,851279847053607069),(1467,131956697145449),(1468,626467786025566779028117192851),(1469,11363487112520941248532),(1470,1026907584580100126),(1471,115465624150917801633890374),(1472,1387137825643986969),(1473,1860038327513047062),(1474,79172421296209),(1475,13577312602188096593959),(1476,9335097462319832473764),(1477,93695551328666361425813529),(1478,126034501659974902867107860),(1479,1121502422369738905),(1480,4949502223425314807096729626787972),(1481,131956831363177),(1482,819740900598718518),(1483,1121531010141839510),(1484,89464237222577360865640456),(1485,1108003719926767639),(1486,229256563433501),(1487,11437274089915827929119),(1488,14020088508101865996339),(1489,14020088513050473963612),(1490,136905708339381),(1491,1121502417604116532),(1492,11474397264393022095380),(1493,1445689568937689110),(1494,2398355982998929981462),(1495,37783101291044111051563044),(1496,34156213156235533949059120),(1497,1720443782971269151),(1498,9187334333253817720985),(1499,107598678076773038303895588),(1500,125352446664809),(1501,11363685274753373151252),(1502,2150128559605231334346751075393563),(1503,3137895),(1504,131955757547545),(1505,1121530463808970977),(1506,105565935476894),(1507,1121523316177813670),(1508,1121530462735098049),(1509,1121520016703365301),(1510,3121509),(1511,13171538285660035973180),(1512,4612194980715517411364),(1513,1040455223410835663),(1514,1108009218089869510),(1515,118210789040275),(1516,9150553435095270719608),(1517,2398346975800010866710),(1518,262470492037476332793527369759),(1519,139103255052384),(1520,69822218406311467728904278),(1521,131957435981998),(1522,33551491928950896100589612),(1523,210013029621815),(1524,1026920778719633462),(1525,34714098371530974360876913147404806476809793323014),(1526,123155503849496),(1527,123159664394313),(1528,122060220457095),(1529,287236245327382478658266857508),(1530,999917328065290393),(1531,15034138720),(1532,12214255641),(1533,11275001896),(1534,563016481458937918),(1535,40546322241551484486557595976487829672),(1536,122060220211335),(1537,1400686561704026167),(1538,10201342025),(1539,136905708314793),(1540,16711999717),(1541,117657945514070),(1542,136905372786913),(1543,1139510222534189209),(1544,37783396443449041405517855),(1545,126451958226985),(1546,9445872513900143747260),(1547,37783396497497735163265053),(1548,2535588436701712380478071385751581),(1549,386578382959305066761281567924922548912145),(1550,1080989266169765993),(1551,1040432131183132807),(1552,864796144500588702),(1553,14020088513050674954269),(1554,1139547610023682263),(1555,1031423832416747653),(1556,15033171993),(1557,1107986125795221654),(1558,13208364209916567396390),(1559,1040435979809603759),(1560,1031444175261311109),(1561,138555176222816),(1562,563009331411722271),(1563,136905708339252),(1564,14610384314611744227394),(1565,1080943079768596521),(1566,12214526006),(1567,4612077867333123825693),(1568,562997786539450397),(1569,1013409981984587804),(1570,14362673192),(1571,1139532208202645532),(1572,309517654655852331993401729053),(1573,14020088513050675208252),(1574,74357940782199410422628500),(1575,1121520015226888373),(1576,89464347903048400192700433),(1577,85772108734599),(1578,1121500773102297223),(1579,1720497661390233703),(1580,9003056068993060470933),(1581,5050891988524489403412245893644312),(1582,1026944420367073308),(1583,9297978754048064987190),(1584,9298194926832661831741),(1585,1134992872836702269),(1587,131949516365865),(1589,1121499673590669476),(1590,1121500773102297238),(1592,138553766912117),(1593,9445818456959444811983),(1595,1135032458745421929),(1597,107599010140684363212816420),(1598,945894393044345653132953894950),(1599,4611978786491718869014),(1600,1098981675319574661),(1601,1139547611097530583),(1602,14647012062339038109700),(1603,14905446628855839596585),(1604,1004371444501381182),(1605,16643981409),(1606,1441214007528095785),(1608,140754200355045),(1609,609136625549358428175966994583),(1611,968380035039142047),(1612,1117018059497611305),(1614,1753209),(1615,210021687181374),(1617,108202698242201285109932073),(1618,2031713),(1621,136350716928040),(1622,262463237744585288282276012038),(1623,107599010140684363347304516),(1624,11806208975238309740589),(1625,1711506404651393084),(1626,1711436585461653564),(1627,968387732626989206),(1628,14020088509750529499195),(1629,1711436585461653596),(1630,210014908588079),(1632,11474338740137988890665),(1633,1139542110049312935),(1634,113945095885355380191453225),(1636,13208337187768711176199),(1637,8560329707622524969126),(1638,544997684567384131),(1639,107598678076773038438522948),(1641,4280126567442128027684),(1642,3991983132392807325053001755931206494487461892),(1643,210013029670971),(1645,175934544551998),(1646,175930249584699),(1649,9076870068535266394247),(1651,9076766458802244731033),(1652,89464348029139843910148101),(1655,118207567093831),(1656,2353039321721917269672125079879748),(1658,210014103388219),(1659,309519164374105167747145441300),(1660,12064648055249806393410),(1664,31434469665959508711882760),(1665,135802303979684),(1666,549490835948290108),(1667,9150553435095270621214),(1668,126457663250599),(1669,63145550647122476612680803369643114532),(1670,35062317049478168128692244),(1673,886432171444096440866301599782),(1674,122060219670551),(1675,9003096605238333579460),(1676,5050884550002666913483924413153438),(1677,11437445230550093045801),(1678,2941239),(1679,1616826354777866278),(1680,257513593465923049908695498769),(1681,31133566412661804285370376),(1684,1135007168165814326),(1685,1720443784716410942),(1687,609136625549358428175966994566),(1688,495449289687171103),(1689,31132238211059700178690070),(1690,106113140523036),(1691,93699942342885263777652774),(1692,25233924200),(1694,14905446628856175190060),(1696,139104933036225),(1697,107599010100150317097787465),(1699,11437274089915626545177),(1700,136905372770529),(1701,11437445232199360462895),(1702,13208337187768711651407),(1703,14020088513050138124341),(1704,13134545706773056495657),(1705,309520072839564499570479824976),(1706,279807698175895001061485166640),(1707,1135026966690889852),(1708,9445872513900143747292),(1709,63473172402018691619650015179443634207),(1710,869278847164915733),(1711,981897982156013608),(1713,7707625167042290613445144036737044),(1715,1108009218089869462),(1716,9076811512392851906713),(1717,9187564039927511089359),(1718,107603142224867673034735684),(1720,3984960646211910934569),(1721,139104933036273),(1722,309519165997544756919495245870),(1723,126458804101254),(1724,9076834030390988685446),(1725,107598678076773038438522916),(1726,14093821435703349223455),(1727,84122571825161),(1728,2150170654704944627616125928456236),(1729,1157531219254345876),(1730,73752887527039391577047172),(1732,304565289076457720656460890156),(1733,1121528813467394229),(1736,1121527164602982497),(1740,1031423832416821381),(1741,122113314206249757130080309),(1742,107598678099293235598630948),(1743,7896134314484615553175),(1745,6198808639032118452264),(1746,1396151622304153622),(1747,1008905282778824725),(1749,563016480854884414),(1750,4612208471721982025757),(1752,1441249191900184631),(1753,1616828004045307942),(1754,1441187618577842207),(1755,287221736446443472858439196697),(1756,11363757332347545362452),(1757,1697908740726382630),(1758,175926222913567),(1759,1080962876816883733),(1760,98966516727829),(1761,15089914069593136472110),(1762,563013729458307101),(1763,1026904284635504661),(1764,93091568047714663261249556),(1765,2150190453584401461496005454520324),(1766,123705326305308),(1767,1031427681043259561),(1769,981890832041975954),(1771,436884901539864605),(1772,138003609215111),(1774,206716307046501),(1776,1108007568553951367),(1777,238048629997616),(1778,2924853),(1779,61150735087880607393324618455609393197),(1780,1108003719927685270),(1781,11363649248705133297709),(1782,8227792849608137695270),(1783,968373436022988947),(1784,1013428127551135879),(1785,999917327058518166),(1788,279808000370424893023302664236),(1791,4612194980714175078429),(1792,14094753691269427855407),(1793,13577312604388730609711),(1795,123705326370846),(1796,74357793388417197140197542),(1799,563003284097769503),(1800,16643981399),(1801,2031703),(1802,136905372737705),(1805,6678505071188846551193),(1806,115465993126336620609208367),(1807,3023169),(1808,9076843046387410321519),(1809,139104932995304),(1810,1396198901975277621),(1811,1112516666678747300),(1812,11474370266987869544486),(1813,108203030288100962167349295),(1814,10201260056),(1815,732933044414580774423776010276),(1818,4828269243116819972885765104543256983550181382),(1820,1112516666678870180),(1821,131956831232041),(1822,881448370989410184922258546724),(1823,74356280534697629862477956),(1824,1035927981732978822),(1825,2251602508857063349096448023543861),(1826,309517049787010571166598676524),(1827,128452537793668146686074897),(1829,140754200354985),(1831,12885614656),(1833,309519165960714331811377225757),(1835,9187523509178185056352),(1836,140754200338601),(1837,1035913683047718933),(1838,1441214007528112145),(1840,9335169517714511872120),(1841,14093821435703147896863),(1843,9335174024054931456054),(1844,3800484172986658922516),(1845,9187527987483609169974),(1847,119860593524808),(1848,3800484178484351377449),(1849,123705326370844),(1850,3800322043400073584669),(1851,107598678076772488547999780),(1852,37783101291024319976538153),(1853,423374103127711782),(1854,123705594806296),(1855,35062317049477068147122196),(1856,7895918115861831000198),(1857,287230501269325153310247092244),(1859,35061247115800046077345812),(1860,68010121075103512023670824),(1861,51081285320316933118812212),(1862,228702781161520),(1863,15033172055),(1864,1835095),(1867,123705326370880),(1868,11363716799951167463444),(1869,123151745474585),(1870,35063018025749120331128852),(1872,11363649245956488470569),(1874,77380587593335930254500013),(1875,9445872508951536099516),(1876,1607818055877165076),(1877,131956831748201),(1878,1080990367291875392),(1880,1080963974248079414),(1881,8855473066865884733464),(1882,1026926276277772352),(1883,8412417925680925843484),(1884,1080949680596918300),(1885,1035933475532513344),(1886,8855473088856117289024),(1887,8855464081656862548032),(1888,1441187619047645213),(1891,819747495520755752),(1894,16643981337),(1895,8301723952636058116149),(1896,16644243576),(1898,14094280846850437333102),(1899,14362542166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691951 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26dc632c471134d 0x241e4838aee98d3 0x5b445284bd0622 0x248462d896f0ce2) (w 0x1c3460485591106 0x240c3a1455980d6 0x5c44b44c5b959e 0x1ac62d848918df)) (q (w 0x25a262dc5591812 0x38ba5e8c96f17a2 0x1b843c4874f02de 0x2dd4617833317a2) (w 0x2ca415a819105f6 0x2dc447f8171052a 0x12242a94b758cfe 0x1b843c28a110d76))) (q (q (w 0xbec68c45538666 0x1b2462a81710aa6 0x307c08280ff098a 0x5c43a18b750d92) (w 0x302462d80a1052a 0x1564086806b0e1a 0x3a04627899081ff 0x13122a9c10d18a6)) (q (w 0x2dcc26245fb8bf6 0x17ec04c80cf0f4e 0x1ac47f855307b2 0xa5407f8559021a) (w 0x1312067c70d1812 0xf645b945539792 0x244608bd10212 0x36140c882fb0016)))) (q (q (q (w 0x154c0678b29056a 0x43403588ff0d0e 0x1c3460482950ab2 0x213444f40cf8cfe) (w 0xf66244889e8213 0x33c2448b590211 0x1d0c07f85591812 0x2b3a067c55900d6)) (q (w 0x83c48d41099bfe 0xf6418a81091242 0x3fc06780a116a6 0x33e0358c090ab2) (w 0x33c0428ad30e19 0x3fe24489ae819f 0x1e1c3e38ec11085 0x4261858341106a))) (q (q (w 0x29fc325864d16d1 0x24a408489770dee 0x2bf40848976841f 0x24a40b088d1041e) (w 0x83e23889be8213 0x12241c6888b0212 0x276405089af16e2 0x4264948ad3010a)) (q (w 0x1e3c12e817510c5 0xc4425e8aef1062 0x313c04288ad12ee 0x3fc4458ad302da) (w 0x276449481090cea 0x1c340358c09019e 0x4261a78c2e819f 0x273212ec77f16d5))))) (q (q (q (q (w 0x26bc067834f8902 0x156624089ae8aa7 0xb4c330871308d1 0x17ee07b8687176a) (w 0x2512370c06b141d 0x1c3e343870f0e26 0x9743c181df1591 0x200c3c8876a83bf)) (q (w 0x14143ea87cf0eaa 0x31c01d8b8500b6 0x1294267814102d2 0xbac0da85dd0db6) (w 0x2f144c886f90e7a 0x29dc16b836d06b2 0x192c330844309a6 0x11a450b84650a9a))) (q (q (w 0x1a1c0ee87130d72 0x1c3c0ef803116e2 0x120401f89688077 0x12642ee86db05f6) (w 0x1be439e84f7178a 0x19341d68a7706da 0xb4c6f980a10cb6 0xec50c82d91166)) (q (w 0x33c386806b0d0e 0x1b8460481450aa6 0x3dc583403b960e 0x230a01dc70d0076) (w 0x1c4c23241418902 0x17ea0dac0f71be6 0xec0a081b502ae 0x227a01dcb070e1a)))) (q (q (q (w 0x121401d41b59bae 0x1e9c0848b728077 0x12344614109852a 0x97623789a283bf) (w 0xa3417e83371481 0x25ac48189c285d7 0x976240825c86b3 0x16dc60c403b8076)) (q (w 0xd7437c895a8887 0x198c5c8448d8d76 0x3a6c4404499852a 0x12344b681090932) (w 0x12364da867f11fe 0x26d4246839b13a1 0x133e2448880891b 0x2f8462644998932))) (q (q (w 0x424244888101ee 0x123422c89a50932 0x42647f86870cfe 0xe34246cc491a69) (w 0x240c4b685b70af2 0x2844d289c5123e 0x113c63d44998212 0x15e40cd87711976)) (q (w 0x23d22a6c9c50b6e 0xb5419986e30e02 0x2e0402e82890376 0x32ec2a687e10e2e) (w 0x253c2f983130d4e 0x2e343b8874d106e 0x16dc24c88811b4e 0x15e44e489850d0e)))))) (q (q (q (q (q (w 0x271408480a10336 0x1d3c519405d923e 0x216c1b480670f12 0x228c55a81690682) (w 0x25b41388a4f0612 0x12241c688810e66 0x27441cd89b5134a 0x247c4e2857900ba)) (q (w 0x154c38681090142 0x1ac067803b1812 0x20d43c383648077 0xccc185857f071a) (w 0x1dec5cb8c33134a 0x30a444080f714e6 0x27144aa803b0b26 0x28fc151405d9812))) (q (q (w 0x2fda035c0b70f8e 0x24c44b6405d80ba 0x269202ec03b00ba 0x42609080cf899e) (w 0x25c02b864914e5 0x17448f85930212 0x1a1c61b803b12aa 0x21da02bc03b0b26)) (q (w 0x303401d405d898a 0x4261a08d20812f 0x486461848910d5 0x1f743b78aff167d) (w 0xc5405e87b70546 0x15a24cc4bd0336 0x12244614057812e 0x133e2408056812f)))) (q (q (q (w 0xeb42ab454d92a2 0x2a3c35c45538bea 0x164c3438a7301ee 0xee2a680570076) (w 0xee01d84cf1345 0xec0f88057180a 0xee02b846f00ae 0x49202bc6f71c95)) (q (w 0x379463d41f18cfe 0x2dba267c19b0e5a 0x16dc33787d91412 0x16dc18a8d0a8a9b) (w 0xcd42f445578cee 0x6ec5088af2866b 0x1a9c5778afb104a 0x17a624082768bbb))) (q (q (w 0x18ca2f9cafd1369 0x1c5c40482ab0a3e 0xc543608831104a 0xaae33884bd017a) (w 0x17cc2cb8afd1d1d 0x2e9212ec59704ba 0x30344df451f8d0e 0x18ce60689ae8bf7)) (q (w 0x17ee5fb85fb08e2 0x1a1c09286490bb9 0xc2c01d828b0b2e 0x28433884510cb7) (w 0x198c19e8cf68cc7 0x17ec050830b0076 0x393c4b545fb83e2 0x30ca2fdc25d0bf6))))) (q (q (q (q (w 0x17722fdc5fb12fe 0x165c343896b0616 0x28414586650c92 0x1f8c258803b03e2) (w 0x97423781250cf6 0x11c274425d8bf6 0x1459b82a909d3 0xa2c19e8b650e2e)) (q (w 0x1ddc00245fb8cf2 0x11a426980d30dce 0x20fa331c33d08c6 0x13a400245fb8bf6) (w 0xfc577883116ca 0xc2c33c833d1602 0x34c0dd846c89d3 0xd42236c005166e))) (q (q (w 0x9565f182550aa2 0x278430384031629 0x32cc6a783631c02 0x2d945048785107e) (w 0x2cdc58b8775140a 0x12a412a85550376 0xc2c32d86a70972 0x14e412d86f904a6)) (q (w 0x7a415e80010d0e 0x28433c828b06ba 0x1a8433d86491812 0x94e01d833d0b2e) (w 0x1c5c152830b126d 0x214c26986e7107e 0x1cbc0c8838101d6 0x187433185510402)))) (q (q (q (w 0xd4619e828b0bc6 0x2bec59b84511751 0x155461981bb0616 0x94c379835106ea) (w 0x192c33d81d91112 0x1a1c09286a10c92 0x28433c828b0b2e 0x22020ecc03b03e2)) (q (w 0x7642cb8e15075e 0x94e12e835d01be 0x2824153845115dd 0x278441f88370e2e) (w 0xc2c35382530bc6 0x19e4145877b111e 0x76401d81f10142 0x94e12e835d01be))) (q (q (w 0x177457785150395 0x1a9c67b8451089a 0x222c4bf888f0616 0x1a1c19e81d904a6) (w 0xd7406f825d0b2e 0x7c405086790516 0x2c1c44041cb8076 0x72c43b805703b3)) (q (w 0x72c498876a84a7 0x95612a825a86a3 0x153c34383af06a2 0x192432588891812) (w 0x96e12e8597024a 0x20dc1658b9b13fd 0x37321a8c3490eea 0xd442a68375897a))))))) (q (q (q (q (q (q (w 0x2d042aa85770376 0x22f44bb825512d2 0x25bc4b68161181a 0x22240e58c090d0e) (w 0x28414586490c96 0x30cc01d85970a9e 0x94c092867b04b6 0x394c69a41cb84ba)) (q (w 0x16dc4d2838d0aee 0x15c4988e57139a 0x28412d8c330396 0x4942a78c090cf6) (w 0x4962cb825d04a6 0x16dc2948bcd1975 0x27340cd857f071a 0x395c050891f134a))) (q (q (w 0x494338854f15fa 0x360a0e5c9311812 0x28431e84570156 0x38f441485210322) (w 0x32ec41587b50fb6 0x24c44e685b70ce2 0x282129cc09138a 0x16dc1298aa1091a)) (q (w 0x247c4d289cd071a 0x94e4988c09138a 0x94a12ac0f505e5 0x4940e5855f02ee) (w 0x72c25e8d348397 0x17c29a82648397 0xf4c34b8b991662 0x1f843aa87170fee)))) (q (q (q (w 0x133c71e80af017e 0x19c415e80010b6e 0x15fc0cd838d0516 0xe3424c864280bf) (w 0x3244050887d1106 0x21c444086f71796 0x72e33881250396 0x11c448e425397ee)) (q (w 0x21c402f887c84b7 0x19fc0508177110e 0x1bdc01d86870d3a 0x83a12ec12504a6) (w 0x72c12e8277181a 0x3244634420f84a6 0x83c12986f70396 0x72c6a08c328397))) (q (q (w 0x391c3c541cb8d0e 0x3034440420f9082 0x9c4534803a84a7 0x72c43b82531116) (w 0x97609288710f0e 0xcf41ad85ed0641 0x15e413882bd0002 0x222c12e8a0904cb)) (q (w 0x223c604888304a6 0x21c443b88870076 0xb22129c1cb024a 0xaf400082c511ba) (w 0x17b42f5823a84bb 0x1b9c5f386370d5a 0x284415e800114a6 0x8ee3c387d90f0a))))) (q (q (q (q (w 0x2204129849f0ec9 0xd2451d896c84a7 0x224a190c03b067a 0xc821d7cb091c3e) (w 0x23f2190c2530396 0x282246c5b7071a 0x1a1c18584c38986 0x72c30186f912da)) (q (w 0x32444e244cf8d76 0x9c437c84cf03f2 0xec092891f0c06 0x133e0e5896d0d76) (w 0x171a28ac28b12b9 0x1fcc10482631482 0xfa42018763162a 0x123e52a86e3091e))) (q (q (w 0x20c441f8aef0d7e 0x28414586730a2a 0x43438539174a 0x247c4e48321057a) (w 0x25b4353803b024a 0x133c4e685930396 0x165c1858c368b2f 0x1a1c26789cd0b26)) (q (w 0xda2267c1cb12da 0x171e3c7859784e2 0x296a303c91f107e 0x1dec4e68271140a) (w 0x320230ec96d123e 0x1416280a10512 0x32b2324c0d315a2 0xce4396865b8382)))) (q (q (q (w 0xa2c17e83071666 0x1a5e13882bd0002 0x1d3c34b8c810141 0xda43c38789152a) (w 0x1a1c42984670cc2 0x9c433d803b1392 0x1a5e2c789c505f6 0x1f82113c2270715)) (q (w 0x17ac1e182270b8e 0x18c431b86ad0bda 0x134c5f386e50dce 0x163c4d289c50d2e) (w 0x272415e80010abe 0xec33d82fb0c92 0x1cb454a8e8c844f 0xa2c3bd89cd04e2))) (q (q (w 0xec3438ba50142 0x13b400788528717 0x1b9c50184d30bb2 0x38241d685e3041a) (w 0x271428c8bc70aaa 0x6ec0e085350716 0xc1c59b87a90eb6 0x89c5d280a105fa)) (q (w 0xe6c4da861d0c92 0x434382fb0c0e 0x19ec01d89c9057a 0x247c4b6877b139a) (w 0x162c2ec8704844f 0xeb427688531862 0x28411b846d0c92 0x25b4343854f0d32)))))) (q (q (q (q (q (w 0x163c28c867b0076 0x6ec71086e6846f 0x2f6c59b845d0717 0xec3438ba50142) (w 0x2cda22ec58f0a32 0x8dc05084d30716 0x163c22e89b50a9e 0x284450286870a32)) (q (w 0x273413883630f0a 0x247c4b682270ef6 0x32c0a142378076 0x29c446e414390a6) (w 0xb24162801d0c7e 0xaf400080d315a2 0x19840a1438b9392 0x8ec269838b08ce))) (q (q (w 0xe6c4da8675071a 0x15e475080a1134a 0x2a543ec8237138a 0xd8c3c28787140a) (w 0x19ec01d8687044e 0x25b43bd89cd04e2 0x4942678c33123e 0xc8412981cb01be)) (q (w 0x131c4c585128287 0x119c1d68659001e 0x2292113c85308ca 0x1a1c5244237847e) (w 0x32cc2478d4e8717 0x1454418883f15de 0xa2c15e80010d4e 0x1d5a22ec6730616)))) (q (q (q (w 0x100c3fd8b150926 0xec29c845c891f 0xc840a1838b1866 0x124c60689288927) (w 0x214a249c1250286 0xfbc456425584aa 0x24a40ba816d1876 0x124c050867f1786)) (q (w 0x50c1c58c330076 0x20c2249c12504a6 0xd6c2d382651bc6 0x9c41f78c5d04e2) (w 0x2254188862c899f 0x133c49085b702da 0x1a1c5d2855f0ce2 0x30cc35384930076))) (q (q (w 0x302409283210716 0x18b2267c2530286 0xc2c33986a70b6e 0x17ac0e08bea89db) (w 0x2a5452a89e1166e 0x20fc04a8535940a 0x2f6c3c287871062 0x24841388b430a2a)) (q (w 0x19cc67b84ed13aa 0x133c050828b0616 0x124c15e80011812 0xe2c61986a70076) (w 0xe2e09283210286 0x20fc04a85a50a69 0x16c43c287871062 0x9c45a1851517b6))))) (q (q (q (q (w 0xa2c35382bd0002 0x2561858cf70ce6 0x25cc01d805f12d1 0x72c092838b122a) (w 0x1fdc1e9865a80bf 0x1c5c3d48b2b0e5a 0xa2c15e800116ca 0x25da1e9c19b0ce6)) (q (w 0x50c1c5805f181a 0x1b146e6405f8396 0xd1c1068a030b6a 0xa2c15086bb057a) (w 0x163c28c867d0076 0x4941c5805f12de 0x1a9c0e582530286 0x25ac45c846680bf))) (q (q (w 0x115c06984710156 0x6740cb863d04ba 0x38f429084d30322 0x20dc3da87db0dca) (w 0x32ec2a6882b0eea 0x1a9c1c685b712e6 0x25bc4b4867106ea 0x3034604855f12ee)) (q (w 0x1a1c02f80a1174a 0x94c0a183210076 0x4940e5838b122a 0x34c64f822680bf) (w 0x18dc5028a11058a 0x1cb43d28c250ece 0xe6c5a080bd12d6 0x1dec5b8867b0d0e)))) (q (q (q (w 0x32444b7819b0516 0x28943848dcd0076 0xe2c48a805f12f6 0x37c12983210286) (w 0x17e09286870396 0x50e12a80eb10a5 0x17a0e5c46f00bd 0x94e4b4820d8902)) (q (w 0xf4a12ac481134d 0x19c45b8819b19a6 0xd2441f8255141e 0x502190ca0709ba) (w 0x153c050832102be 0x3024092803b00be 0x9cc22143219262 0x19bc0b98a61108a))) (q (q (w 0x234445b88c30842 0x17c498812502be 0x32da190c3210abe 0x12c402f434781e2) (w 0xe2c4a085e88717 0x17c01d832109ba 0x2bdc604805f04aa 0x268a190c05f0e66)) (q (w 0x94c10683210396 0xc86007890084a7 0x94c1c5c20d10f9 0xf4e19e845c84a7) (w 0x110e129833d0075 0x72e0e58af500bd 0xf4a249c5b71241 0x14e405083d38d76)))))))) (q (q (q (q (q (q (q (w 0x49449482530076 0x17c27d8a8a899f 0x72c35d825306ba 0x254249862c89db) (w 0x1be419e86a71922 0x284267830b0ce6 0x4941ae84fb09da 0x94c02f86bb0076)) (q (w 0x124e54580a0812b 0x72c04a85930a9d 0x2841858364899f 0x13b61298443099e) (w 0x37ac1ed824b091d 0x2a546af89fd0dc6 0x1e1c2a981891422 0x249443888b70f0a))) (q (q (w 0x2c0422e84ed0376 0xa2c18586a7007e 0x429c84cf0142 0x1aec01d8125057a) (w 0x180c0e5825300be 0x62604a84430b26 0x248428c84b10bb9 0xa2c185867308ba)) (q (w 0x1a1c29c854f0142 0x17c35d803b024a 0x164c30181cb04a6 0x2560c480950886) (w 0x94c02f833d1669 0x268a0c4c5e30076 0x2454f84d701f6 0x230c28c858f1a5e)))) (q (q (q (w 0x9c46988189134e 0xd7406f82bd0d0e 0x94c01d833d024a 0x103420785e300be) (w 0x11dc232891c8313 0x246c28c858f1926 0xaf434381891242 0x103c02f803b024a)) (q (w 0x8e45c44189881a 0x98461d80930106 0x135c1a389be8107 0x20c69888d1153e) (w 0x2f1c697804f0012 0x24a44ec85190b1e 0x1034204818913ee 0x1a1c2f185f50822))) (q (q (w 0xcf404a8125057a 0xe2c02f82530076 0x364412a4083878e 0x269a041c05f0106) (w 0x1dec5ff4093841a 0x146433e8687174a 0x2cd44df41898b1e 0x1fb41cd89a30ef6)) (q (w 0xcf404a81250fc6 0x36442f182530076 0x62211cc05f0126 0x5142fd41898bb2) (w 0x214c269873d0dce 0xe5c297877d0322 0x62437c84a10c32 0xd7406f84fb024a))))) (q (q (q (q (w 0x94c01d833d012a 0x36442f185190cfa 0x284648845900be 0x6262c7838b0a9e) (w 0x153c0c483211aad 0x24c28c858f0472 0x20e04a81250106 0x17fc10b8b79053d)) (q (w 0xf44343877b047a 0x146433e80830796 0xec15e805f1b22 0x8e42c7854f024a) (w 0x60c38241898126 0x62437c86190a5e 0x14642c78d911922 0x20c1e580930cfa))) (q (q (w 0x94c1ae805f09f6 0x25457b805e8107 0x25626e823a8127 0x20c02f80d31532) (w 0x281401d82530676 0x24fc03b41898f0a 0xad40b4802f0cc2 0x19ec1958c0f022e)) (q (w 0x28433b809480ef 0xcec1b4818900ee 0xec092825300be 0x17c0a080930106) (w 0x1dc1388a0e80ef 0x1de092825300be 0x17a04ac38d1235 0x5a45c2418989ba)))) (q (q (q (w 0x1f440c4844f0a0a 0x17c19d83690f1a 0x20c04a82710076 0x230a0c4c253024a) (w 0x20c03b8189071a 0x2dc42bb891a80ef 0x20c28d812500ee 0x26ba03bc0930ef6)) (q (w 0x1dec03b8189841a 0x1dec0c440778126 0x56403b41898126 0x14140388b8480ef) (w 0x119c49f84d30f06 0x45c47286610532 0x28143e882c501a6 0xcf41b487850f1a))) (q (q (w 0xec34381630142 0x24c33d80830a36 0x624092891b04e2 0x1dc44f84b304a6) (w 0x2e0a03bc20d00be 0x34c0788785167a 0x239417d8117191a 0xa2414580a102aa)) (q (w 0x624106891b00ee 0xec092825300be 0x24c33d80830a36 0x148c20e899280ef) (w 0xf0c31886370c2a 0x200c5638a5317ce 0x17b42f58a110fb2 0x1e143c3878b0b4e)))))) (q (q (q (q (q (w 0xaf40008369153e 0x227a0aac33d04e2 0x55402f420d8902 0x1dec041851b16e2) (w 0x94c01d81890126 0xa2c0b1820c82ab 0x134c0a180cb0142 0xec1ae80df02aa)) (q (w 0x1dec041805f00ee 0x62412982710126 0x294c31b83e482ab 0x28443ee8ac714da) (w 0x1cb426987670eda 0x19dc0cd82eb0672 0x31c05081430516 0x419e81550192))) (q (q (w 0xec1ae80df057a 0x2dc402f80770156 0x24c3bd80830a36 0x283c0c4825304e2) (w 0xe2c0e5805f024a 0x97203bc48500bf 0x17a041cb651002 0x368c496409388ea)) (q (w 0xc4445040df922a 0x54535412592d6 0x58e614805e82ab 0x30a20c4c05f090a) (w 0x20c41841cb890a 0x994355835b061e 0xaf4000833d03f2 0x33a2041c2710cea)))) (q (q (q (w 0x99404188310eaa 0x269c02f803b16b2 0x20e4d782711356 0x134c3c280d71705) (w 0x56c2898a691186 0x19645e98e6f07da 0x132c1958ad50db2 0x3094376805f0076)) (q (w 0x2b2c6a388c283f3 0x85e19e84d309e2 0xb140f685bb176d 0x34c5d6825d08d6) (w 0x1c9c6748217044e 0x281450887d90e9e 0x29a43c287870f12 0x1a1c19e81f9113e))) (q (q (w 0x23fc33f805f0076 0x9c44d386751356 0x30cc61286ed135e 0x20e27d89a30106) (w 0x20a0aac01902a9 0x163c2af805f0912 0x7b6244805e8107 0x17c04980830989)) (q (w 0x17c3a181890142 0x268a041c0a103e2 0x20c28f41f188ea 0x1bdc0c440838142) (w 0x20c33f86870d3a 0x303461440838142 0x20c02f848500be 0x21c1828cba8107))))) (q (q (q (q (w 0x108c43140878d4e 0x7e62f58d748313 0x26a10bc3091b6d 0xbf45a5409b8cf6) (w 0x26c3768c28844f 0x1204dc07700be 0x198a11cc6a71806 0x9dc4b4423b8c96)) (q (w 0x15c0028968847b 0xa2c50f8767140a 0x92e02f803b0106 0x94e48d8c8d0c65) (w 0x269c5b8819b0aad 0x1bdc13b8c910c06 0x92c48d825312d2 0x43c25e8489134a))) (q (q (w 0x1e1c3b687dd062a 0x287c38b8831152a 0xa2c04d80771866 0x43e02f803b0106) (w 0x287c3b7872908d5 0x17c01d80830516 0xe542db86c48497 0x1e4c4d783e70246)) (q (w 0x1bf45e184570e56 0x743258439190a 0x4f427880fb093a 0x35406c88c30276) (w 0x23bc12580d301ae 0x12f424489a3134a 0x19cc05882bd0002 0x1dbc3dc8715062a)))) (q (q (q (w 0x26c03b8c33143e 0x17c01d80830516 0x5bc42b40d5821e 0x66c5c6874d1396) (w 0x246c5b88b59134e 0x1bdc02b86031922 0x20c4d2889f04ee 0x122404d8c3300be)) (q (w 0x15e02f8083016e 0x34c262833d18fd 0x29404b40d988ce 0x192c06c84d309e2) (w 0x17c01d86871786 0x33dc07f40a58106 0x131419e830b016e 0x30cc02f803b014a))) (q (q (w 0x58c02b80830136 0x268a01dc0d500ee 0x36e201dc03b03da 0x15e33986bf146a) (w 0x29ea01dc0930075 0x269a02fc6931502 0x1de18a8cb50b12 0x1dc2c48e8b134d)) (q (w 0x8d441b8a091356 0xec4d489af0d4e 0x71c043407789a6 0x1a9c2f28561074a) (w 0x25a437b8e588107 0x21e01d89a9079a 0x340c4b482fb01c5 0x6ac350869f0dee))))))) (q (q (q (q (q (q (w 0x19f42ce80870142 0x1dc4a88083134e 0x28242f289ab12fa 0x8d441c87e7106e) (w 0xec4d489af0d4e 0x12f465d407789a6 0x1a2460389af134e 0x20dc50480771346)) (q (w 0x26bc44f86a7046a 0x1de269803b1352 0x32d2041c3151845 0x24e43680879426) (w 0x26da03bc0770109 0xff204dc8c909e2 0x269a052c04b0486 0x21b42c48837147a))) (q (q (w 0x134c01d89a912a2 0x35ea06ac9af010a 0x157c0c887d90cde 0x31ac41b89a716b2) (w 0x2544436858914e6 0x19fc269803b1352 0x35418580a105f6 0x1dc63789af010a)) (q (w 0xa9c22a86c281ab 0x19cc54a8a0911fa 0x37e42008a2881b3 0x29743d584b91c8a) (w 0x38e2b085b70d86 0x16741ed8429134d 0x13ac277869f02aa 0x2a0423a89a30d12)))) (q (q (q (w 0x35427d8693079a 0x134c042803b1352 0x39f403b8c6f135e 0xe6c4d1407780ee) (w 0x1de03b80d5893e 0x1da087c33d0ee5 0x8843a240779c2a 0x34ac6ce860f0f36)) (q (w 0x28443ed880311d6 0x2094415882d1a9a 0x87428b8cbb143a 0x1a9c2b085b70bca) (w 0x23ac3ca8c388247 0x48c25c842907fe 0x87449785e50ac2 0x1bb44b489af010a))) (q (q (w 0x25f427d86f70de6 0x26a428b86751356 0xffc12741558076 0x259425484b90126) (w 0x2d64091892f0616 0x146c4d5897d0d4e 0x191a0b1c9af0cea 0x230c42b8d4714ca)) (q (w 0x85c44f815b02de 0x29fc4a8833d0516 0x13ec0b18c330cf6 0x17c33a803b1352) (w 0x134202fc9af02aa 0x5441e383d1080a 0x25a46a08bc90e3a 0x1a2401d807700be))))) (q (q (q (q (w 0x17e23a81551346 0x5441e3842b0bc1 0x167c2488c830e3a 0x268c344815500be) (w 0x146c03b803b08ea 0xe744978e9680bf 0x268c0aa8a770e3a 0x354042803b1352)) (q (w 0x5b40b083b282a3 0x26bc042815102ee 0x17c43e8e1501aa 0xf34042405f80ee) (w 0x2bf406a89af12d2 0xec4d480751c2a 0x1de2c489510b3a 0x19f434f868903e1))) (q (q (w 0x269c03b887d0b3a 0x2e8406c405f80be 0x61203bc5b71412 0x1a6206ac341108e) (w 0x24ca06cc67b0dda 0x2e8c50e8825083a 0x145c2f285b70ac2 0x252422041518d4e)) (q (w 0x16b40a884b509fe 0x1a9c2b0851710da 0x2fca0a8c5e50b6e 0x55613685bb033e) (w 0x16820b1ce29166d 0xec350869d0cfa 0x7b63448bd4838f 0x19210bc483123d)))) (q (q (q (w 0x19648f86030902 0x5dc110c74310e1 0x71a032c0650487 0x194238891d0d12) (w 0xaca032c91b0dee 0x32ba0d7c1af063e 0x284c65d41c78ac2 0x247a0a8c66f02a2)) (q (w 0x196032824b941e 0x6861c981a10f49 0x24aa129c7af116d 0x24f2132c9230076) (w 0x207c40a8b651422 0x13bc6b5429f867a 0xc862188342860b 0x28219cc6730e21))) (q (q (w 0x31b405040c98192 0xa6614c80a08687 0xd6e185867315cd 0xe2e2f68cbd0c25) (w 0x2820d3c1a70141 0xadc05042b38566 0xaee15d80a0856f 0x28215ac2b50141)) (q (w 0xae4050431f863e 0xac615880a08573 0x282066c0cd0141 0x30c05040c5818a) (w 0x32e06580a08187 0x2821cac67f0141 0x1a1405043978d06 0x6a60d480a0874b)))))) (q (q (q (q (q (w 0x28214ac2950141 0xc6c0504297852e 0xc7618e80a08637 0x2820d5c1ab0141) (w 0xa840d941b18362 0x6e615081b88367 0x282157c2af0141 0xca4050432b8656)) (q (w 0xece51180a08653 0x2821e5cb630141 0x188405043e5961a 0x100659480a087db) (w 0x282202cc4f0141 0x2c8405042318462 0x103e62680a08813 0x282208cc2b0141))) (q (q (w 0x197c050441d984e 0x10a646f80a08847 0x28221cc4cd0141 0x330c0504441992e) (w 0x115647680a08887 0x282193c3270141 0x3664050445d9bde 0x11de55080a088d7)) (q (w 0x282247c79d0141 0xa8406844918ab6 0xfd61fa80a081a3 0x28224ec2a10fdd) (w 0x230405044b594a2 0x133e1508dc0899b 0x282268c2a11b7d 0x299c05044d79b9e)))) (q (q (q (w 0x13fe70d80a089db 0x28228fce270141 0xa8419645219506 0xfae1f580a0865b) (w 0x28229ac95b0141 0x153c05045579b16 0x156e5e580a08a9f 0x2822bccd850141)) (q (w 0x2014050458b8ba2 0x7ae0f580a08b1f 0x2822c9c2a1130d 0x6c05045ad8d92) (w 0xa8615086048037 0x282073c0e70141 0x2b5c05045b19432 0x17463e180a08b8f))) (q (q (w 0x2822eecb8f0141 0x194c05045e1916a 0x17fe59c80a08bf7 0x2820c5c18b0141) (w 0x13845ee40a1835e 0x100c12741af89ce 0x181635386e313fa 0x2182303c48904ed)) (q (w 0x183c37782e1197a 0x205c50488190f32 0x125410d881d1006 0x1a541ef88151422) (w 0x2ab2170c6a70cce 0x19b437f449586ba 0x70c68f87be8c2b 0x323419c87868c33))))) (q (q (q (q (w 0x1cd41c8854c8c3b 0x16dc50487ab1c8a 0xa9c51a80e28a9b 0x1f945d7819f0c76) (w 0xc2c2b080770ffe 0x444020804281c7 0x27cc3ad8cc90e8e 0x353c41887170dba)) (q (w 0xdac13380e300ae 0x67c28b80b70b6e 0x1f943928787175e 0x106185856100ee) (w 0x10e14b831b0571 0x1b0202bc6711845 0x1a9c02b40778ce2 0xc044c440579412))) (q (q (w 0xc4c0cf8bae81c7 0x12dc3e688da8223 0xc6e0e18b468573 0x19bc6678bcd1ac5) (w 0x1de18880768c43 0xcba319c6a71ab5 0x18fc651432f895a 0x2d94323cac30586)) (q (w 0x2bc2324c81f102a 0x122c4bc46538736 0xada32fc03b0cb7 0x11da331c71d1622) (w 0x3dc2fd467f8de6 0x150469b45fb8b9e 0x195415b4683873a 0x19c404146458c8a)))) (q (q (q (w 0x19260e186488107 0x2232342ca79115d 0x120424489cf02ee 0x76c0ee8d788d0f) (w 0x76e3308691059e 0x7060e080e1058d 0x26fa077c33d01dd 0x77637686f306b2)) (q (w 0x2cdc163c6450985 0x70c0fa874b140a 0x26e43768ad312a6 0x21cc46242cf8076) (w 0x26e46a48161137e 0xa2415b46458076 0x270a34bcb37142a 0x16c13782cf0c8a))) (q (q (w 0x21642b98aab123a 0x1cc478891d1346 0x26e44da802d005e 0x251a167c00b0076) (w 0x5d442c8645871a 0x15ac28b89e88d33 0x167471c869e8d57 0x52c0b146bf8cfa)) (q (w 0x2b4c4a985e51d0e 0x1afc4db86ab1386 0x178445083090cf2 0x2ac0638035006e) (w 0x26fc2b58aab0012 0xec4dc805f1c2a 0x270c1d789b6806b 0x42c4508ad30b12))))))))) (q (q (q (q (q (q (q (q (w 0x5d40b0816d10b2 0x38544df8035022e 0x26e201acaab00be 0x270c137803b10e6) (w 0x268c1c68498806f 0x19bc01b89bf0aae 0x228442c8ad31386 0x5b40ba88c50216)) (q (w 0x2474555811702c2 0x4544e14037806a 0xbec184830b1142 0xec73a89b88217) (w 0x4540d882c6822b 0x2b4c4a9816d1142 0xd448e8aab0dda 0x231208ac037136e))) (q (q (w 0x30ec439414b82c2 0x35244628175137e 0x26dc08a89c302c2 0x2aac01d89b9006e) (w 0x270a01bc035123a 0x3a1c4a98ad31232 0xc246a489bf04e2 0x45645080ab0cf2)) (q (w 0x1db43ee8d511345 0x228408a89b713de 0xdc05580c70bc2 0x26e45558035123a) (w 0x422004c0090076 0x270c46281490616 0x2b4c0b0840112d6 0x2164017802d092a)))) (q (q (q (w 0x13ec167800b11e2 0x1cc48e89a30ae6 0xd601d89b90012 0xa2c6f588e70551) (w 0x26044dd81490cee 0xde48e81c3136e 0x281401b83950d2d 0x1d343a583a3152a)) (q (w 0x7413781f51a46 0x2164017802d00b6 0xb3c4db800b11e2 0x70c4d1857309f6) (w 0x1cc48e803512a6 0x2e01d89b90012 0x52433b838d1209 0x2c4b586f7058e))) (q (q (w 0xec4dc803512a6 0x2474017802d00b6 0xb3c4db89a300e6 0x292a004c4fb0012) (w 0x1d443ee81f30042 0x42c750876d11f6 0x159c0e18d710b6a 0xd6415089be8017)) (q (w 0x2c4a98ad30aba 0x26e448e814903ba 0xd744db80090076 0x860ba88588017) (w 0x26e456986991385 0x38544df805f0076 0x38541e689be805f 0xbc4a9803b1372))))) (q (q (q (q (w 0x53c13a8020806b 0x115a010c38d0cee 0x1dbc0d087b91636 0x22841fb85db017a) (w 0x1b4c25284cb16ce 0x19dc4dd85b50b72 0x58c0e480210516 0x2924327838d0bca)) (q (w 0xd44e180330dda 0x15944df802f12a6 0x145c005805f1c2a 0x270401d89b9136e) (w 0x14dc67a8d888017 0x9b420b841b1422 0x53c67887d704ce 0x145c1c6867505da))) (q (q (w 0x2922010c5e50aca 0x16dc4e186ed0852 0x26044dd82fb0042 0x17c4db803b1372) (w 0x1f7a017ce15137e 0x21640c88a2b1402 0x159428b8175058e 0xec4dc85e500be)) (q (w 0x1cc2019ce15137e 0x58446289fb177a 0x9041fb80330156 0x228420484a516ce) (w 0x29240b684290dbe 0x16e42dd89c30dda 0x26ec01085b50b6e 0xec4dc898111e6)))) (q (q (q (w 0x38544df805f136e 0x26fa017c33d005e 0x186437980338bca 0x26e432a82890986) (w 0xcc3a440358076 0xce01d89b90de6 0x18ac3c7826106cd 0x2d9c22b842b0f76)) (q (w 0x1e8a01bc6d3094a 0x5d43f088590f1e 0xbec2b385b505da 0x281413081ee8213) (w 0x19042158a150c56 0x424369803716ce 0x70c19e845505f6 0xe3407789bf0cea))) (q (q (w 0x247432788110bc6 0x19045ab4037936e 0x49425e8afb15de 0x268c1c680371386) (w 0x228405580330d3a 0x19d401a816d0af2 0xcf4017891d0386 0x26dc004803b1372)) (q (w 0x532017c39506ba 0xb642af89bf043a 0xa5461b85571386 0x254c569855d0d16) (w 0xec4dc800b005e 0x2e4db89c10012 0x2ab2017c0871a55 0x249a005c4fb0016)))))) (q (q (q (q (q (w 0xcf4080863b1b66 0x26fc71d85e50067 0x29fc4a981c31a92 0xd601d89b90cfa) (w 0x1de408087e9124d 0xcf459b85e5006f 0x27ec5328b9e810f 0x25ac01a891c81df)) (q (w 0x70c19e8100806b 0x49406484cc8213 0x52a085c96b0616 0x1a2c08581fb0682) (w 0x179408489530aba 0x26fc353856d04e2 0xd437686f31386 0x26e448e817712d6))) (q (q (w 0x2c33e80090076 0x23dc1f640099382 0x19444e183cd0922 0x1a7c4a9896b0dda) (w 0x16244df85f30d42 0x19f40048e150b3a 0xec4dc84fb0016 0x2bb415340099382)) (q (w 0x12c4145830b09d2 0xd60048b3a8017 0x1cb452580270489 0xdc68d40278516) (w 0xa6415a40378386 0x45664e80348217 0xb24024829301c9 0x70c2b88649142a)))) (q (q (q (w 0x2d943ad87fb0e42 0x2382072c33d103e 0x64c0cc863f037e 0x10220a4c2a3054e) (w 0x18720a5c6cf0bf2 0x594425414d8616 0x6863368dc882c7 0xbda0dfca451cc5)) (q (w 0x1a9c38b84e31062 0xd0410541dd8ce6 0x5bc42541ef9766 0x14e448d8eab08c2) (w 0x20ec40185e50c06 0x12f444a84b1123e 0x21b441b8a0915de 0x1a2c61b41f38ce2))) (q (q (w 0x8860b682208417 0x283c48f81f301be 0x24aa0f9c9150d76 0x2ae40f9806505b6) (w 0x7ce338886d1072 0x1944958243042d 0xff46f382948487 0x3b1c19e804b0eba)) (q (w 0x92445b863b0666 0x8d43738b7f0376 0x250c4018cd71cc6 0x207438b8ac31422) (w 0x15a416d881f102a 0x9262f289250cd6 0x8d431b8ac308bd 0x398c45b81030666))))) (q (q (q (q (w 0x24742f286e71d8e 0xa94114860e8543 0x183a114c30704da 0xa41af845704d6) (w 0x8a40d182a70552 0x2dc54888708053 0x1d6c3fa873f0052 0x1ff411f82290ec2)) (q (w 0xd0c15087670f62 0xccc19f8ec70206 0x22dc31d86310c72 0x398c11a86e70b66) (w 0x92449585e5124a 0xff2014c653123a 0x2b4c125404b8096 0x2474124892b125a))) (q (q (w 0x7cc12189150ca6 0x183c11583628347 0x114c48d422984da 0x12cc0b488948457) (w 0x212c115860b0a0a 0x1b64376891f1cba 0x8ae17d892d0b6a 0x247a11ac4211235)) (q (w 0x183c3f8823502ea 0x21c41b2822b0c1a 0x1f4476387430f1e 0x24ac41d8803107a) (w 0x68c2f2891d0492 0x90c48a8029107e 0x3aac28d81f30ca6 0x247a014c5390c06)))) (q (q (q (w 0xa44948a0f1a92 0x24ac5528daa8347 0xd040b088b683e7 0x7ce495821703e6) (w 0x1a946b48549116d 0x2acc36f82fb0cb2 0x120c48f86f109f2 0x24b448e86810b9a)) (q (w 0x68c49581f30ca6 0xa4494853910e2 0x7ce128824a8347 0x24a4245892b02f2) (w 0x24aa014c1a30052 0x90c48a41798732 0x12f403b40298052 0x68e01d817880ef))) (q (q (w 0x24aa014c0291246 0x1bec1da4217890e 0x3b1a0f6c68903da 0x2b0c35983330f5e) (w 0x11840b1422b8bca 0x22dc11587fd02c7 0x15ac26983ff09ce 0x245434489230bca)) (q (w 0x59445b422b80ca 0x3a242894235923e 0x24b41ed86ed184a 0x8d42708d750e6a) (w 0x184c306884b044a 0x134c48b892508c2 0x8960328915123e 0x1a943768cdb0dad))))))) (q (q (q (q (q (q (w 0x179469586e3125a 0x201c3c78065122a 0x3b1a11ac7fd1422 0x8d4199834104a6) (w 0x1a242f287fd1586 0x24b211ac065122a 0x1bb445b80df01aa 0x1054289816502de)) (q (w 0x8d423082251096 0x19433e89150456 0x134c240891f042e 0x248c2f2856b0052) (w 0x37c1b242258346 0x2454289816f0dda 0x7b46af422b80ca 0x212c1158433085a))) (q (q (w 0x24ac032891508c2 0x20ec3c78803090e 0x17942b58cf5107e 0xd14411422b9246) (w 0x247a115c22b066e 0x134c11582438902 0xcfc1338d548457 0x17942b58065122a)) (q (w 0x58a124c9231956 0x19433e8915046a 0x15ac26988b7042e 0x92448f89230bca) (w 0xa40d1822b044a 0x380c56d88e282c7 0x19f448a823504ce 0x134c28d891700ca)))) (q (q (q (w 0x8240d189230052 0x248c2b5841b042e 0x139c2708249123e 0x8ac11281630696) (w 0x184a0b1c0290346 0x19f448a823504ce 0x58c243892b00ca 0x8ac1128249123e)) (q (w 0xa4269856b0bca 0x186a014c1a31246 0x196423185130992 0x16bc20185b282c7) (w 0x7cc10b41a3885e 0x1eba014c0291252 0xa448d41f38d22 0x31043294029988a))) (q (q (w 0xec1e881ec8413 0x8961848ae883db 0x11dc489822b817a 0x8d6032891514fe) (w 0x246c12d850f14ed 0x246c10b80290cfa 0x2cac02387bc8053 0xa6014824a842f)) (q (w 0x179431c8c571275 0x30742b082648493 0x92e49480291242 0x1a9431b8d6d0db5) (w 0x283c110891e84a7 0x225405e854e8443 0x96e5fd891d0442 0x37c25e85b70c41))))) (q (q (q (q (w 0x120448f80d9125a 0x246c04a85a104b6 0xa449089290496 0x24743448221112a) (w 0x19401d892317f6 0x8fc51a80828497 0x1ee422b86410c72 0x37c33f823f904e)) (q (w 0x88444a8675125a 0x248404a8065122a 0x92c5fd891d0052 0x25433d8234812b) (w 0x248411088950cea 0x1bcc5fd891d0052 0x89448940958496 0x248433a8ad308ee))) (q (q (w 0x245411088950052 0x247412586f300ca 0x25425e892d17f6 0x11da014c221112a) (w 0x22543798029017a 0x92c5fd891d0442 0xa60bc891b0486 0x152a032c4c7152d)) (q (w 0x127c76640959a2a 0x246c05a89a881bf 0x3b5a05ac03b00be 0x23a20bcc39b0012) (w 0x5dc768422189d6 0x27520bcc179093e 0x5e2112c9ab09e6 0x8420bcc1770256)))) (q (q (q (w 0xd443f421182ee 0x90e2448764846b 0x3274121839b0011 0x3acc00d8a9a8013) (w 0x2b0c5088c7c8487 0x15ec43e424b8bca 0x135c014425b9106 0x9ae3548c4a84cb)) (q (w 0x177a150c667182d 0x71402242a980ce 0xa3414781990292 0x15cc15382a30c7e) (w 0x5262b282ec808b 0x22c20e2c33d0151 0x254a147c4b10966 0x30c429842c788e6))) (q (q (w 0xd460542cf801e 0x3b5a16dc9b50d26 0xbde34982ed806a 0x27aa156c2ad0dc5) (w 0x121c4e04307884a 0x8fe05e823e8697 0x8521acc2f70a01 0x18bc315855f0bc6)) (q (w 0xd7e24389a4842b 0x81c0144367939e 0x10941398612840f 0x27142ce89a50052) (w 0x20ec50488031976 0x25541a48d2b106e 0x28bc0b985dd10b6 0x5ac2f288a3097a)))))) (q (q (q (q (q (w 0x271c37a855f139a 0x1ccc23b854f1866 0x9ce08a83670076 0xa21ccc65d08d1) (w 0x5dc13941ab8356 0x192c33082b484e7 0x30c14c82b6856b 0x6265c281888533)) (q (w 0x171a1cdc48304e5 0x3adc44f43a38362 0xed6259889e875f 0x269c01d81511351) (w 0x49c24089b11356 0x546139839b021a 0x5444fa8481174d 0x301a0a8c2730736))) (q (q (w 0xe6c0a88c8b0d12 0x322a0a8c11504e6 0xe6c0a8899f0e66 0x22ba0a8c11504e6) (w 0xf6e39984b302d6 0x5441ed816b051d 0x546139839b022a 0x54464586890b1d)) (q (w 0x546139839b022a 0x322a1edcd1d1945 0x42a1cdc2730736 0x3dc208410b8186) (w 0xb2e68e82ca87db 0xff607580f51339 0x12045828a071185 0xa3c28287cb1422)))) (q (q (q (w 0xa5c17c43ff8312 0x97c050821e8843 0x374c330842100a6 0x2fc46ec84650bfa) (w 0x134c09b80031bc2 0x1a8c1ca868907fe 0x1ccc4cf810d0076 0x17740af817302d6)) (q (w 0xbcc07a836d06e2 0x11dc1b786f50bfe 0x1bd401d854f0b42 0xe8c2d0400388ee) (w 0x11dc37a803b0a9e 0xe6c23b800306de 0xe139811502a2 0x45c02882b508d1))) (q (q (w 0x92c3fe405181ea 0x179419e81c3034a 0x18d431d8b2680a7 0x2861b281330f0e) (w 0x1d2099cc070051 0xa0a8c00308e2 0xc74881511c26 0x1be03780288007)) (q (w 0x28ba0a8c16b1691 0x2094508886d09ca 0x54400186a70106 0x54601d84711352) (w 0x11bc0a8847106e5 0x20e353808282a3 0x230c0c484dd0571 0x180c00189a5113e))))) (q (q (q (q (w 0x5ac0af817306e6 0x2b0c122415f82ee 0x39a412687d7017e 0x126469a40bf9aa2) (w 0xc9401480030cf2 0x2712122c15f071a 0x1a242d4824502ee 0x12043498151006a)) (q (w 0x12040af424582be 0xec07588d6849b 0x97e0bb89cc81d7 0x34d2139c245049a) (w 0x12040bb89c70d56 0xad60af803b0006 0x57c15a848104bd 0x19f45e44245848a))) (q (q (w 0x97e01d89c713a6 0x20dc50480831a69 0x97c139800310da 0x54401a8245049a) (w 0xe2c60d42b58d26 0x20b439b8a111006 0x20c2128831104a 0x272442d8315097a)) (q (w 0x5dc0b98d351aba 0x43409382b509ce 0x9cc2b586a70006 0x914126825f02be) (w 0x28bc3498151006a 0x12046194083849a 0x20c32980350e66 0xd439989b30d26)))) (q (q (q (w 0x20e04186930ca6 0x17e02f894f0051 0x26920a8c2030051 0x1d820afc9c50af6) (w 0xd941b5833704d2 0x1fea0b9caeb1b86 0x9164f082038806 0x2792126c3e10b95)) (q (w 0x223212fc56b0b02 0x1bc4032427397da 0x8562da821480cb 0x203c406808316a1) (w 0xad63e9890b02f2 0x29da15cc4870f8a 0x23a433d82f30dd6 0x1f4c1ea84a30572))) (q (q (w 0xae615a83cf0792 0x2c1a00bc0170569 0xec73342b5890a 0x9ae338826a864b) (w 0x26f217ac68105e9 0xa54554436d8cde 0x50e47f814286df 0x10ba1b8c0030bf5)) (q (w 0x15dc24643738b4a 0xe6e13a88728717 0x7e20aac67702a9 0x159c00f41f98bda) (w 0xc662b88318803f 0x52a1d1c6730931 0x18c4129414b8da2 0x58e327816284a7)))))))) (q (q (q (q (q (q (w 0x21f211fc315047d 0x167c014416782ce 0x9fe13f80288793 0xa20d3c1a70051) (w 0x166c01443e18b3a 0x100e2c8802887ff 0xa2210c5950051 0x9e4014427b84f6)) (q (w 0x1ce039802884f3 0xa20d4c1a90051 0x74401441cf839e 0x74e0e9802883a3) (w 0xa20ebc1d70051 0x7f401441ad835a 0x7560ea802883fb 0xa2100c2010051))) (q (q (w 0x81401441ff83fe 0x7860f481e08053 0x6da0f2c1e903c9 0x7a40d941b783d2) (w 0x8160f482828367 0x1682141c1e90509 0x169435741e983d2 0xb7e33e82de850b)) (q (w 0x204a214c3c90f81 0x2674214880f0902 0x1fe2216c2f3031a 0xa1c21b842f88de) (w 0x202c21680830f92 0x203c086803b0d46 0x267417986a10de6 0x10ba143c2b9031a)))) (q (q (q (w 0x1bcc40782870a9e 0x6344ce82f30d42 0x11a407884f6850f 0xbcc33f868916da) (w 0xf3c1ea83810706 0x4340c6899d0d46 0xe0e23887f88703 0xe0a1c0c8130702)) (q (w 0x1a8c405801f086e 0x19bc409810d0076 0xbcc14385990f5a 0x10b41c082b90616) (w 0x6344ce80830f92 0x1bcc53b418d870a 0x1cc4a2818c850f 0xbce3488ce68573))) (q (q (w 0xe064f6803b13bd 0xec442808312e1 0x9fc13d821e8707 0xe1620c84da84ff) (w 0x8821e7c30b1b71 0x3c0c6422189de 0x234a007c019002a 0x7fc07c82611442)) (q (w 0x560ea804d05a6 0xb4a00cc8191385 0x227a07cc1d5020a 0x75c17943d5890e) (w 0x10be5f881e4885b 0xe8a16fc3e105bd 0x240c0204433871a 0x38741a2804a8083))))) (q (q (q (q (w 0x20dc2a185451a56 0x1a9c2f287e50ffe 0x28441248808868b 0x20c1b342499586) (w 0xd9e4b68c291102 0x3b5426981bb1a25 0x17945618a11153a 0xa414d827e886f)) (q (w 0x4d442d429b85e6 0x2ad40b484538682 0x2ac4f784559146 0xd9a22bc367022e) (w 0x33bc359445588aa 0x36ea22fca11151a 0x11a60e18b2509a6 0xec4e385651349))) (q (q (w 0x2ad2246c35f139e 0xd940f7878700ae 0x228a02bc367067a 0x15c18583110192) (w 0x1a7c08b8689136a 0x14444aa867d06ce 0x273c2af848d138a 0x14ec308405786be)) (q (w 0x19cc00282390eea 0x7be35383670516 0x137a11cc0cb0839 0x2841318e7b07d2) (w 0xcd40e1831b04d2 0x13b40d582fb1a66 0x28632a833d056e 0x228c0768209118d)))) (q (q (q (w 0x28404c80c9031a 0x1a244da81ef0472 0x15c069869f0caa 0x271c1b389c9130a) (w 0x14444aa867d0076 0x273c2af848d138a 0x388c4e6405786be 0x157c01d89c70ad6)) (q (w 0x273c02b89d1134a 0x33044e2405786be 0x320c23b85991a36 0x29fc4aa833d17be) (w 0xec4e383670dd6 0x1d2c0fa40998cf6 0x70c029824b077a 0x172a029c271067a))) (q (q (w 0x179c57582ff0836 0x1154309822f191a 0x3dc21b87850ffa 0x7a428d82710bca) (w 0x2734029895514e6 0x19ec1b389c7134a 0xec02b89d10132 0x27445ef835f139e)) (q (w 0x25541f08a7280a7 0x233c544833d138a 0xec4e385e506ce 0x34c6d240a19586) (w 0xcf44f0845f0c76 0xe740dd88b312aa 0xb7c4e28a29185a 0x2b0c50880a1136a)))))) (q (q (q (w 0x271c2f28367140a 0x6443ef40a18076 0x6ec309826103fe 0x17945148c2d0776) (w 0x271c16f89c50a2e 0x3b61af89cf0076 0x231c27383c30291 0x18ec356815d1a96)) (q (w 0x261419e89e10dce 0x20ec2d987eb16ca 0xec4e385e50fd2 0x7be1b3835f139e) (w 0x6341a08ec10195 0x5a40ea88c71146 0x3dc08b8ed502ba 0x1fa441d81ef12aa))) (q (q (w 0xb7c07589c501da 0x118442d87d70f0a 0x19ec02980a10ffa 0xec4e385e513a2) (w 0x15c1b3835f139e 0x1a82050c9d117be 0x7be37580ed8792 0x7bc4e680a11349)) (w 0xd7c4e789d100a6 0xa7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,12953264180),(2,1396151622304178198),(3,421964425521710937570674693505602948218884),(4,139103322161225),(5,309520072249169588576273735704),(7,14631420108),(10,22655394198536800139848255766213893227380730200104),(11,89619191332988),(12,623986461795815583985099784252),(13,127008962437172),(15,35062649252999981638787113),(16,2292179712301459104015973872050238),(18,4612163435725708501021),(19,7261984144513478249273217291558953),(20,1044931881714384936),(21,126033025614159698469126149),(23,4612194981816908103740),(24,108312164221061),(25,4058752127206559244326),(26,117658012811350),(27,33249297426074484062199849),(29,2040039),(31,436884902009806879),(32,20771540473459823321091072033139630105),(33,9002853371271070253108),(34,32704533607949322257717609316852706240407930216468),(37,262464748901864310168371920935),(38,104465886683271),(40,74356870853012241870020660),(41,1008890438298337376),(43,1008890438298181728),(46,12886147136),(47,616562146253667680506291388469),(50,1139543211977056444),(52,633901773896662832674883518516),(53,19647258416739891890298897),(55,84121834545192),(57,84121834528808),(58,1121520012541624372),(59,1711436586065338397),(63,262466260059102798556430442500),(64,1153060607929049303),(65,16711688345),(66,138555177050236),(67,34155991790787105210671142),(68,114852565098911132782436397),(69,4422080338314117699579800034803847),(70,8892371093253319286929),(73,4612194981816908365884),(74,886432171443916293582604255255),(75,10603446297),(76,9335174030110432690217),(77,8412728730129971986462),(78,896314743211597958),(79,93394131796240165501386805),(81,136353804386424),(82,262464748901864311817639362599),(83,1945623766286172220),(84,933444573017611153723598815285),(89,122105677222671446914342965),(90,75263933760746983898128409),(95,3800484182882397888553),(96,8264848494286016135264),(97,84122639949876),(98,86321663205428),(100,86321931657268),(101,84122639835188),(102,86321663090740),(103,15033630816),(104,85771907293237),(106,4612194981814492168223),(108,1139547611433074913),(111,1139534415212249113),(113,15089999660526313381934),(114,2311093828806945619470829106257066924936480872837056544792),(115,596759038729724023150615117876),(117,136903627317395),(118,140754200436776),(119,2398346975800010784799),(124,968378385771323432),(125,8523395679379462021252),(127,16107044889),(128,36876296250373396186456102),(131,3991987215781190081523141789265487285484634156),(132,36876296250373396387782697),(133,1098981673440272436),(135,100066161860671),(136,4612194981816908029997),(138,14362550358),(140,9187577559523157352663),(144,10604445726),(145,20771540473459823321091086328200233025),(146,7896071240446439505981),(147,548888),(148,10201538584),(149,1245305),(150,1139543212379906212),(151,292764215905853462),(153,136905708314664),(154,1441187619047546897),(155,999917328669024391),(159,74960115971417532077940758),(160,10603995166),(161,8855477608954727702660),(163,36876406930837838443765801),(164,1603340847884836937),(165,5132046386948660105942762339450932),(166,37783101241484723471327252),(167,35063018219430295808540720),(168,1044926384022028328),(169,2031641),(170,34156213151735781605679149),(175,1026943868463816800),(177,633901168695811224612172939479),(179,557131353957590717509520498729),(185,15090877862453650563113),(188,16980385985),(191,37782732189509659102978096),(192,9076798001592829141151),(193,13691822245),(194,175926223011871),(195,9335137996365679403184),(196,131951059804241),(197,1085494519158644788),(198,9798992004),(199,16107118704),(208,93091752515155400356765716),(209,4259594797532611226069142793327421635126738988),(210,111225344864159681416273961),(211,95118829191208),(212,90718635196456),(213,125905154768936),(214,125905155432488),(215,32040039443471537736613919),(216,125905155432500),(217,774709854475821097),(218,5755821039748016152607),(219,1026915284114505769),(220,1026915284114505781),(223,279805582297442758075980718111),(224,11437229051169969790983),(226,933444573017611153723598757941),(227,13134644792563942072388),(229,1835033),(230,262474118076930293647676858374),(231,100617059360808),(232,96218475716648),(233,127005338427432),(234,100616522227752),(235,127005875298344),(236,15033630744),(237,968374537212518567),(238,51343966918200530299349478621498015797),(239,86867928399897),(240,819750800901324841),(241,31435871632023758280400904),(242,1035923583015108649),(243,1035927981531652233),(244,1080992019110461481),(245,76473007717344430653481012),(246,136904298946775),(247,139104932995112),(248,14361886745),(249,7261652348471514111895649307656295),(252,37783101327077308130410554),(253,37783101291024319976538160),(254,128104178720808),(255,792724804889280552),(256,1044931881714614312),(257,33854018585813373099032620),(258,7084346957107567919145),(259,1044931881580167208),(260,47833118138397),(261,136904768413748),(262,10469777436),(263,6511029860069627927431084159541272),(264,139103322169537),(265,563013729458053149),(266,5192893608504399605203343332188222),(267,1396149973036736519),(268,6247586343998958740120056403238932),(269,563016481257619518),(270,13245325257006199382081),(271,102266259734690),(272,9150598493086072537208),(274,195728371441768),(275,35061247124809444355358740),(276,911220587149068666456068571181),(277,522453294594301981),(279,13577312604388663361577),(280,1153060604707446836),(281,105016045478050),(282,117655797940248),(283,93095700528240579821609010),(284,1031422181471461428),(285,609140553967850216186148479029),(286,136896714440768),(287,37783211921950815801483293),(289,72542301369822399038914584),(290,63473111530030778348448003184524640300),(291,860288146155643045),(292,68626385287509873659948683947267604530),(293,15237519568823499866150),(294,37480722248666069948809260),(295,2150173131189928875084353894891550),(296,1121528813736173783),(297,7221164290312465483973489165377604),(298,15301640289),(301,1026904286045216792),(302,767554863178799545422083964932),(303,1117019159009239113),(306,1031427681042202664),(309,208915598630972),(313,136354475474968),(315,136902150586440),(316,97318524297256),(317,132503030849576),(319,1085469776657268776),(320,1085469776657268881),(321,8855301943827497320489),(322,519972228317351984283084773371408185507884),(323,1121530463808921815),(327,138548934877277),(330,12282388532),(331,12550823988),(332,1098968479300739124),(333,4888635183644796048922745444040744),(335,1697917537020731414),(336,4612231011161266962461),(337,1387141674136010772),(340,31434764827383183528214545),(341,309521886043794943481771081757),(342,36876406957862187805835326),(343,103914923008052),(344,103365100077108),(345,1098981675118133300),(346,1245281),(347,1098976176620339252),(348,64986515060298955814387752),(349,1107989974219931700),(351,63477898210887006263669869452288516147),(352,4612235524106072006685),(355,117659958976566),(357,13245041498340280549398),(358,7181353014),(359,72846340952475784269037701),(361,104465886920854),(365,136904231796822),(366,1441255792191217705),(367,136904567349288),(368,309521583996848027255427629122),(369,131951596871792),(371,968378385771675798),(372,1878034033922203674),(373,3726535069304258691113),(374,14362280022),(377,968374537145335961),(378,1139543212379906269),(379,16711860310),(386,9187564039927376830671),(387,111225344855152481691770897),(395,1085494519158989007),(396,4464607518425933602857),(397,37782732306603249750171689),(398,139100906020916),(399,106115557072948),(400,1139543211977195725),(401,15436030054),(402,1139547601768284214),(403,1031424931592904756),(404,139100905906228),(405,139100905775156),(406,7084410015748688412725),(407,1393947677893437113076274530885941702139559965),(408,118208708272223),(410,562985691509088278),(412,15385147558008749203476),(417,1121500773102043188),(418,4638725161255366285845016373467896381522116639),(419,968387732626989209),(421,136353803845705),(422,16644243480),(423,131956428636233),(424,8438091526605934303234776403066911),(425,860288145685758111),(426,77380587552798587014054061),(427,105565935550622),(428,1753174),(429,563000535318716469),(431,15033376864),(435,15033172032),(438,14020088513049668362285),(439,74356059173765447081541684),(440,8191322743262508384308),(441,277331515718263861816842534956),(442,1013394037187256384),(443,32039854985041848588976134),(444,1612350795985772611),(445,20771641883031961537770422966644359228),(446,940931148534693700615275003949),(447,2031768),(448,8053940326),(449,136896043286552),(450,12987016787981905813535),(453,15385147569556372922428),(455,8458398706495535807934369781587988),(458,16712114228),(459,16980549684),(460,1108010317332922518),(461,4612194981814491930641),(463,13208377720165357969481),(465,37782658434060210789490717),(466,16443547700),(467,139103657795686),(468,12027664488512367419398),(469,12027736550504854511622),(471,1026906485068472348),(473,134698496884788),(474,85768417288264),(480,1135039063399170237),(481,279807395833728110513388732462),(482,15053020595190753755202),(484,136905372803112),(485,1098981675453677620),(486,4612194981814492127285),(487,11363757335096324431892),(489,37783064393032572460245033),(490,10469974044),(491,16912449657),(492,10469212185),(493,93997819861729392307134505),(494,4612194981816908087344),(495,933444573054567718107344601165),(496,136904835899432),(497,14020088513050675093573),(498,74357940741653817556369460),(501,77380587593326032367927348),(502,9076766458802043297844),(503,562985691240595485),(505,4612208486566060326943),(506,1031424930250530868),(509,13577312602189103489072),(510,9150553418602596302968),(511,132506789388328),(512,1121496923536261172),(513,128108608659496),(514,1121520015226888244),(516,1139514621251829812),(519,74357940782199408342237236),(520,1107986125392363572),(526,1031422181135917108),(527,279807698175895012606894129200),(528,132506789404712),(529,124807187562548),(531,111225344864159682556985361),(532,136905372737576),(534,8523364136590958075944),(535,8486502191232848289833),(537,4612140922125483843613),(539,124829523799403360160645223),(540,9335174030109158121524),(541,15435874329),(544,968380035038961716),(545,1139542110049198132),(547,115460976102887664130965566),(548,8560329705974398378119),(553,96722330359086483117514783),(554,11806925097609726337052),(555,53175367368197944177729248079317999657),(557,126459139006569),(558,968358592548855860),(559,124829523650764230888316990),(560,111225344864159680946511889),(562,122060220711062),(564,933471773848556985929699876905),(565,1031422181739896884),(566,6288121451133903653367538870837301),(571,140754200223796),(572,10201342039),(575,136353804124185),(583,1031424930988851252),(585,76171514195257415664402484),(587,126035018123768025208995866),(589,74357203016031898994720918),(590,864795044049289269),(591,139104932864215),(592,9003096602489420095684),(602,1139511321576022068),(610,12885426201),(614,9076897063189559279668),(615,85772107948053),(616,1080947480969256981),(618,3991983132392807325053002493891056829720805420),(634,74357424376962979915284614),(639,6420205617060791918644),(640,16644751446),(643,9335178535359395651772),(644,1139547611433148648),(648,136904768790711),(650,1072091135268264128056886992937),(654,1022575348967339911848835563557),(655,1112516666678607924),(656,139098758209588),(658,107598714970261185723138084),(659,13134550210374361489413),(661,111225344864159680141066285),(664,8892375604549394137252),(666,140754199961652),(667,1720442135448969278),(675,4464634542225271103526),(676,549490835948273695),(678,567611759503734256304188129306130849841196),(679,136904768675892),(681,8892375605649576943782),(684,16107044961),(685,1121520016703365172),(686,824242854582845526),(709,8449478085502699847732),(713,1013393482599088149),(715,1441214007528112169),(721,1396149973305188390),(726,1080950232232017972),(728,968374536339898420),(729,210014103412795),(736,65804249997893968256935446047940362281),(740,105563317608512),(741,37480722248663321169739820),(743,999917328870596761),(744,74356280534688833165500468),(746,8781690632659889864870),(749,1387144423049437213),(756,136902150586465),(768,131407076245678),(770,63473172362402495258932434535149191198),(771,136902150586393),(778,4464580475936642949149),(783,12214804534),(785,16644489270),(786,119988322814690197361541124),(788,72846562295392469364818062),(790,37783433390988081605623868),(793,7748189984737403504464144032432159),(801,1013416029231218712),(802,37783101291044111924076561),(803,8377402720568368475406257415856166),(804,113945095885355379990126633),(809,1015895),(813,136352327270425),(815,127006478434329),(817,8191322751509583790132),(831,1121528813467656244),(833,767589927672524290240012599351),(834,136353804419100),(835,136352394838089),(848,17181909224),(856,105563317411904),(857,15237519568823499931710),(859,12885893184),(860,9187523502031695700121),(865,1711436585126035516),(867,2535581006341135292622127065735221),(869,76473450434700799683182664),(896,1720442135448633391),(897,1787965337157812228),(899,4612231017761222754396),(901,13208364209916566986790),(906,3514653),(907,3547445),(908,105563317526592),(909,1022632168259496368033604354070),(910,134705074331846),(911,122060220588179),(913,9335115478367811158180),(921,139104932782273),(923,3547421),(924,6973414259195776606270),(925,968374535467376775),(928,1153060608667254963),(936,3481897),(937,9445872508951535780027),(938,3547433),(940,139104932995301),(941,1783483730447679532),(943,1819512527466643500),(944,1842030525603495980),(945,14942340130748496445506),(946,139102583455768),(948,6247591279737933690714596791722004),(949,12885696576),(953,819741997962616886),(959,1080982120351064196),(960,15532708012996233412658),(967,3547457),(971,4169428083101386858537),(973,3318087),(975,3449161),(976,933444573017660715312148398109),(985,3416405),(991,13208364209366676987945),(992,136905372795105),(995,1441187618913329169),(1004,3416421),(1005,3449189),(1006,3481957),(1012,3481959),(1025,3481969),(1028,15237560107816880586802),(1036,4612231017761222754364),(1037,604170053135926692917126078488),(1040,14942250052158476574726),(1043,15790975927630359339028),(1047,4501428928087922745382),(1049,3137893),(1057,123705326010384),(1060,4464634540573453582367),(1064,732933045890356351110408904742),(1065,8523395679379461947524),(1066,1134992872366907445),(1079,210014103363639),(1081,4612194981814492069919),(1084,11806479219254303899693),(1085,125352446599209),(1096,84114653020176),(1097,111225787599526599590420497),(1099,943345372842998735326683996233),(1109,2535581008456939921856173227614254),(1113,968382783818088601),(1126,74357424422001724364054665),(1132,4169428084750654242847),(1137,307042076661112988414421516332),(1140,1117012568181407864),(1146,2535581008456939921856172757729324),(1148,106109314777112),(1151,163),(1153,4612194980714980483113),(1154,287233222680611878381157646344),(1155,37783212016539602115854377),(1156,33249297426094277888819238),(1158,4612208498112744398893),(1159,4612077867331848757265),(1160,302206466937805720125092042900195741319176),(1164,562985691106377757),(1171,13208422760010325221414),(1175,4612194981816908169281),(1178,9150409303414520447096),(1180,36574286196931572561330238),(1185,15237519568823500128294),(1186,118209782268051),(1190,1121528813736091831),(1203,1135033558257049705),(1210,1035927977974374454),(1217,76473782561666368001384636),(1223,8855301951524279926928),(1226,4464634540573453697084),(1228,4464634540573453680671),(1231,2064508),(1232,15053020599040051101762),(1238,74357830281905344559308966),(1259,1035913684323213340),(1264,1720442135247331383),(1271,93091014645392451370721300),(1277,1441187618913443871),(1278,210015110283326),(1282,3383607),(1284,3416445),(1285,114859316620755654112813076),(1286,11474343244840013709350),(1288,3383679),(1289,3137917),(1290,1396151622304153638),(1291,138003139313814),(1293,77380144848943670346776751),(1295,11363757328498918924313),(1299,77380587570808036982833302),(1300,13208364209916567396422),(1302,3121473),(1303,106113140523038),(1304,34155954888307702462160927),(1307,111225640025578959729721392),(1308,84119082500126),(1309,1013415479542808606),(1313,19647332235247981995261972),(1315,886458763938104537795170590758),(1316,139104933036257),(1317,13134545706772720951337),(1318,210015110414398),(1321,1720442134173589559),(1322,1720443783441031223),(1323,3137857),(1324,12544330956260445290516),(1326,14020088509751603241019),(1327,549499632041312304),(1329,4612194981816908087334),(1330,2629943),(1334,1720437186572705854),(1335,15033376840),(1337,136905574121655),(1338,9445872508951536042172),(1339,140754200461527),(1342,1108005919286091926),(1343,140754200461495),(1346,1135012671898640540),(1347,3088693),(1350,1720437186975481918),(1353,14020088509750731038780),(1354,3416373),(1359,495447640419844144),(1361,34155880939183128199897108),(1363,1134990675491397656),(1367,136353804714048),(1368,86321931223104),(1369,76473782561672966145056988),(1370,84119082221596),(1371,83572547723273),(1372,3449209),(1373,9076811512390771531929),(1374,36574286156377732552253471),(1375,4464634540573453697072),(1376,1013428126947205273),(1377,3383655),(1378,13171443699621292458022),(1382,1720513060794449982),(1383,15301640217),(1385,139104932864183),(1388,9335137996365948010660),(1389,4612194981814492184624),(1390,7748821399743472791143216371433527),(1391,170978420703292),(1392,1076411992350638128),(1393,15101075577),(1394,309521886338902304169849552916),(1395,4612208486566060326967),(1396,4279937392065435312148),(1397,175926222905385),(1399,1711436585662906428),(1403,16912449633),(1404,15385052987366927048740),(1405,309520072064607569498224345126),(1409,257509664014224383754369138696),(1410,12214607926),(1411,10201341976),(1413,517249969382001810154369715882618668826668),(1415,292764215704682534),(1416,122060220711091),(1417,4612208471722317766685),(1419,4501428926438655279142),(1420,881448370989392170525762625604),(1422,4612235513111626752041),(1423,8302003220901925413017),(1425,8523409190181364228249),(1426,933473892936810283072366239785),(1430,139104932995287),(1431,299616552525263421529078882321),(1435,1396151622304178214),(1437,15034138710),(1440,125357211033664),(1441,96718677764131257546350633),(1442,8855464076159572877366),(1444,10469695516),(1445,35061247124809994111172628),(1446,36574286196931570010931217),(1447,981897982155882520),(1450,869298643609600052),(1452,1080989263283986504),(1453,10920940888539839766533),(1454,35061247124807245332086813),(1455,125356539945014),(1456,14362001433),(1458,3547447),(1467,131956697145449),(1469,11363487112520941248532),(1470,1026907584580100126),(1473,1860038327513047062),(1474,79172421296209),(1475,13577312602188096593959),(1477,93695551328666361425813529),(1481,131956831363177),(1482,819740900598718518),(1486,229256563433501),(1493,1445689568937689110),(1494,2398355982998929981462),(1496,34156213156235533949059120),(1498,9187334333253817720985),(1500,125352446664809),(1501,11363685274753373151252),(1503,3137895),(1504,131955757547545),(1506,105565935476894),(1511,13171538285660035973180),(1515,118210789040275),(1516,9150553435095270719608),(1522,33551491928950896100589612),(1523,210013029621815),(1524,1026920778719633462),(1525,34714098371530974360876913147404806476809793323014),(1527,123159664394313),(1528,122060220457095),(1530,999917328065290393),(1531,15034138720),(1532,12214255641),(1534,563016481458937918),(1536,122060220211335),(1541,117657945514070),(1544,37783396443449041405517855),(1545,126451958226985),(1546,9445872513900143747260),(1549,386578382959305066761281567924922548912145),(1552,864796144500588702),(1554,1139547610023682263),(1558,13208364209916567396390),(1560,1031444175261311109),(1561,138555176222816),(1562,563009331411722271),(1563,136905708339252),(1566,12214526006),(1567,4612077867333123825693),(1569,1013409981984587804),(1571,1139532208202645532),(1576,89464347903048400192700433),(1577,85772108734599),(1580,9003056068993060470933),(1582,1026944420367073308),(1583,9297978754048064987190),(1584,9298194926832661831741),(1585,1134992872836702269),(1586,15301640279),(1587,131949516365865),(1592,138553766912117),(1593,9445818456959444811983),(1595,1135032458745421929),(1601,1139547611097530583),(1603,14905446628855839596585),(1604,1004371444501381182),(1605,16643981409),(1606,1441214007528095785),(1612,1117018059497611305),(1614,1753209),(1615,210021687181374),(1617,108202698242201285109932073),(1618,2031713),(1624,11806208975238309740589),(1628,14020088509750529499195),(1629,1711436585461653596),(1634,113945095885355380191453225),(1637,8560329707622524969126),(1638,544997684567384131),(1642,3991983132392807325053001755931206494487461892),(1646,175930249584699),(1649,9076870068535266394247),(1656,2353039321721917269672125079879748),(1660,12064648055249806393410),(1664,31434469665959508711882760),(1666,549490835948290108),(1667,9150553435095270621214),(1668,126457663250599),(1670,35062317049478168128692244),(1675,9003096605238333579460),(1677,11437445230550093045801),(1679,1616826354777866278),(1680,257513593465923049908695498769),(1681,31133566412661804285370376),(1684,1135007168165814326),(1685,1720443784716410942),(1688,495449289687171103),(1689,31132238211059700178690070),(1692,25233924200),(1694,14905446628856175190060),(1696,139104933036225),(1697,107599010100150317097787465),(1700,136905372770529),(1701,11437445232199360462895),(1703,14020088513050138124341),(1704,13134545706773056495657),(1705,309520072839564499570479824976),(1708,9445872513900143747292),(1715,1108009218089869462),(1716,9076811512392851906713),(1721,139104933036273),(1723,126458804101254),(1726,14093821435703349223455),(1727,84122571825161),(1728,2150170654704944627616125928456236),(1741,122113314206249757130080309),(1743,7896134314484615553175),(1746,1396151622304153622),(1749,563016480854884414),(1750,4612208471721982025757),(1752,1441249191900184631),(1754,1441187618577842207),(1758,175926222913567),(1762,563013729458307101),(1763,1026904284635504661),(1765,2150190453584401461496005454520324),(1766,123705326305308),(1774,206716307046501),(1780,1108003719927685270),(1782,8227792849608137695270),(1784,1013428127551135879),(1785,999917327058518166),(1788,279808000370424893023302664236),(1795,123705326370846),(1799,563003284097769503),(1800,16643981399),(1801,2031703),(1807,3023169),(1810,1396198901975277621),(1813,108203030288100962167349295),(1814,10201260056),(1818,4828269243116819972885765104543256983550181382),(1821,131956831232041),(1823,74356280534697629862477956),(1824,1035927981732978822),(1825,2251602508857063349096448023543861),(1826,309517049787010571166598676524),(1831,12885614656),(1837,1035913683047718933),(1838,1441214007528112145),(1840,9335169517714511872120),(1845,9187527987483609169974),(1848,3800484178484351377449),(1849,123705326370844),(1850,3800322043400073584669),(1851,107598678076772488547999780),(1852,37783101291024319976538153),(1853,423374103127711782),(1854,123705594806296),(1855,35062317049477068147122196),(1857,287230501269325153310247092244),(1859,35061247115800046077345812),(1864,1835095),(1867,123705326370880),(1868,11363716799951167463444),(1870,35063018025749120331128852),(1874,77380587593335930254500013),(1875,9445872508951536099516),(1876,1607818055877165076),(1878,1080990367291875392),(1880,1080963974248079414),(1882,1026926276277772352),(1884,1080949680596918300),(1885,1035933475532513344),(1886,8855473088856117289024),(1887,8855464081656862548032),(1888,1441187619047645213),(1894,16643981337),(1895,8301723952636058116149),(1896,16644243576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2691951 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16dc1dc83bb19e1 0x271428b866f125e 0x1be435083e1134a 0xec4e386030bca) (w 0x2861b3835d0d76 0x1ae434f823b12a9 0xe844da86890a9e 0xec4e38367073a)) (q (w 0x29cc3268bb48477 0xccc1a08955118e 0x1fa441d8a4d13c2 0xec4e3823b1452) (w 0x342211dc6a706ce 0xbcc35c83b98816 0x2cda1ddc03b0b9e 0x98401481bb141a))) (q (q (w 0x26d41dd895502fe 0x192c32683951d22 0xec4e38367130a 0x14c05089cd0792) (w 0xef61af89cf00ae 0xf2434f868917ed 0x273c02b80a1139a 0x20ba205c05306be)) (q (w 0xeec38e895509a6 0xe741d08541136a 0x192c3268395077a 0x271c28b823b0816) (w 0xf2435383670076 0x15c02980a1139a 0x2fda050c35f139e 0x273c05089c505be)))) (q (q (q (w 0x115a050c9a506be 0x1f8407b878f0e2e 0x26947488d51136a 0xec4e38511138a) (w 0x8ee1af89cf0142 0xe860cd8ea91aa1 0x166433e86f914fd 0x45c05583a0877b)) (q (w 0xd7c4e7803b138e 0x28402983670616 0x102c07b8bee8817 0x1aec11d83bd138a) (w 0xd741af89cf00a6 0x228a11dc9a506ce 0xd0c06483331b8a 0x11c44da80f7022e))) (q (q (w 0xef44e289a50cde 0xd9c1ae823b0416 0x14c35d835f139e 0x32458988a28477) (w 0x8ec4aa8367022e 0xb221dec0530ce2 0xcf41de80d315be 0x8ec4aa81c306ce)) (q (w 0x273c050803b138e 0x2eac22a43bd86be 0x228c064811701a6 0x25540e18367067a) (w 0x28401d89c70476 0xef2205c35f139e 0xd9c029840b0622 0xdf41f481a2877b))))) (q (q (q (q (w 0x20fc54987851a9e 0x2c5c57d8a051062 0xa2c68d801f0a2a 0x17941de830b0ce6) (w 0xcf40e181090be2 0x1a9c050823b12aa 0x27244c2805700a6 0x273c01d89c706ce)) (q (w 0xf84288401f86be 0x32c0d482b080a7 0x2861658c2c80af 0x33a0d1c45f0f09) (w 0x75c15c401f803e 0x284452a89d08477 0x7d44e6874b0132 0x16c1b381c30f2e))) (q (q (w 0xec4e38573003e 0x1cec4aa4099934a 0x121c13789cf0132 0x1bc03689a510b6) (w 0xd9c60084d3019e 0x76c0f2406d803e 0x37ca04cc2d705a6 0x34040dd88b31aee)) (q (w 0xec07b80990666 0x78c4aa40998d12 0x216c2b9826f0132 0x271c0c6807100e6) (w 0x121c4e7803b01d6 0x7c02d8367134a 0x95c0f2401f80da 0xa7407e894505ae)))) (q (q (q (w 0x7e00f80ce80b7 0x39040a8406d97ee 0x91c0144071840e 0x63204cc2d305b2) (w 0x772067c0f301d2 0x106c47140f38bca 0x7760d5848e83b7 0x632123c3031d31)) (q (w 0x1bc03981fd0532 0x321c69e85a283fb 0x100c665425784d2 0xf2428442cb83ae) (w 0x26604c81508607 0x18603081991605 0x6662b681c3010d 0x19cc2e2819f0a45))) (q (q (w 0x19cc18985c5179e 0x2d540e7836e833f 0x4c00b4313863e 0x69c103400d801a) (w 0x4e0e8804f043e 0x6345eb83b90e3d 0x5e03780730572 0xae621081d31359)) (q (w 0x207c5b281c3148d 0x3a18fc8151586 0x60a1afc4c70982 0x9fc2968ad9030e) (w 0x29d46ac82ef0cae 0x1a042e686bb001a 0x13bc639418387fe 0x175412c809085df)))))) (q (q (q (q (q (w 0x18a40ba81371582 0x18aa048c4ef075a 0x8163008ea5040a 0xd243248683063d) (w 0x2b6212cc81f16ca 0xffc0d5814b1d4e 0x6ca006c6bb001a 0x39a01cc3550072)) (q (w 0x8020a5c5cd0036 0x175c31540138026 0x1cc0c641b38862 0xa741aac06f063f) (w 0xdbe0d383ca853b 0x3a607480c3081d 0xee60ea81050b61 0xca61cb832906dd))) (q (q (w 0x9ec009831f040d 0xffc06484ff0086 0x4e0d583a50532 0x2c62021c275084d) (w 0x9ec103431f8722 0xb4411981fe86df 0x54402c807085a3 0x3dc11d809880b3)) (q (w 0x100c28c844903ae 0xef607b8df28477 0x10b21e5c65f10ed 0xf04158440b852a) (w 0x14bc2998c5907e2 0x146420181ab074a 0x87c14b82b68783 0x6ac1d282b918b2)))) (q (q (q (w 0x108447f85190316 0xace14b82b28573 0x31621f8cd5112ad 0x10fc40444278846) (w 0x9c46da442d8526 0x252c0018874887f 0xaee07b82ba8893 0x11564b780031105)) (q (w 0xd5222bc30b0a29 0x10840eb829b128a 0x6e61ff81b88537 0x16ac2d389e10599) (w 0x123e081886a891b 0x2df4465868d0475 0x1246461856f1176 0x1a445c9823b16ed))) (q (q (w 0x13640b989a0892b 0x89e146822682e7 0x107a146c0f7091d 0x387c021441f8bca) (w 0x2e1c025448f9cba 0x28c417e87fd0312 0xfc21b81691212 0x55428b84dd0682)) (q (w 0x26a44d388c30bca 0xec16f80f702b2 0xb3424289b110fa 0x26bc2408459057a) (w 0x94c3c041558902 0x11c2e581cd0a2e 0x99c6d28b370c1a 0x2ec45b287d91006))))) (q (q (q (q (w 0x20fc41b88391076 0xbec3b18a6d0bd6 0x3a7457482270166 0x113c225850309fa) (w 0x19e435d84a508a2 0xa2c33d84af094e 0x44a889ab067a 0x26bc24081551362)) (q (w 0x20cc11240478902 0xf2464140b3891a 0xa6a023c0471916 0x1214446415591fe) (w 0x1a242af869e8313 0x11e0238c8b0cf6 0x896442856b10f9 0x11e02384810769))) (q (q (w 0x94e33e83e10d35 0x11e02384b115ed 0xa6e0cd8ea91495 0xec17ec4811351) (w 0x564461444b9916 0x2f941348cb0889f 0x20fc0b98be70dce 0x2cdc5028b650f0a)) (q (w 0xad20b9c1c3067a 0x9c446c8481089e 0x11c259820d0ab2 0x1664641420d8896) (w 0x39ac73a88a484d3 0x1bac6418a7f0b32 0x2c12227c6030cf6 0x29fc2cc82551ce2)))) (q (q (q (w 0x126633d86eb1906 0x129c4a681731a51 0xad40868127095e 0x390a0b9c49913e2) (w 0x9bc01f8d3105d6 0x5a40ac886711aa 0x5cc4ee810d024e 0x12bc25382b50932)) (q (w 0x29fc7388b94807f 0xa3c33d86eb089e 0x322c225820d007e 0x271a01fc0470962) (w 0x39fc04d4047874e 0x26e26986730616 0xcf45028e2508bd 0x5a43c2845282e7))) (q (q (w 0x255407b8437156a 0x4e62b681390332 0xb72106c03f003d 0x58c40386d70f1e) (w 0x58e2898415034a 0x16a147c49f0419 0x46344803b0022 0x29cc325864d0775)) (q (w 0x273432289a480b7 0x5a442d805b0792 0xb7c4e2803b138e 0x64457c835080b7) (w 0xd5401482070376 0x145c4d280eb0aca 0xec4e382df138a 0x1a2434f864b0516))))))) (q (q (q (q (q (q (w 0x26141e4817f04c2 0x16c4aa8159118e 0x26a014c03b138e 0x1ac422405b9b8e) (w 0x16c0cd854910d6 0x56c269830b0d4e 0x3c218816f0a26 0x94418286f303da)) (q (w 0x26ba02dc4a508b2 0x240c4f184d10742 0xd0473c406b8616 0x25a04dc88b10d6) (w 0xc2c04d80ff01aa 0x2844142409b82b6 0x89c0bfc7850b7e 0x9c41a08dbd186a))) (q (q (w 0x22144f188cb016e 0xec28d809b131a 0x26e353815b0cf2 0x1ac46480d513b1) (w 0x240c4f1406b8616 0xec04d806b13a6 0x12e4254805b02b6 0x83401f828f1866)) (q (w 0x18ca02dc20d02da 0x1e1c5088a951776 0x30d40c282270f0a 0x265c26888d10682) (w 0x2322035c30b0cf2 0x19e406a88bf0082 0xd0401740418616 0x4cc020886b1106)))) (q (q (q (w 0xc2c03583cd059a 0x89c2db817e8083 0x2dc1a08c35030a 0x263444289e31196) (w 0x1164353815b0082 0xc2c33c86890076 0x83402d816d0852 0xa3c61984a90972)) (q (w 0xa040d94041807e 0x81435a821f0c02 0x10c40328ab3093a 0xec182800f0ba6) (w 0x23fc61286ed0cf6 0x1ae24f8c3280b7 0x12f41ec409b803e 0x26c06ac4bd10d2))) (q (q (w 0x5cc3b385da8137 0x10401f809a82ff 0x22b40cc88988137 0x134c2a48ab48367) (w 0x10c425e86a70a26 0x16c0078c3310aa 0x129418286f303da 0x3a0a02dc01f06ba)) (q (w 0x58c26984f10ee6 0x39d44af82710bca 0x157c0d980bd0612 0x1bb461280d915a6) (w 0x19e4344803b0cf6 0x39e41a08ab481b3 0x30cc42a84bd115a 0x16c00f84a501b2))))) (q (q (q (q (w 0x3a1c1928c3281b3 0x396c13884bd0612 0x16c06c89e3114e 0x93a02dc6790076) (w 0xbc049839f0682 0x229402f8517043a 0x12e445388a9115a 0x30cc42a84bd0952)) (q (w 0x16c21482df093e 0x26c0868127003e 0xfc22c803b0082 0x2932020ced1003f) (w 0x5b44e7405b9422 0x17e00f8041007e 0x3a049cbc50659 0x1bc4190808105de))) (q (q (w 0x36625e89f88137 0x6440cd812d13b5 0xd7413782051486 0x9845ae41b390ca) (w 0xb9c30089610c56 0xbcc4b042058cf2 0x189c130855116ba 0x289c10284210c5e)) (q (w 0x81633c85d30e82 0x4fe06980f7027d 0x4fc10280bd0365 0x1941a0849d0126) (w 0x5d428588d30ba6 0x1bc427784f10442 0x22bc184835d0136 0xc2433c8d0c827f)))) (q (q (q (w 0x13c4469834109a6 0x64c0eb83bc8367 0x14dc151875f13ca 0x284454a87630e02) (w 0x1e143c3863b09ce 0x3b045a58d0d044e 0x27b40b088d30682 0xc2457489611336)) (q (w 0x19e425584bb13ea 0x129409f80bd0366 0x273c020805f115e 0x22bc06c803f003e) (w 0x3b200fc01f00be 0x17244b6403f8dea 0x17e2f282ac8083 0x10600f87330081))) (q (q (w 0x1041b38485154d 0x19f40f44041803e 0x1040c489ce81b3 0x6262f688f48083) (w 0x3504042817101a9 0x1740208ed10d12 0x3643504041803e 0x1aa06ac03b14fe)) (q (w 0x322c4e7406b89f6 0x25e4020817701b3 0x1dac4b64171803e 0x1040b88083003e) (w 0x83607b8436840b 0x81424f83750109 0x7e00f804102e2 0x602020ce2b09a9)))))) (q (q (q (q (q (w 0x87a0b8c69109e2 0x23fc204418191fe 0x1a647f8068840b 0xd4a10fc8ff10a5) (w 0x23fc1f5422791fe 0x3ee47f80fa849f 0x8ca140c8ff0b15 0x23fc71f423391fe)) (q (w 0xa3e47f85d0850b 0xb42009c8ff0025 0x23fc13f42ad91fe 0xb4647f831284ff) (w 0x145c5f2802319a9 0x60a16eca4b0ace 0xbae26582e78de2 0xb9401183e700fd))) (q (q (w 0x1c541b2813b027a 0x209c13a82670f0e 0x243448c823f173a 0xc2433c89ed13ea) (w 0x10dc3fe402393f2 0x10dc3fe804280ff 0x1a1c4bc42e58bca 0x5fc45742ef9362)) (q (w 0x97c4f282ef13ea 0x184a189c9f51362 0x279403fc5e500fe 0x1094177827504be) (w 0x3b4407b817510ca 0xc4c4b089f51362 0x2f4574431381b2 0xbbc4b083090cf2)))) (q (q (q (w 0x45c04e81fe864b 0x2761aa898f0762 0x251416982d91166 0x3dc0eb816102ea) (w 0x3b44189868d064a 0x22bc06c82ef06ba 0xc9619288ae865b 0x2a542ec8c310431)) (q (w 0xdac551878713b6 0x173c0a1864b0cba 0x27d413883090366 0x3dc6b38b23001e) (w 0x8c05e86911da2 0xc94189801f017a 0x36445782ef065a 0x2b405c80068047))) (q (q (w 0x944fc40078516 0x219460d88d2815b 0x39841fb817502c2 0x266c4f6801f027e) (w 0x3b4445783090046 0x281438a8d4b015a 0x2f42ed87670ede 0xbbc14588af13da)) (q (w 0x2b64f28c8b139e 0x145c2b28ac50291 0x305436a89db0b6a 0xe740dd82d70126) (w 0x58432c864b0cc2 0x13bc6f48bf5077a 0x8c378813f1cc2 0x2794177835d1362))))) (q (q (q (q (w 0x258406c80f70d22 0x14ca049ced1015a 0x192c32e8031035a 0x4dc6f4871f031a) (w 0xc607b869109de 0x2b61a0811d0c65 0x2b405cc16111a5 0x4ec09e807900f6)) (q (w 0x20c441287371422 0xc244cd801f15de 0x2f433988651da2 0x5d404989f9115e) (w 0x3b4406c89e505de 0x154c730813e80f3 0x285457781bb13f2 0x1d9c38b8a051062))) (q (q (w 0x258414585db0cf2 0x7c03c81550842 0xbbc18480231da2 0x24203dc0d9115e) (w 0x4fc73080918bea 0x3b4406c82ef0046 0x1634298409380f2 0x2b944ed83870322)) (q (w 0x23a405e8433047e 0x258407b8b231ace 0x180c00f83d30d4e 0x22bc18489b10046) (w 0xbbc03d8ed101b2 0x19cc03c868d0a72 0xb72011c09313f2 0x8b408f811d0236)))) (q (q (q (w 0x1c5473b813b027a 0x1dbc1c88ac30fba 0xa8c14d87670eda 0x1e60cd8679017a) (w 0x1c0a03dc4dd037d 0x362049c0e101ba 0x8e768802302da 0x2d9471a80e10589)) (q (w 0xcec1458aef1062 0x28b45a140e18616 0x46e185834115de 0x274a025c5b30095) (w 0x230a09bc56b0aee 0x2924440413d836a 0x8c15a86890912 0x6b6244888a827f))) (q (q (w 0x16dc65d88971aa5 0x25bc4b881b38bca 0x4cc44141b5826e 0x122444282250366) (w 0x19cc344803b003e 0x8c15a813f1866 0x5c4461413f835a 0x67c5048951068a)) (q (w 0x145c65d80b512d2 0x269c5ac81230ac2 0x29244d986a70266 0x21f434484590cf2) (w 0x26bc01d89a91356 0x8c00f813f134a 0x1c5c02240b5856a 0x1f94418819306f2)))))))) (q (q (q (q (q (q (q (w 0x1a9c19c86c115ca 0xd2447c40458ce6 0x1bdc06a8875006e 0x222c2f288811c76) (w 0x2a7a099c03b110a 0x134c278886b0682 0x8c01d88850bca 0x5941078c8c827f)) (q (w 0x2d2c31d8a5e82e3 0xc240b8886b0682 0x58c26584cf10d2 0x38ec33d86ed027e) (w 0x19e42f2888103da 0xad4099887704e2 0x8c01d8885016a 0x164c022413f9116))) (q (q (w 0x4fc619830b0236 0x220433c813310ee 0x122444388851116 0x2d471d82b5003e) (w 0x26ca022c0230076 0x3544a8821102ce 0x127c4d240d58dee 0x4ce0228023056a)) (q (w 0x1f9419984f103e5 0x46c19c81fb1186 0x254409989b30616 0x3544b4819904e2) (w 0x26bc2f28679016e 0x11443e89a51352 0x2d471d82b5003e 0x2242022c0230076)))) (q (q (q (w 0x179419e817f091e 0x356240806c816b 0x18f444982ab1085 0x16dc36387ff0c7e) (w 0x274c353838d0716 0x2092099c30b026e 0xf345778957041a 0x6d418581330366)) (q (w 0x4ea099c673026e 0x234405588ad015a 0x3dc0b0811702da 0x1f6c6a1835b12be) (w 0x209441587371422 0x145c360819f1062 0x2764353830b0aca 0xec09989e312ee))) (q (q (w 0xb7c08681270106 0x30cc33980eb06aa 0x3543448a4909f6 0x2b60228023003e) (w 0x366c51884191041 0x1e140e484dd00f6 0xcf40b98087016a 0x4f203dc56108b2)) (q (w 0xb9442b815d02d2 0x269403d895101ee 0x116409189b31492 0x20c4b489ab0d12) (w 0xb7c4d385610cee 0x2b401d89a9135e 0x1ee0228023003e 0x3dc21b87851919))))) (q (q (q (q (w 0x66445189550612 0x12044e3896d0272 0x21e01d8e3b0106 0x25c401b83491475) (w 0x1a9c76786c0806f 0x10dc04288250ce6 0xdc4a580f715a6 0x20c01d89710bca)) (q (w 0x29a01bc03b1c76 0x29e19e830b08ae 0x241a056c1a306d1 0x19e424f80850616) (w 0x11403d8087006e 0x218a01bc01f0046 0x39d409a88ad02de 0x28545028785067a))) (q (q (w 0xa2c01d89e30386 0x11403d808312ee 0xc2c1f940878046 0x58404288d10ce6) (w 0xd3c043895f15a6 0x20c00f803712ee 0x230a01bc023008a 0x21e46c8b8502ba)) (q (w 0x26cc46186790235 0x21c4d28ad302c2 0x6644a880f700fe 0x9c401d89a91c76) (w 0xdc4d7808312d2 0x8c00f804500f6 0x1161848078806f 0x8c01b803f00b9)))) (q (q (q (w 0x8040f38206807f 0x1ee301860680f3 0x127c04284330c85 0x166403d88811106) (w 0xad4350860304ee 0xfc01b80230dea 0xad4036403f80ba 0x1f04036405d84a2)) (q (w 0x230a03dc2b50792 0xf64022807f82ca 0x26a44d5897d02de 0x311a022c9a70076) (w 0x1d3454a838f13de 0x2adc42b826f03ee 0x66c2b380b7008a 0x12244d489a5134e))) (q (q (w 0x1bac03d805d0076 0x269403f8856808b 0x1e3c3e381850912 0x19cc1858aef1062) (w 0x1ec15a80451866 0xfc00f8023006e 0x133c4f78868808b 0x2104583888102de)) (q (w 0x1f843aa871718a2 0x220c2b9819b1aa2 0x1ec022888510fa 0xdc011803b00ba) (w 0x34408b403f807e 0x116078815909ea 0x22ea02ec0830ed5 0x11457b8e0f0016)))))) (q (q (q (q (q (w 0x192c32686650776 0xf240f783550d3e 0x434344803b08b2 0x952022c05d01d6) (w 0x1f643a887e9004e 0x346c3ba8779152a 0x1ee582833d05fa 0x1f1c240815d10ad)) (q (w 0xc2c57788310f1e 0x1a246b9867915ee 0x1ea03fc05d008a 0x19ec6418a7f0b32) (w 0x11402e803b0dd6 0x2bdc7078140808b 0x116022807f00ba 0x176022816100d9))) (q (q (w 0xeec451802512a9 0x30cc325864d0052 0x7bc4b689c90d3e 0x20c34484290792) (w 0xe8c6e64025808a 0x2fc4a58ad312f6 0x25b41288b4112de 0x20c01d896912e2)) (q (w 0x1ee01d80468053 0x9c4e2816d046d 0x2a543ec87510fd2 0xcf468d87750ef2) (w 0x9e64185990516 0x314403fc175109d 0x66c6a887e10eaa 0x9c4aa895112ae)))) (q (q (q (w 0x29fc2af859900f6 0x9e375867b1906 0xc2c01d83f31195 0x9441f8407b8ce6) (w 0x2322043c95512a2 0x25341f988c31aa2 0x29c3ed807b010e 0x19cc1858aef1056)) (q (w 0x17401480271866 0xdc01f8025008a 0x155200fc01f0046 0x8e28c81d70806) (w 0x75c16c829d0131 0x2702012c68f0842 0x9e4d8801f08e2 0xa61b18a571499))) (q (q (w 0x27e401bc17912f1 0x7c23c8c0a807f 0x3a4401a404580da 0x257a01ac01f008a) (w 0x2d82022c9e30636 0x38b202ec475003e 0x20c445407b8106 0x1ec727408792ee)) (q (w 0x9c00f805d046a 0x9c00f82f680f7 0x254406d812e814f 0x2d603d80a708fa) (w 0x29a05bc653014d 0x29449740bf88fa 0x269c53183dd0222 0xc24079824700a6))))) (q (q (q (q (w 0x25f433982bd0162 0x29c01d89a91356 0x1c2a052c027017e 0x287c1238dcb1bf2) (w 0x1e1c5618a9516f6 0x18425684bf0f0a 0x38ec138814d191a 0x25f44d589a9014a)) (q (w 0xec05b8673017e 0x2f040588309004e 0x18603d801f016a 0x8d2052c4710469) (w 0x292053c01f0ca6 0x30fc70340a5803e 0xd405380a510fa 0x18411a807b0612))) (q (q (w 0x2d244504061803e 0x25a2030c061003e 0x39f2041c87d0106 0x8d401a806108e2) (w 0x21f201ac01f00ba 0x10a4748406180ba 0x17400f8235006a 0x11c40304027804e)) (q (w 0xd600f805d046a 0x230c487817510ad 0x11c401a802702c2 0x11bc036807b0ca6) (w 0x7e00f805d046a 0x14aa013c2170399 0x1a3c01140358446 0x176241801e8047)))) (q (q (q (w 0x25ca030c3cb12e1 0xb344f889e102f2 0x25aa03dc5ab0b4e 0x223a052c9c302f2) (w 0x121c00f40a782f2 0x1bc417a81828163 0x19b419e8994816b 0xe205bc30b003e)) (q (w 0x17343408d1706be 0xc5c28c858d025a 0x11c4f340398de2 0xcf40138b36808f) (w 0x100c28c8722804f 0x25a40bc89a4817f 0x6ec269844681a3 0x2d9419e8b3708da))) (q (q (w 0x35640a8a11103e 0x7a06dc6531345 0x1ec4e440f38916 0x269c17589ae80f7) (w 0x2b8c4b44111913e 0x282c1b9411b934a 0x11442738a951412 0x34143c383e90952)) (q (w 0x19b40c2862d07e6 0x48e1a0801f0d4e 0x3ce07980b110f9 0x26da07ec0fd0319) (w 0x554097c9a30af6 0x116c079801f16ee 0x367c0124133803e 0xb2c11d840d137e))))))) (q (q (q (q (q (q (w 0xc8c079868f0046 0x7a011c01f0266 0x8ec4d140259772 0x945c980f30d1e) (w 0x7c01186030b02 0x38428e88248047 0x113422880af0d82 0x27c18583cf054a)) (q (w 0x58475a8b7d067a 0x49c33686a702ee 0x2fa414580f3021a 0x9845704025803e) (w 0x174c0c384d30c4e 0x3c36581338862 0x26a09bc6f10102 0x2441af800f0266))) (q (q (w 0x1bc475a8081067a 0x3cc0128c7702ee 0x8c5f48b770abe 0x7c0af801f025e) (w 0x7a012c01f08b6 0x2c44a84133993a 0x4e60b080f28163 0x114405780e11185)) (q (w 0x27c1538139090e 0x49c336830b067a 0x7c14580f3021a 0x3cc00f81770d6e) (w 0x94036851b0162 0x2d41eb409f8046 0x1b400f818f003e 0x7c1918025013e)))) (q (q (q (w 0x18244378026804b 0x3a1c5028a1104ce 0x2f418487671d3a 0x9e00f866d0bb6) (w 0x26ac013816d1d71 0x3cc30189a51d62 0x269474b801f0b02 0x7c01285810046)) (q (w 0x454079402381e6 0x49c0e2861e804b 0x7c0798155021a 0x3cc0aa861e804f) (w 0x1c0d0409f803e 0x3cc08681270c2a 0xcf410b828b0e2e 0x19b434a881f16ca))) (q (q (w 0xbec6d84007803e 0x3c1eb8065030e 0x35406983ad1ace 0x1a34013809f000a) (w 0x207c5b2878f0842 0x8c00f866d0d2a 0x9e0bb80f2800b 0x34204fc01f0d6e)) (q (w 0x1404f40af890e 0x140c7801e800b 0x2aec4654005804a 0x3dc199834105ae) (w 0x2a4023409f8d22 0x3cc0868127013e 0x27e00f866d0d2a 0x27c4ac80b7008d))))) (q (q (q (q (w 0x14191409f8046 0x268a002c06d003e 0x27416940098012 0x25140ba82f31166) (w 0x3cc0eb80f702c2 0x14301835d0162 0xf52002c133013e 0x8e011801f000e)) (q (w 0x8a04ec4871185 0x16079800502da 0x5dc011c6b7003d 0x1603680f3000a) (w 0x14e4241801f08e6 0x5b41ea409f803e 0x1c02e80f300da 0x1e00f813308b2))) (q (q (w 0x255400f86151885 0x58445d40a981e6 0x1c4aa80a90163 0x7c35b805d01e6) (w 0x26cc08889a4800f 0x142b4856f0ac6 0x1c099845900ba 0x7c336822b003e)) (q (w 0x2d670389a48153 0x27c00f80a912e9 0x7c04f8ebb000e 0x19b400540a9800e) (w 0x4cc22c80f3021a 0x2692005c0a9003e 0x27c4eb80b782da 0x116400f80050ade)))) (q (q (q (w 0x16a05ec0f30266 0x3b0407787850a7a 0x1419e830b017a 0x275a02dc13308b2) (w 0x16c05a40bd8582 0x3cc00580050ade 0x1c00f813308b2 0x7c04f89750152)) (q (w 0x27c00f8ebb000e 0x5ac0794007800e 0x2bc0bb89d08017 0x16e079801f06ba) (w 0xf52054ca2f01e5 0x3745f583150016 0xb1410b84e70b4e 0x49c1a48c110436))) (q (q (w 0x282438b80f3021a 0x207c5b2828b102e 0x7c353866d0d2a 0x259a02dc05b0152) (w 0xd7404f801f01a2 0x7c002805b0ade 0x2f2054c13308b2 0x7c02d800b013e)) (q (w 0x1c02e80a90d4e 0x7a003c01f0c3e 0x2f140dc400b8c2a 0x3e44e681ff0132) (w 0x3045a6826103aa 0x21241a0885b018e 0x2ac40b68169022e 0x7c04f866d002e)))))) (q (q (q (q (q (w 0x3cc00380f70d22 0x5e0a2805d0266 0x2e00f800b07a9 0x7c02e84870235) (w 0x27c466835480b7 0x3cc00380f70d22 0x2c02d40998266 0x1da44ca4017802e)) (q (w 0x1a4433681170156 0x4cc079800701ee 0x174036405b803e 0x1a54543805a8153) (w 0x26451c8ab50612 0x3cc00f866d0152 0x2da00bc01700ba 0x7c02e80050ade))) (q (q (w 0x5c099845901e6 0x4dc09189b280b7 0x3cc08681270682 0x58424840998612) (w 0x12544eb80310132 0x15bc2b48ebb08b6 0x2a427d80050ac6 0xaf422c809f003e)) (q (w 0x157c09980f3000e 0x2a4013805b002e 0x3cc0b680a8800b 0x4e400f809d0016) (w 0x29ba003c0230152 0x2e002801f0b0e 0x254401c83d31365 0x2c6338c1310f6)))) (q (q (q (w 0x7c2b885830b0e 0x39ca005c007000a 0x230c02e89a50132 0x161c079857d0b06) (w 0x157c43d8c67062e 0x1c002801f1826 0x192c61884a0802f 0x26942788d69043e)) (q (w 0x5c53e800f00ba 0x319c609887b062e 0x7c00280070b0e 0x3cc00580f70d22) (w 0x7c003858712d2 0xeb41a34005800a 0x3cc0bb806c800f 0x11cc012805d000a))) (q (q (w 0x134c5924005803e 0xa7c069845e8017 0x5e2f2833d102a 0x7e002831d0ea5) (w 0xc6a011c11510fd 0x179408440258622 0xc65028646804f 0x2bac66e824514a9)) (q (w 0x12dc01240398d4e 0x544119804c804b 0x1c6a026c1d50402 0x1cc038405b940a) (w 0xacc0c0405d831a 0x54411881d1040a 0x1c6002806f040e 0x15c0a881d30409))))) (q (q (q (q (w 0x1c40c6805d00e6 0x36aa038c0050532 0xcf42b886950016 0x1ce19e84688017) (w 0x25aa013c56d004d 0x266002887f0006 0x81204fc1d102a1 0x174211806f06de)) (q (w 0xa641ff812d15b2 0x2a600281ab074a 0x222c2a786530229 0x144cf83e10eb2) (w 0x267c13485588157 0x32943498653046a 0x153c2378114815f 0xad40028ca50b32))) (q (q (w 0x11c42498234816b 0x2d404389af06ba 0x1a4c27d80af0d76 0x21e2428005194a) (w 0x141d284270561 0x194c16f8234815f 0x70c12540b58d26 0x1e1417e80b7867a)) (q (w 0x2d471d827106d2 0x21c301803b067a 0x11dc11a40b5994a 0x1a4c27d86f908de) (w 0x1aec002835d0c06 0x21e6528087016a 0x21c65284810105 0x18ec5874087960a)))) (q (q (q (w 0x2d60e18271004e 0x36a043c485010d 0x17dc0a5811508f6 0x267c378801f0302) (w 0x3205ec0050316 0x1bc4173835f0856 0x1404380a91102 0x2a600282b6801b)) (q (w 0x30a060c0050561 0x1406540c3800a 0x32e0028394818f 0xe9206ac005072d) (w 0x1414a40db800a 0x3be002829681c3 0xaba079c0050361 0x1419540f9800a))) (q (q (w 0x46e00283b28223 0xf92091c0050685 0x14200412d800a 0x4de0028c368267) (w 0x81209cc0050809 0x14208413b800a 0x4fe002841c827b 0x10e2034c00500d1)) (q (w 0x142214141800a 0x53600283268297 0x11aa0aac00508b9 0x1423b4159800a) (w 0x58e00283f482bf 0x13320b3c0050969 0x1428f416b800a 0x5ce002852082e3))))))))) (q (q (q (q (q (q (q (q (w 0x14d20bbc005049d 0x142a7417f800a 0x64e002855a8307 0x103a0ccc0050501) (w 0x140f5419b800a 0x6e002801a833f 0x39a03ac00500e9 0x142d840e7800a)) (q (w 0x68e002828e8343 0x62a0d6c0050415 0x14062418b800a 0x6c60028440818b) (w 0x16b2064c0050191 0x1406641b5800a 0x6e60028662819b 0xdc20dfc0050cfd))) (q (q (w 0x140d541c5800a 0xe00280028357 0x42a0e4c0050485 0x14028410b800a) (w 0x6a600281a880a3 0xfb20d3c005034d 0x1414c41cd800a 0x4e002801283a3)) (q (w 0x9920e9c00503f9 0x140ee41d7800a 0x15e002805683bb 0xca2074c00501d1) (w 0x141dc41e7800a 0x7be00282d083d7 0xf020f9c0050471 0x1422a41f7800a)))) (q (q (q (w 0x7f6002844883f7 0x102a100c0050571 0x1415d4205800a 0x4ec037809e800b) (w 0x36c0e880af00ba 0x63c4fa409f8356 0x267c055800d0417 0x15c40398694801b)) (q (w 0xe7450b40ab8cd6 0x18fc17d8ca3182a 0xb24161836101a6 0x1d445028ac30f16) (w 0x9bc03381f50e96 0x26c42b9817510ca 0xcf403686f10156 0x194c08a8b2d0386))) (q (q (w 0x7d6006899f010e 0x22f41a48ded04b1 0x19ac2b8869502c2 0x2cb40fa897912da) (w 0x267c0438003022a 0x45600681c30ca6 0x94443b80ab1119 0x4544408765014e)) (q (w 0x456006899f010e 0x25dc055849f13e9 0x4544e689bf02f2 0x194c4cf8087001a) (w 0x5c41cc8c58801b 0x1bc0a8805500b2 0x6ac06d81d100ba 0x11cc10480b880ab))))) (q (q (q (q (w 0x1540118685155e 0x3bc054806d0852 0x174037820704fe 0x36c001801303a2) (w 0xffc0d58539010e 0x36c08c834c80ab 0x1541ff80871102 0x1bcc0b8825280b3)) (q (w 0x16443f8473111a 0x6ac1ff80551102 0x21c0364055810e 0xc05586b680b3) (w 0x12f41888ae680bb 0x2ae338816d115e 0x6fc02e800312f2 0xf8c5ad8a5880bb))) (q (q (w 0x39143ad86330e06 0x1904148804901ca 0x2854164837d085a 0x1ecc5048a110a7e) (w 0x17bc3c78b650eaa 0x205c40a8cc50be2 0x1a9c19e8319103e 0x151c2398aaf0d2a)) (q (w 0x70c33886930ae2 0x8d46a48e108093 0xc60e1803081cb 0x4001804901c9) (w 0x3402a805900ba 0x2204128834c8093 0x223202ac0870092 0x15443f84731a92)))) (q (q (q (w 0x12604380491102 0x4da02ac2df0415 0x1760d583e102e2 0x27d423980550045) (w 0x11202ac04900ba 0x5b445684bd0622 0xc4bb8087139a 0x34024888b00aa)) (q (w 0x2f4023400d8a72 0x39c2fb8180808b 0x11444240478316 0x7c128804713ca) (w 0x194c2e686f106b2 0xfba022c087133e 0x2a14453807904c2 0x4c0b880af0402))) (q (q (w 0xc35d81ab07fe 0xc0418782028027 0x11e1bd8dab0436 0x338c023824103c1) (w 0x86c2f185a70aaa 0x3cc16740498002 0x3c42788a7d01f6 0x15634683170b1a)) (q (w 0x5b46318b13113d 0x163434680490b0e 0x1aec19e83230a32 0x16402280130ce2) (w 0x8c00186b7001a 0x19c46d6401388e6 0x1240b688ae8093 0x25e402a88d300bb)))))) (q (q (q (q (q (w 0x394001825113ca 0x4c02c800d008a 0x221401d834c8027 0x2ba009c00d0026) (w 0x2fc20180710d9a 0x260a022c0db0356 0x13ac372800f0d4a 0x1561af80db09a6)) (q (w 0x74038c09304b9 0xec10540798286 0x36006801313c6 0xcf40c28a651715) (w 0x2d9412b83628027 0x4c302883f0f1e 0x17bc3b183c501c6 0x12a419e81c30be2))) (q (q (w 0x54c00640af8972 0x4aa05ec05904a2 0x3340c640bf821a 0x11d45b0800c819b) (w 0xc205ec0bd001a 0x2f407f4031873a 0x944311400d801a 0x34043895512be)) (q (w 0xb1c6a48960817b 0x344aa895f017a 0xfec0ed400d810e 0x69430786ad0452) (w 0x1e5c01387850ffa 0x9c419e80b70bca 0x5c4b440b78b0a 0x1a5402c8179090e)))) (q (q (q (w 0x34301899f1726 0xdfa05ec3230cd6 0x1a4c4cf80bd008a 0x3d40f9818c81c7) (w 0x150c1ce84651622 0x2a3437184d30c6e 0x3965618a110bca 0x1184073c17510c9)) (q (w 0x26c42af80e50ffa 0x36c16f809f03a2 0x279400685e50356 0xcf4022849f111a) (w 0x38c24f888d12f2 0x11602c899f02f2 0x30204fc33d17f9 0x2b7445382fb0192))) (q (q (w 0x1e3c5048a1100ee 0x1a5440f8817102a 0x1a9c0d5800d013e 0x2e4c00186b70cce) (w 0x114095800d0c06 0x22bc0b4886481c7 0x20943fe807708c2 0xcf42f2825f01ca)) (q (w 0x7444bc89e51362 0x6ac06d800305be 0x34071888d0d4e 0x1aec0fb804505be) (w 0x1160068603008a 0x43416f8ed1017e 0x1d44d84045808a 0x127c4f2407590fa))))) (q (q (q (q (w 0x146c05b807481c7 0x11402c800d0002 0x2dc24f8978816f 0x1644cf817901c6) (w 0x2d421d40b7817a 0x2d605b8045001a 0x249a071cc3313f1 0x396080863b1a3e)) (q (w 0x2d407181790989 0x16404380bd016e 0x3ec53e819e816b 0x146407884f1000e) (w 0x19ac55f40078d1a 0x342c18271067a 0x47417440b7808a 0xe2403183be817b))) (q (q (w 0xf1404983ab0836 0x18ec3568da50382 0x134c03c40ef8b0a 0x1d6c3cd80ef14a6) (w 0x1164301875f0ec2 0xaa03cc33d0a72 0x2ec0ca806300fa 0x170406e809306ee)) (q (w 0x18ec3568da50382 0x200c3c28a050f0e 0x9c419e83690f16 0xb2414986248057) (w 0x170400e80931b4a 0x294c26984e10286 0x281430180790056 0x1e243cf87851422)))) (q (q (q (w 0xcf41b4878b1006 0x17ac0d2402b84e2 0x2852031c585082e 0xcf40de87010c76) (w 0x2f203cca11140a 0x1e4015807d85fe 0x1e1c3c5880300c6 0x5b445783690f0a)) (q (w 0x26c4446800711a6 0x44cf80b713da 0xcf402c80b50076 0x1e022800d04e2) (w 0xec0038ecd017e 0x3444d94007816a 0x10f408f84968127 0x2ee35684e10956))) (q (q (w 0x21c00384870125 0x24c01b80e28127 0x21c05a803b000e 0x7e4585400780b2) (w 0x28242f584e10112 0xcd452f81bd1706 0x10fc5d687850f0e 0x9c419e86a701ae)) (q (w 0x5b444240378ce2 0x229c1c08001006e 0x114013827107de 0x2dc00680070d4e) (w 0x56c465409380b2 0x9c1f788a70126 0x3413880070d4e 0x2232049c059008a))))))) (q (q (q (q (q (q (w 0x9c1c0803702da 0x9c41f788af0d4e 0x9c0ad88d2804f 0xfbc049803b115e) (w 0x1140008271016e 0x9e006800700b2 0x16a01bc48b1109 0xc1bf405b812a)) (q (w 0x1a4c049c02712d2 0x64c43b4095890e 0x64c4f240b5911a 0x64c4b440b792e2) (w 0x24e02c80270126 0x2fe013809505dd 0x214202dcac300b5 0x58402d874b02ca))) (q (q (w 0x2fc0c988bd09e2 0x70c2f281470692 0x1a9c02c8603016e 0x161404a8027000e) (w 0x1e022800d0126 0x254003803b05dd 0x1d464e8007804e 0x9e00381f100b2)) (q (w 0x11c401380070695 0x122411a4045804e 0x9c02284710d26 0xbec55e4007800e) (w 0x16f46a58106804f 0x32e4135863b0c6e 0x2b0c50480770d86 0x1e143c3890d140a)))) (q (q (q (w 0xc4425e867113f6 0x16613c81fe808b 0x16e00382df0c45 0x9c44b0866b1091) (w 0x317c0b4884e8127 0x17944b180290736 0x24c01d8959093e 0x9c44aa88750682)) (q (w 0x255443a80b103fa 0x1c4a88585010e 0x92a006c05b001a 0x28442f286b30096) (w 0x1c5fc800c8053 0x3461e8952801b 0xffc0264007800e 0x12e241806c801b))) (q (q (w 0x36c0b181d10319 0xd3402dc0070356 0x6b4043c00703d6 0x7ac02d888b07fe) (w 0x11cc0114093800e 0x27d4006805a812b 0x1c0eb81ab111a 0x1c049809500a6)) (q (w 0x26c2049c48b001b 0x34003848900a6 0x3140c6400d8126 0x1c0ee80e102b2) (w 0x21dc16f865a8127 0x1a440f581ef00b6 0x4ea04ac00703ae 0x26644cf828d027a))))) (q (q (q (q (w 0xbec335848b0392 0x1a44006860303ae 0x2fe00381eb00b6 0xb545ec802d0559) (w 0x27e409d81cf027a 0x75c0d580e1017e 0xb6003869103ba 0xccc16b83411a0d)) (q (w 0x20945088d2b017f 0x12f434880e115de 0x21c24589e5115e 0x24c16f802d0ce2) (w 0x75c17d801b03d6 0x3274016c007001a 0x5411981fe810f 0x58c02d806f03aa))) (q (q (w 0x340eb82fb0356 0x2704003801b13ca 0x11fa006c02d010e 0x21c006888d005a) (w 0x254006c00700a6 0x327400180a2802b 0xb600a800d155e 0x1344b5805b0e31)) (q (w 0xb434583e103de 0x6ac0eb800d002a 0x285c034400d800e 0x157407481cd050a) (w 0x116407080db02c6 0x1bc400f80070d22 0x1419980ac802b 0x1a4422c81630aba)))) (q (q (q (w 0x342b68271000e 0x8bc01a824c803f 0x323457585b3146e 0x20743c78a111006) (w 0x9c428d881f102a 0xb62f2800d0ada 0x36c09f877f0335 0xd6003869101c2)) (q (w 0xdfa026c04b01b1 0x14e1ae899f002a 0x4ec5fa8df100a9 0x7341428333031a) (w 0x36c0b1800501d2 0x1c348835d01c2 0x1a5440a8a1105c6 0x14c4f189f70ae2))) (q (q (w 0x134003801b0cd6 0x547684053801a 0xd7402989f513f2 0x1401b4053809a) (w 0xb43c783690666 0x19ac2c18695103e 0x9c400386910036 0x7c768402d801a)) (q (w 0x1c00d802d13ca 0xa145fa401f80a6 0x1c34880e102c6 0x3400d8c12805b) (w 0x32240164037800e 0x36c00280e90666 0x4ac029c0070d22 0xde00f835d006e)))))) (q (q (q (q (q (w 0x32402acdc5115d 0x24d4002819b0666 0x1a441ae80db02c6 0x1c01b801f0ce2) (w 0x22a00fc0371da2 0xf1c1e88283080e 0x2f14232804f02fa 0x68c0c681a10936)) (q (w 0x26ba01bc005039a 0x1b40d684810b32 0x534629404f800e 0x68409e822703ca) (w 0x36c081812d0246 0x1c348800d0036 0x13e027801e80b7 0x222a037c50d0059))) (q (q (w 0x36c53b806f01fe 0x1c128800d0022 0xda027c01f009e 0xad40b180cf02ce) (w 0x34008869100da 0x180c1ae8007006a 0xd60a2801f009e 0x180c1ae86f902bd)) (q (w 0xd601a801f009e 0x231c465841f1185 0x7945f884d302ae 0x48c0d0813d0666) (w 0x38ec1388691051a 0x6c006804f0c06 0xde01a8007003e 0x43402d81df118d)))) (q (q (q (w 0xd600f8035006e 0x10ea01bc8731109 0x1bc01b834115b6 0x21400880db14ee) (w 0x9c400f8035093e 0x1c00d804f001a 0x29dc037805b0242 0x36c00f8011006a)) (q (w 0x1d200fc007001a 0x7c280403588e2 0x13e239888c806f 0x11c4237807500d9) (w 0x11d401b847300b7 0x7c1ac4037806e 0x1a4c01a806c803f 0x11d400f803708de))) (q (q (w 0x120c4b6401f803e 0x9cc00f800312f2 0x15c4029897a806b 0x25dc4b88979002a) (w 0x7c003801b0006 0x2b8c4464015801a 0x7c01a801510ee 0x19ac2698938802b)) (q (w 0x25e475e8333005a 0xc00280e912e2 0x1a4400f801b01b6 0x250a016c603000e) (w 0x6ec1ef85bf035e 0x2ff435382e1102a 0x1794335869505aa 0x22340cc80a70ada))))) (q (q (q (q (w 0xb443b888510d6 0xb343488015006a 0x6c07082bd0046 0x49c00f800d000e) (w 0x13c0018aae802b 0x12a00dc01f08b2 0x58c07482851582 0x540d8897910ee)) (q (w 0x36c00d80230d22 0x54c00f800701c2 0x6e00f876a802b 0x25b453b806f0d61) (w 0x25a400880db0036 0x7c006801512d6 0x3600f8e4f000e 0x72c006800303b1))) (q (q (w 0x1c00a800d0272 0x362928528800f 0x602008c0c70319 0x55406082f1034e) (w 0x5602b818d0186 0x1a440cd81a308c9 0x38405f401b81aa 0x6a4060401f8d22)) (q (w 0x332016c1b5031a 0x6a407e4035818a 0x7ac01a813302d6 0x60a01ac6890196) (w 0xde59d804d0792 0xdc37c815f05ed 0x3240284037809a 0x1c12a404b8d12)))) (q (q (q (w 0xb402582b4809f 0x1a2418181730222 0xb6026803705ee 0x20dc1d480bb19f1) (w 0x13741c28d7d1462 0x10c42b815d1186 0x1f2c3eb87fd063e 0x145c01e80f508be)) (q (w 0xf633a85e50ac2 0x2840be81bb00b1 0x4ec06980f10512 0x6a402b81170152) (w 0xcf401e818d018e 0xed42f2804f0ac2 0x74c075802d113e 0x32c01b82f70306))) (q (q (w 0x89c610402d809a 0x79c00281cd002a 0x26ac016895103d6 0xc0c2ac812710fa) (w 0x13401b82f70d12 0x13401d82fd0902 0x52016c76b090a 0x7ac00281cd0276)) (q (w 0xb6016806c806f 0x1b401680030569 0xe741ed82c8805b 0x70c233846301a6) (w 0x34cc6bf81e2807b 0x3dc0b54043867a 0x9bc02189510097 0x159c064816910ae)))))))) (q (q (q (q (q (q (w 0x792021c007134e 0x68419989fd0662 0x3dc00281cd1422 0x943608951104a) (w 0x12c4021889f18c6 0x21f459689b30d4e 0x26a44d784850cea 0x32c01d8969134e)) (q (w 0x1c0268689005a 0x9602685e90902 0x39473d85c3065d 0xc44316831b0026) (w 0xcf42b386a70cde 0x9403640138386 0x10e0f48182804b 0x134016804f8076))) (q (q (w 0x9600380250c06 0xb6a016c1c30065 0x1b4237804d004a 0x1c24389a6804b) (w 0xcc0df89da8067 0x1c01289b713b2 0x68c58f835e8067 0x3540e6804b02ee)) (q (w 0x13634880250de2 0xce019800718c9 0x42c0078df10319 0x20406a806500ae) (w 0x63c39c80518de2 0x940198669067a 0x3a029c99f0256 0x9ec0c3845b0122)))) (q (q (q (w 0x1bc402880810276 0x2ddc02cc0070abe 0x94029825b000e 0x192029c007133e) (w 0xe9c048800f004e 0x232a013c6f10102 0x1ce4032406d82c2 0x9c0368091001e)) (q (w 0x327a013c6f10102 0x7429381430c6e 0x1c43ad401d8afa 0xc3417f826300db) (w 0x2d9419e8abd1092 0x2342037c695103e 0x218c00e806f02ba 0x278c0b688ad026a))) (q (q (w 0xcf40128073004e 0x205c3ec881f0f1e 0x15f434a88151422 0x85200ec0330cd2) (w 0x149c0ce800d0c6e 0x212403782610726 0x21040b7843510d2 0x1e3c19e8127026a)) (q (w 0x1a5440b87d9103e 0x9437886690afa 0x23409a8840801b 0x2041908885001e) (w 0x207c3c7833d00e6 0x21ac01284f10de2 0x1ec00e888b001a 0x15f434a88151422))))) (q (q (q (q (w 0xcc334812700a6 0x9427d8023133e 0x22ec17d8998801b 0x584026805100b2) (w 0x1a4401b401d804a 0xcc334801d12be 0x4d403f401d8256 0x1a5440f878f0682)) (q (w 0x1340588025009a 0x4ec2834027804a 0x12c0d1801b142e 0x6e34880f7039a) (w 0xd74012802712be 0xcc2be80d50cd2 0x8c006801d0256 0xa841ea400d933e))) (q (q (w 0x76012833d02da 0x2df4024816d075d 0x1c0128161003a 0x2fd40d181c4803b) (w 0x134c0b688990d22 0x941a082a11b56 0x8e0128161013a 0x116a013c00717d1)) (q (w 0x8c0038027040a 0x7664e800d003a 0x207c3c7800b0071 0x1a9c40b8a0906da) (w 0x1a5440a8a11001a 0x2e01986690afa 0x11c2698539085d 0x73416c83331b56)))) (q (q (q (w 0x1a4407b8aeb000a 0x1a5440f878f01c2 0x187c01986690afa 0x123400681270016) (w 0x15f434a88151422 0x32740198669003a 0x10ac50d400b8256 0x4ec378835f0da2)) (q (w 0x3e41fe8116801b 0x74c0a581ff0352 0x142c2e981870c56 0x9ec006809b0442) (w 0x27d437880510276 0x44c232401d893e 0x6441ce80238372 0x2444f289051a46))) (q (q (w 0x6fc33a809b06be 0x281405e806c804f 0x65c0ce87850f0e 0xbec1208d2106c2) (w 0x8841af806502ee 0xe34033802709de 0x2194457826f1362 0x6fc0ba816d13da)) (q (w 0x9e19e80250de2 0x2584013857f00e9 0x27d40b0804d11a6 0x267c08d801d093e) (w 0x760938033004a 0x22b2013c0ab0049 0xa1c468816d0092 0x940b080270196)))))) (w 0x6f 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,1581209),(2,1108003718585311385),(3,229),(4,139103322161238),(5,544997133334880280),(6,9335137992517120139440),(7,14631420108),(8,84122639941766),(9,1393940871747597631065733428401117489984151577),(10,64986810307294872915197992),(11,113949191107594434233507895),(12,623986461795815583985099784252),(13,76473561115161392106102937),(14,64985408066485205271584792),(15,9150553435093189795903),(16,2292179712301459104015973872050238),(17,999917328065134745),(18,224),(19,9150274180030455619639),(20,562165247649023744225686252846745488031784),(21,1416186775837188234289509678459644312204275269725826834461),(22,4058752127206559244329),(23,4612194981816908103740),(24,124828933147782788946518057),(25,917604),(26,1121514516997447720),(27,64985408070988804898955319),(29,2040039),(30,40878264097695863098256161605138440233),(31,1117016410968490048),(32,32702359277124525600797663009032324197346728927276),(33,9187559539077065400361),(34,20771479608898944014757494410958856221),(36,562985691240456221),(37,9076897080783959957652),(39,1121528263913168937),(42,74959156763273938116026430),(43,103364361756712),(45,8053776408),(46,614086267208168641724647137311),(47,36876406948852789460729918),(48,105563317649472),(49,13577312588443731632169),(52,9445872513900143394990),(53,136904298913916),(58,123703111778328),(59,1711436586065338397),(60,15237519547379801776169),(61,1720443234557886550),(62,15384877323888829390877),(65,136894030020632),(66,138555177050236),(68,114852565098911132782436397),(75,10603446297),(76,117653516058648),(77,9335137992517187502295),(78,10604191774),(79,4612231016111619448887),(82,1013427572224737344),(87,1393947677893437113075669809631639315019014169),(89,1026879545892585537),(90,8302003190660120182808),(91,8486515702028105990208),(92,1117016412914647070),(93,229254281551901),(99,10268876933),(101,2040053),(106,2072821),(111,1139534415212249113),(112,1499315),(113,138546787582048),(115,1117016412914647056),(117,136903627317395),(118,140754200436776),(132,36876296250373396387782697),(133,134153036308627),(135,100066161860671),(140,9187577559523157352663),(145,136901949841558),(146,7896071240446439505981),(147,548888),(148,10201538584),(149,1245305),(151,1026938370905677910),(157,16980091054),(160,1139547611097309341),(161,8855477608954727702660),(164,1603340847884836937),(167,35063018219430295808540720),(187,1153060609002799278),(188,16980385985),(191,17181909175),(196,309519166071403799054708588588),(198,9798992004),(201,136904298913985),(209,1107994922022281365),(214,16712007863),(217,309520072839546484622080311369),(219,1026915284114505769),(223,136905372737751),(227,13134644792563942072388),(230,1108003718115483801),(244,1080992019110461481),(245,118209782013992),(246,136904298946775),(253,125351036977176),(265,563013729458053149),(269,563016481257619518),(270,13245325257006199382081),(282,117655797940248),(286,136896714440768),(292,68626385287509873659948683947267604530),(323,1121530463808921815),(340,31434764827383183528214545),(351,63477898210887006263669869452288516147),(358,7181353014),(368,309521583996848027255427629122),(374,14362280022),(379,16711860310),(386,9187564039927376830671),(387,111225344855152481691770897),(410,562985691509088278),(422,16644243480),(427,105565935550622),(428,1753174),(431,139103322218702),(447,2031768),(449,136896043286552),(463,13208377720165357969481),(481,279807395833728110513388732462),(541,15435874329),(560,111225344864159680946511889),(591,139104932864215),(610,12885426201),(643,9335178535359395651772),(678,567611759503734256304188129306130849841196),(715,1441214007528112169),(790,37783433390988081605623868),(793,7748189984737403504464144032432159),(859,12885893184),(899,4612231017761222754396),(967,3547457),(976,933444573017660715312148398109),(991,13208364209366676987945),(1004,3416421),(1025,3481969),(1036,4612231017761222754364),(1037,604170053135926692917126078488),(1057,123705326010384),(1060,4464634540573453582367),(1084,11806479219254303899693),(1109,2535581008456939921856173227614254),(1160,302206466937805720125092042900195741319176),(1175,4612194981816908169281),(1226,4464634540573453697084),(1228,4464634540573453680671),(1231,2064508),(1284,3416445),(1288,3383679),(1289,3137917),(1316,139104933036257),(1318,210015110414398),(1326,14020088509751603241019),(1369,76473782561672966145056988),(1371,83572547723273),(1372,3449209),(1377,3383655),(1382,1720513060794449982),(1383,15301640217),(1422,4612235513111626752041),(1431,299616552525263421529078882321),(1442,8855464076159572877366),(1446,36574286196931570010931217),(1447,981897982155882520),(1455,125356539945014),(1456,14362001433),(1458,3547447),(1467,131956697145449),(1477,93695551328666361425813529),(1500,125352446664809),(1503,3137895),(1506,105565935476894),(1524,1026920778719633462),(1532,12214255641),(1552,864796144500588702),(1558,13208364209916567396390),(1569,1013409981984587804),(1582,1026944420367073308),(1584,9298194926832661831741),(1585,1134992872836702269),(1592,138553766912117),(1612,1117018059497611305),(1614,1753209),(1629,1711436585461653596),(1638,544997684567384131),(1685,1720443784716410942),(1692,25233924200),(1728,2150170654704944627616125928456236),(1749,563016480854884414),(1754,1441187618577842207),(1766,123705326305308),(1774,206716307046501),(1801,2031703),(1826,309517049787010571166598676524),(1878,1080990367291875392),(1884,1080949680596918300),(1887,8855464081656862548032),(1894,16643981337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2691951 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x5b44698213115d 0x12a01cc02502c2 0x257c07581eb0022 0xe406582870d12) (w 0x743378025006e 0x6fc02e40118066 0x940df80b9004a 0x13c4fa4037803a)) (q (w 0xde0038011006e 0x258400f816d00a9 0x6fc021401f804a 0x4401b801f0076) (w 0xcc012801d0cde 0xc140074011800e 0x3e0f684cb0282 0x178c3748bbf0f7d))) (q (q (w 0x5ec352827d0c56 0x2d3c21885d31566 0x26c182817709a6 0x21d407681ed0196) (w 0xec44286f302fe 0x104a00ec025001e 0x52404787d70062 0x1b5417c85b500d2)) (q (w 0x4ec13e800c8063 0x1b5430b8030801b 0x19842228131001a 0x13bc01e817b0cb2) (w 0xd5c00e835f0856 0x157c07681ed0d12 0x145c0bf88750232 0x1bcc065803b110a)))) (q (q (q (w 0x2442006c025001e 0x5944208ab704de 0x32c08c855f09e2 0x21d401d88850386) (w 0x3e37980ed02fe 0x21040b7804910d1 0x21ac00680850552 0x21d40e1833d001e)) (q (w 0x1d407688850abe 0xec065811902fe 0x44445888d0de6 0x941ae800b046a) (w 0xc35b400b8066 0x12e4383400d8016 0x4a2007c6690b86 0x6fc4bc400d801a))) (q (q (w 0x3405a800312ee 0x2e012800b0132 0x37c071400d8916 0x94006800b09f6) (w 0x760bf8bf88023 0x46006801105d9 0x20fc35e85c30c65 0x1dd45b280af1412)) (q (w 0x9427d8b8b0212 0xaf4000866f0d4e 0x347664031867a 0xcd4018400d8016) (w 0x26ac4d48b1d01ae 0x2c019823d1186 0x2c244803b0d4e 0x3437980ed0022))))) (q (q (q (q (w 0x4c4d44031804a 0x13ec11e89ab113e 0xaf40008033004a 0xc40ad84890076) (w 0x9400686f301da 0x2c00e80110016 0x46012800d0de6 0x157c00680cb0231)) (q (w 0x2c5b080250022 0x26bc244800a801b 0x308400a400b801a 0x7ac3488005039a) (w 0x384c005400d8006 0x4e23a800a8023 0x5643480031135 0x9403a84710015))) (q (q (w 0x2e00980110d26 0x464bc80031119 0x4e00585e50059 0x5c42c817510fd) (w 0x943348ddd169a 0x217200bc00b0ac2 0x1c62e401d82ea 0x19a45978842805b)) (q (w 0x180c0b688af1d72 0x310c012802d0016 0x72016c02506fe 0x276c3358bb9169a) (w 0x1c01283410016 0x201c3c78db4803b 0x39c018c46104ea 0x2c2f2801700ea)))) (q (q (q (w 0x50a00bc0250682 0x5d4566885f0a0e 0x42c02b818d01ea 0x266440a82fb1422) (w 0x180c3348ddd169a 0x941a080d50016 0xc1c03e83c28067 0x1e1c3c580bb1006)) (q (w 0xc46da85ed0bd6 0x1d4073800b04ea 0x7409380170066 0x1d200bc0250012) (w 0x7400b85750aee 0x5e1bf80250016 0x205418682670051 0x37744cc80331092))) (q (q (w 0x25845f488750cd2 0x5c166895712a6 0x5e00383410016 0x279403a80630055) (w 0x2ae409380251a72 0x4c3c588030f12 0x1f43c280791932 0xd0413883690f0e)) (q (w 0x2232009c0070016 0x7600388831bba 0x7401280130011 0x9c41b487891572) (w 0x1c0058c990682 0x255c6ee89608013 0x284455c807b0012 0x9c41b487850f12)))))) (q (q (q (q (q (w 0xd0401680171932 0x267c005802509f6 0x2744694009800e 0x58401240098012) (w 0x492004c00906fe 0x1532009c01902da 0x17ac40b8301061e 0xb8434a88190bda)) (q (w 0x50c63040178aea 0x2c301816d00ae 0x1e3c2cb82fb004a 0x26546d5881f09a6) (w 0x27c6388bb90d2a 0x1c19e86bb0016 0x16dc009401d804e 0x26dc11a812f0cd2))) (q (q (w 0x2435d8025003a 0x4e003835d0016 0x206400ec5ed1155 0x2fa4334870705c2) (w 0xb344ab8961168a 0x24093800b0c06 0xc3c6c04027800e 0x36ac2f685eb0602)) (q (w 0x1c1c1708819001e 0x223433485b70aea 0xcf40098883110e 0x49c0058009004e) (w 0x6c0124009800e 0xd7464e800f81aa 0xd7400782350012 0x2292007c34d0012)))) (q (q (q (w 0x17b42f588170a9a 0x34e41888301061e 0x7c5bb89950436 0x14338816d0666) (w 0x2c30180250d22 0xb82009c007057a 0x15d400c8707003a 0x26dc11a86690b6e)) (q (w 0xaf416681270016 0x1c007899f0012 0x19a42db80168033 0x640098883111a) (w 0xaf4166800f133e 0x1c093800b0012 0x229402289d28013 0x1c4ea89571192))) (q (q (w 0x31844548020801f 0x18b400585b70622 0x2c2db86710d4e 0x5840b6800f021e) (w 0x2c24f899f00ea 0x1a4c11a803b024e 0x71a007c0250012 0x17c41b83b70fb2)) (q (w 0x1a9c2db892f1a56 0x158424f887d010a 0x220c43a8885067a 0x8d401d800b001e) (w 0x1c01280090d26 0x14340db8022801f 0x31c0d1800d178a 0x32c002804b02c2))))) (q (q (q (q (w 0x1c012817f0d12 0x41440d802e800b 0x6ec16a82d90666 0x22142f2821d185a) (w 0x157c04280051106 0x3c07081ad1492 0x1a4c06582350d12 0x2c01280090076)) (q (w 0x1da002c00706ba 0x274c19e8d2b1426 0x1a9c0058957114a 0x122c0024009800e) (w 0x347668004801b 0x32ec52e8188801f 0x28445048a4d0112 0x19bc35387850f0e))) (q (q (w 0x92009c00b0b6e 0x1c567401780d6 0x17c1fc80408033 0x145c497821d0042) (w 0x2c2db86a70bca 0x157c01d843b0037 0xc0434480cb0d3e 0x2c2db862d061e)) (q (w 0x5c1a086710d4e 0x2ca00ec005001e 0x844a8401f800e 0x16dc00f801d12b2) (w 0xec00583410032 0x157c0008005002e 0x3c34480cb0d3e 0x23240ad8008803b)))) (q (q (q (w 0x6a004c007004a 0xcf4005802f0602 0x7c00988790876 0x157c01d800b067a) (w 0x5c34480cb0d3e 0x3912009c005001e 0xe7c19f833704da 0x87401081b3029e)) (q (w 0x25644a88b5f0a2e 0x242db8013059a 0x1a7c2af801d0ce2 0x1a24065803b0016) (w 0x1c000800f002e 0x318c44e80208013 0x1aec316831118c2 0x2c2db86710d4e))) (q (q (w 0x48c08180968027 0x6400983330682 0x7a400b803b006a 0x2415e81ad059a) (w 0x2c301800f0076 0x2702002c007000a 0x1600282f7001a 0x267c01281790d6d)) (q (w 0x944cf849f0022 0x9400280a50916 0x1ac0128005007e 0x260128005014a) (w 0x360128dcd10ed 0x3afc34a87a10916 0x14301896f12e6 0x2433380010016))))))) (q (q (q (w 0xc0954001800e 0x7ea000c0010007 0x3e00380050916 0x6cc0b684bd0029) (w 0x15840c988770106 0x7ec00883830cde 0x1c002800b004a 0x276c0c9896e8023)) (q (w 0xafc1244007800e 0x5243eb8ac31422 0x3ab44b485e50a2e 0x252c01d8689016e) (w 0x19bc353860312f2 0x9400280070b6e 0x64c76640078016 0x400880070027))) (q (q (w 0x32000c009004a 0x1e840018061021a 0x333417086950bca 0x199c00785b70aea) (w 0xb340058009000a 0x1312000c001057a 0x9400280110026 0x61ac80010012)) (w 0x16c000400388e6 0x11d400040038006 0x6 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h42 h44 h59 h63 h64 h80 h92 h100 h106
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2691951 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3828,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1037 u92 92),(R u37 Z1970 37),(R Z2858 u127 127)⟩,⟨⟨(R Z297 u69 69),Z3931,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1224,(R u44 (R u42 Z2234 42) 44),(R u121 Z2977 121)⟩,⟨⟨Z556,Z4006,Z556,Z556⟩,Z1504,(R u44 Z2440 44),Z3319⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4083,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 (R u65 Z1698 65) 101),Z2664,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1077 21),Z2028,Z2900⟩,⟨⟨(R u65 Z443 65),Z3951,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,(R u101 Z2322 101),(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R Z643 u5 5),Z4026,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1538,Z2562,Z3425⟩,⟨⟨Z903,Z4100,Z903,Z903⟩,Z1773,(R Z2696 u100 100),Z3658⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3895,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1129,(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨Z486,Z3968,Z486,Z486⟩,(R Z1362 u28 28),Z2358,(R Z3181 u64 64)⟩,⟨⟨(R u80 Z712 80),Z4044,(R u80 Z712 80),(R u80 Z712 80)⟩,(R u63 Z1563 63),Z2613,Z3493⟩,⟨⟨Z944,Z4130,Z944,Z944⟩,(R u37 Z1878 37),Z2769,Z3722⟩⟩,⟨⟨⟨Z155,Z3913,Z155,Z155⟩,Z1182,(R Z2196 u59 59),(R u121 Z2944 121)⟩,⟨⟨Z529,Z3986,Z529,Z529⟩,(R u21 Z1449 21),(R u63 Z2398 63),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u80 Z810 80),Z4062,(R u80 Z810 80),(R u80 Z810 80)⟩,(R (R Z1627 u16 16) u28 28),Z2648,Z3525⟩,⟨⟨Z983,Z4149,Z983,Z983⟩,(R u37 Z1908 37),Z2804,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1044 21),(R u101 Z1987 101),Z2866⟩,⟨⟨(R Z323 u5 5),Z3935,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1235,(R u44 (R u42 Z2238 42) 44),(R u121 Z3028 121)⟩,⟨⟨Z560,Z4011,Z560,Z560⟩,Z1512,Z2469,Z3325⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4087,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u42 Z1723 42),Z2668,Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1083 21),Z2033,Z2908⟩,⟨⟨Z455,Z3955,Z455,Z455⟩,(R Z1312 u28 28),(R u42 Z2335 42),(R u57 Z3111 57)⟩,⟨⟨Z651,Z4030,Z651,Z651⟩,Z1544,Z2567,Z3437⟩,⟨⟨Z923,(R Z4107 u100 100),Z923,Z923⟩,Z1787,(R u37 (R u21 Z2719 21) 37),Z3665⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3899,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1140 21),(R Z2112 u106 106),(R u121 Z2932 121)⟩,⟨⟨Z497,Z3973,Z497,Z497⟩,(R (R Z1366 u28 28) u59 59),Z2370,Z3193⟩,⟨⟨(R Z747 u16 16),Z4048,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u63 Z1572 63),(R Z2618 u59 59),Z3505⟩,⟨⟨Z956,Z4135,Z956,Z956⟩,(R u101 Z1890 101),Z2777,Z3756⟩⟩,⟨⟨⟨Z161,Z3918,Z161,Z161⟩,Z1193,(R Z2220 u108 108),(R u57 Z2948 57)⟩,⟨⟨Z541,Z3990,Z541,Z541⟩,Z1470,Z2404,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u80 Z814 80),(R Z4067 u100 100),(R u80 Z814 80),(R u80 Z814 80)⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2652,Z3564⟩,⟨⟨Z989,Z4154,Z989,Z989⟩,(R u37 Z1913 37),Z2813,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),(R u101 Z2000 101),Z2882⟩,⟨⟨(R Z347 u69 69),Z3940,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u57 Z1248 57),(R u37 Z2290 37),(R u121 Z3041 121)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4017,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1516,(R u80 Z2481 80),Z3331⟩,⟨⟨Z883,Z4091,Z883,Z883⟩,(R u42 Z1729 42),Z2677,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1103 85),Z2051,(R u57 Z2915 57)⟩,⟨⟨Z471,Z3959,Z471,Z471⟩,(R Z1335 u92 92),(R u42 Z2341 42),(R u57 Z3124 57)⟩,⟨⟨(R Z666 u69 69),Z4035,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1551,Z2590,Z3452⟩,⟨⟨Z929,(R Z4111 u100 100),Z929,Z929⟩,Z1811,(R u101 (R u85 Z2745 85) 101),Z3707⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3903,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1156 85),(R u44 (R u42 Z2130 42) 44),(R u121 Z2936 121)⟩,⟨⟨(R Z510 u106 106),Z3977,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1384,(R Z2380 u106 106),Z3204⟩,⟨⟨(R u80 Z752 80),(R Z4053 u100 100),(R u80 Z752 80),(R u80 Z752 80)⟩,Z1585,Z2639,Z3512⟩,⟨⟨Z968,Z4139,Z968,Z968⟩,(R u101 Z1895 101),Z2792,Z3762⟩⟩,⟨⟨⟨Z178,Z3922,Z178,Z178⟩,Z1200,(R u44 (R u42 Z2225 42) 44),(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨Z545,Z3997,Z545,Z545⟩,(R u85 Z1487 85),Z2415,Z3304⟩,⟨⟨(R u80 Z819 80),Z4072,(R u80 Z819 80),(R u80 Z819 80)⟩,(R u80 Z1652 80),Z2656,Z3570⟩,⟨⟨(R Z1011 u28 28),Z4158,(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R u101 Z1937 101),(R u63 Z2824 63),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1068 85),Z2019,Z2887⟩,⟨⟨(R u65 Z434 65),Z3945,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1271 121),(R u101 Z2304 101),(R Z3099 u108 108)⟩,⟨⟨Z618,Z4021,Z618,Z618⟩,Z1527,(R u121 Z2516 121),Z3341⟩,⟨⟨Z897,Z4096,Z897,Z897⟩,(R (R Z1759 u100 100) u106 106),Z2684,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),Z2064,(R u57 Z2924 57)⟩,⟨⟨Z476,Z3964,Z476,Z476⟩,Z1339,(R u42 Z2346 42),(R Z3155 u127 127)⟩,⟨⟨Z671,Z4040,Z671,Z671⟩,Z1558,Z2594,Z3460⟩,⟨⟨Z934,Z4126,Z934,Z934⟩,(R u44 Z1820 44),Z2765,Z3713⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3908,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1167 85),Z2170,(R u121 Z2940 121)⟩,⟨⟨Z520,Z3982,Z520,Z520⟩,(R Z1391 u92 92),(R u63 Z2390 63),Z3208⟩,⟨⟨(R u80 Z804 80),Z4058,(R u80 Z804 80),(R u80 Z804 80)⟩,(R Z1603 u127 127),Z2644,Z3519⟩,⟨⟨Z972,Z4144,Z972,Z972⟩,(R u101 (R Z1904 u69 69) 101),Z2796,Z3776⟩⟩,⟨⟨⟨Z261,Z3926,Z261,Z261⟩,Z1214,(R u44 Z2230 44),(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z550,Z4001,Z550,Z550⟩,Z1496,(R Z2434 u127 127),(R Z3314 u127 127)⟩,⟨⟨(R u80 Z823 80),Z4076,(R u80 Z823 80),(R u80 Z823 80)⟩,(R u37 (R u1 Z1672 1) 37),Z2660,Z3577⟩,⟨⟨Z1016,Z4165,Z1016,Z1016⟩,(R u37 Z1959 37),Z2842,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3829,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1039 u92 92),(R u37 Z1972 37),Z2859⟩,⟨⟨(R Z298 u69 69),Z3932,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1229,(R u44 (R u42 Z2235 42) 44),(R u121 Z2979 121)⟩,⟨⟨Z557,Z4007,Z557,Z557⟩,Z1507,(R u44 Z2446 44),Z3321⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4084,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u101 (R u65 Z1703 65) 101),Z2665,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1078 21),Z2029,Z2901⟩,⟨⟨(R u65 Z447 65),Z3952,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1309 u28 28),Z2325,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R Z644 u5 5),Z4027,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1539,Z2563,Z3427⟩,⟨⟨Z906,(R Z4104 u100 100),Z906,Z906⟩,Z1775,Z2700,Z3660⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3896,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1130 21),(R u121 Z2102 121),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z488,(R Z3969 u100 100),Z488,Z488⟩,(R (R Z1363 u28 28) u59 59),Z2359,(R Z3182 u64 64)⟩,⟨⟨Z722,Z4045,Z722,Z722⟩,(R u63 Z1566 63),(R Z2615 u59 59),Z3495⟩,⟨⟨Z945,Z4131,Z945,Z945⟩,(R u37 Z1882 37),Z2770,Z3724⟩⟩,⟨⟨⟨Z157,Z3914,Z157,Z157⟩,Z1187,(R Z2217 u108 108),(R u121 Z2945 121)⟩,⟨⟨Z531,Z3987,Z531,Z531⟩,(R u21 Z1452 21),(R u63 Z2399 63),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u80 Z811 80),Z4063,(R u80 Z811 80),(R u80 Z811 80)⟩,(R (R Z1628 u28 28) u64 64),Z2649,Z3531⟩,⟨⟨Z984,Z4150,Z984,Z984⟩,(R u37 Z1910 37),Z2806,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),Z2875⟩,⟨⟨Z333,Z3936,Z333,Z333⟩,(R u57 Z1239 57),(R u44 (R u42 Z2239 42) 44),(R u121 Z3029 121)⟩,⟨⟨Z564,Z4012,Z564,Z564⟩,Z1513,(R u80 Z2470 80),Z3327⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4088,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1724,Z2672,Z3617⟩⟩,⟨⟨⟨Z61,Z3876,Z61,Z61⟩,(R u21 Z1085 21),Z2045,Z2909⟩,⟨⟨Z459,Z3956,Z459,Z459⟩,Z1313,(R u42 Z2336 42),(R u57 Z3112 57)⟩,⟨⟨Z654,Z4031,Z654,Z654⟩,Z1545,Z2580,Z3445⟩,⟨⟨Z924,(R Z4108 u100 100),Z924,Z924⟩,Z1791,(R u37 (R u21 Z2720 21) 37),Z3668⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3900,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1142 21),(R u44 (R u42 Z2118 42) 44),(R u121 Z2933 121)⟩,⟨⟨Z499,Z3974,Z499,Z499⟩,(R Z1367 u59 59),Z2371,Z3197⟩,⟨⟨(R Z748 u16 16),Z4050,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u63 Z1573 63),(R Z2619 u59 59),Z3508⟩,⟨⟨Z957,Z4136,Z957,Z957⟩,(R u101 Z1891 101),Z2778,Z3758⟩⟩,⟨⟨⟨Z163,Z3919,Z163,Z163⟩,Z1195,(R Z2221 u108 108),(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨Z542,Z3991,Z542,Z542⟩,(R u85 Z1475 85),Z2409,Z3301⟩,⟨⟨(R u80 Z815 80),Z4069,(R u80 Z815 80),(R u80 Z815 80)⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2653,Z3566⟩,⟨⟨Z990,Z4155,Z990,Z990⟩,(R u101 Z1932 101),(R u63 Z2814 63),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1064 85),Z2009,(R Z2884 u64 64)⟩,⟨⟨Z402,Z3941,Z402,Z402⟩,(R u57 Z1251 57),(R u37 Z2291 37),Z3052⟩,⟨⟨(R u80 Z592 80),Z4018,(R u80 Z592 80),(R u80 Z592 80)⟩,Z1518,(R Z2482 u108 108),Z3333⟩,⟨⟨Z894,Z4092,Z894,Z894⟩,(R u42 Z1732 42),Z2678,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1104 85),Z2052,(R u57 Z2916 57)⟩,⟨⟨(R u42 Z472 42),Z3961,(R u42 Z472 42),(R u42 Z472 42)⟩,(R Z1336 u92 92),(R u42 Z2342 42),(R u121 Z3137 121)⟩,⟨⟨(R Z668 u69 69),Z4036,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1553,Z2591,Z3454⟩,⟨⟨Z930,(R Z4112 u100 100),Z930,Z930⟩,(R Z1813 u100 100),(R u101 (R u85 Z2746 85) 101),Z3708⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3904,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1157 85),(R u44 (R u42 Z2132 42) 44),(R u121 Z2937 121)⟩,⟨⟨Z512,Z3978,Z512,Z512⟩,(R Z1388 u92 92),Z2382,Z3205⟩,⟨⟨(R u80 Z753 80),Z4055,(R u80 Z753 80),(R u80 Z753 80)⟩,Z1591,Z2641,Z3514⟩,⟨⟨Z969,Z4141,Z969,Z969⟩,(R u101 Z1896 101),Z2793,Z3763⟩⟩,⟨⟨⟨Z181,Z3923,Z181,Z181⟩,Z1201,(R u44 (R u42 Z2226 42) 44),(R u57 Z2953 57)⟩,⟨⟨Z546,Z3998,Z546,Z546⟩,(R u85 Z1488 85),Z2421,Z3307⟩,⟨⟨(R u80 Z820 80),Z4073,(R u80 Z820 80),(R u80 Z820 80)⟩,(R Z1654 u92 92),Z2657,Z3572⟩,⟨⟨(R Z1013 u28 28),Z4159,(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R u101 Z1939 101),Z2829,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3861,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1069 85),Z2023,Z2888⟩,⟨⟨(R u65 Z437 65),Z3946,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1274 121),(R u101 Z2313 101),(R Z3100 u92 92)⟩,⟨⟨Z619,(R Z4022 u100 100),Z619,Z619⟩,Z1532,Z2541,Z3352⟩,⟨⟨Z898,Z4097,Z898,Z898⟩,(R (R Z1760 u100 100) u106 106),Z2686,Z3649⟩⟩,⟨⟨⟨Z87,Z3884,Z87,Z87⟩,(R u85 Z1109 85),(R u57 (R u42 Z2067 42) 57),(R u57 Z2925 57)⟩,⟨⟨(R u42 Z477 42),Z3965,(R u42 Z477 42),(R u42 Z477 42)⟩,(R Z1340 u92 92),(R u42 Z2347 42),Z3158⟩,⟨⟨(R Z694 u16 16),Z4041,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1559,Z2595,Z3465⟩,⟨⟨Z936,Z4127,Z936,Z936⟩,(R u44 Z1823 44),Z2766,Z3715⟩⟩,⟨⟨⟨Z141,Z3909,Z141,Z141⟩,(R u85 Z1168 85),(R u44 Z2175 44),(R u121 Z2941 121)⟩,⟨⟨Z522,Z3983,Z522,Z522⟩,(R Z1392 u92 92),Z2391,Z3209⟩,⟨⟨(R u80 Z807 80),Z4059,(R u80 Z807 80),(R u80 Z807 80)⟩,(R Z1604 u127 127),Z2645,Z3521⟩,⟨⟨Z979,Z4145,Z979,Z979⟩,Z1905,Z2797,Z3778⟩⟩,⟨⟨⟨Z262,Z3927,Z262,Z262⟩,Z1215,(R u44 Z2231 44),(R u121 Z2973 121)⟩,⟨⟨Z551,Z4002,Z551,Z551⟩,Z1500,Z2435,(R Z3315 u127 127)⟩,⟨⟨(R u80 Z824 80),Z4077,(R u80 Z824 80),(R u80 Z824 80)⟩,(R u37 (R u1 Z1677 1) 37),Z2661,Z3578⟩,⟨Z1022,(R u37 Z1960 37),Z2851,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1040 u92 92),(R u101 Z1985 101),Z2860⟩,⟨⟨Z305,Z3933,Z305,Z305⟩,Z1230,(R u44 (R u42 Z2236 42) 44),(R u121 Z2981 121)⟩,⟨⟨Z558,Z4009,Z558,Z558⟩,Z1510,(R (R Z2459 u16 16) u64 64),Z3322⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4085,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u101 (R u65 Z1704 65) 101),Z2666,Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1080 21),Z2030,Z2903⟩,⟨⟨(R u65 Z449 65),Z3953,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1310 u28 28),Z2329,Z3105⟩,⟨⟨Z645,Z4028,Z645,Z645⟩,Z1542,Z2564,Z3433⟩,⟨⟨Z908,(R Z4105 u100 100),Z908,Z908⟩,Z1782,(R u37 (R u21 Z2710 21) 37),Z3661⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3897,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1131 21),(R u121 Z2106 121),(R u121 Z2930 121)⟩,⟨⟨Z491,Z3971,Z491,Z491⟩,(R (R Z1364 u28 28) u59 59),Z2365,Z3183⟩,⟨⟨Z724,Z4046,Z724,Z724⟩,(R u63 Z1569 63),(R Z2616 u59 59),Z3500⟩,⟨⟨Z946,Z4133,Z946,Z946⟩,(R u37 (R Z1888 u5 5) 37),Z2771,Z3735⟩⟩,⟨⟨⟨Z158,Z3915,Z158,Z158⟩,Z1189,(R Z2218 u108 108),Z2946⟩,⟨⟨Z534,Z3988,Z534,Z534⟩,(R u21 Z1461 21),(R u63 Z2401 63),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u80 Z812 80),Z4065,(R u80 Z812 80),(R u80 Z812 80)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2650,Z3545⟩,⟨⟨Z985,Z4151,Z985,Z985⟩,(R u37 Z1911 37),(R u63 Z2811 63),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1060 85),(R u101 Z1996 101),(R Z2880 u64 64)⟩,⟨⟨Z335,Z3937,Z335,Z335⟩,(R u57 Z1242 57),(R u44 Z2241 44),(R u121 Z3039 121)⟩,⟨⟨Z565,Z4013,Z565,Z565⟩,Z1514,(R u80 Z2471 80),Z3328⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4089,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u42 Z1726 42),Z2674,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1086 21),Z2046,Z2910⟩,⟨⟨Z465,Z3957,Z465,Z465⟩,(R Z1314 u28 28),Z2339,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z660,Z4032,Z660,Z660⟩,Z1547,Z2588,Z3446⟩,⟨⟨Z925,(R Z4109 u100 100),Z925,Z925⟩,Z1808,(R u101 (R u85 Z2736 85) 101),Z3670⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3901,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1144 21),(R u44 (R u42 Z2121 42) 44),(R u121 Z2934 121)⟩,⟨⟨Z502,Z3975,Z502,Z502⟩,Z1378,Z2375,Z3199⟩,⟨⟨(R Z749 u16 16),Z4051,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1580,Z2624,Z3509⟩,⟨⟨Z959,Z4137,Z959,Z959⟩,(R u101 Z1892 101),Z2790,Z3759⟩⟩,⟨⟨⟨Z172,Z3920,Z172,Z172⟩,Z1197,Z2222,(R u57 Z2950 57)⟩,⟨⟨Z543,(R Z3993 u100 100),Z543,Z543⟩,(R u85 Z1481 85),Z2412,Z3302⟩,⟨⟨(R u80 Z816 80),Z4070,(R u80 Z816 80),(R u80 Z816 80)⟩,(R u80 Z1642 80),Z2654,Z3568⟩,⟨⟨Z992,Z4156,Z992,Z992⟩,(R u101 Z1934 101),(R u63 Z2815 63),Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1065 85),Z2011,(R Z2885 u64 64)⟩,⟨⟨(R u1 Z408 1),Z3943,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1265 121),(R u37 Z2296 37),(R (R (R Z3074 u28 28) u59 59) u64 64)⟩,⟨⟨(R u80 Z596 80),Z4019,(R u80 Z596 80),(R u80 Z596 80)⟩,Z1519,Z2488,Z3337⟩,⟨⟨Z895,Z4093,Z895,Z895⟩,Z1735,Z2680,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),Z2057,(R u57 Z2918 57)⟩,⟨⟨Z473,Z3962,Z473,Z473⟩,(R Z1337 u92 92),Z2343,(R u121 Z3138 121)⟩,⟨⟨(R Z669 u69 69),Z4037,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1554,Z2592,Z3456⟩,⟨⟨Z931,Z4124,Z931,Z931⟩,(R Z1814 u100 100),Z2753,Z3710⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3905,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1159 85),(R u42 Z2135 42),(R u121 Z2938 121)⟩,⟨⟨Z515,Z3979,Z515,Z515⟩,(R Z1389 u92 92),(R u63 Z2385 63),Z3206⟩,⟨⟨(R u80 Z754 80),Z4056,(R u80 Z754 80),(R u80 Z754 80)⟩,Z1596,Z2642,Z3515⟩,⟨⟨Z970,Z4142,Z970,Z970⟩,(R u101 Z1898 101),Z2794,Z3764⟩⟩,⟨⟨⟨Z184,Z3924,Z184,Z184⟩,Z1202,(R u44 (R u42 Z2227 42) 44),(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨Z547,Z3999,Z547,Z547⟩,(R u85 Z1490 85),Z2426,Z3308⟩,⟨⟨(R u80 Z821 80),Z4074,(R u80 Z821 80),(R u80 Z821 80)⟩,Z1659,Z2658,Z3574⟩,⟨⟨(R Z1014 u28 28),Z4162,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R u101 Z1941 101),Z2838,Z3817⟩⟩⟩,⟨⟨⟨⟨Z35,Z3862,Z35,Z35⟩,(R u85 Z1073 85),Z2025,Z2894⟩,⟨⟨(R u65 Z440 65),Z3947,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1277 121),(R u101 Z2317 101),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨Z621,Z4024,Z621,Z621⟩,Z1533,Z2545,Z3378⟩,⟨⟨Z899,Z4098,Z899,Z899⟩,Z1765,Z2688,Z3652⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,(R u85 Z1111 85),(R u57 (R u42 Z2070 42) 57),(R u57 Z2926 57)⟩,⟨⟨(R u42 Z478 42),Z3966,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1341,(R u42 Z2348 42),(R Z3179 u64 64)⟩,⟨⟨(R Z697 u16 16),Z4042,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u63 Z1560 63),Z2601,Z3467⟩,⟨⟨Z941,Z4128,Z941,Z941⟩,(R u44 Z1836 44),Z2767,Z3719⟩⟩,⟨⟨⟨Z149,Z3910,Z149,Z149⟩,(R u85 Z1170 85),(R u44 Z2177 44),(R u121 Z2942 121)⟩,⟨⟨Z524,Z3984,Z524,Z524⟩,Z1393,(R u63 Z2392 63),Z3210⟩,⟨⟨(R u80 Z808 80),Z4060,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1606,Z2646,Z3522⟩,⟨⟨Z980,Z4146,Z980,Z980⟩,(R u37 Z1906 37),Z2802,Z3780⟩⟩,⟨⟨⟨Z264,(R Z3928 u100 100),Z264,Z264⟩,Z1218,(R u44 Z2232 44),(R u121 Z2974 121)⟩,⟨⟨Z554,Z4003,Z554,Z554⟩,Z1501,(R u44 Z2436 44),Z3317⟩,⟨⟨(R u80 Z827 80),(R Z4079 u100 100),(R u80 Z827 80),(R u80 Z827 80)⟩,(R u37 (R u1 Z1678 1) 37),Z2662,Z3579⟩,⟨Z1031,(R u37 Z1961 37),(R Z2853 u127 127),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3832,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1041 u92 92),(R u101 Z1986 101),Z2863⟩,⟨⟨Z308,Z3934,Z308,Z308⟩,Z1232,(R u44 (R u42 Z2237 42) 44),(R u121 Z3027 121)⟩,⟨⟨Z559,Z4010,Z559,Z559⟩,Z1511,(R u80 Z2465 80),Z3323⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4086,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1712,Z2667,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1081 21),Z2031,Z2906⟩,⟨⟨(R u65 Z450 65),Z3954,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1311 u28 28),(R u42 Z2330 42),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z650,Z4029,Z650,Z650⟩,Z1543,Z2565,Z3434⟩,⟨⟨Z920,(R Z4106 u100 100),Z920,Z920⟩,Z1785,(R u37 (R u21 Z2716 21) 37),Z3663⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3898,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1133 21),(R u121 Z2109 121),(R u121 Z2931 121)⟩,⟨⟨Z496,Z3972,Z496,Z496⟩,(R (R Z1365 u28 28) u59 59),Z2369,(R Z3184 u64 64)⟩,⟨⟨(R Z745 u16 16),Z4047,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u63 Z1571 63),Z2617,Z3501⟩,⟨⟨Z954,Z4134,Z954,Z954⟩,(R u101 Z1889 101),Z2776,Z3752⟩⟩,⟨⟨⟨Z160,Z3916,Z160,Z160⟩,Z1191,(R Z2219 u108 108),(R u57 Z2947 57)⟩,⟨⟨Z539,Z3989,Z539,Z539⟩,(R u21 Z1467 21),(R u63 Z2402 63),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u80 Z813 80),Z4066,(R u80 Z813 80),(R u80 Z813 80)⟩,(R (R Z1630 u16 16) u64 64),Z2651,Z3563⟩,⟨⟨Z988,Z4152,Z988,Z988⟩,(R u37 Z1912 37),Z2812,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1061 85),(R u101 Z1998 101),(R Z2881 u64 64)⟩,⟨⟨Z336,Z3938,Z336,Z336⟩,(R u57 Z1245 57),(R u37 Z2278 37),(R u121 Z3040 121)⟩,⟨⟨(R u44 Z574 44),Z4014,(R u44 Z574 44),(R u44 Z574 44)⟩,Z1515,(R u80 Z2477 80),Z3330⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4090,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u42 Z1727 42),Z2675,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1102,Z2047,Z2911⟩,⟨⟨(R u42 Z469 42),Z3958,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1331,(R u42 Z2340 42),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z665 u69 69),Z4034,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1550,Z2589,Z3449⟩,⟨⟨Z927,(R Z4110 u100 100),Z927,Z927⟩,Z1809,(R u101 (R u85 Z2742 85) 101),Z3689⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3902,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1145 21),(R u44 (R u42 Z2128 42) 44),(R u121 Z2935 121)⟩,⟨⟨(R Z507 u106 106),Z3976,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1381,(R Z2377 u106 106),Z3200⟩,⟨⟨(R u80 Z751 80),Z4052,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1584,Z2630,Z3510⟩,⟨⟨Z967,Z4138,Z967,Z967⟩,(R u101 Z1894 101),Z2791,Z3761⟩⟩,⟨⟨⟨Z175,Z3921,Z175,Z175⟩,Z1199,(R u44 (R u42 Z2224 42) 44),(R u57 Z2951 57)⟩,⟨⟨Z544,(R Z3994 u100 100),Z544,Z544⟩,(R u85 Z1482 85),Z2413,Z3303⟩,⟨⟨(R u80 Z818 80),Z4071,(R u80 Z818 80),(R u80 Z818 80)⟩,(R u80 Z1648 80),Z2655,Z3569⟩,⟨⟨(R Z1010 u28 28),Z4157,(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R u101 Z1936 101),(R u63 Z2823 63),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1066 85),Z2017,Z2886⟩,⟨⟨(R u1 Z411 1),Z3944,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1268 121),Z2299,Z3083⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4020,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1520,(R u57 Z2490 57),Z3339⟩,⟨⟨Z896,Z4095,Z896,Z896⟩,Z1757,Z2682,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1107 85),(R Z2060 u100 100),(R u57 Z2923 57)⟩,⟨⟨(R u42 Z475 42),Z3963,(R u42 Z475 42),(R u42 Z475 42)⟩,(R Z1338 u92 92),Z2345,(R u121 Z3150 121)⟩,⟨⟨(R Z670 u69 69),(R Z4038 u100 100),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u63 Z1557 63),Z2593,Z3458⟩,⟨⟨Z932,Z4125,Z932,Z932⟩,Z1819,Z2764,Z3712⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3906 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1166 85),(R u42 Z2142 42),(R u121 Z2939 121)⟩,⟨⟨Z518,Z3981,Z518,Z518⟩,(R Z1390 u92 92),(R u63 Z2388 63),Z3207⟩,⟨⟨(R u80 Z760 80),Z4057,(R u80 Z760 80),(R u80 Z760 80)⟩,(R Z1602 u127 127),Z2643,Z3517⟩,⟨⟨Z971,Z4143,Z971,Z971⟩,(R u101 Z1901 101),Z2795,Z3775⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3925,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1206,(R u44 Z2228 44),(R u57 Z2955 57)⟩,⟨⟨Z548,Z4000,Z548,Z548⟩,(R u85 Z1493 85),(R Z2432 u127 127),Z3309⟩,⟨⟨(R u80 Z822 80),Z4075,(R u80 Z822 80),(R u80 Z822 80)⟩,(R u37 (R u1 Z1666 1) 37),Z2659,Z3575⟩,⟨⟨(R Z1015 u28 28),Z4163,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1958,Z2839,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2026,Z2897⟩,⟨⟨(R u65 Z441 65),(R Z3949 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1282,(R u101 Z2320 101),(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z622,Z4025,Z622,Z622⟩,Z1537,Z2551,Z3384⟩,⟨⟨Z901,Z4099,Z901,Z901⟩,Z1771,Z2691,Z3654⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1112 85),(R u57 (R u42 Z2074 42) 57),(R u57 Z2927 57)⟩,⟨⟨(R u42 Z479 42),Z3967,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1352,Z2349,(R Z3180 u64 64)⟩,⟨⟨(R u80 Z700 80),Z4043,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u63 Z1562 63),Z2606,Z3491⟩,⟨⟨Z943,Z4129,Z943,Z943⟩,Z1841,Z2768,Z3721⟩⟩,⟨⟨⟨Z151,Z3911,Z151,Z151⟩,Z1180,Z2188,(R u121 Z2943 121)⟩,⟨⟨Z528,Z3985,Z528,Z528⟩,Z1447,(R u63 Z2394 63),(R u63 Z3231 63)⟩,⟨⟨(R u80 Z809 80),Z4061,(R u80 Z809 80),(R u80 Z809 80)⟩,Z1608,Z2647,Z3524⟩,⟨⟨Z982,Z4148,Z982,Z982⟩,(R u37 Z1907 37),Z2803,Z3782⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3930,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1221,(R u44 Z2233 44),(R u121 Z2976 121)⟩,⟨⟨Z555,Z4004,Z555,Z555⟩,Z1503,Z2437,Z3318⟩,⟨⟨Z830,(R Z4080 u100 100),Z830,Z830⟩,(R u101 (R u65 Z1692 65) 101),Z2663,Z3589⟩,⟨(R Z1036 u92 92),(R u37 Z1969 37),(R Z2856 u127 127),Z3827⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
