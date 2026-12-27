import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2737993 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 57349) (lf 57349)) (node (lf 783718705347707014) (lf 15301697636) (lf 783718705347707014) (lf 783718705347707014)) (lf 16040845519) (lf 2056427)) (node (node (lf 112710479126669) (lf 3375485) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849705) (lf 122609976533143) (lf 9445818463007429755056)) (node (node (lf 118208171532435) (lf 131951865233436) (lf 118208171532435) (lf 118208171532435)) (lf 4094074909) (lf 123709890978005) (lf 14020088513050675216444)) (node (node (lf 122606218076311) (lf 117659824472116) (lf 122606218076311) (lf 122606218076311)) (lf 1026932878448541828) (lf 141302345441489) (lf 3227925))) (node (node (node (lf 2483101701) (lf 3277149) (lf 2483101701) (lf 2483101701)) (node (lf 1433773) (lf 139654620758136) (lf 1433773) (lf 1433773)) (lf 132506252353741) (lf 139104396091565)) (node (node (lf 6493974569610265067656) (lf 86871082516496) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550824083) (lf 6510288981) (lf 111830139851395718072385586)) (node (node (lf 118757994471560) (lf 138549069316126) (lf 118757994471560) (lf 118757994471560)) (lf 1135011022429847708) (lf 9298167940976811344028) (lf 69827243663455)) (node (node (lf 2214830105) (lf 1925174) (lf 2214830105) (lf 2214830105)) (lf 12101460473105837752328) (lf 107598382910851810972958756) (lf 3522847))) (node (node (node (lf 10134560903) (lf 3424613) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 14698569875) (lf 140203907735727)) (node (node (lf 945853788618670227) (lf 85772107743256) (lf 945853788618670227) (lf 945853788618670227)) (lf 3691421737) (lf 136904298930329) (lf 7852433461)) (node (node (lf 981886983952629915) (lf 15033720928) (lf 981886983952629915) (lf 981886983952629915)) (lf 516157) (lf 69825364353055) (lf 141304359002353)) (node (node (lf 1008894837821505680) (lf 16107044931) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 6241787981) (lf 130857454813382) (lf 3506485))) (node (node (node (lf 1677860873) (lf 3457393) (lf 1677860873) (lf 1677860873)) (lf 12819226791) (lf 120960776315076) (lf 13577312605488510795824)) (node (node (lf 47830836387863) (lf 136349643374616) (lf 47830836387863) (lf 47830836387863)) (lf 8254873627) (lf 53332555816989) (lf 8523849851)) (node (node (lf 121508719763613) (lf 11274838056) (lf 121508719763613) (lf 121508719763613)) (lf 1728707) (lf 9371954918371161194702) (lf 3227907)) (node (node (lf 99517413531813) (lf 139652204838996) (lf 99517413531813) (lf 99517413531813)) (lf 5436465223) (lf 16712016101) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 138553766936676) (lf 128104447402149) (lf 128104447402149)) (lf 7583965263) (lf 62129722662957)) (node (node (lf 918828892453707908) (lf 3473789) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030833297) (lf 999917878962077846) (lf 958547)) (node (node (lf 963853893275631750) (lf 10940039198) (lf 963853893275631750) (lf 963853893275631750)) (lf 8389107741) (lf 139103053766813) (lf 141304224768189)) (node (node (lf 8191210140627843104918) (lf 15772057652) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12027664488512300269574) (lf 9445746397716005191840) (lf 3277079))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (lf 1053944579064430754) (lf 1080978823360118928) (lf 8855504637150434525356)) (node (node (lf 7674638256168252850312) (lf 98965710602256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094074901) (lf 8120967257) (lf 1859795)) (node (node (lf 10404224882845128286226) (lf 12080021539) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228309023) (lf 69825498701915) (lf 14093884496544365527102)) (node (node (lf 6509830173) (lf 17046683702) (lf 6509830173) (lf 6509830173)) (lf 745549) (lf 130307766132901) (lf 3211559))) (node (node (node (lf 11208351879) (lf 3260777) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 51132995510293) (lf 16040714415)) (node (node (lf 46732801122323) (lf 92369177608216) (lf 46732801122323) (lf 46732801122323)) (lf 450585) (lf 8255152219) (lf 8523800663)) (node (node (lf 33537051025429) (lf 1335403) (lf 33537051025429) (lf 33537051025429)) (lf 499761) (lf 123710025195679) (lf 141304358904033)) (node (node (lf 319523) (lf 16912449603) (lf 319523) (lf 319523)) (lf 7315628109) (lf 130857051930790) (lf 3522871))) (node (node (node (lf 84122371432583) (lf 3391859) (lf 84122371432583) (lf 84122371432583)) (lf 16040583343) (lf 52232641372183) (lf 132507192107185)) (node (node (lf 47832446984211) (lf 10469269532) (lf 47832446984211) (lf 47832446984211)) (lf 16845873339) (lf 53332555767885) (lf 8523833403)) (node (node (lf 1302559) (lf 123156577386536) (lf 1302559) (lf 1302559)) (lf 6778626117) (lf 53332689952801) (lf 3326211)) (node (node (lf 125906229469349) (lf 15772336214) (lf 125906229469349) (lf 125906229469349)) (lf 6375989319) (lf 16712016041) (lf 3424585)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 792726454291169416) (lf 16643981419) (lf 792726454291169416) (lf 792726454291169416)) (lf 7583965261) (lf 68726792429613)) (node (node (lf 113810124955783) (lf 3383707) (lf 113810124955783) (lf 113810124955783)) (lf 1080961229026295952) (lf 5973401685) (lf 974931)) (node (node (lf 1677893641) (lf 10603749406) (lf 1677893641) (lf 1677893641)) (lf 139100906021045) (lf 123709890863261) (lf 141304224522429)) (node (node (lf 1318945) (lf 139650057355316) (lf 1318945) (lf 1318945)) (lf 14430036103) (lf 1859683) (lf 3277083))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (lf 7315234853) (lf 5704933395) (lf 69826572574799)) (node (node (lf 1812111379) (lf 116557896908816) (lf 1812111379) (lf 1812111379)) (lf 103366241173668) (lf 136903762043093) (lf 8389599349)) (node (node (lf 102815008792731) (lf 548899) (lf 102815008792731) (lf 102815008792731)) (lf 69823216705591) (lf 69825498701903) (lf 141304358887647)) (node (node (lf 88521357631633) (lf 14362894422) (lf 88521357631633) (lf 88521357631633)) (lf 1794253) (lf 1062977070778040484) (lf 3195179))) (node (node (node (lf 13356032135) (lf 3244399) (lf 13356032135) (lf 13356032135)) (lf 7449485359) (lf 102762974708232082422267924) (lf 62129856946257)) (node (node (lf 29139004465157) (lf 13087473688) (lf 29139004465157) (lf 29139004465157)) (lf 434201) (lf 14832853147) (lf 13872496543863466164312)) (node (node (lf 51131384569877) (lf 16643981347) (lf 51131384569877) (lf 51131384569877)) (lf 1441185969645944864) (lf 140202833862863) (lf 141303956250849)) (node (node (lf 1368227) (lf 117661971955796) (lf 1368227) (lf 1368227)) (lf 15906513101) (lf 62129454227497) (lf 3375425))) (node (node (node (lf 92918464454789) (lf 3408249) (lf 92918464454789) (lf 92918464454789)) (lf 7583703087) (lf 103367511405016791359471638) (lf 141303419347153)) (node (node (lf 84022336846697872777953286) (lf 10469425180) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16845856923) (lf 53332555702301) (lf 17114816731)) (node (node (lf 88521357615255) (lf 131952670539816) (lf 88521357615255) (lf 88521357615255)) (lf 55531042086981) (lf 12986944728738600452128) (lf 3482023)) (node (node (lf 125906229436549) (lf 139652339056726) (lf 125906229436549) (lf 125906229436549)) (lf 7449731087) (lf 136905372803241) (lf 3162443)))) (node (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 1044931881915941000) (lf 136355548954736) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 7583965201) (lf 139104396091621)) (node (node (lf 82209907429036952849072140) (lf 3506559) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3691405331) (lf 66526963769431) (lf 1007667)) (node (node (lf 972865490711134344) (lf 123155906297886) (lf 972865490711134344) (lf 972865490711134344)) (lf 139100905971869) (lf 139103053717661) (lf 1153060609606779068)) (node (node (lf 53328528793625) (lf 14362001462) (lf 53328528793625) (lf 53328528793625)) (lf 4765294601) (lf 59930162520101) (lf 3522845))) (node (node (node (lf 1543577607) (lf 3309923) (lf 1543577607) (lf 1543577607)) (lf 11879686285) (lf 14698586323) (lf 17114734831)) (node (node (lf 12013723795) (lf 131951059927056) (lf 12013723795) (lf 12013723795)) (lf 4228309015) (lf 136903762043033) (lf 8389566549)) (node (node (lf 102815008776339) (lf 14228414548) (lf 102815008776339) (lf 102815008776339)) (lf 140200551866527) (lf 69825364451359) (lf 1153061709118423230)) (node (node (lf 123705863954577) (lf 15302418532) (lf 123705863954577) (lf 123705863954577)) (lf 1925327) (lf 16040927399) (lf 3326251))) (node (node (node (lf 1677795335) (lf 3342703) (lf 1677795335) (lf 1677795335)) (lf 7449468943) (lf 990910679573217476) (lf 62129722695761)) (node (node (lf 83417800140907063963435012) (lf 125354526933016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 991273) (lf 9224371956933029675162) (lf 17181909208)) (node (node (lf 85837127663781805736230924) (lf 17046683683) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 680003) (lf 140202699612319) (lf 3162371)) (node (node (lf 55528357437477) (lf 15772319828) (lf 55528357437477) (lf 55528357437477)) (lf 15906611405) (lf 7584161833) (lf 3506497))) (node (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (lf 62125695639569) (lf 122610110881991) (lf 9445818464107210014896)) (node (node (lf 118207768879251) (lf 117658213859356) (lf 118207768879251) (lf 118207768879251)) (lf 4094124061) (lf 68725718556701) (lf 2072701)) (node (node (lf 122606352326807) (lf 12080037940) (lf 122606352326807) (lf 122606352326807)) (lf 117111747289221) (lf 141302345490649) (lf 3178761)) (node (node (lf 96218610196615) (lf 131956428636256) (lf 96218610196615) (lf 96218610196615)) (lf 16040730831) (lf 1007723) (lf 3293515))))) (node (node (node (node (node (lf 548871) (lf 3391829) (lf 548871) (lf 548871)) (node (lf 1384489) (lf 15772450916) (lf 1384489) (lf 1384489)) (lf 16040714383) (lf 1941613)) (node (node (lf 95118293049477) (lf 3391869) (lf 95118293049477) (lf 95118293049477)) (lf 132503030849681) (lf 999917878962176198) (lf 974965)) (node (node (lf 118208171532423) (lf 136349911810076) (lf 118208171532423) (lf 118208171532423)) (lf 8389107765) (lf 139103322218715) (lf 14020088513050138345532)) (node (node (lf 105014032031887) (lf 123157382692916) (lf 105014032031887) (lf 105014032031887)) (lf 1630279) (lf 141302345441441) (lf 3326229))) (node (node (node (lf 4630585349) (lf 3211615) (lf 4630585349) (lf 4630585349)) (node (lf 1532077) (lf 139654889193596) (lf 1532077) (lf 1532077)) (lf 123709085556881) (lf 139104127590605)) (node (node (lf 7674566190327676371080) (lf 9663963152) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 837768498751226002) (lf 66526963769429) (lf 2056419)) (node (node (lf 1269787) (lf 139648580960286) (lf 1269787) (lf 1269787)) (lf 1564735) (lf 9298167940976811278492) (lf 14093884496544902529118)) (node (node (lf 53328528777241) (lf 16107044918) (lf 53328528777241) (lf 53328528777241)) (lf 12101532535097922191368) (lf 107598678058756990325784612) (lf 3195173))) (node (node (node (lf 11208302727) (lf 3457381) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 8043744303020015894674) (lf 132507191861423)) (node (node (lf 46730922074131) (lf 86871619387416) (lf 46730922074131) (lf 46730922074131)) (lf 3691421721) (lf 1117015867454570708) (lf 8523817079)) (node (node (lf 981886983818403986) (lf 15301640227) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228358177) (lf 105785658228184424664121374) (lf 141304359002337)) (node (node (lf 1008894837687255184) (lf 16107724912) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 7315529805) (lf 130857454813350) (lf 3359031))) (node (node (node (lf 2751602697) (lf 3482023) (lf 2751602697) (lf 2751602697)) (lf 11745419407) (lf 1761367) (lf 13577312605488242360368)) (node (node (lf 47830433718279) (lf 138548666662936) (lf 47830433718279) (lf 47830433718279)) (lf 94905178124558541550665754) (lf 68725718605909) (lf 8389615707)) (node (node (lf 990879889489084556) (lf 13087604776) (lf 990879889489084556) (lf 990879889489084556)) (lf 1859779) (lf 9371954918371161129118) (lf 3252619)) (node (node (lf 95119098552453) (lf 123159664394326) (lf 95119098552453) (lf 95119098552453)) (lf 6376005711) (lf 15638241449) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 97318121824393) (lf 139653278580836) (lf 97318121824393) (lf 97318121824393)) (lf 62128917192783) (lf 68727060930637)) (node (node (lf 87420906365063) (lf 3506557) (lf 87420906365063) (lf 87420906365063)) (lf 132503030800529) (lf 999917328870719638) (lf 958515)) (node (node (lf 963857191877664902) (lf 92369580261406) (lf 963857191877664902) (lf 963857191877664902)) (lf 68723570810909) (lf 139103322218709) (lf 139105067180253)) (node (node (lf 8191210140627843104910) (lf 131953475846196) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14430101703) (lf 9445746397716005126304) (lf 3293463))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 1728595) (lf 9298240007368015970476)) (node (node (lf 7674638256168252833928) (lf 9664118800) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557072917) (lf 6510288921) (lf 1859763)) (node (node (lf 10404369013426366930962) (lf 12080930868) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 8523341879) (lf 53332690001999) (lf 14093884494345342271550)) (node (node (lf 6509830169) (lf 14227767363) (lf 6509830169) (lf 6509830169)) (lf 12175328519692063703106) (lf 128108474179749) (lf 3227943))) (node (node (node (lf 13355835527) (lf 3178861) (lf 13355835527) (lf 13355835527)) (lf 3288719399) (lf 102762974726248130400632900) (lf 140203773255855)) (node (node (lf 46731190542357) (lf 98966247473176) (lf 46731190542357) (lf 46731190542357)) (lf 991287) (lf 8255135771) (lf 8523800631)) (node (node (lf 51129237069845) (lf 1925283) (lf 51129237069845) (lf 51129237069845)) (lf 499745) (lf 123710025162959) (lf 141304224751857)) (node (node (lf 417827) (lf 16913031292) (lf 417827) (lf 417827)) (lf 100344827939109294114897932) (lf 1908841) (lf 3391803))) (node (node (node (lf 92918464454791) (lf 3506547) (lf 92918464454791) (lf 92918464454791)) (lf 16040452239) (lf 103367511432038939215151174) (lf 141303419363505)) (node (node (lf 47830836371463) (lf 10940022812) (lf 47830836371463) (lf 47830836371463)) (lf 12819325107) (lf 68725987057749) (lf 17114833147)) (node (node (lf 86441664369572614550798358) (lf 125355600674856) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 6778691653) (lf 12986944728738600517712) (lf 3350935)) (node (node (lf 125905424130181) (lf 131955757547606) (lf 125905424130181) (lf 125905424130181)) (lf 7449731143) (lf 136905372803301) (lf 3457353)))) (node (node (node (node (lf 1335431) (lf 3473751) (lf 1335431) (lf 1335431)) (node (lf 1044931881915957412) (lf 16644923512) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 62128917192781) (lf 110016382146554406048989228)) (node (node (lf 927837190414786694) (lf 3408255) (lf 927837190414786694) (lf 927837190414786694)) (lf 1466419) (lf 66526426882133) (lf 974899)) (node (node (lf 119307817394327) (lf 13087522846) (lf 119307817394327) (lf 119307817394327)) (lf 139100906021021) (lf 139103322218653) (lf 139104127525053)) (node (node (lf 2214846493) (lf 548918) (lf 2214846493) (lf 2214846493)) (lf 963883583311200390) (lf 13060772240729089523746) (lf 3293467))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (lf 7315365933) (lf 6107619411) (lf 69826572574767)) (node (node (lf 3422724115) (lf 117657408552976) (lf 3422724115) (lf 3422724115)) (lf 12617949362) (lf 119311441764505) (lf 8121131109)) (node (node (lf 120407194837147) (lf 1335363) (lf 120407194837147) (lf 120407194837147)) (lf 69823216705567) (lf 69825498701855) (lf 141304358887615)) (node (node (lf 123705863954589) (lf 15033172035) (lf 123705863954589) (lf 123705863954589)) (lf 1925325) (lf 1044961022799544484) (lf 3244331))) (node (node (node (lf 7305658333200028598407) (lf 3260783) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3154436111) (lf 102762974726246480931749908) (lf 62129856946225)) (node (node (lf 46731190509573) (lf 116558433779736) (lf 46731190509573) (lf 46731190509573)) (lf 991285) (lf 14967070875) (lf 141303956185305)) (node (node (lf 51131384569869) (lf 16644333688) (lf 51131384569869) (lf 51131384569869)) (lf 1597507) (lf 123710025097375) (lf 1157564759124345056)) (node (node (lf 1466531) (lf 123159530176596) (lf 1466531) (lf 1466531)) (lf 14832738501) (lf 8121032805) (lf 3408193))) (node (node (node (lf 92919001325701) (lf 3424633) (lf 92919001325701) (lf 92919001325701)) (lf 3288702993) (lf 103367511432038939215052822) (lf 141303419347121)) (node (node (lf 84023517438318590189256710) (lf 10469531676) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 9224227824150620029082) (lf 68725987057693) (lf 17114816699)) (node (node (lf 105014166282395) (lf 136350717116456) (lf 105014166282395) (lf 105014166282395)) (lf 55531042021381) (lf 12986944728738332016672) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 125359358771296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 100949364644900102929432590) (lf 893035) (lf 3195211)))) (node (node (node (node (lf 873787397950718084) (lf 3440987) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 385069) (lf 138554572243056) (lf 385069) (lf 385069)) (lf 62128917192721) (lf 132507057823949)) (node (node (lf 82209907429036952849072136) (lf 3539327) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 92484965266054652776169490) (lf 53332287348761) (lf 811091)) (node (node (lf 118757994471574) (lf 125354929586206) (lf 118757994471574) (lf 118757994471574)) (lf 139100905906333) (lf 139103053652125) (lf 1139548160517701820)) (node (node (lf 2214846481) (lf 15033172022) (lf 2214846481) (lf 2214846481)) (lf 7047094343) (lf 59930162274341) (lf 3359007))) (node (node (node (lf 4764803079) (lf 3342691) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 14295916691) (lf 16175194319)) (node (node (lf 14161207443) (lf 136349106503696) (lf 14161207443) (lf 14161207443)) (lf 34638307680279) (lf 136904298930389) (lf 8389566517)) (node (node (lf 120407194820755) (lf 14362001443) (lf 120407194820755) (lf 120407194820755)) (lf 140200551768223) (lf 69825364418639) (lf 1153061708313116862)) (node (node (lf 88521223381137) (lf 876611) (lf 88521223381137) (lf 88521223381137)) (lf 1794243) (lf 15637995687) (lf 3211569))) (node (node (node (lf 2751537159) (lf 3375473) (lf 2751537159) (lf 2751537159)) (lf 11879702695) (lf 120960776315090) (lf 62129722695729)) (node (node (lf 1237015) (lf 10201423896) (lf 1237015) (lf 1237015)) (lf 991257) (lf 1810525) (lf 16712007896)) (node (node (lf 103914654638235) (lf 17046986878) (lf 103914654638235) (lf 103914654638235)) (lf 811075) (lf 140202699579599) (lf 3187075)) (node (node (lf 55528894308389) (lf 131955623329876) (lf 55528894308389) (lf 55528894308389)) (lf 15906480269) (lf 8121032745) (lf 3522881))) (node (node (node (lf 42333143965709) (lf 3539321) (lf 42333143965709) (lf 42333143965709)) (lf 7583703057) (lf 122610110881943) (lf 8892402629997261095088)) (node (node (lf 87421443301511) (lf 123155772080156) (lf 87421443301511) (lf 87421443301511)) (lf 8389107771) (lf 68725718491165) (lf 68727732019261)) (node (node (lf 122606352326799) (lf 12080144436) (lf 122606352326799) (lf 122606352326799)) (lf 125907840311429) (lf 123710025113761) (lf 3457297)) (node (node (lf 11745435815) (lf 136354475212896) (lf 11745435815) (lf 11745435815)) (lf 14966972615) (lf 1941739) (lf 3342667))))) (node (node (node (node (node (lf 548883) (lf 3424597) (lf 548883) (lf 548883)) (node (lf 97318121824421) (lf 131956697071716) (lf 97318121824421) (lf 97318121824421)) (lf 1712209) (lf 68727060930661)) (node (node (lf 918828891648401540) (lf 3416479) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318390276241) (lf 999917878962176150) (lf 1007733)) (node (node (lf 711652314142883974) (lf 138548935098396) (lf 711652314142883974) (lf 711652314142883974)) (lf 4094009373) (lf 139103053766869) (lf 114852565098911132447113276)) (node (node (lf 7010483411371519295630) (lf 125356405981236) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 5839118407) (lf 9445746397716005191888) (lf 3211543))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 132506252353681) (lf 139104127590573)) (node (node (lf 7674638247921714299016) (lf 10939924496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 53332287332377) (lf 2056403)) (node (node (lf 32437673631771) (lf 11274616867) (lf 32437673631771) (lf 32437673631771)) (lf 8523341883) (lf 1826911) (lf 14093884496544902529086)) (node (node (lf 2214830097) (lf 16643981366) (lf 2214830097) (lf 2214830097)) (lf 12101532535098593296392) (lf 107598678076771388835266596) (lf 3309861))) (node (node (node (lf 13355786375) (lf 3506533) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 1744981) (lf 17114718415)) (node (node (lf 29139004465171) (lf 10200834072) (lf 29139004465171) (lf 29139004465171)) (lf 8120623157) (lf 1008925627905638552) (lf 8121147479)) (node (node (lf 981886983952621714) (lf 15302156388) (lf 981886983952621714) (lf 981886983952621714)) (lf 516129) (lf 123710025195735) (lf 141304358969585)) (node (node (lf 1335331) (lf 16643981379) (lf 1335331) (lf 1335331)) (lf 6241755205) (lf 127558517047462) (lf 3408183))) (node (node (node (lf 2751668233) (lf 3506545) (lf 2751668233) (lf 2751668233)) (lf 16040452263) (lf 52232641470535) (lf 13577312604388730732592)) (node (node (lf 47832447000599) (lf 139648178307096) (lf 47832447000599) (lf 47832447000599)) (lf 12819341499) (lf 51133398294557) (lf 8389615675)) (node (node (lf 990895282853224602) (lf 116559507521576) (lf 990895282853224602) (lf 990895282853224602)) (lf 1613893) (lf 1843297) (lf 3293443)) (node (node (lf 125905692598437) (lf 125358687682646) (lf 125905692598437) (lf 125905692598437)) (lf 7449747535) (lf 16712081641) (lf 3375433)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 97318121808009) (lf 16107044971) (lf 97318121808009) (lf 97318121808009)) (lf 53331750412305) (lf 68727060930605)) (node (node (lf 96217938927759) (lf 3539325) (lf 96217938927759) (lf 96217938927759)) (lf 1080961229026328744) (lf 1777753) (lf 1007735)) (node (node (lf 963857191810515078) (lf 98966650126366) (lf 963857191810515078) (lf 963857191810515078)) (lf 95509714816837451367415836) (lf 123709890928797) (lf 141304224653533)) (node (node (lf 8191210140627843072142) (lf 136351522422836) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 118211393151111) (lf 9445746397715736690848) (lf 3326231))) (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (lf 3288702989) (lf 5839167571) (lf 9298226494919463764140)) (node (node (lf 1204243) (lf 9664225296) (lf 1204243) (lf 1204243)) (lf 93091568025196665124454420) (lf 8120901657) (lf 1728691)) (node (node (lf 10404369013426501148690) (lf 442403) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8523341871) (lf 69825498701911) (lf 141304358985967)) (node (node (lf 6509830161) (lf 14228676692) (lf 6509830161) (lf 6509830161)) (lf 1695949) (lf 130307497435301) (lf 3326247))) (node (node (node (lf 11208417415) (lf 3309933) (lf 11208417415) (lf 11208417415)) (lf 4228259887) (lf 102762089264516544363790356) (lf 9372026984762365821102)) (node (node (lf 46730922074117) (lf 10200989720) (lf 46730922074117) (lf 46730922074117)) (lf 3691323417) (lf 104576584825608357357961242) (lf 7986667575)) (node (node (lf 51131384569883) (lf 16107044899) (lf 51131384569883) (lf 51131384569883)) (lf 4094042145) (lf 140202833862871) (lf 141304224751841)) (node (node (lf 811043) (lf 17046683715) (lf 811043) (lf 811043)) (lf 14027432133) (lf 66528037642341) (lf 3277117))) (node (node (node (lf 92919001325703) (lf 3252619) (lf 92919001325703) (lf 92919001325703)) (lf 8781505959783715618958) (lf 103366625961301253300994070) (lf 141303419347177)) (node (node (lf 47832447049751) (lf 92369446043676) (lf 47832447049751) (lf 47832447049751)) (lf 12819325083) (lf 53332555767837) (lf 16980599003)) (node (node (lf 86441664369572614550798350) (lf 11275165736) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 5704818693) (lf 106389051217826615441096736) (lf 3416479)) (node (node (lf 99517413499013) (lf 136353804124246) (lf 99517413499013) (lf 99517413499013)) (lf 5302181903) (lf 132506789388457) (lf 3490121)))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 1044928033423917192) (lf 16912449643) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 7584096337) (lf 110016824881924623630434348)) (node (node (lf 927837191354310790) (lf 3441023) (lf 927837191354310790) (lf 927837191354310790)) (lf 3691421747) (lf 48934106603545) (lf 1007715)) (node (node (lf 119307280507017) (lf 116558836432926) (lf 119307280507017) (lf 119307280507017)) (lf 103915996946589) (lf 139103053717709) (lf 1153060609606910172)) (node (node (lf 53328528793629) (lf 1597494) (lf 53328528793629) (lf 53328528793629)) (lf 5436399685) (lf 1876195) (lf 3326235))) (node (node (node (lf 882795696314450053) (lf 3195235) (lf 882795696314450053) (lf 882795696314450053)) (lf 11879686309) (lf 5839151123) (lf 13503521126143666798638)) (node (node (lf 1812127763) (lf 123154966773776) (lf 1812127763) (lf 1812127763)) (lf 12148162724) (lf 136904298930391) (lf 8121131093)) (node (node (lf 102814874558611) (lf 1597603) (lf 102814874558611) (lf 102814874558611)) (lf 69823216672815) (lf 69825364451415) (lf 1153061709118554334)) (node (node (lf 88521357598865) (lf 15033983072) (lf 88521357598865) (lf 88521357598865)) (lf 1695939) (lf 1062975421309026468) (lf 3260715))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 102762974726248130400518164) (lf 62129856913457)) (node (node (lf 46732801187861) (lf 117657945423896) (lf 46732801187861) (lf 46732801187861)) (lf 8120606761) (lf 14698569883) (lf 140754200363224)) (node (node (lf 85837127663781805736280084) (lf 16912449571) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 565315) (lf 140202833862815) (lf 1157564758855909600)) (node (node (lf 1859747) (lf 125358553464916) (lf 1859747) (lf 1859747)) (lf 15906480325) (lf 7047258153) (lf 3440961))) (node (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (lf 7583703085) (lf 103367511432038389123694614) (lf 141303419314385)) (node (node (lf 84023517546404981246148614) (lf 13087506460) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1548349) (lf 68725718556749) (lf 16846119099)) (node (node (lf 122606352326811) (lf 138549740404776) (lf 122606352326811) (lf 122606352326811)) (lf 97926681115943859833552900) (lf 12986944727638820388896) (lf 3547567)) (node (node (lf 1368103) (lf 15033262176) (lf 1368103) (lf 1368103)) (lf 14027448519) (lf 909419) (lf 3244363)))) (node (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 483373) (lf 139654083887216) (lf 483373) (lf 483373)) (lf 132506252353743) (lf 132507057823917)) (node (node (lf 82209907429036952849055752) (lf 83572547584016) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12550840499) (lf 8120901719) (lf 811059)) (node (node (lf 118757524684936) (lf 131951999451166) (lf 118757524684936) (lf 118757524684936)) (lf 851282596235411612) (lf 9298167940976811344076) (lf 1153060608667254972)) (node (node (lf 53328528793617) (lf 15301640246) (lf 53328528793617) (lf 53328528793617)) (lf 7047094341) (lf 107598678076773038304280644) (lf 3408159))) (node (node (node (lf 1543626759) (lf 3375461) (lf 1543626759) (lf 1543626759)) (lf 12684992677) (lf 14698602707) (lf 16175194287)) (node (node (lf 12013756563) (lf 138548129792016) (lf 12013756563) (lf 12013756563)) (lf 93696104730988573316399126) (lf 123709622493337) (lf 7852564565)) (node (node (lf 837756402579759250) (lf 14362632278) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015844126878) (lf 52232641437727) (lf 1148555359906676926)) (node (node (lf 123705863938201) (lf 1925187) (lf 123705863938201) (lf 123705863938201)) (lf 1053962173398220994) (lf 15235342503) (lf 3195187))) (node (node (node (lf 1140924421) (lf 3408241) (lf 1140924421) (lf 1140924421)) (lf 12819243183) (lf 118761551708356) (lf 13577312605488510992464)) (node (node (lf 47830433718291) (lf 15771828248) (lf 47830433718291) (lf 47830433718291)) (lf 4228358203) (lf 53332555817045) (lf 140754200363224)) (node (node (lf 121506840682651) (lf 98967321215016) (lf 121506840682651) (lf 121506840682651)) (lf 1614019) (lf 140202699579551) (lf 3195139)) (node (node (lf 55528357404677) (lf 136353669906516) (lf 55528357404677) (lf 55528357404677)) (lf 8707854109071898083468) (lf 13282196226605860028456) (lf 3547567))) (node (node (node (lf 86321394720901) (lf 3187075) (lf 86321394720901) (lf 86321394720901)) (lf 91882494582086001678942224) (lf 119311441649815) (lf 9445818464107209818288)) (node (node (lf 118208171548823) (lf 125354795368476) (lf 118208171548823) (lf 118208171548823)) (lf 68723570860085) (lf 105181121531399715726917660) (lf 14020088513050675347548)) (node (node (lf 87421577519247) (lf 13087703092) (lf 87421577519247) (lf 87421577519247)) (lf 125908377182341) (lf 141302345490593) (lf 3522833)) (node (node (lf 11342766215) (lf 138553498501216) (lf 11342766215) (lf 11342766215)) (lf 16040714439) (lf 1958123) (lf 3391821))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473749) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 92919941079177) (lf 136354743648356) (lf 92919941079177) (lf 92919941079177)) (lf 6510223439) (lf 62129722662989)) (node (node (lf 918828892453732493) (lf 3441021) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030833321) (lf 972895731106496662) (lf 958563)) (node (node (lf 963857191877664914) (lf 139648446742556) (lf 963857191877664914) (lf 963857191877664914)) (lf 8389107757) (lf 121510733455517) (lf 14020088509751603462204)) (node (node (lf 8191075032088930599054) (lf 12080472116) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 5839052807) (lf 8302034753247350751392) (lf 3227927))) (node (node (node (lf 4630683653) (lf 3375457) (lf 4630683653) (lf 4630683653)) (lf 1532067) (lf 1080987069898670284) (lf 130307497500845)) (node (node (lf 7674638256168252850316) (lf 92368640737296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 33538661834773) (lf 8120901717) (lf 2056371)) (node (node (lf 50029859676187) (lf 11275624488) (lf 50029859676187) (lf 50029859676187)) (lf 4228309039) (lf 53332690034775) (lf 14093884496544902398014)) (node (node (lf 53328528777233) (lf 16912449590) (lf 53328528777233) (lf 53328528777233)) (lf 12101532535098593280008) (lf 107598678076773038304034852) (lf 3326245))) (node (node (node (lf 10134610055) (lf 3539301) (lf 10134610055) (lf 10134610055)) (lf 15906218125) (lf 51132995625029) (lf 17114718383)) (node (node (lf 46731190509587) (lf 10939990040) (lf 46731190509587) (lf 46731190509587)) (lf 450601) (lf 6376104027) (lf 8121147447)) (node (node (lf 1286173) (lf 1925155) (lf 1286173) (lf 1286173)) (lf 4228259873) (lf 140202833862875) (lf 141304358969569)) (node (node (lf 303139) (lf 16644595832) (lf 303139) (lf 303139)) (lf 7315497029) (lf 130857454583974) (lf 3506487))) (node (node (node (lf 79790579942186610048679940) (lf 3359091) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819226767) (lf 52232641470487) (lf 141303419363565)) (node (node (lf 47830836371475) (lf 86871887822876) (lf 47830836371475) (lf 47830836371475)) (lf 12685107355) (lf 68725718605853) (lf 8523833435)) (node (node (lf 990895282853224588) (lf 117659019165736) (lf 990895282853224588) (lf 990895282853224588)) (lf 5704884293) (lf 53332690051105) (lf 3318163)) (node (node (lf 99517145063557) (lf 14362173526) (lf 99517145063557) (lf 99517145063557)) (lf 5436465167) (lf 16175145129) (lf 3408201)))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 128104447385737) (lf 16108052592) (lf 128104447385737) (lf 128104447385737)) (lf 6510223437) (lf 68726792429645)) (node (node (lf 96217938911367) (lf 3359103) (lf 96217938911367) (lf 96217938911367)) (lf 1080961229026328720) (lf 53332287348821) (lf 974947)) (node (node (lf 1253401) (lf 10603642910) (lf 1253401) (lf 1253401)) (lf 103916399665309) (lf 139103322218701) (lf 141304224653501)) (node (node (lf 8191210140077751713934) (lf 138550545711156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 13893165191) (lf 9445746396616225063072) (lf 3244315))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (lf 7315267629) (lf 6107603027) (lf 1957999)) (node (node (lf 1543675923) (lf 13087408144) (lf 1543675923) (lf 1543675923)) (lf 103915996995749) (lf 123709622509781) (lf 137454121795762)) (node (node (lf 87421711769747) (lf 1335350) (lf 87421711769747) (lf 87421711769747)) (lf 8523341855) (lf 53332690001951) (lf 141304358985919)) (node (node (lf 88521357631641) (lf 14362001475) (lf 88521357631641) (lf 88521357631641)) (lf 1679555) (lf 1062977070778040516) (lf 3162411))) (node (node (node (lf 13355901063) (lf 3211631) (lf 13355901063) (lf 13355901063)) (lf 3288719375) (lf 102762974726248130400632852) (lf 1974385)) (node (node (lf 46732801155093) (lf 10201096216) (lf 46732801155093) (lf 46732801155093)) (lf 434217) (lf 14967087323) (lf 2039929)) (node (node (lf 51129505521685) (lf 16107462768) (lf 51129505521685) (lf 51129505521685)) (lf 401441) (lf 123710025162911) (lf 141304224686305)) (node (node (lf 1351843) (lf 17047249022) (lf 1351843) (lf 1351843)) (lf 14832771277) (lf 7584161893) (lf 3350935))) (node (node (node (lf 84122371432581) (lf 3375481) (lf 84122371432581) (lf 84122371432581)) (lf 1450033) (lf 103367511432038939215151126) (lf 132507057856721)) (node (node (lf 47832446984199) (lf 98966515908636) (lf 47832446984199) (lf 47832446984199)) (lf 12550824091) (lf 68725987057741) (lf 16980598971)) (node (node (lf 86441664369572614550765582) (lf 15771959336) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 6778560517) (lf 12986944728738600517664) (lf 3449251)) (node (node (lf 125906229502117) (lf 138552827412566) (lf 125906229502117) (lf 125906229502117)) (lf 7449862223) (lf 136904835899561) (lf 3539273)))) (node (node (node (node (lf 1335443) (lf 3539287) (lf 1335443) (lf 1335443)) (node (lf 1044931881915957384) (lf 17046683755) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 6510223377) (lf 110016824868412175078228012)) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (lf 3959873587) (lf 6510288983) (lf 1007699)) (node (node (lf 87971199107208) (lf 117658348077086) (lf 87971199107208) (lf 87971199107208)) (lf 139100905971885) (lf 121510330736797) (lf 1153060609606910140)) (node (node (lf 2214846489) (lf 14227767350) (lf 2214846489) (lf 2214846489)) (lf 7047012421) (lf 1876069) (lf 3440925))) (node (node (node (lf 1105927) (lf 3228003) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 14430150867) (lf 13503584176538449985582)) (node (node (lf 10403111059) (lf 125353990062096) (lf 10403111059) (lf 10403111059)) (lf 12617949348) (lf 123709622509721) (lf 8389566565)) (node (node (lf 120407060603027) (lf 14227767331) (lf 120407060603027) (lf 120407060603027)) (lf 69823216672799) (lf 52232909938719) (lf 1153061709118554302)) (node (node (lf 123705863954585) (lf 15301640259) (lf 123705863954585) (lf 123705863954585)) (lf 1794255) (lf 16040927431) (lf 3309867))) (node (node (node (lf 1140924423) (lf 3309935) (lf 1140924423) (lf 1140924423)) (lf 7449600047) (lf 121510599237829) (lf 62129856716849)) (node (node (lf 46732801122309) (lf 123155503644696) (lf 46732801122309) (lf 46732801122309)) (lf 335897) (lf 16846119067) (lf 17181909224)) (node (node (lf 85837127663781805736280076) (lf 16912769148) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 581699) (lf 140202699612375) (lf 1157563659344281824)) (node (node (lf 1351717) (lf 14227955796) (lf 1351717) (lf 1351717)) (lf 13758931085) (lf 8121098345) (lf 3473729))) (node (node (node (lf 756688309476966532) (lf 3473785) (lf 756688309476966532) (lf 756688309476966532)) (lf 7583703081) (lf 119311441748167) (lf 9445818464107210014928)) (node (node (lf 87421443301523) (lf 116558702215196) (lf 87421443301523) (lf 87421443301523)) (lf 4094124085) (lf 51132995575837) (lf 9372081034554964132026)) (node (node (lf 105014166282391) (lf 139649252048936) (lf 105014166282391) (lf 105014166282391)) (lf 125908377247941) (lf 123710025212065) (lf 3383707)) (node (node (lf 10846892702916925472774) (lf 15772418144) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 14966989007) (lf 876643) (lf 3260747)))) (node (node (node (node (lf 1409359877) (lf 3178845) (lf 1409359877) (lf 1409359877)) (node (lf 10994736881380318609442) (lf 138555109113976) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 123709085573265) (lf 139104396091597)) (node (node (lf 97316510998665) (lf 85771570872336) (lf 97316510998665) (lf 97316510998665)) (lf 12148170899) (lf 5973401625) (lf 679987)) (node (node (lf 972865490711134344) (lf 136350046027806) (lf 972865490711134344) (lf 972865490711134344)) (lf 1135011022429913260) (lf 8265136760400524181660) (lf 2089087)) (node (node (lf 6509830175) (lf 876598) (lf 6509830175) (lf 6509830175)) (lf 12101532535098593296452) (lf 107598678076773038304280612) (lf 3440927))) (node (node (node (lf 4764917767) (lf 3391845) (lf 4764917767) (lf 4764917767)) (lf 11611185293) (lf 14430134419) (lf 140203907735759)) (node (node (lf 14161240211) (lf 139647641436176) (lf 14161240211) (lf 14161240211)) (lf 450613) (lf 136903762026649) (lf 7852564533)) (node (node (lf 981871590655615122) (lf 15033172003) (lf 981871590655615122) (lf 981871590655615122)) (lf 139650796044462) (lf 69825364418591) (lf 141304359002361)) (node (node (lf 123705863905425) (lf 1597547) (lf 123705863905425) (lf 123705863905425)) (lf 1679437) (lf 16040648871) (lf 3391797))) (node (node (node (lf 1677795333) (lf 3441009) (lf 1677795333) (lf 1677795333)) (lf 16040468655) (lf 120960574963908) (lf 13577312605488510992432)) (node (node (lf 30238650343447) (lf 131951596797976) (lf 30238650343447) (lf 30238650343447)) (lf 4094124083) (lf 68725987057755) (lf 2056315)) (node (node (lf 121508719730843) (lf 11274731560) (lf 121508719730843) (lf 121508719730843)) (lf 1630403) (lf 140202699514015) (lf 3219847)) (node (node (lf 88253503491431971867082756) (lf 138552693194836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1695823) (lf 16175145189) (lf 3227973))) (node (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (lf 97318524493969) (lf 122609976631447) (lf 9445818464106941382832)) (node (node (lf 118207768879239) (lf 10469859356) (lf 118207768879239) (lf 118207768879239)) (lf 4094074925) (lf 105181121517887267174711324) (lf 14020088513050675347516)) (node (node (lf 105014032031895) (lf 116560312827956) (lf 105014032031895) (lf 105014032031895)) (lf 954875284410613892) (lf 141302345474209) (lf 3178773)) (node (node (lf 11745419399) (lf 139653010145376) (lf 11745419399) (lf 11745419399)) (lf 13893165199) (lf 1925347) (lf 3359055))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x289616c82cb12bd 0x289e4e8849913a5 0x289c251849313c5 0x3a40778006944f) (w 0x1a4037801a9453 0x28b60f382b69457 0xcdc517c6e10e4d 0x10b42374a318d96)) (q (w 0x1bf434b844a9467 0x1dc44438807146b 0x169c42088430ede 0x28de302836b0b9e) (w 0x28e634886970e4d 0x217451dc885107d 0x11cc348846c947b 0x11ce2ad848288db))) (q (q (w 0x1f9451fc8911019 0x290e44887c29483 0x220a522c5331461 0x29264148a47910a) (w 0x13bc2b78a4b8dfa 0x9ac0494a4d8c1e 0x294635585c2949f 0x116a529c6a50e69)) (q (w 0x1a7c2374a558872 0x1a9422d4a578d26 0x1bac38a4a598e2a 0x10b4248844e94b7) (w 0x297e07e848494bb 0x2204530c891111d 0x14fc380872714c7 0x6a532c6e10d92)))) (q (q (q (w 0x1f4533c0f701f6 0x1244076847094d3 0x2172535c42d0d9a 0x6dc08f4a6d948e) (w 0x29c60f4821494df 0x29ce447889110dd 0x29d640688911001 0x1fca53bc8850fa5)) (q (w 0x1bac38c4a7990fe 0x29f6448882694f7 0x2a062b98a7f911e 0x1a82541ca7508a1) (w 0x15ca433c77710ce 0x1a6c2d14a858932 0x2a264428802950f 0x29f44064a8b9052))) (q (q (w 0x11aa547c56d151b 0x20c44174a91951a 0x15cc54ac7d91527 0xb840964a9786a2) (w 0x21d4402412d8996 0x132e34b872285c3 0x7a42d94a9988d6 0x2a7637587169537)) (q (w 0x14a54fc32b0e4d 0x1d0c53d4aa183fa 0x2a963c280f09547 0x3ca553c1e10451) (w 0x6bc0c34aa98f0a 0x2ab61ed871a9557 0x168a557c89110b5 0x1d9c3c54ab18d2a))))) (q (q (q (q (w 0x1e2e0f482188ecf 0xeac3db88250ff1 0xa7c1594ab3843e 0xfb41f88a98956b) (w 0x1134344845487db 0x87c3b587b8889b 0x2a6621b845a8f73 0x1c6255bc8290ae9)) (q (w 0x1b245104ab98632 0x297e2ae8a5e9577 0x116a3c3c86d0f0d 0x1dac3c64abd8a32) (w 0x1efe44287be8f1b 0x271e4a989c70035 0x201a55fc61f0e39 0x1144560c84310c6))) (q (q (w 0x2a2c2ba4ac38b46 0x2b1e18c82b2958b 0x202222acac508a9 0x1cfc36b4ac99062) (w 0x2b362be87189597 0x2b3e0de81af1231 0x2b460e781d10429 0x21c2569c87510e5)) (q (w 0x1b9c3934ad59512 0x2b6637684d895af 0xef256dc50f0b09 0x1edc10f4add8a12) (w 0x2abe557888e8f6f 0x136256fc5131571 0x1a0209bc441026e 0x11ba220c621050e)))) (q (q (q (w 0x3e400d4ae19472 0x244c00d4ae381fe 0x3fc07c89099212 0x299c48b491381fa) (w 0x244e489893d1362 0x221a571c92f15c5 0x18143834ae590ea 0x18b433d875295cf)) (q (w 0x27ac3a289f095d3 0x2bb62dd86da95d7 0x1c1c370860515d5 0x21743324aeb8e02) (w 0x2bc6346870095df 0x1b843658a63153d 0x2bd653186fe95e7 0x236257bc4a1132d))) (q (q (w 0x2be630186050b62 0x220a57dc4a112c9 0xafc4cb4a7794ee 0x2bfe3a289e095fb) (w 0x1b6a580c3d50c55 0x1582581c5bb091a 0x6340c283fb09a6 0x158637a86ae830b)) (q (w 0x2c1638087751119 0x18d41d58a79109d 0x2c1e43a881094f3 0x21d43f44b09912a) (w 0xe94586c82b1617 0x18c588c573161f 0x1bac39a4b13835a 0x2c5e4368760962b)))))) (q (q (q (q (q (w 0x236258cc0070f66 0x9043154b1b8b5e 0x86258ec5af0b66 0x2c7e315823b0482) (w 0x7a42d8870f056d 0x2c8e18b82289643 0x79c15a82b7053a 0x1c4422f4b258702)) (q (w 0x2c9e15a82b70d5a 0xa74377843b0d5d 0x7840f382290036 0x232c5908b25164e) (w 0xd7c0fd88cd057e 0x16f42dd805103a2 0xc445914b2591ba 0x2c9e16388cc9647))) (q (q (w 0x1d4c5928b299192 0x1b5c1d685650c9e 0x16ec028835f0726 0x2c9657684b10e3e) (w 0x1c58bcb170fe9 0x28a44664b2b8756 0x1bfa596c8cf118a 0x2a4c2b94b2f8c06)) (q (w 0x30417886f69663 0xeaa599c29f0d5e 0x1d8c38087f509de 0x28a415b876105ea) (w 0x2ccc00d801d03ce 0x10ac344843301b6 0x2204408846b08da 0x223c44a87770ede)))) (q (q (q (w 0x233415f8a9f1196 0x1d2c47186e11652 0x1b242968b2511be 0x231446e81d10e3e) (w 0xf7c1db88cf11b6 0x23541af83930dae 0x16f45818aed0962 0x28a62dd838300a2)) (q (w 0x13bc525ca4b0ad5 0x2c9634b86890c16 0xc243b688830e01 0x15cc460882909e6) (w 0x6340c78191025e 0x232a59ac6970d12 0x1abc14f8b37857e 0x230c59a872f1673))) (q (q (w 0x7400d88cd01da 0x1fd43b18761165a 0x36c2338b250756 0x10ac47288cf11b6) (w 0x2ce446644678866 0x2cd65248700964b 0x13cc1848b398aea 0x63c0c8812f1182)) (q (w 0x2cee34b8689031a 0xaf42b98a7d0f85 0x29f60cf83290a5e 0x2c943978b3b1186) (w 0x1a4421581f5119a 0xacc59b4b258d3e 0x6340c7814302b6 0x1cbc4668a7d1186))))) (q (q (q (q (w 0x1bfa397c6a70de6 0x1f0c17a87771102 0x79c15e8af9056e 0xbac10088cd0546) (w 0x1cf4357832304c2 0x744592801b0e5e 0x1a44344842b03ea 0xad2175c69f0d2e)) (q (w 0x232c0fd872f954e 0x1bcc16382bf1192 0x74408480b90d5e 0x119c17588cd11ba) (w 0x1440e8835f0856 0x23542de85bf0b76 0x237c20a88e311ca 0xbae0f48b368213))) (q (q (w 0x914233c2b7166d 0x237417585b10c56 0xbac16388c885d7 0xbae2de85bb119a) (w 0x149c5968b170755 0x233c46d846b08e2 0xd2437f4aa78d9a 0x217c2ce86650d2a)) (q (w 0x1db43b7883f1106 0x18141cf87e70fd2 0x167a58bc6b70b9e 0x1bfc0eb8b258d2a) (w 0x15413783490432 0x216c44083a50cca 0x20343bb87e5107a 0x2c5c1b4836f154e)))) (q (q (q (w 0x181420a88cd1652 0xbac46c86b70b9e 0x1d1447188df0212 0x1b5c51488e50e7e) (w 0xedc1ef83ff07f6 0x12c446a8393075a 0x1441c1835f15da 0x11aa084cb030b76)) (q (w 0x28a636482eb8a5a 0xd941b586031635 0x200c44287e6954f 0x2c5e26286da95db) (w 0x4242dd856508c6 0x15d4545844a9637 0x236426d836b0d7a 0x8dc11d85b10e36))) (q (q (w 0xa4414781ad040a 0x96c46f8415113a 0x8a414e8b36851f 0x23740e88285119a) (w 0x16f421e86ed0d5e 0x96c147820104b6 0x2c0c2dd805103a2 0x1bb43a5810911a6)) (q (w 0xa3e2de8b1b11aa 0x8a40f180710431 0x232c14f829d0036 0x23240fd88cd057e) (w 0x1440e8835f164e 0xada148c8dd0b76 0x6c11481e3062e 0xafc465829f053a))))))) (q (q (q (q (q (q (w 0x7ec46681e391ba 0x230259dc1d1165b 0x136c27684d90266 0x230c3b7882b0aea) (w 0x2c4c1d285330fd2 0x6b459d88c900c6 0xe0c1478291113a 0x4244698b0300a2)) (q (w 0x237c20a873f11ca 0x10f437686af0e96 0xd7c46e838b077a 0xa3e2de8b1b11aa) (w 0xa3c2ec8b2d1191 0xef421e86ed0d5e 0x16f402881d106be 0x2c6c46a838b11ba))) (q (q (w 0x8a2147c74b11be 0x2a9c3324291853a 0x2a9e2ec8277073e 0xdac46c86230b5d) (w 0x188c2d84b1386ca 0x16ec23b86da965b 0x2cf637786ae9677 0x79400d82290542)) (q (w 0x188c2d785b106f6 0x2d0617a82b2967f 0xafc0f183511196 0x2a7c39285670ca6) (w 0x75c2d185a70d2a 0x78e19586cb03a2 0x232c2b3c319056d 0x13b446081e3057e)))) (q (q (q (w 0x200c41f87d50896 0x1ddc3b6876f111e 0xe7c3f287e70fd2 0x2cfc46c86bd0b9e) (w 0xe0c1af81fb119a 0x2374581805103a2 0x237c20a873f11ca 0x4244698b130e96)) (q (w 0x2cec59485bb0b7a 0x78e58d88d5051e 0x2332147c1b10319 0xc6c11447d5857e) (w 0x146c56e431b8626 0x2b7418d816695bb 0x6c37681369627 0x2c4c040807d077a))) (q (q (w 0x98c0498add95ba 0x76c2d14b3b83a2 0x2d0e53f8726967f 0x2b725a2c5330ae6) (w 0xcbc5a24add91ba 0xcac55482bc968b 0x1c3ae88cd0ebe 0x1dec04e805d00ae)) (q (w 0x20b43bb87710f86 0x233c46281f5104e 0x61c176833e813b 0xaf406d833f831a) (w 0x15c003477b919a 0x290c3f24aa980ba 0x2aa419583a10ef6 0x1fd43b18761119a))))) (q (q (q (q (w 0x13a422385310756 0x1e404e85750ae6 0x6b45a288c31626 0xe0c56e889d04f6) (w 0x236c46281f503a2 0x237c20a88e5119e 0x10bc34f86970d22 0x23541c58b3b0862)) (q (w 0x2761af805111ba 0x27604e81fb1651 0x2aa43b4c76b0ed1 0x14c41d583a10ff6) (w 0x15d42b984e9088e 0x10c421787e5104e 0x1dae14f80c0888f 0x2324516801b025e))) (q (q (w 0x232c16380db0632 0xd7c46682bf057a 0x1dee02881f503a2 0x1f0c3bd832b1199) (w 0x6c444e84470eee 0x2740c88b451186 0x236c4628b030706 0x1cfc4728b1b119e)) (q (w 0x10ac3a588df082a 0x78c34f86970d22 0x236204ec10911a6 0x111e1b2836b1536) (w 0xd440f482f5056d 0xe7c2e7865511b2 0xafc39288cb088e 0x2a9c46488cd0656)))) (q (q (q (w 0x223c3f488610fb2 0x1ddc3b787710ee6 0x209c415882d105e 0x230427681a90aea) (w 0x78c3488697013a 0x1d2c47288df082a 0x16f42dd83830e7e 0x27608488d31606)) (q (w 0x16cc11d86731601 0x78e0f485b10432 0xa8435786f30ea5 0x1b6c114801b08ee) (w 0x2cda3b8c1e503d6 0x1dce46688dd03c6 0x78411486f51665 0xa7c35788dd03a2))) (q (q (w 0x1abc17482b08deb 0x8641438229053a 0x79c37a801a8ef7 0x1b6c23b847d0ef6) (w 0x237c3a282bf1196 0xd7c3b988d90b9e 0x233446e805103a2 0x1c0417a84668deb)) (q (w 0x200c441844b0d2e 0x81c1d087e70eda 0x1ae41c186f500aa 0x233446988e309d6) (w 0x119c2238b3688cf 0x16ca233c8cd11a6 0xd941b588d90ee2 0x1440e8856506be)))))) (q (q (q (q (q (w 0x1dcc46c46f591ba 0x1bf457c8605040e 0x200c441844b0d2e 0x1bd41cf87e70eda) (w 0x13ac35c838311be 0x15d237ac8d311c6 0x220c41587010696 0x1f9c3f4876d0ede)) (q (w 0x232c3708447073e 0x1bd43a282bf11ca 0x238c27586b90706 0x167237ac8cd11a6) (w 0x200c41f844b0d36 0x119c37a47718eda 0x1bd6184835088cf 0x18d4000825101b2))) (q (q (w 0x1dfc3c2884f01e6 0x1fc43f9875b0ebe 0x1a7c21883ab057a 0x112c22685290ad2) (w 0x20145228a2f0e4a 0x1dbc3e1888f0fa6 0x220c44387770eda 0x111c30186fd1102)) (q (w 0x19ec19586e10d96 0xafc14588e51196 0x105c46f889d0e8a 0x10142078407082a) (w 0x7d40fd88cd08ce 0x2c0c2de85bf0b76 0x1ae446a88cf11b6 0x42446988e309d6)))) (q (q (q (w 0x111e0e882008213 0x424594446780a2 0x16ba04ecb1b013a 0x2202084c44b06ca) (w 0x20c440a4569947e 0x28b455a801a8d3f 0x1c041a18a2e8ebf 0x209c44088950ade)) (q (w 0x203440887770ede 0x1b8421686c908d6 0x28da1a1c4eb0d72 0x1b8437e477383b6) (w 0x2a6e23c86da8f87 0x16ec028835f0726 0x113a04ec09d07f6 0x2a9e36084ed01aa))) (q (q (w 0x274554c5bb0dad 0x29265248574813b 0x76e0ed85d50b45 0x25e256eca910add) (w 0x1b342354af98592 0x267430289a29603 0x2c062168b009627 0x261258dc4150ae9)) (q (w 0x180c30285af0606 0x15ba594c6fd0e02 0x8ec33b4b33966a 0x2a342b74b358cfe) (w 0x19dc59a862c9677 0x2d1e37982288cef 0x15ca3f6c8310fd9 0xb4457c4b498836))))) (q (q (q (q (w 0x2d361b5844a9697 0x1a5a7c2e1110d 0x113a3b0c7630ec2 0xbaa3b1c76f100a) (w 0x10b4364844f14ea 0x19fc1e8862c85d7 0x14b41a14a758cf2 0xcc1e6837e8687)) (q (w 0x15825a8c5b10cf6 0x186c11483bd087a 0x26122b0c5fb0c3a 0x1ee442c461b86d6) (w 0x1014301867a96a7 0x20a444385750dfa 0x200c402876d0ede 0x26725aac4eb0d72))) (q (q (w 0xf1c37e4b5786d6 0x2d6e202867a96b3 0x16cc4bc81e912bd 0xb5c16882c916ae) (w 0x2d762de85bb06ca 0x113414e80cf12f1 0x18742b08b550452 0x15864d084eb0ce6)) (q (w 0x16bc2d8820516a1 0x11140e881fb0ac2 0x2d465a885ae8ac3 0x14cc455828f121d) (w 0x20a41d0856f082e 0x1bf4441876d0fce 0x32c4788b510c06 0x96c0328b55089a)))) (q (q (q (w 0x8044af826304c2 0x7441c1835f0ac2 0x16f42df85bb00a2 0x11141c586e11606) (w 0x6ac16484eb0d72 0x159438f86f90ea6 0x16ec36d847908fa 0x105c454428f96ba)) (q (w 0x11f63ba87c888f3 0x744102820b0ef5 0x15d458683a08ac3 0x113420281110eeb) (w 0x7ec2b08b550cf6 0xb5c164895f1342 0x6a088c1ab09d6 0x11dc0884561853e))) (q (q (w 0x16ec1c18b4b0db6 0x1b8458185bd0b7e 0x159438f86f90ea6 0x7ec114411196ba) (w 0x257c18a830f0ef7 0x16740eb85d5056e 0x7444ce88f10b4a 0x32c42082c912f2)) (q (w 0x112c226876f0d36 0x19cc37e8b55110e 0xb4408885fb0c06 0x6ac3a98b5d051e) (w 0x2c0c2df85bb0aca 0x1c7c55486f9013a 0x44627586b90dc2 0xe92147c60512e1)))))))) (q (q (q (q (q (q (q (w 0x87a339c4150bb2 0x180c37e476f9632 0xb41ea837e8f93 0x7a40f185b10b66) (w 0x2d4611282009633 0xa7c1d886af0dee 0xcc00d837f087e 0x7441af85af0b62)) (q (w 0x2c342ba4b5580a2 0x1054030877496bb 0x6ac16b8971114e 0x8a4131825b014a) (w 0x1abc5aa86f30e8a 0xa7c1d983cd07ae 0x6c1bf8077087e 0xd9401981e903de))) (q (q (w 0xe0c1af85af0b62 0x25c203bc05103a2 0x6ac16b8575082a 0x25da1e6c7450767) (w 0x1db441483cd05ae 0x1abc36f86fd1106 0x7c400d843f053e 0x180c02881d106be)) (q (w 0x1dd620b8774879b 0x2940d58065117e 0x18ac3a2867112ee 0x804110826304b6) (w 0xf541bf802d0062 0x2c641e685b306ca 0xe0c1af80770bf6 0x1de37c805103a2)))) (q (q (q (w 0x2d2a1e6c3650b65 0x16f42dd811100ee 0x1ae4222809d1606 0xe7a03bcaa909d6) (w 0xb4404e4671882a 0x1ece3d9821e96ab 0x105422a82c916ad 0x2d7e0d584eb0d72)) (q (w 0x2d7c5b0c2c91345 0xb244d44b5f9606 0x2d9634a859c96c7 0x2d7e5af874516c5) (w 0x28125b3c0650745 0x1fd41d54b698baa 0x2740888b5e8feb 0x8a25afc0771552))) (q (q (w 0x1d7c5b5c315061e 0x2dbe53b870696db 0x23c25b8c2c91341 0x2dce5b88b6b0592) (w 0x180435382e90e5d 0x7ec5b9875e85d3 0x1cbe02881d106be 0xecc3a28417117d)) (q (w 0x6ac2ba8405014a 0x1c04441876d1052 0x1abc015802f0dbe 0x1ae40e882af03e6) (w 0x98c11082f509d6 0x1c021d9c46704b6 0x200c441844b0d2e 0xe8c3f38b738eda))))) (q (q (q (q (w 0x25dc1b585d500ca 0x1cf25bac6b91416 0xecc15a4a9b9536 0x2dd454d86a50d4e) (w 0xe0c17a846704c2 0x218c43043b389d6 0x1994430c82d08cf 0x1d145b04a9b8aea)) (q (w 0x10545ae867296c3 0xe7a5b0c06516c2 0x2dd62e78575161a 0x25ac5bbc41506d6) (w 0x1d140d58b6112e2 0x75c15b4b6189d6 0x112c34d85a316f3 0x1db4401883f16f7))) (q (q (w 0x175403283a30fce 0x2d84505897706d6 0x16ec1c1872f0766 0x1ae458185bd0b7e) (w 0x2dd2032c0cb09d6 0x1d144c581ab082a 0x1944c889850c36 0x1dc5aa8b5f0222)) (q (w 0x2c0c1c18aa909d6 0x173c1cf4065813a 0x1cfc505407786d6 0x1d1450d41119412) (w 0x1d2c50e43b38e7e 0x269a1d9c3b31446 0x28ec3f3472f8592 0x2d5611e82b2907f)))) (q (q (q (w 0x2d7e16b82c912bd 0x2cf41144b61813a 0x1aba59ec1e1053e 0x2d2c14f8b3d0c02) (w 0x1440e8835f0036 0x2d2a59ec1fb0b7a 0x11dc5b08b3d03ce 0x2cf604e85bb0db6)) (q (w 0x1aba5bac74b0dad 0x1d7a384c2b10e12 0xd7c4d08229062e 0xa7402881d10592) (w 0x218c3f547098e12 0xa8e05e82a28fd7 0x1b6c23b87091695 0x2cf42dd81fb0b7a))) (q (q (w 0x2d842dd86d7013a 0x1c2631285b088ef 0x1a59ec6990e4d 0x1cba3acc75b0eb2) (w 0x19604e806508ee 0x1aba23bcb6b0565 0x18045a3475b8176 0x2ca61b28b28968f)) (q (w 0x220c235844b0d1a 0x1ddc3b6880d1006 0x1ae42b788271052 0x112a3b6c42d09d6) (w 0x1ae440188831652 0x7445b682008eef 0x2df61b2844a9653 0x279430186970211)))))) (q (q (q (q (q (w 0x1ae457587070e02 0x2c5a575c8831006 0x1942b284450b76 0x14b459d8a2880cb) (w 0x2dfe37587369677 0x23c25c0c42d1451 0x3844874b8389da 0x18d41928b5281c3)) (q (w 0x2e16391872704ae 0x2e1e4cb82c90139 0x1d7a5c4cb4b0139 0x2e2e0e881fb1646) (w 0xd7c5c48b5f16e2 0x6a5c4c09d00a2 0xa7c22f8b8d805a 0x8dc15a82190d5a))) (q (q (w 0x6a5c7c75f03c2 0xad435781e70876 0x2ca42918b8f0522 0xe4c1d683b70772) (w 0x1d7c36d82e90962 0x1442de85bb03f6 0x15945b0835f03a2 0xdf42d94b299712)) (q (w 0x6c0f88ae896c3 0x2e2625886da95d3 0x1a9c14f873d15d1 0x2ba636b82b3056e) (w 0x2e1a582cb050fb5 0x2db2032c0651652 0x15ca594c1d103f6 0x2e1e2368b6d951a)))) (q (q (q (w 0x88c3164b8f8a5e 0x18043a2867b0dee 0x259c29689768c03 0xc1c44c8b849723) (w 0x1a244178b331062 0x14b43708b3b0ade 0x4bc0604b938d92 0x2e5e19c873c972b)) (q (w 0x2725cccb470452 0x274168806515f2 0x1814184870680cb 0x2a542ba409d8d6e) (w 0x36c0fd833e952b 0x25e416382bd12ba 0x2434393869903ea 0x15cc0c8819f068a))) (q (q (w 0x20c441388950f8e 0x204440a889110ea 0x14b43648b81101a 0x1cfc4c58991082a) (w 0x25fc4c789810e96 0x12fc36b8b030706 0x12e41c983ff07f6 0x1942dd86db06be)) (q (w 0xb1c4854b9b80a2 0x67c0c28b9d921e 0x2e1a5cfc5650322 0xb1c0768971082a) (w 0x2e0452086729743 0x2e844cb89a312be 0x61408b8055173a 0x2e7c29685650706))))) (q (q (q (q (w 0x2e0420a8b6c8ce7 0x290629689971346 0x6bc59d84ed11d9 0x2e844b2890b085a) (w 0x2e7c3398a41058e 0x22aa339c52d0706 0x15bc0d68345057a 0xbc149816709b6)) (q (w 0x50c18c82b70566 0x7d40c58a6701ee 0x29025b6c0db03a2 0x2db45ce819f1742) (w 0x224441888270f8e 0x11b4054880d102a 0x19cc06d8113022a 0xedc1c1852d0d92))) (q (q (w 0x8941ff83f507f6 0xe4c223826104b6 0x25da089c05106be 0x1f1e4d48673858e) (w 0x1cfc3a584bf0226 0xb1c4cc41138972 0x2e2c0898b6d92ce 0xe4c1dc86d71606)) (q (w 0x2e6c2dd86db0972 0x44e1af806500a2 0x6a45bb8b3b0765 0x2c644828a0909da) (w 0xe0c16389751652 0xee436b8b030b7a 0x2e6c028835f0726 0x27bc25f89df085a)))) (q (q (q (w 0x16ec36d84b90226 0x44e08989a700ca 0x1b6a5c5c2cf11d9 0x21142d34b9b8972) (w 0x1bc0514b9f9062 0x2e8e25f86da9743 0x2e9603285bb1735 0x28a5d3c2bf12bd)) (q (w 0x22ac19f807514d2 0x2ea603a80a894d3 0x6b44878a6911e1 0x29040c8819f0352) (w 0xe0c0e882bf1332 0xe4c1ff83f507f6 0x2e8c38f805106be 0x16ec0fd86d70e96))) (q (q (w 0x2e9408980651606 0x29a63a5867e9483 0x29045d5c2cf174d 0xafc4d44a418226) (w 0x1b5c089873f175b 0x269a520c5bb1482 0x2b145534baf857e 0x44a5d8c42d09da)) (q (w 0x44e52089a7057e 0x1aec181819f1665 0x2ece19787269483 0x26625dac6050df9) (w 0x2ede36d84b9057e 0x2ee603285bb0a5a 0x2d4a5ddc3fb0725 0x95c3508635039a))))))) (q (q (q (q (q (q (w 0x194417e82a707ca 0x1c8c51785f30466 0x21ac37e87010ad6 0x20c44408827112a) (w 0x204440a889110ea 0x10b45c082eb101a 0x13ac37086bb0d92 0xe0c5dc8bb705d7)) (q (w 0x44c0328b030b76 0x16ec5d18afc85fb 0xbf617e881580ca 0x2eea175c52d05d5) (w 0x45a240c35f0902 0x2a4257ec0db00aa 0x67c520856f0d1a 0xbf45d64a418a5e))) (q (q (w 0xe0c2168a4085fb 0x290608984eb1606 0x2214548c8291635 0x27ac181819f15d6) (w 0x2c0c2de85bb1482 0x44c27582fd0e8a 0x2d4e2758b1a9483 0x2e825dbc2630141)) (q (w 0x2c741bf8ba180fa 0xeb41fa83ff13ca 0x22cc20a839300ee 0x6440d481ad11f2) (w 0x22143f3882916a6 0x27a44f5830315d6 0x1be4028835f0706 0xc7a5a9c4eb088a)))) (q (q (q (w 0x58c11b8bb985ce 0x1d6a053c0a702ce 0x8a45a381170542 0x27e0e8825b013e) (w 0x242a3adc1d116a1 0x594097891b0ee6 0x2a403a875b063e 0x1fc31585af013e)) (q (w 0x2e8400d837f014e 0x1aec15286f903a2 0x2e2a04fc4450e8a 0x8e45cc40a780ea) (w 0x29c05480a304b6 0x74404f80a791ce 0x8e60d4819109d6 0x6a3adc6f3172d))) (q (q (w 0x45c097877380e6 0x8e415f88aa96a3 0xfec1fa83ff0a3a 0xe4c1dc83ad076e) (w 0x1be42b2805106be 0x24a11cc1ad088a 0x4bc0c3426384c6 0xffc5d0801b14ce)) (q (w 0x8e25c5c3fb07ea 0x19417e8a410b7e 0x44c2dd85bd1606 0x2e2e1af8b8a8473) (w 0x247445c8b978726 0x6a40d682391202 0x1441af81d10322 0x290417e874500ca))))) (q (q (q (q (w 0x239c20a8bb08473 0x2e660da81bb123a 0x28c20a807512e1 0x1e5c0ac82cf00f2) (w 0x3545d8880510ea 0xc0c21684eb154e 0x24045c5891c8147 0x1441af809e82b3)) (q (w 0xffc1fa83ad0772 0x2e640518159014e 0xfec1fa83ff0a3a 0xe4c1dc83ad076e) (w 0x16fc028835f03a2 0x13ac22286f90aca 0xbf43a28a4116a6 0x16ec2de8b0300ca))) (q (q (w 0xd4204fc2390226 0xc8c45b80a384f6 0x1b7c1b2873d0b5e 0x1c1c380844b0c06) (w 0x22143ec888b1006 0x15d441788291062 0xe0c275841516ee 0x2c0c2df85bd0b76)) (q (w 0x29e08983030d76 0xd941b585af1409 0x200c383844b0c06 0x20a441888851116) (w 0x22e420b8575105e 0xd7c1c983fb014e 0x2c0c2de85bb00a2 0x44c18184eb0d76)))) (q (q (q (w 0x56615f89a2814f 0x10b411c809f014d 0x44c17e874516a6 0x16ec2de8b0300ca) (w 0xd7c1ff8392813f 0x27c40a40a780a2 0x8e620a891c813f 0x1942dd8b9b013d)) (q (w 0x1cf436f8776813f 0x1db44148525110a 0x13ac20d81ad0aea 0xb1c4bc42fd885a) (w 0x7ec3bbc95d0a3b 0x2e5c4544797813e 0x6a40d6890d11de 0xd7c0e88191033e))) (q (q (w 0x7445cb481580a2 0x50a520c05106be 0x1d6c0c6818b01ee 0xe4c1db83fb07fe) (w 0x62e028835f1482 0x62a520c88b1769 0xbf4454418b836a 0x24341a189910316)) (q (w 0x25fc40a876d0a5e 0x62e4c083831746 0x23bc55581af16a1 0xd44238830901b6) (w 0x20c444887d9101a 0x106c2ba882f104e 0x8fc05042fd84f6 0x6d414280750432)))))) (q (q (q (q (q (w 0x29c36682fd1152 0xc8c11489790402 0x14bc486818b0eb6 0x1e5c40a876d0a4a) (w 0xd0c4c887451316 0x1441af838303a2 0x262458185bf0b7a 0x25fc216811309d6)) (q (w 0x26042dd80651746 0x1dca04fc09f174a 0x29e15a8219053e 0x7ec4b282c7132d) (w 0x275435b8ae68317 0x8044188b191116 0x16f420a8575105e 0x23dc0d484f305ea))) (q (q (w 0x44c37c818b16d6 0xd7c1c983b91606 0x74404f8051174a 0xbf62dd80651746) (w 0xbf44ed8b9315fd 0x2dac47b84f30352 0x2c0c1c181d10316 0xe4c1ef83b90226)) (q (w 0x2e944e8805106be 0x27c5d1893713ae 0x2ba20c5c0650b76 0x8040f6825b04c2) (w 0xadc159829f0036 0x2db20f6c1d10ebe 0x21d4402844b085a 0x1c1c2d9888706ca)))) (q (q (q (w 0x1d4c33d86030c5a 0x1be435382af0e7a 0x2792157c6b905ea 0xbf635c89eb146e) (w 0x6440d782390ae9 0x11c429780db022e 0x112c5ab86cd1602 0x20a440282fd085a)) (q (w 0x221c4428875101e 0x1b7c30087011106 0x110c357802b03e2 0x13ac5d186f90036) (w 0x8e615a81d70d72 0xd0c4d48a6b1245 0x2664522891685fb 0x203c44982fd13e2))) (q (q (w 0x2fc05d8885031e 0x1bdc38386af1106 0x2c742d787450c06 0x8e4005837f03e6) (w 0x7ec19082af056a 0x884112825b04c2 0x2e8c58185bd0706 0x13ac17a83ff076e)) (q (w 0xfd40f6818b0d72 0xe4c1dc83ad07f6 0x27c03281d1174a 0x16ec2df85650df2) (w 0x2ee089835f00a2 0x80411cc28b1751 0x105c48b88b3036a 0x20a42b785750a66))))) (q (q (q (q (w 0x2bac47c88850352 0x1d1427581d113e2 0xcfc0da88be84c3 0x11c42ba80db082e) (w 0x200c442880f1052 0xdac297844b1246 0x26a43668a0b15ba 0x10b41a189070352)) (q (w 0x1ae4275874504c2 0x8f411b80a684c3 0x1d4c39e82e50452 0x80458c82e904c2) (w 0xbd40c580bb16d6 0xfec1fa83ff03da 0x27c1c983b9075a 0xe0c0e88ba51746))) (q (q (w 0x16f42dd805106be 0x19458185650b7e 0x19655481130df2 0x1b2429686e1153d) (w 0x29e26086dc813f 0x118205dc4c10db5 0x1a5426d859d06ca 0x2d8c05d88e48227)) (q (w 0x62e03285bb13fe 0x1c1c0f6cb4f0895 0x181411ec36b0403 0x2c6427c842d13e6) (w 0x23ec35c82f513c6 0x274c3af848d0972 0x260c5d186db1652 0x266c16482bf11ae)))) (q (q (q (w 0x16ec028835f03a2 0x27dc3a289f90b7a 0x1d1c032873f13fa 0x266a130caa90316) (w 0x984157c969058e 0x2aa40c5874700ca 0x98621b845c8317 0x2eca174c68f0b39)) (q (w 0x2d3c38042fd8a7e 0xc2c06a84f914ba 0x32c478430b8d76 0x16ee25a86d887ff) (w 0x1c5c35382350561 0x234054423b8476 0x16fe27c844e8b7b 0x180609281271565))) (q (q (w 0x1b6237bcaaf0cc5 0x1d4436b475f8976 0x16542e2476d8bca 0x1fc0b347738bc2) (w 0x200e32382288f2f 0x2102402caed074d 0x169c37f881595ca 0x26262a58482905f)) (q (w 0xac252ec6bd08a1 0x2aa6111829d03e6 0x217a573c3fd0c99 0xac15a485f90ea) (w 0x14fc5184ae98242 0x6dc5748a6695d7 0x114c5a7870495db 0x210643a884088a7))))))))) (q (q (q (q (q (q (q (q (w 0x1c5a560cac10b39 0x204c2354aff8c06 0x186c24884509607 0x152c2c64b19885a) (w 0x181437f458d883a 0xdac302882e9653 0x20265cf8808905f 0x1c162d388150e09)) (q (w 0x1b6a421c8631085 0x217c3f448638bc2 0x10641d386650fd3 0x1a9c159485f80c6) (w 0x112c26d871916a3 0x1a9c57f85a696a7 0x2bfe15b82b303ae 0x1b443808ae510e5))) (q (q (w 0x2b9651f886e90e7 0x11ba539ca730da1 0x124c21686d115ca 0xbce09882f295cb) (w 0x28ba5b1cb091465 0x168a539c6c314e6 0xac15b4b6d86ca 0x2e4e31785c09717)) (q (w 0x2b563688ad5089d 0x1ab414f8b8d08b9 0x14fc5b18aea971b 0x17125cbc6cd01da) (w 0x1b145724b99808a 0x2e7e536866495cb 0x2e2c2b04ba18dfa 0x1a8c39b45618566)))) (q (q (q (w 0x1aac1584ba58b92 0x2ece20c83a69753 0x1a5ddc6ab0569 0x12445cb47698ed2) (w 0x18e03183a6977b 0x2efe07c8a2b0241 0x1cda5e0c6c905f9 0xcbc5324bc38c72)) (q (w 0x2f1631c867894cb 0x5aa5e3c1f10569 0x1e7c228844b0296 0x204444888751002) (w 0x12441b5846f101a 0x26923cfc6bd085a 0x2d5415a480d858e 0x21d62a684849023))) (q (q (w 0x4325aac2d91019 0x198a5e4c00b0012 0x1b645aa4bcb8fd2 0x2de617a8b78979b) (w 0x29925e7c62f0e79 0x2f4618484f90d72 0xad4408886303e5 0xc245324bd38406)) (q (w 0x2f245e94bd589f2 0x2d54163899515da 0x2d5c42f4aed88c6 0x124443189a31626) (w 0x28ac5c688ab132e 0x245e481b70242 0x172c14f8463132a 0x1f4437a4a2b8db6))))) (q (q (q (q (w 0x6440de889111e2 0xcbc5e08121111e 0x299c00d8b9d0082 0x1b844ca82031456) (w 0x1d1c4d4874d134e 0x1d4416389a304ee 0x2bb414f8bcd16aa 0x1bfc53b83508deb)) (q (w 0x2c4c0c882f50d6e 0x2f1c57482b3133a 0x13e45828350911f 0x6440de88f10612) (w 0x16d45894a2b8d72 0x221444186ff0c06 0xbd40cd83510fa6 0x1584015802d1156))) (q (q (w 0x1ae45158121177e 0x2b8c07f888f0d56 0x15fc0904561932a 0x15844cb8b8d08b6) (w 0x2e74197888f0d5a 0x266407f80fd15c6 0x1b844ca82030dea 0x1d1c4d4874d134e)) (q (w 0x1d4416389a304ee 0x1f6a2b0cbcd16aa 0x1bd61a8857f8fba 0x2f0418487db9136) (w 0x6f45ce88f1065e 0x46c3708191036e 0x10dc51589969107 0x15f45ce8485065e)))) (q (q (q (w 0xd422bec6e1036e 0x15f408d488f865e 0x9dc2b088831332 0xb1c4d489a71346) (w 0x2d543a3874d0ea2 0x19922b0c203179a 0x2c24237457d8832 0x1b8429f82fd1107)) (q (w 0x8d41464a2b8d92 0xa363708700846b 0x15862b084c116a9 0x41e0858011020d) (w 0x20ba085c76d11bd 0x1244519482f8d72 0x29de16b8b2694cf 0x73c15a45618ac2))) (q (q (w 0x15862b08ae383a6 0x116a572c6b515c9 0xe0c5c94aed8a16 0x29ce3588a72960b) (w 0xd42593c02d08b9 0xbf25b7c60516de 0x1b2419786e10fb6 0x2e36370882e8fb7)) (q (w 0x28ba3d0c7dd0f41 0x20242254af595ea 0xb3c2b0851c9013 0x2aee3628aba8ac3) (w 0x23c217ec6e105f9 0x269a5c9c9a70612 0x1ce25cec92101da 0x2efe5a382290672)))))) (q (q (q (q (q (w 0x4325e3c36b1411 0x8fc0f9410d853e 0x100c527423f805e 0x1260248262949f) (w 0xe4a11fc1cf047d 0xd84221426386be 0xdfe1ae837e8727 0x19321c0c35d0701)) (q (w 0x17ec31444438bfa 0x18ae2fd862a8c53 0x7ca316c5fb0c59 0xbbc15141f3839e) (w 0x193625982608547 0x185a573c5fd15cd 0x17cc30a46178be6 0x184e2f986128c2b))) (q (q (w 0xa6a0e4c1c903ed 0xd541ba41f78396 0xdd61ab83888537 0x18da0efc1c703bd) (w 0x17d431a43898bea 0x164e2fb85928c6b 0x1c9a31bc48f1701 0x1b2c54f4b818d86)) (q (w 0x76e35f81da953f 0xbf22dfc6b90b7d 0xc5c11d42fd8d92 0x17ee2fd8b1e8477) (w 0x2ec235fc2271551 0x173c5c64aa9891e 0x293635b8a4c963f 0xfb251bc6b7146d)))) (q (q (q (w 0x12845bb43ed8a76 0xbae24782ea96ef 0x1c121a1c48f0685 0x9e442f47058d6e) (w 0x20be2e7882e84f3 0x29f242fc6b716dd 0x1d940034a7d8d9a 0x1e3ae80068ecb)) (q (w 0x87a3aec7af043d 0x1ed410f47af8f62 0x7de3de81f6843f 0xeaa171c7cb05c5) (w 0x1fcc1d547b18fe2 0x1ef63fb83aa8f6b 0xeaa3e5c7f90755 0x1ff41e543ab8ff6))) (q (q (w 0xfce3ff83f28797 0x13323f8c8190999 0x206c26647f3903a 0x1fde41b8592899b) (w 0x164a3fcc83b0b25 0x20e42c947fb906a 0x1ff643486a08b27 0x1e6a350c86b0d41)) (q (w 0x22441f9479b9122 0xb8e44282e287e7 0x1fc21e5c8850795 0x22143fe47f1910a) (w 0x1fce41887f28ffb 0x1df23ccc7dd0f31 0x21f43ae477d8fba 0x1ec643e87b08ebb))))) (q (q (q (q (w 0x1a3d1c87f0f45 0x21fc3d7400790fe 0x7de43f81f68f5f 0x1fea3dac87f0f69) (w 0x21b43c047dd90fe 0x1eae43687aa8f03 0x1f8a3efc86d0fbd 0x21b43fb47e390da)) (q (w 0x1fee42a88528fef 0x87a3ffc8551091 0x21543de421f90aa 0x1e4e41287928f7b) (w 0x1f2a3b2c8250ec9 0x1f3c3d347cb904a 0x1e563e787948f4f 0x1e0a3d6c7cf0f59))) (q (q (w 0xed400d47838f9e 0xd861b0801a876b 0x6a1aec35d0035 0xd4c00d47cf937e) (w 0xd7e1af801a86a7 0x6a1b1c3630035 0xeec00d43af875e 0x20664b1801a8777)) (q (w 0x6a40dc9b90035 0x272c00d481d935a 0x20c64e7801a904b 0x6a41ac9c30035) (w 0x265400d48379362 0x20ee468801a9073 0x6a424c9b50035 0x22bc00d485392fa)))) (q (q (q (w 0x6e47a801a90ab 0xef200cc0190779 0x3c1de4869926a 0x5600a83bc801f) (w 0xa8a1dec94b10d1 0x25243e742a383a6 0xd4e49983528f9f 0x1fe20eac1d506c5)) (q (w 0x7342c94363839a 0x1f760e687dc8b27 0x20623fbc1cd0fed 0x251440d47f9924e) (w 0x206e49c881c9033 0x20c240ec9571049 0x253c41a482592b6 0x20d649e88369063))) (q (q (w 0x20ea41bc92f1071 0x25044244839918e 0x212649588529077 0x6a429c8a510a9) (w 0x1b241f6401b91d6 0x21560cf8b4487db 0x78a13cc5d904f1 0x3b453e41e38bde)) (q (w 0x1c1c30185b490d3 0x204401581f290d7 0x644e3486d856a 0x21f6509800f002a) (w 0x47243fc6b71651 0xc82442c02d1792 0xad42d8829d0c3a 0x17b40f48bbb056e))))))) (q (q (q (q (q (q (w 0x151c2a880149123 0x22be1228718914b 0xf5435288d18c52 0x142c52c845b08c2) (w 0x21fc0a686fc91d7 0x224c3d08a4702d6 0x14fc19b8aeb1136 0xaca0a6c6050dc2)) (q (w 0x1a9c37988110642 0x7a414f82b491eb 0x9ec302857c9257 0x1ad435989d48afb) (w 0xb2c1698978926b 0x24f62f38bc49273 0x250639c82690679 0x1d824a4c6eb162a))) (q (q (w 0x11bc2368435070e 0x14f429b87ca9297 0xcbc19489a88a6f 0x258e0f382b4929f) (w 0x25f64ce85cd1345 0x26724cac5d31235 0x124c51949ad8ba6 0xc2447749b18d8a)) (q (w 0x234438a49b58606 0x1ac43598a0891a3 0x26fe20e85849373 0x10ec1ae49c38aa2) (w 0x53635b814c9397 0x291c383811310fd 0x15f4302885d1476 0x18bc39241138d6e)))) (q (q (q (w 0x273e35186df0b92 0x2c6a53ec6e9153d 0x2ca60d58aeb8956 0x8fe15b823f02cd) (w 0x2cae218842f1655 0x11525a2c415074d 0xe9a5b7c4ed0196 0x1af45bd4b5d96ba)) (q (w 0x1b625bdca891476 0x1bac39c4b8d8962 0x2f1614e82b29763 0xeaa5e6c52915ad) (w 0x1c6a209c40b0826 0xa741794bd38d4e 0x10fc08080c085e7 0x185a080c12f053e))) (q (q (w 0x15ba30bc7cb109a 0x14a45e68bd794fe 0x13742254bd989ba 0x2f761ec862897b7) (w 0x2a245308a39089d 0x2f7e2b78829104e 0x1c625f0c55710f9 0x87c3e64be38dde)) (q (w 0xcc1c0430d861a 0xcdc299872a8f9b 0x2f9e1ec871897cb 0x28823f4c7e9074d) (w 0x1f40554be98656 0x2fae301865c8157 0x2fb6045807f0141 0x5aa199c3330e4d))))) (q (q (q (q (w 0x2fc644d8bef8f42 0x26dc4e486050b39 0x15d25f9c35506b6 0x1b8443f4bf589d6) (w 0x2fe62fc86fc97ef 0x1c925fdc6e50e01 0x112a5fec24d04a2 0x18525ffc35906aa)) (q (w 0x18562f987b11096 0x1d0458a4c01845e 0x30162fb859e9807 0x7442fe82651645) (w 0x2fe62f98bf8980f 0x19fa5fdc2fb17f5 0xf246004c098c72 0x17e42fa87228793))) (q (q (w 0xc943748b808bf3 0x934127816e9803 0x15cc1f28722849b 0x17cc602424f8a62) (w 0x302e5b286fe980b 0x2062606c03306b9 0x303e0078019002a 0x1ce439e86390ead)) (q (w 0x304e31c85c69823 0x169a606c1cf1819 0x17dc2ce4c1583ae 0x1ba43924c178be6) (w 0x11741e985229833 0x307631f8b149837 0x307e18b86211539 0x18d253dc74114f5)))) (q (q (q (w 0xc1c3b74c2190b2 0x308e3a08c1e8edf 0x6400780151069 0x2c341d349e993d2) (w 0x1a8c39e4b0d8ae6 0x2c3e5878574984b 0x1ca2613c42f0895 0x21f2394c72b0d1a)) (q (w 0x1722284c51b0a12 0xdbc1d1451b8716 0x30a640a859c8e57 0xe02615c3350f6d) (w 0x116c22e8c2d87a6 0x1c5a618c00b185f 0x2f5c5174c338dde 0x2c541348bbe97af))) (q (q (w 0x171a60fcc1f1762 0x188438b4c358c7a 0x41261bc2291646 0xe8a61cc483009e) (w 0x18443824c3b86ca 0xe020ecc1d9060e 0x11741e98c3d801e 0x1a8c2e14c3f88b6)) (q (w 0x17943a286390e6a 0x1cd435185c09883 0x1794620863900ca 0x14a43fa4c418e8a) (w 0x1a1c2d045298a62 0x2f6e2178bda8b43 0x116a621c6cb0e49 0x2442622c4370962)))))) (q (q (q (q (q (w 0x2a72623c9cd0aba 0x17645b44c498e7e 0x180c26d877096d3 0x312e3758c490e32) (w 0x15ba626c6050cc9 0x73c1584c4f89e6 0x1f841ba41d383a6 0x122c35485c48fc3)) (q (w 0x314e27589a698a3 0x2dca62ac391090d 0x1dc262bcb7b05ea 0x316635e84eb0c0a) (w 0x20c2625c6bd1895 0x316e5078019002a 0x111a62ec6e30df9 0x317e2e285c104ca))) (q (q (w 0x15bc630ca8b089d 0x31965f38c4898c7 0xd8261ccc390909 0x1b843914c67887e) (w 0x8a419c873698d3 0x31ae1448283168e 0x59a33bc63f0ced 0x145452d4c6d8102)) (q (w 0xcec39b4c6f8c3e 0x31ac33f4c718c82 0x31ce3a286d498d7 0x167263ac4eb146d) (w 0x31de35b83690c1e 0x1d6c14382810451 0x1eac0e44c798cf6 0xf541c04c7b8f66)))) (q (q (q (w 0xdd61ba839e98fb 0x112a63cc63918f1 0x28d263fc8451592 0x2a2435b860f06e2) (w 0x179c63c4a35948e 0x32061c1839e98f3 0x320e1ab8355073d 0x77a62bc6b718ad)) (q (w 0x3342264c858462 0x1a5c4394c8786e6 0x62c2e148738d22 0x322638f85c10317) (w 0x512240c04f0901 0x12e436c4c8b816e 0x323e297890a991b 0x15ca648ca9310f1))) (q (q (w 0x99c0494c93882e 0xedc2a48189030e 0x32563a686d88127 0x181443f83490cbd) (w 0x32665d3895c992f 0x53264dc7470db1 0x10b456a414d81da 0x15dc5664ad58926)) (q (w 0x2b363a787148aef 0x130464a4c9d8c32 0x32862858460993f 0x1972651c6190e29) (w 0x327c4b94ca588ce 0x2f544b34ca7944a 0x1ae464d85bb12ee 0x242c65389750982))))) (q (q (q (q (w 0x16ee0de88ed036e 0x2b24368888b15e1 0x25ca578ca8910e2 0x16ee2dd8ca9944a) (w 0x2594512875f12e5 0x218c4b545bb8b76 0x1f4c523887f1957 0x1b84197827b06a2)) (q (w 0x1d1c3a8897712e2 0xc242dd85831952 0x6fc48588ed114e 0x25d40c881b7037a) (w 0x21b40904583994e 0x218c43645bb92ba 0x2e602087f90172 0x180c30285b512d5))) (q (q (w 0x32b45cf86fe995b 0x1ae44b8841904f6 0x2ec4b287510b96 0x229c17a845d0db2) (w 0xac01686ab0d5a 0x1b84574806f1716 0x257464d812112ee 0x46c09080b90982)) (q (w 0x15f205cc4c112ba 0x2e23f4c4190fd2 0x25d45128973174e 0x114a05cc583194e) (w 0x1b42229c6950d36 0xba43684583894e 0x98a174cad31082 0x1bc2144b9f87ea)))) (q (q (q (w 0x2e660218b98994f 0x11ba64dc4c11935 0x15ca656c56f151a 0x259a657c6d11922) (w 0x175c3684c8f991e 0x175c20a8cae9963 0x32ce0378120995f 0x32aa65ac0690ff1)) (q (w 0x1d2c36c4cb786d6 0x10544ba89711973 0x12842b7857309d6 0x1c1c3a2828e9977) (w 0x20a43708a4712ee 0x46a147c56f1666 0xae43934cbd835e 0x1b3451f8a6108de))) (q (q (w 0x33062978cac997f 0xbd4414836b16f5 0x13ac35e828f0ade 0x14bc24289669987) (w 0xdac5864cc58a4a 0x25d465c89710836 0x172c57d8cc51986 0x28944b986db0db2)) (q (w 0x21b448588a70d5a 0x6440d781bb00aa 0x2e44b4811b023a 0x25944b58ba712ba) (w 0x1045c587f89987 0x94c304830c998b 0x28ec15e816f0b3e 0x20cc414847d0f42)))))))) (q (q (q (q (q (q (q (w 0x1a543748a970ae6 0x2bec19586cb10aa 0x9ec20d81910a66 0x6bc0dd890b114e) (w 0x25c44bb8cc50242 0x1b6465c85cb0e7e 0x75c149829f0db6 0xc644af82b70566)) (q (w 0x51c4b6892512ea 0x36c4b286bd12ba 0x9ec20d8a9a84a7 0x105c62b8ab6861b) (w 0x33162e584eb06d6 0x21b4037829f0ff1 0x331e0dd81210082 0x2bec0d68cc50db5))) (q (q (w 0x32a44ae896504a6 0x25ac6618cc7114e 0x2e9c4ae80b912d2 0x2894431897284a7) (w 0x1bc3fc425384a6 0x46c09080f701f6 0x1d144b84cc3836a 0x15d4299841512ee)) (q (w 0x105442a4cbb9976 0x32e439f897112ee 0x112c4ba86910d2e 0x32ec4148a8918ae) (w 0x259435e8afb06d6 0x323436d85cb1977 0x218c4b581a909da 0x2e9c4ae825311da)))) (q (q (q (w 0x331e4b280b912d2 0x15bc4148a891699 0x259c216848f0a5e 0x1af40d484ed198e) (w 0x94c476886312d6 0x331e4b280b912d2 0x229c6638cc31215 0x198c4308574998f)) (q (w 0x259435e8caa9993 0x25ac66289749957 0x25942f58cb915f6 0x2dda662c1a90db6) (w 0x21b435684870706 0x3f408e886312d6 0x10b465b844a9997 0x20a45448ccb12ce))) (q (q (w 0x25c457d841b0aea 0x6a44b284ed198a 0x94c47680b912d2 0x32ac6638ba712ba) (w 0x218c65d896a95f7 0x242c36d85cb0db2 0x13b45d3895d15f6 0x2e44b481a912ca)) (q (w 0x25aa129c25311da 0x94c6544afb8ba6 0x26c607689b084a7 0x323e07b80f9191d) (w 0x32a2655c6d91951 0x1f3465bc5ab1746 0x1ab422e845b0a2a 0x257412982b3056e))))) (q (q (q (q (w 0x32dc0f94cbb974e 0x118435682b50066 0x32ec388831708b6 0x2e9c4ae82531956) (w 0xcc2d581f2996f 0x25c43a28b909977 0x259c24b8113051e 0x330c147c8a70d6e)) (q (w 0x7cc0c8811d1792 0x25a44b585bb10da 0x10dc17a85cb12ea 0x204465d846109b6) (w 0x218c4ae86ad056a 0x121c022811c8b77 0x19d4213486d81fe 0x8dc1db8095014a))) (q (q (w 0x70419085230442 0xad407e8161053a 0xcc018811d0242 0xf4c1c08009005a) (w 0x1c1a213c45b08ba 0x6441474675902a 0xb444281211986 0x218c4b584270702)) (q (w 0x117422d84db07a6 0x2e44b482f50b76 0x32dc4ba8ba712ba 0x28944b98ba30b96) (w 0xcc616428f84a6 0x1ab422e845b10c6 0x25cc14782b3056e 0x2e9c4ae8253144a)))) (q (q (q (w 0x46c020812084a7 0x109e34b8cac851f 0x2e92129c2531955 0x3f408d45bb8902) (w 0x2e965dd85b2902b 0x7ca524ca490e0d 0x2aca5e4c2b51022 0x1c9c1f586330dd2)) (q (w 0x28fc530846b0e52 0x32ae3428726985b 0x187630e81ef0b61 0x1b344b984b912cd) (w 0x179436b4cb78d8e 0x1af41b588089987 0x16a430184db12d6 0x1b5c38b87190b96))) (q (q (w 0xacc15b86a703ae 0x10b44af82bf12ba 0x12e425f896712ca 0x94c2468a2512e6) (w 0x20260d48aa88b53 0x6b408b806f114d 0x1942e14aa98322 0x32d408b40658b82)) (q (w 0x6440d688a71552 0x2c0458287289553 0x15cc4138a3f14c2 0xcac355829f1552) (w 0x123405c89690566 0x2c1615f895d04a6 0x7d465ac62f0b85 0x11f444c82bd0e52)))))) (q (q (q (q (q (w 0x205c34f82930d56 0x2c1406d846f0566 0x123415f832b12ba 0x1054364842d04a6) (w 0x45a582c0b912d2 0x257a662c0550322 0x25dc5c88971160a 0x1b4c3a5896712ca)) (q (w 0x32a425c84bf0e7e 0x94c05c89690b52 0x67c29785728b53 0x2d3635e8b4c960b) (w 0x2a245a6859512d5 0x13b40d485751052 0x2e9c4ae831911da 0x10542d48253091a))) (q (q (w 0x1ce2663c0b912d2 0x1cfc4858ccb8676 0x14945c8852f0dd6 0xe0c31b4ccd88c6) (w 0x191c13285c512ee 0x209c51f85e100ca 0x6a44ae85751646 0x249c4b784ed154e)) (q (w 0x23b418c8c98999f 0x16a42468ccf1933 0x118c12984450986 0x331c05c8969082a) (w 0x32662768c98998f 0x2a24663896b169a 0x25a412985a9091a 0x32642b54cc78172)))) (q (q (q (w 0x105466388290b52 0x2e44b48253091a 0x257440488ec9933 0x32646668b230636) (w 0x25a4493896f082a 0x2e422284c30b52 0x330a2d4c46304a6 0x16a44b88c998e96)) (q (w 0x94c05c84450986 0x12fc65445a988c6 0x94c2d48cc792ca 0x16a42168cc68b53) (w 0x12e465445a984a6 0x16a612985a912ce 0x2daa663c5950b61 0x4bc15981890676))) (q (q (w 0x6a455488ed053e 0x2aa6493896f0322 0x1d14666c5eb0dad 0x33460378116999f) (w 0x334e2f085950b5d 0x1c1c1b2896b0c06 0x2a245238b73169a 0x96c0504cd58d72)) (q (w 0x3132223c447011a 0xe0c3b9896b0b9e 0x11c43fc807d088e 0x36c08a8c8f01f6) (w 0xd3c55488ed114e 0x15d40c881a9035a 0x1234407882910ba 0x14bc48584eb085a))))) (q (q (q (q (w 0x2e446208971082a 0x259c25f89650a4a 0x257c65b85a912ea 0x32a425c8ba712ba) (w 0xd3e12980b912d2 0xa740f782490451 0xd9c15982b71566 0x2fec17a830712d6)) (q (w 0x291c66a8b4d0896 0x2e9c4ae834f1512 0x24944b7852b0a4e 0x1234493896d12c2) (w 0x12e44b3842d0d72 0x32a425f896509d6 0x25d405c896904a6 0x191c4bb434f8b52))) (q (q (w 0x7bc51780650452 0x257c4b58cb70bc2 0x2984355829d169a 0x209c15982b71512) (w 0xd041a5856f1052 0x1234493896f05ea 0x12fc4b284eb085a 0x25d412984b912ce)) (q (w 0xd3c05c89690b52 0x1b2451743419952 0x1b5c3a28977088f 0x10541a289710bca) (w 0x20a4449856b0ade 0x10b4246834119aa 0x259c25f896509d6 0x25d465482530972)))) (q (q (q (w 0xd3c05c89690b52 0x18e43a28c6a8683 0x242c2f2844712ee 0x67c1a288a712e2) (w 0x15bc2028417082a 0x335441488930ad6 0xd3c1a0895d0606 0x259c4b2842d09d6)) (q (w 0x25d465484b9097e 0x25a4129848d0b52 0x2e6493896f0172 0x94e5c687111889) (w 0x2e605c8b5f1191 0x15ba1a0c74b1999 0x1654032434f9686 0x178436b45a98bc2))) (q (q (w 0x23263188722914f 0xfca118c2310c29 0x28fc318838507da 0x2abc32e43ed94c2) (w 0x23b63f283a487e7 0x1132485cac108a1 0x32b2493c4a106d6 0x39423849658866)) (q (w 0x25a62ca86ae92cf 0x5aa4b5c2450641 0x14cc44d87a1066e 0xb1c4c9496d948a) (w 0x2aa6039812092e3 0x264a557c2c9119d 0x17a436d4b438592 0x25845d3c4b91723))))))) (q (q (q (q (q (w 0x2d0c467497192e2 0x2ffa4b8c9711687 0x13ac35c8b291516 0x13ac35c8bfe988b) (w 0xacc14f8c0c98d7 0x4cc4884c8f856e 0x323c22f4ca991e6 0x33362f289c0996f)) (q (w 0xd5c2e5839f082a 0x1b5c66ac7eb06aa 0x244266bc4971026 0x28a407689cd1996) (w 0x125c66b8ccb88e2 0x1c6412282e70452 0x26f449983570e2a 0x134426984d706b2))) (q (q (w 0xd5c6654cd78d9a 0x31aa665c6cd06b2 0x12fc66a89ab100e 0x125c66cc6d90dae) (w 0xb244678cd71392 0x336e4c98971135e 0x270447981a91635 0x273448887450266)) (q (w 0x20a42388a2901da 0x13ac4008a89147e 0x1b341ac835718d6 0x135425f845a99bb) (w 0xafc4bd4cdf89a2 0x161c653812099c3 0x24445ea88f2994f 0x1ae465381b7037a)))) (q (q (q (w 0x1d443a689cd1392 0x3b40b54bd58e8e 0x23cc0998911033e 0x2a7c342844b09da) (w 0x1a7c3d08a891132 0x14b41958817101e 0x272439f89cd1452 0x2f544d9848f19ba)) (q (w 0xd541ac83570db2 0x134c1d883b70246 0x337c4d589af09a2 0x264c4b882c9119e) (w 0x329e31785a897ab 0x1dc3948ce3936e 0x1a7c672c7eb1132 0x28a4296832b1026))) (q (q (w 0x1cfc4e089cd082a 0x336c66e89c90e96 0xd5c24684c11366 0x337c4d589af06b2) (w 0x264c4b882c9119e 0x13b40d48b3a99cf 0x27341a9813711e6 0x33744e4873f17aa)) (q (w 0xd641ab8cdb091e 0x26bc26884d309ae 0xb244678cdf1356 0x336e673899312e2) (w 0x27244798bd11221 0x1d3409b813b139a 0x2f5436c83530e8e 0x337c4d589af09ae))))) (q (q (w 0xb244678cdb1366 0x1344673899312e2 0x12544b3413789a6 0x1256366835906ae) (w 0x14b427681a90add 0x190439d4971891e 0x1cec135818c97a3 0x14bc0ca8cac831b)) (w 0x19581da 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019703812),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(36,113260906021007),(49,99135754527527676150095889),(50,1121527164670066785),(59,99136086627472197265522758),(73,557139212270719285252192338054),(78,14020088508101866258461),(79,14093884498192760496183),(81,11806425148020893155345),(83,1153058409375604889),(85,62870636594536924620849285),(92,1376296),(93,136904768757913),(112,711616573504430103),(128,968373436358566035),(131,117658348617879),(132,56496977043998783962672026143597174866),(133,1121520012474843160),(134,7896021713497137275014),(136,9482747975546707083364),(137,534854476883373740126638669841),(150,1270082716897075218),(155,1121516714141466691),(166,2576175538829464527169595507990557),(172,16107044917),(194,5152286701149998147341654684778638),(197,9187550532977187938430),(198,633902377326325282232486584470),(202,2393564521407059343750801230389277),(228,1324083581899038726),(233,12617949347),(234,124804368744580),(236,309521885896220996390659399721),(237,13134536697924198768681),(239,10773132750418941878276),(241,5213203265182545509298726564601992),(246,115154464377298079441371204),(249,1026915284316102788),(251,14499402080404399087634),(256,2535588435189964738085235238404156),(271,14794766160564486242338),(280,307042983687519092713074475045),(282,1080961229026295973),(284,72845455238512379174199438),(285,1153060604975915181),(286,2535588435190296797494609988698172),(287,68916889132202542184530077),(294,86441664311034065799340054),(295,7748752016770491319457928652120096),(297,1139547609352544445),(304,118761685950660),(305,117661570228358),(316,4169450597801190039569),(326,14020097521899197399100),(327,118757994471559),(328,8633891476446593253538),(333,11953940565911115702276),(337,12081062043),(343,15033761888),(368,3449173),(369,126035017979635242799349786),(372,1042382087364464605039352807492),(373,38388006895679902000398389),(377,75564874335441879479607453),(382,1720444885033213983),(389,4612235505416387600413),(390,279807093712985204193801535505),(397,9335106447525364908189),(409,115457101795695840444506143),(415,76774980683611986398986382),(416,139104932995301),(417,4686035998007800537158),(423,2576168112700238546999185020272672),(425,80273342496835),(430,887298196832829572),(431,896305396087570564),(432,950348591616016516),(433,224307083763778),(442,6653437518338680291284817728274438),(447,116561924366468),(448,125358017388676),(452,1648386740299874350),(457,981902380739747986),(469,15053020595190753755202),(471,923326993851793540),(473,1157562001888608368),(474,932334193106534532),(477,986377388634980484),(478,119860593524899),(484,307042983687532610109160570929),(485,126034501605920164077404172),(486,1044961022799282245),(502,1022576860013884418950655770703),(505,14130714927699797540944),(511,702608274738061333),(521,123314603042287727034376258),(531,2495028564418346339810553052266518),(544,77380587593332631719485609),(545,1144046262788145326),(547,14093884498192559169598),(550,12544200349672429617172),(553,2535588435190223010516664742019092),(554,2352999702199755993894608833871892),(563,3481969),(566,12617996333166656798742),(569,9408812373322977894598),(571,8633891475896837357725),(572,810727104274112564),(574,3547447),(576,14966907031),(586,12617964806318655463449),(613,14093884494345342271571),(614,126941712488478997090025498),(644,9335169515514481582200),(653,1071980970558218406),(654,12080021545),(660,119688342092277903713206338),(667,122407650373614628820762655),(688,1843241),(691,139100368961693),(692,3121495),(699,9335178524913900683425),(702,13577366650333038419985),(703,3547457),(705,13872496543863466164309),(710,77380144799408473029337248),(713,222108060508226),(720,107598714970261185723138084),(724,136905171443809),(733,77380661366793178665238679),(734,62870636662092569238446216),(735,102763306749625409193877524),(764,1720444884563615838),(765,76171182140357687318487176),(768,17613853160286055090968586459025743899),(777,13429734148748914294828),(778,307042983687519092713074475052),(779,2515288693821595319438654726225964),(781,1026919676791791668),(782,8892375604550803300525),(788,1080994217999302828),(789,1135039063399170220),(790,1135037413527748780),(794,1648379043718479918),(795,12618144956902162473030),(806,118211795779737),(824,99136086640987944151203908),(825,139649252048951),(826,13171538282360964087868),(827,42540468503560865323464559402889633996),(847,3514711),(848,129359564235807841105625138),(863,8412562077157986467972),(890,1950092727538810912),(891,14130714927699528908848),(898,2535603290470878943056945564057636),(900,9335097462319832473764),(916,1720444884026638398),(917,99135754586078869486370821),(919,16912449561),(940,14351864145614343290884),(941,1148548761762881695),(942,14352044302795457003554),(943,140754200305877),(944,14647012050793696116740),(945,127243722573444371188432916),(946,14942159955973048942596),(947,3318039),(948,15089733908562725355524),(949,945855437886111891),(950,16712081633),(951,20771337532983821035635739933188079620),(952,8458052039456695282286245492465732),(953,136904567210150),(954,240188176162157156133788327944),(955,12080971828),(957,8633913990596103823522),(958,3547409),(960,3252501),(961,3350805),(963,3252503),(965,8560320674033514651784),(966,3350807),(969,3318043),(970,3350811),(971,8117414164280642871441),(972,3547421),(973,3383583),(975,19608161693956502602497815978887585814),(976,3547423),(977,3219749),(979,3350821),(981,3252519),(982,3350823),(983,14499618255385133416482),(984,14352044320389790793794),(985,14610298719827390726178),(986,14499618272979467206722),(987,14905446625006743552034),(988,15089914065743839068194),(990,14794766178158820032578),(991,3416373),(993,14020097521899197530204),(995,17047027838),(996,14020592917858611003484),(997,14942340130748496445506),(998,125358017388709),(999,80273342496875),(1002,10200981528),(1005,38388006850629059836379167),(1006,216060746555458),(1007,3252549),(1008,1765458338164301830),(1009,3252551),(1012,309519165813126861275992825864),(1013,3481929),(1014,3514697),(1016,126035018123768025208995866),(1017,129661795582611912733114394),(1018,14610298737421724516418),(1019,218259769811010),(1020,756685010740740136),(1021,3285359),(1022,126035018231867610875183154),(1023,3285353),(1025,9408915966558156980386),(1026,12581147881015041622024),(1028,3579060210201847570461),(1030,16643981353),(1032,12148162733),(1034,972895727750733977),(1036,1026900988382969956),(1037,954843394345042004),(1038,1134987379439861884),(1042,1143994578694602878),(1047,37783433377473435774976036),(1048,1080944183911415920),(1050,963850593599782998),(1051,80273342496822),(1052,684627416702812184),(1053,1008886589873487968),(1055,2924873),(1056,3449189),(1057,3481957),(1060,810728206269186100),(1065,657604719426961424),(1066,38387896309796549677416479),(1071,309519165702405850142901403680),(1072,3023201),(1073,16711983320),(1075,124826092412252981700476978),(1076,240186967199489082207850774559),(1077,7707882694237168135828367953592380),(1078,972895731106128007),(1081,309521584107501461302619562044),(1082,9408852906269715611798),(1086,1117012568181407864),(1087,14020088513050473963580),(1089,115759001083088888255889430),(1090,7969957318475283374213),(1095,11806488197315359408159),(1096,9298244506566039773340),(1106,9408893443614701092999),(1107,17181909221),(1111,9445872513899875238061),(1124,115457101795695841719861327),(1128,77380587633869427754893516),(1141,77380587588826834210062549),(1142,15200585539481797967880),(1146,1148556460290384028),(1156,711649014467035166),(1157,19275996696640531701773557191911440404),(1161,689133764974657566),(1171,12544240887017348177940),(1173,125906229469331),(1178,125358553636981),(1180,1474681),(1182,9445881516151260184745),(1184,77380661420845172434354334),(1188,9445881522747390509214),(1189,65969876167093161339265910414778744836),(1191,17046167583),(1201,99517749076101),(1202,2393564522011669845528404686012438),(1203,846786653429897554816791928857),(1204,137454323122354),(1205,1135037410910355612),(1206,314474552489265612859512143894),(1208,12987079838376353505309),(1214,1080989263015518262),(1220,8302007728900404797638),(1226,1026907584580100126),(1238,125352446599222),(1240,103367622112502831582208031),(1242,98966516506685),(1244,138553766912117),(1247,77380144799411771899838671),(1249,77380661380305079072653519),(1251,1116972980930379896),(1253,7859263343234412232836),(1255,115461676930526082587607102),(1268,981902380337037398),(1298,1376377),(1299,1008923978503233625),(1300,103367843486943064869191750),(1301,38388006855147505152417814),(1302,103366241099909),(1303,14093884498194169839678),(1304,14093884498192558907423),(1305,103367511432038939215175702),(1306,126035128835757664656597069),(1307,37783101282031965873807396),(1308,1720444882952806462),(1309,3416421),(1310,3023205),(1311,3383639),(1312,129359674934286682879205468),(1313,3383607),(1314,14093884498192760234015),(1315,3416445),(1316,2535588435190149223542019976560672),(1317,2535603292888878138225496202870864),(1318,309521885785522518650746675232),(1319,131401304367238),(1320,130857454428326),(1321,1153061708313116883),(1322,120960977666261),(1323,12617996333166656643094),(1324,9445872506202152960213),(1325,1153061709319864540),(1326,102762421305909871135719444),(1327,9408812373322977501337),(1328,3383679),(1329,3137917),(1330,38388006981251043833643039),(1331,12618104422856248696854),(1332,76473745654672370307825840),(1333,12617964806318856790047),(1334,3121521),(1335,8302007698110253547656),(1336,8560320674033044865160),(1337,38388007003775639510253630),(1338,5192920853161189796119410466226348),(1339,1245225),(1340,277332120402534598015944507438),(1341,1148557009375428796),(1342,1720444882952609847),(1343,3137889),(1344,14130642861308324216864),(1345,103669669072943054303297556),(1346,106389936675054051826204704),(1347,107598678058756989319151652),(1348,3416405),(1349,2892117),(1350,2892119),(1351,103668968123693699798007840),(1352,15348200029416728494112),(1353,3514721),(1354,11843246595068828188704),(1355,240188780625111996147993804832),(1356,120960776331477),(1357,2292179711696774792755625400336416),(1358,1153061709319864508),(1359,1720444884831944759),(1360,7305671843998910709895),(1361,1148557008301686972),(1362,118476722705714804257079302),(1363,102762273731957281459183645),(1364,972870438983245957),(1365,67101249760377172994998414),(1366,9335178522163913654413),(1367,10201096247),(1368,107598936367218867256721444),(1369,2150158270771006118241827568320546),(1370,12617949331),(1371,15348127969073642995744),(1372,9445872513898734067869),(1373,139654620700759),(1374,1139529467276443805),(1375,9445872508950931939516),(1376,103065206253218178899132484),(1377,19275915559573569796066474858350149652),(1378,12581116358017210253344),(1379,139100369076381),(1380,3514709),(1381,140204713124072),(1382,9335178533710866424028),(1383,725165861937872926),(1384,127554691555464),(1385,3449209),(1386,299617157098853708131478446100),(1387,14093884494344268505150),(1388,9335052421375286984858),(1389,77380587521269540660576461),(1390,2393564522011669832017055712854048),(1391,9445872513899069612189),(1392,7748727257969557929808502066757654),(1393,1482915),(1394,4464580491881843695638),(1395,1144046262788087982),(1396,7969808689242353901701),(1397,12987016787981905428505),(1398,1139534415280120018),(1399,15348200035464847687728),(1400,844312890189126845218178138172),(1401,1715941285405900855),(1402,2576175541550174941234547688718396),(1403,116554742833206),(1404,12080021529),(1405,1026913082138239016),(1406,87971198066697),(1407,7221171720671603667238291109617732),(1408,103366625961301253502320695),(1409,128150490734138837296627782),(1410,12986944725439730024479),(1411,3449175),(1412,3137879),(1413,3449161),(1414,257520848090868998546137546760),(1415,257520848017082022251433558024),(1416,257520848090868998546271764488),(1417,1080989263283986486),(1418,1153061709319880926),(1419,9187523506980572004504),(1420,841868142127126952721036771348),(1421,12987016787981905887264),(1422,623994323983129723818510745796),(1423,38388006967745192619638820),(1424,77682819007702244307411113),(1425,9335106447525834768546),(1426,107598936367221066481573924),(1427,972894631594369157),(1428,1585329197751697433),(1429,2150145892881844370974053398265860),(1430,9335097462319832735908),(1431,14020592917858611003452),(1432,15827743316089602965536),(1433,2535603292888472296343975930331168),(1434,9445818464106941382829),(1435,98966247497752),(1436,2535603292888472287334577115463712),(1437,314466089824209518745889587232),(1438,14093884494344268267571),(1439,881448370657337264748827680809),(1440,12148162621),(1441,1245251),(1442,99136086640987944151187464),(1443,1148555905367113890),(1444,106389641527148872540094481),(1445,1474585),(1446,12544240884268300673106),(1447,3121493),(1448,16845865141),(1449,56497382744171945496208457852261122116),(1450,2031657),(1451,125350030385206),(1452,114852565098911131373248581),(1453,8892402629997260832849),(1454,257520848017082022251299340296),(1455,1376281),(1456,8560320698775009263749),(1457,115759001083088888255914006),(1458,107598936367221066481573956),(1459,99135754527522178591957017),(1460,131956697014313),(1461,8633927506343123763357),(1462,107601666485341776270606372),(1463,2352999700990719471290939779293209),(1464,1925145),(1465,1032479775975929111078129664060),(1466,139104932995304),(1467,34155881083315910609518624),(1468,12147204133),(1469,8458230324885248585012813404741700),(1470,102765963206876661629493330),(1471,1153061709319880894),(1472,14093884496545103724606),(1473,702614874425565238),(1474,63473212966842433723160152819062112290),(1475,240188780625143531241661005846),(1476,136904768676053),(1477,103366240837765),(1478,140754200223957),(1479,240186967199489090452979965974),(1480,16711876777),(1481,138548934582326),(1482,7748434239113395355795),(1483,38388006855147505353941023),(1484,127558516547719),(1485,136904768675993),(1486,1134993975838171159),(1487,117661771554950),(1488,2535603292889062655211326757535792),(1489,136904768659609),(1490,1044961020786155684),(1491,136903627448473),(1492,124807187701924),(1493,1376309),(1494,17046683701),(1495,16912449589),(1496,1153061709319749822),(1497,99136086640982995006267400),(1498,114852565098911132782731356),(1499,53199193175658590463164552),(1500,1135011022027194523),(1501,15235195044),(1502,4686035992510107934751),(1503,633902377769191254640641196191),(1504,1720444884831887391),(1505,1153061709118578878),(1506,12617998517),(1507,1135032458745126981),(1508,1026920232789540996),(1509,12138466567738897334320),(1510,14093884494344469831742),(1511,1148555358832672879),(1512,9445881516150320775343),(1513,1139540462862303411),(1515,2576175540340474259280834415018016),(1516,314472436869243447634991497248),(1517,102762974748767778006278212),(1518,1080994217999442092),(1519,21103847432788343848839105142306635796),(1520,77078171589914098054824056),(1521,1153060607593251003),(1522,115457101777677044089806879),(1523,9445872513899875115196),(1524,1144050652847530039),(1525,13577871053491706593360),(1526,435807185773826451725500874887),(1527,130869688240410236721250326),(1528,115758115495227372037423126),(1529,107603696131599640461901891),(1530,106390084249003342833516576),(1531,14020097521898996146236),(1532,1711436585663029340),(1533,1711436585662906427),(1534,14093884496544902029359),(1535,12544308438262711230531),(1536,1720444884764835899),(1537,1148557009375576286),(1538,13134604256868827963428),(1539,1139542110049312935),(1540,9445881516150992011440),(1541,7708197100478817945883887129886780),(1542,108312969494662),(1543,8634103167071704154212),(1544,77078319285482020820205758),(1545,1148550411701502118),(1546,107600485893723258083909700),(1547,13134604256868827963460),(1548,14093884494345342009403),(1549,623989487800172861842882445468),(1550,9445881522748665872591),(1551,5192928284428313647703888930029727),(1552,1837530228068040750),(1553,1148557009375109293),(1554,1148548762098712766),(1555,102762974726249779869425732),(1556,115154464449364470646194244),(1557,1000293939048353528887267131426),(1558,2531777676972748910353812396277695066994422363388094283810),(1559,1026939476592181380),(1560,1026939476592181395),(1561,1153060608666992827),(1562,1085495066834100390),(1563,5192923331761462141452026243301538),(1564,67103352950441140932509842),(1565,12101951378660568645640),(1566,8634103167071704154309),(1567,70730573144656898594324686),(1568,1148554810352189537),(1569,14093884496544365264951),(1570,37783101264015368139595801),(1571,1004420922859872286),(1572,1148557009912430780),(1573,567633528492631396218464842760039789404228),(1574,111225787599528250737033264),(1575,106390084249006641569333277),(1576,8560289167529297100950),(1577,1134960438653132854),(1578,972895731106103431),(1579,8458212976799737115084156371116100),(1580,8458074323888559693652228924153924),(1581,8855419053362740494448),(1582,14020088509751603462235),(1583,1044959371652825222),(1584,106691983639995675218427924),(1585,2352999702804366491168061698342932),(1586,77380661434362020442513596),(1587,968389929234120836),(1588,14093884498194169970782),(1589,12544348973408136634435),(1590,8117490733720645378193),(1591,9445881522748665798861),(1592,9445881521099398045855),(1593,1148554810352271576),(1594,37783101282034714652876836),(1595,13134644787616005505101),(1596,5172611207365368944802145661894815),(1597,262460819450183665559380705286),(1598,130307430326404),(1599,107900909459610304393134148),(1600,12101960385859823468612),(1601,1477237858288402499),(1602,10773389459995748507652),(1603,102762421323925919113617413),(1604,1148554810150944994),(1605,981886983952621719),(1606,140754200223897),(1607,108314513285254),(1608,3088737),(1609,12986944728738331623441),(1610,139104932864216),(1611,940945655644529074519124279397),(1612,16980582641),(1613,140204444491929),(1614,9335178533710396661980),(1615,139104932864153),(1616,1139534415280120004),(1617,9445872513900143747292),(1618,15680241429891399876688),(1619,136904566497377),(1620,986373535041830940),(1621,14093884494345812033598),(1622,2393564522011669832017055712542742),(1623,299617157098894243277373636640),(1624,13872496543863466238040),(1625,972865490711093381),(1626,127558516785263),(1627,8117526774614171492486),(1628,139104932995288),(1629,1049447026616762533),(1630,972864941223780502),(1631,1022576860345925812277427716151),(1632,2393564521407059343750799686885398),(1633,17181909233),(1634,84122706124809),(1635,129757943210148),(1636,2292184663456931934276724996833312),(1637,56829689735700809876742355038620901431),(1638,136904834940995),(1639,140204444623077),(1640,720660063086321797),(1641,136905037226180),(1642,15680853987059949043779),(1643,5192923331458418673975820590538807),(1644,77380439623004443512602691),(1648,12080144439),(1649,1121457336822276163),(1650,39099908045898682059206414757560857921821107314750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2737993,get4 s2737993 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2737993 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32a25eac4bd08b5 0x162a654c19f0352 0x271266dc74f084a 0x264c09b8cdd8596) (w 0x337e0f482b6826f 0x264a673c6390e69 0x2fbc40b4ce98596 0x10dc2598a5e97df)) (q (w 0x6f40db813e99d7 0xd5c5f7847499db 0xc241464bef86b2 0x33c609788f299df) (w 0xacc0f8829f06a5 0x157c39d4cf3856e 0x146438d4cf58c7e 0x33e651f896699ef))) (q (q (w 0x2fba678ccf11221 0xca467dc0ed0a5e 0x4840c881af1222 0xacc4bd4cfd8d9a) (w 0x34061738cff857e 0x28fc31b4d038286 0x12e422589af1002 0xd541ac8357091a)) (q (w 0x340c5638ce09a0b 0x342666a88069a0f 0xd541ac848f0896 0xd6c1aa8b3e9a17) (w 0x59c03e88ac967f 0x31c2686c191035a 0x4dc6834c718dd6 0x13045574d079326)))) (q (q (q (w 0x34463a68ade9a1f 0x26bc4db86bd1a15 0x233c6468cf30dae 0x136c28c89ab0592) (w 0x34444d983191572 0x26dc35e8d049a17 0x2e2e6798b8b0242 0x14640ae89ab155e)) (q (w 0x34444d9831909b6 0x1a9c685873f139a 0x33cc516823e9a17 0x342c16488cf035e) (w 0xbbc0a281430632 0x4dc4c98d070546 0xbbe1a98ce9138a 0xd641ab86cd08e1))) (q (q (w 0x341e258848499e7 0x46a05ec0bd19fd 0x6440b34d0b82ea 0x67c0d48cf09a23) (w 0x33ee3668cfa99e3 0x344e0da8075022d 0x2cee1ac83571675 0x201c2f78b4d136d)) (q (w 0x1b5c1638cd512c2 0x13b459d89cd0e7e 0x12fc4d989ab19e2 0x23cc1ac848d0982) (w 0x1cfc5d84cf1825e 0x123c2768b3a9a2b 0x136c24b8b3a9a2f 0x273468b89ab08b6))))) (q (q (q (q (w 0x5d40b989b31a2a 0x33c408d8191036e 0x4bc47980b7017e 0x50418c8ce09677) (w 0x50259dc2e71676 0x2fc25c84851a16 0x56c08d4141816e 0x26bc0a084b9016e)) (q (w 0x2abc05e82e71676 0x271409b899305de 0xf4c22e40bd99d2 0x306c22d414188b6) (w 0x22b424b877485df 0xd541ab805500de 0x1ab405f8d028eeb 0xb2446784bf05de))) (q (q (w 0x1dd40d688ac85df 0xca467d406f80de 0x1dd60c881af1222 0xd4c091806f19f9) (w 0x26bc67489c5097e 0x482037c993086e 0x136c2308b3b805a 0x10dc4d7877500de)) (q (w 0x12fc1a981231326 0x2cea037cce9138a 0x1bc22d845d02ba 0xd4c67489c5097e) (w 0x271405e82ef155e 0x26cc4c9813719d2 0x1dd61c5847280df 0x1b2c36689cd135e)))) (q (q (q (w 0x2fbe1948bee9677 0x1b34072852f0332 0x12c425f89af119e 0x156c6834c1b9366) (w 0x33c466089ae99e3 0x664255896d139a 0x233a06fc35901be 0x2dc09180df0236)) (q (w 0x2fc59d845b09b6 0x116c0a0815d0032 0x2fc09789111836 0x264c4de82ef00de) (w 0x33a44e281370246 0x1be4d980bd1392 0x1d1406fcaeb1381 0xe2c245415d8356))) (q (q (w 0x2d044bd42ef8ab6 0xa4c575c2950e02 0x2b24433888b1677 0xd642508c6b1002) (w 0x1b2c35c84eb06b6 0xbbe17789cd0dc2 0x27340c08a451221 0x219a239c4730906)) (q (w 0xd6436586e11676 0x191439d4b3b86b6 0x5fc59d89cd02ba 0x12e423d88cf020a) (w 0x200405b86b909d6 0x2b244458a891052 0x271417784a118d6 0x27244d9899319d2)))))) (q (q (q (q (q (w 0x11ee03789ab017a 0x30e40ae817f0e75 0x1cf260dc0b7119e 0x297c0a282f105da) (w 0x271427581371836 0x2a2441480b719d2 0x27244d984a118d6 0x297e03789ab017a)) (q (w 0xff452f8b3b1399 0x222c23d84730902 0x31ac4008ac914c2 0x13ac4c982ef0942) (w 0x1bc4d586b91366 0x25ea177c0bd1392 0x6445c587fd052a 0x29144b682e71126))) (q (q (w 0xd6407e8911028a 0x1ae4275812306b6 0x36c499843f06c2 0x2baa239c6e10d96) (w 0x200456488671116 0x233c252847b98d6 0xd6436586e108e6 0x1ab435c84eb06b6)) (q (w 0x2a24414815c88e7 0x12940bf8c6b0e72 0x33a44e288cf020a 0x272403789ab09d6) (w 0x512082c9b3017a 0x273408280fd1a02 0x4dc4c9847f08e6 0x26ac4d980bd1392)))) (q (q (q (w 0x1a9467489c500de 0x416177843f0d5a 0x294c31f8b291381 0x233c544882902ba) (w 0x122424684b918d6 0x576275855b0716 0x1b2c37084a108f5 0x1ab4082815d139a)) (q (w 0x264c1ad835905de 0x26cc2758ce9138a 0x272403789ab0d72 0x2722082c9af017a) (w 0x2b2444588011676 0x31040d180de82bb 0x121447984b9119e 0xf72177c0bf025e))) (q (q (w 0x1e42028bf306f6 0x55c2ba86030cb2 0x270418481a90e0e 0x88c1128bbf0e8a) (w 0x24cc47985210286 0x1ae42758123137a 0x201c421880b0f32 0x2b244458a891052)) (q (w 0x26ac4e489b318d6 0xd5c03b89b680f3 0x7c418f8d0c82af 0x16bc2d983d90c4e) (w 0xc7e1bd84850d52 0xc7c25c81ab119d 0xc7c2e58c82863f 0x13ac20a857502ae))))) (q (q (q (q (w 0x2a2441488070fd6 0x27020abc9c918d6 0x1e409881571882 0xd4c00789ab1366) (w 0x20a427589bd05de 0x27244d98c6b1512 0x6ac2ba40799356 0x233c62089c1082a)) (q (w 0x5744e6807901fa 0x20a44d786b909d6 0x27244d98c6b1512 0x67c58d40799356) (w 0xbb439c87451382 0x310406f415785e2 0x121425c88cf0332 0x55c0a28c8b017e))) (q (q (w 0x1e44888a45139a 0x200453089af09d6 0x26cc6358a891052 0x15ba03cc9ab1392) (w 0x13ac48880df833e 0x26cc6358a891052 0x311a0abc5251392 0x1e40ab816902ba)) (q (w 0x1ae44d984eb18d6 0x1e64d789c91356 0x1e20abc2c112f5 0x4dc4c981050942) (w 0x26ac4d98ce9138a 0x25a203cc0bd00de 0x33141d041058726 0x31044e084150aea)))) (q (q (q (w 0x201c3f584eb06aa 0x2c042928a891052 0x18dc4e68cf301b6 0x233c67489c506ae) (w 0x31ac4008a3f092a 0x2f44e489b3091e 0x264c03c806f1356 0xbc4176873880df)) (q (w 0x2f63708a9e80f3 0x258209bc69f1132 0x57636d85e90ac2 0x33a44e2806f0982) (w 0x26dc35b8bf280df 0xbbe5b389608583 0x2aba18fc5e10da9 0x1a82037c99300de))) (q (q (w 0xd6c1ac82950d76 0x2a0a14ac6e10d96 0x26bc4d58495019e 0xd6424684b50976) (w 0x33e441e437b86aa 0x17944e08bf3093e 0x1adc2cb835906ae 0xf7636685cb1392)) (q (w 0x1212239c7470dad 0x264a23dc483009e 0x17a44b0447f859a 0x2ffa23fc47f0a43) (w 0x1ae427584a11a12 0x26cc676811e8c4f 0x122421e80450c4e 0x12e407f801108f6))))))) (q (q (q (q (q (q (w 0x28c4488496d9356 0x29842a6854f139a 0x2fcc313883d1366 0x1ae42e585e51382) (w 0x27244b685251356 0x10dc62a46278bc2 0x233c07f84b90c4e 0x11fe037899308fe)) (q (w 0x33dc22c83d50c51 0x88c17382f10a32 0x121c0c08145027e 0x134c1c885e50bc2) (w 0x4421b84b108f6 0x233a0c0c47f00de 0x189e07f82f1859a 0x51417386bf02ad))) (q (q (w 0x1bc00480111326 0x1afe2f085e912c2 0x23cc4bd8319047d 0x28ec26d84ed167e) (w 0x1dc40387e7169a 0x26cc250841519aa 0xd5c35f854f02ea 0x270423f85cb06b2)) (q (w 0x1af42f489610bca 0x6044d585e1136e 0x60625c82f082eb 0x5d44b086270911) (w 0x25840c0806f0722 0x11ea0bac9930bd2 0x6040ba84d509a6 0x1bc4c985e912c2)))) (q (q (q (w 0xd5c250867082eb 0xe3424442f186aa 0x11ee1638960871b 0x264c1648b9b119d) (w 0x2eec4bd417582ea 0x11442d180cf03ae 0xbc43f38a891476 0x12e44d588cf0d7a)) (q (w 0xd541ac848d0962 0x16ca23fc9b706b6 0x33fa313cb2d06fe 0x5432287350d4e) (w 0x6cc2c4851102be 0x1e400889bd0286 0x5cc2c446bf8e8e 0x1afc26b84d10e72))) (q (q (w 0x191c19e41738e8e 0x135c4a0873489a3 0x264c03c8173028a 0x5ce3a3806f0022) (w 0x3b4366819117dd 0xca40cd816a89af 0x135c2c78423115a 0x3b423a88170f42)) (q (w 0x2294488813f0a22 0xd5c29284d30aaa 0x440918359137a 0x1b5209fc7470d9a) (w 0x4fc0b943dd87ba 0x5d44d7806f1326 0x34541ee89b6827f 0x3ec0bf8773119e))))) (q (q (q (q (w 0x1972026c04f009a 0x10542ce8173947a 0x17844db86050d6e 0x272431786d50b96) (w 0xd6c1aa8d150e76 0x2bba0bfcc411382 0x258451d8277082a 0xd542e585e90b3a)) (q (w 0xf7635b860506b6 0x2f2c1d144d38daa 0x15413b8497082a 0x172c2f4805312c2) (w 0x1b5431785b90b6e 0x27041aa8357162a 0xc7c4db44d79882 0x60c26b89c909a6))) (q (q (w 0x31044e0804d02fe 0x17841ee89b6809b 0x26cc39f89c90db6 0x32a467d4183827e) (w 0x1341918911028a 0x27040c1807902fe 0x4409189931882 0x26cc0ba89af00de)) (q (w 0x3354581404d827e 0x1b341ac8357092e 0x31cc0c189c08247 0x13429281230daa) (w 0x26bc4c9813f1366 0x48c36d404d82ea 0x26ca0a2c52d027f 0x1344e6814502ba)))) (q (q (q (w 0x1360ba89af1326 0x26cc260837b119d 0x51635c835705d6 0x20442f485e103e5) (w 0x1ff414986d7056a 0x13044678495101e 0x1b84366835b06b2 0x5160a2897b0d72)) (q (w 0x26cc26284eb1a09 0x26ac4d786b9028a 0x14b409186d6828b 0x2d4a0c1c9af02ff) (w 0x114406588f30632 0xd541ac837b12f6 0x203c54489c9091a 0x26cc26088cf092a))) (q (q (w 0x1af445389b685d7 0x26ac0a2818305d6 0x5fc4d94145935e 0x244d781450976) (w 0x172c2f482ee828b 0x204c3f583550dae 0x1b341ab835912ce 0x50a0bfc9af091a)) (q (w 0x1e46658b5316d6 0x204c3758cd70d7a 0x27244db8525100e 0x33642f0812319aa) (w 0x13044d589b30dae 0x24cc0bf88cf097e 0x441aa8359137a 0x5144e6848d135e)))))) (q (q (q (q (q (w 0xbc441f81da80f3 0x17844e08961136e 0xd542e585e50bd2 0x26ac4d986d706b6) (w 0x233a0a1c4bf0982 0x1e44bd81430586 0xe7c41f8bf280f3 0xd541ab89b70b9e)) (q (w 0x51625f8aae8287 0x1cb44b484d50726 0x105435d81430b52 0x1d1439f89c11392) (w 0x4603c848d0022 0xe7c39485cf19c5 0x1d2c4e084150656 0x1fac44c82951392))) (q (q (w 0x14b451488130d3e 0xa941518011139a 0x26bc1aa835906ae 0x5d40268079091a) (w 0x2722008c99300de 0x29c20bfc74b017a 0x1544db896103fa 0xe7c1d085cf0bb2)) (q (w 0x5fc4e084150307 0x204c34f87eb1132 0xd641ab852d1452 0x12fc467417f86aa) (w 0x15cc4d581ab03b7 0x28fc544882718d6 0xd641ab846b101e 0xd5c0c14295891a)))) (q (q (q (w 0x76c4d5418386aa 0x2a2451f8c6b12ce 0x10540c187e70fca 0x1d1439f89c11392) (w 0x444bd817f139a 0x26bc366835906ae 0x5d403c86d3091a 0x46026899300de)) (q (w 0x1340088d0f1365 0x17c436b40119326 0x1be2f786d6809b 0xd641ab849b12cd) (w 0x172c36b40798d9a 0x1d1404f89cc82eb 0x27344e48a291612 0xd641ab87450e96))) (q (q (w 0x264c0088cdc82ff 0x10dc2598abc8023 0x76e35287188307 0x27120ccc1990add) (w 0x10fc06042eb99d2 0x30ca177c0f9053e 0x97433e43238c32 0x152c07f838c86f7)) (q (w 0xf76123862a871b 0x2b6224ac5950b65 0x6fc090449b8a8a 0x151c37884d889a7) (w 0x9d413b8c7a89af 0x136600189bb1262 0x198a288c6e110cd 0x18aa2dcc27b0832))))) (q (q (q (q (w 0x5744e246bb848a 0x17c436e415d99d2 0xb044e446bf8ea2 0x5742608b428583) (w 0x26ba0aecce9138a 0x320c4d58497171a 0x5744d9841505e2 0x312a178c7eb0b96)) (q (w 0x2c5432389ab1646 0x233c4e682c1097e 0x1e45148a3b0a4a 0x320c4d787e70246) (w 0x26dc36c848d0302 0xd644de893306ae 0x204c2e5899306aa 0x5744d9841505e2))) (q (q (w 0x14844c981570bc2 0x105467241578dae 0x11ac4d588130d3e 0xd641ab848d097e) (w 0xb24467813f0a5a 0x5744d9852d0656 0xa5209fc9930d9a 0x1b3409186db082a)) (q (w 0x27240ae89b31326 0x55c09f89cd0e7e 0x62439985a88247 0x2a2441485750322) (w 0x1ae42758c6b0286 0x273439f89c90022 0x24442928157027e 0x125c20a81230a5e)))) (q (q (q (w 0xb02091c15d1366 0x320c3f38a3b0bc2 0x2e8c4d541438b96 0x33cc46780db0246) (w 0x105424b814300f2 0x273439f815d1366 0x1e64c98157027e 0x31ac4d581450db5)) (q (w 0x50c03c880f1512 0x1cfc4e48415092e 0x26cc4c9813f139a 0x233a03cc15702ba) (w 0x12c425c89ab188a 0x26bc0ae89b30db6 0x105437c814300f2 0x3ca091c15d1366))) (q (q (w 0x1ecc16482bd0f0e 0x1a6413a827109b2 0x1c9460c8be50cc6 0x1400189bb1262) (w 0xcac365815d1366 0x11fc36d40039326 0x16a44d785e900ca 0x1fb443280030c5e)) (q (w 0x1fbc23e87e514c2 0x273420a80791906 0x55c09189c90e7e 0x264c23d815d1366) (w 0x1654087288007 0x26dc2ca8b2119c1 0x172c2ec85cf12c2 0x264c09189c90006)))))))) (q (q (q (q (q (q (q (w 0xafc4c9400382ae 0x181435b867481e7 0xbd438889c90582 0xf4c1c08009191e) (w 0x10dc22d845d09b6 0x26dc25085cf1356 0x26bc0ab815d1366 0x25ec001848d00f2)) (q (w 0x21b41a9412381e6 0x10dc22e82ef06fa 0x128425589ab119e 0x26bc0ae89b30022) (w 0x25ec001848d00f2 0x3334001c12301e6 0x5fc36b40118db6 0xc4e084b9135e))) (q (q (w 0x44246815d1366 0xc4e085e51326 0xfe433c40039686 0x1d0463840118d02) (w 0x3ce3a08c1e80f3 0xbaa091c6430cf1 0x7a466340038006 0x50e2598a98827f)) (q (w 0x12120a2c5d30da1 0x6f408d4157887a 0x5fe35a858282bb 0x14bc20a819f170d) (w 0x18643a087148303 0x1cfc36c42958dd6 0xbae25f86d88583 0x1162178c7450dad)))) (q (q (q (w 0x1d0c52d43558a16 0xb408e44598a16 0x11fe2f88ba288f7 0x229a26cc5e91745) (w 0x6f408b45218e7e 0x19d62a88c1c8b07 0x1d241d6841d0ced 0x3c00c881a8cef)) (q (w 0xbca33cc9d9002a 0xe4463342f38672 0x2a823f7c489090a 0x2e6a452c3910116) (w 0xa7415845eb8bd6 0xa0410b48ad83d2 0xb443ea48cf83f6 0x32406b876891e7))) (q (q (w 0x24c62758b729223 0x3c00a80191071 0x10ec3b5493391ba 0x140c21e849a9283) (w 0x126e1728228887b 0x258638c8715048a 0x259e507800f18b5 0x8424b4c4990add)) (q (w 0x15ca014c02f0052 0x46a017c417033a 0x6d408b419d8986 0x228c03a892492db) (w 0x2f024bdc27b04ee 0x2cca4c9c7d114c2 0x26be27989ab8612 0x23124d9c48d1721))))) (q (q (q (q (w 0x105458749bb8956 0x17a42b08924937b 0x271625f845c9383 0x71c4e4c36b0b45) (w 0x6fc05449cd839a 0x132c23749d9884a 0x283e16389248997 0x142c0a14a3d925a)) (q (w 0x2544165892c948b 0xad252fcc9514a7 0x13045294a718d5a 0xb244964a5f94be) (w 0x297e52f8a81918a 0x1c22541c5e90dad 0x6442ba4a9983de 0x2abe163892c9543))) (q (q (w 0x2dfa56cca831479 0xb2c4a84aeb8c72 0x2b664968ad915df 0xadc15981e10521) (w 0x22920e2c947038a 0x1cfc577429180d6 0x2c0e56c892d114b 0x14b44928ba71275)) (q (w 0xb2439482c7118a 0x1e2a44bc32b112e 0x198c4a1826f12f6 0x2e8c49b8415139a) (w 0xb1c46289250bd2 0x297c49f892d0592 0x119c56c874b129a 0x297c49f88971086)))) (q (q (q (w 0x273449b478b925a 0x231449285e91746 0x250c49682c9058e 0x24fc3c5862f0b52) (w 0x2b1c474489794be 0x1aac49b893b12e2 0x1b6c0328ba30972 0xb1c46289250bd2)) (q (w 0x225c4228a930592 0x24fc496878b0c5e 0x7ec0e2478b94be 0x25643c58aee838b) (w 0x2b9a3c5c92d1606 0x250c2d4877304be 0x17a45d189370d7a 0xb1c4628925038a))) (q (q (w 0x297c49f892d0592 0x2b6452f8b030eaa 0x250a44bc64f0f16 0x84c49b81e90d7a) (w 0x24942f481c51746 0x1d5416482c7118a 0x193c56c8a5f125a 0x2b644968897114a)) (q (w 0x32fc41341c58f16 0x24dc49d852d12e2 0x17a436d8ba30972 0xb2416388c5124a) (w 0x23a445289590eaa 0x24fc49681c50632 0x1a243428ad914be 0x2bba0e2c64f0f16)))))) (q (q (q (q (q (w 0x24b40e2894d0e96 0x165459041c595b2 0x25342e585cf1286 0x25444928ad90e96) (w 0x71449682cb058e 0x297c49f84a9038b 0x323c00483808f17 0x50c2f7871107a6)) (q (w 0x24ec49b864d1712 0x2abc49284970942 0x254452f893f038a 0x7144dd8ad90f16) (w 0x16c20e2ca5f127e 0x16540f48a470f92 0x28dc59489431052 0x12e449b88c509d6))) (q (q (w 0x17a436d8b89091a 0x1a0c0e28955038e 0x24fc366893b0d1a 0x25643a2894d0e8e) (w 0x24b4507892d0d96 0x2a0c16689248d07 0x24ec3418c8d118a 0xbc2166c92d0d9a)) (q (w 0xf541bf42f18be2 0x24923c5c02d0d07 0xb2416388c5174e 0xb2446247c9925a) (w 0x24b44e080bb112f 0x1ae421687fc914b 0x24920e5c1cd0396 0x225a0e6caaf0bd2)))) (q (q (q (w 0x125c63a89371746 0x7343e4893b125a 0x25540e388a5127e 0xd945d241c7838a) (w 0x1d40f148e98896 0x15d40d685951146 0x1b5c16488c5082a 0x10b44748a891052)) (q (w 0x251c35c848f09d6 0x7343e4893b125a 0x229449f81c512aa 0x71e0e3894303d2) (w 0x71c49b8ba31501 0x1c8a0e3ca3d039a 0x231637088a38a5a 0x2a7a474c7530dad))) (q (q (w 0x1b8429681cb1126 0x24b436b874512b2 0x7343e4893b059a 0x229449f81c7129a) (w 0x24da0e2c1c512aa 0x225c0e681c51746 0x13cc2ba41c5925a 0x7160e28a52838f)) (q (w 0x174c62b887102fd 0x105c2ba41cb86d6 0xb360fd8c34839b 0x16c42d983d50bf5) (w 0x170c1fe82628f93 0x225e2f28ba287fb 0x7160e282bf1251 0x24b2452c6391911))))) (q (q (q (q (w 0x91c31441c5838a 0x9fc2de492587b6 0x142c0ed8aec8b7b 0x24a61fb858e83b7) (w 0x28a227fc3c109fd 0x93e12783e10d2e 0x334a496c7451985 0x1794452493786ca)) (q (w 0x187c2108680914b 0x24fe3178b5a9277 0x1fda2c9c35b0b25 0xd6c1b147f786b6) (w 0x1f761ad87dc86c7 0x2baa1eec3db07b9 0x1d244e149438e82 0xa460818290928f))) (q (q (w 0xb32467c5e7119d 0x141452a42cd8bce 0x25463658be4929b 0x23d22bec5cf0af9) (w 0x13d451a48f58dd6 0x25663758c6492ab 0x31d21dcc3b90ced 0x1ae45b946778942)) (q (w 0x185e2f9861692f7 0x2b523b8c6bd0ee1 0x1ac457849bb8d8a 0x21ce34488729383) (w 0x114a174c6b305d1 0x68c5b744538d0e 0x1a1e35b8c0a8347 0x1fa24e1c4a9195d)))) (q (q (q (w 0x14ec1f647e98b9e 0x132e36484ca87db 0x72a4e6c5ef1641 0x10ec61841cb894e) (w 0x256639f8958941f 0x26ea462c6c91189 0x12940d149bb8d6a 0xfb620483ec8347)) (q (w 0x28d626e84e90755 0x146418c8b511571 0x24964928166947b 0x95c16e87f70f65) (w 0x1bf422387230466 0x291c3fe889917f2 0x3a4519880f0d3e 0x10b435c86cb0532))) (q (q (w 0xb743d94299838a 0x111c391823304ae 0x291c44c8bf90dfa 0x3bc238880f0d3e) (w 0x1dfc3c08759070e 0x1e060e286cb0006 0x111c11982dd1855 0x291c44c8bf90dfa)) (q (w 0x294e0e2880f0d3e 0x17e437e82330f65 0x1ff443388931102 0x1b2c15d82dd066a) (w 0x5243f94a55838a 0x2fe415383ab01b2 0x224c44c8a470ffa 0xe141b18a550e4e))))))) (q (q (q (q (q (q (w 0x1d943b48a5308d6 0xc07780e50ec2 0xa9e0e287810d96 0x1f2c26681490251) (w 0x1d7442586130c62 0x1c8c11982dd066a 0x1e4c5fc86fd088e 0x2c1c5298a471132)) (q (w 0xa9c519880f0d3e 0x1ae436580030532 0xdac2488b97085a 0x4a60e2836706da) (w 0xaec3b4836310cd 0x11bc223838701d2 0xc51f8a6108d6 0x113a0a4c1c50d96))) (q (q (w 0x220440087010252 0x1ae41b5836d0292 0x18d2094c42d0922 0x1ee442c83630c0a) (w 0xb7419a82330d42 0x1bf438083850576 0x11bc22387230bf2 0x28fc530888b08d6)) (q (w 0x4a422588011592 0x10b424886b90d96 0x20142254129838a 0x10b4248836b0293) (w 0xa663a18b148467 0xe02153c5f116e9 0x292215dc0330b56 0x303a19ac4150c0a)))) (q (q (q (w 0xc5c38e43639406 0x1f2c2c944cd8c42 0x1a8606e846e8b57 0x1d763688c910ae9) (w 0x150e3da88230a85 0x1a241b486070b39 0x2d6422547818d36 0x1fce5238a8909ea)) (q (w 0x112c38080270edd 0x7145238a89089e 0x1d643bf80d88edf 0x3e408d4805838a) (w 0x212e20b875c9047 0x27c242cc38108bd 0x248a501c5330a5e 0x280e50189170a5a))) (q (q (w 0x294e2eb85d31409 0x266252ac6470b8d 0x1cf2363c6c50d8e 0x1b344f64a5f8c8e) (w 0x2b82363c6c7134a 0xcde076853f066e 0x45a540cb2510fd 0x17f44014aaf840e)) (q (w 0x24a42c448038b92 0x2b1e39f8b149253 0x39407480ef1009 0x92c12a866295ab) (w 0x1a5c34888c88497 0x198c117861684ab 0xc1c38048c98cba 0x99c121849a95b3))))) (q (q (q (q (w 0x624555816302ca 0x10402284888937 0x122637b87288083 0x167c1e386091565) (w 0x1c8a37bc1c50b46 0x2aca555c6e70a6a 0x2b860e285350a76 0x15ba573c6a908bd)) (q (w 0x2e12575c5730782 0x7143004aef838a 0x1d660e287588c03 0x2caa003c1c5000d) (w 0x7143b44af1838a 0x1d860e287608ed3 0x1eda3b2c1c50ec9 0x7143dc47b7838a))) (q (q (w 0x1ece0e287b28f73 0x87a3d7c1c50f5d 0x7144a5421f838a 0x2ace0e28ab29297) (w 0x2442581c1c51859 0x1a4c59e41c5838a 0x24462f88a688d27 0x29a647084b313d9)) (q (w 0x29a425884bf11a9 0x11442f58bc694d3 0x238c4f789df1436 0x195c1f28a789613) (w 0xc2fa857315d6 0x28d42b84b2184a2 0x9d432b86310f72 0x2692592c2510bea)))) (q (q (q (w 0x1f4c1a88b211366 0x67c3e087bf1526 0xcbc2998bcd0e52 0x1f061b4859c8f7f) (w 0x23cc590c0751155 0xb3c05c82bf04f6 0x274425c88d29653 0x29a40958aa71657)) (q (w 0x5bc0b68a29016a 0x209c3d08a89147e 0xfc42b988331052 0x1b6c31a840d07d6) (w 0x1ba45e687291472 0x276a05ac5330e4e 0x9f2206c9df0e96 0x67c10c8b29016a))) (q (q (w 0xb3c05c82d105a6 0x1ebc42787bb04de 0x17d4128821f0f22 0x14cc39386e90e52) (w 0x8ac4d985e9065e 0x2e43df82ad03ae 0x1a4c16982bf059e 0xcbc29987270d0a)) (q (w 0xb3c2f480b8816b 0x123420a8a9684fb 0x12fc4ed42ad8db6 0xa9c47147af91be) (w 0x103436b47bb897e 0x1b6c3d7840d8f76 0xb44517827d055a 0x67c29982cf0172)))))) (q (q (q (q (q (w 0x18da13ec0b5065e 0x111458487af872a 0x27aa3ddc48d08a2 0x2dd446f84b90f5e) (w 0x123454b84510f76 0x2a243e88a3f05a2 0x28e436d83510fa6 0xab43938685145e)) (q (w 0x2e405a827d0bd2 0xcbc299819f059e 0x2d616982bf134a 0x5ac0b6803d0ed1) (w 0x316068814b018a 0xf60b5803d02d9 0x52e0e280d18256 0x207c06284ff0192))) (q (q (w 0xf941d587b10f2a 0x17d42b7857315d6 0x1f6454987d10f36 0x5b615f89a4818b) (w 0x2c40b5427d85a6 0x1e540a540b1815e 0x3d40b5414b8756 0x12345c8827c81eb)) (q (w 0x4ac07a42ad9756 0x1d84003878f0f0a 0x2e445d540f58006 0x2bac1f2814a89ff) (w 0x28fc3d088270ae6 0x32406a85f5102e 0x18d43b088508297 0x1e3e51483eb070e)))) (q (q (q (w 0x15bc2b983e51469 0x71407a879b104e 0x32406a80030bea 0xdac2ee40f581ae) (w 0x1e441d283a10ffe 0xf40b7812b0072 0x20cc41587a11616 0xfac1f883e50ae6)) (q (w 0xf2c41441c58a66 0x8b4575840f06ce 0x87c3de8a35045e 0x282210fc7910f2a) (w 0x244447189ef0bd6 0x11241e484050b4a 0x28ec413856f0ae6 0x4ac01e879d0f36))) (q (q (w 0x1e3c07a81c5043e 0x1b3c2fa862f1472 0x32406a825104de 0x1ca4001814b01ae) (w 0x1a1451789a30a66 0x2f3439386e90d2a 0xf61978533033e 0x1e843c980d10ec9)) (q (w 0x2c9413a88330f6e 0x35406480d7007a 0x1ba45e685f5033e 0x1ca412880030e4e) (w 0x11ba01ec533065e 0x29a459540c981d6 0x9c58640d18d9e 0x3440648761003e))))) (q (q (q (q (w 0x1e8451f80b11722 0x15cc3d98833104e 0x67c32b865504ea 0x1c9c37485f51472) (w 0xcbc39482510006 0x10344d140c98a66 0xf406485e90db6 0xb3c5d580c506a2)) (q (w 0x67c1688003057e 0x1ba45e68a2f0e52 0x2d419785330e4e 0x2d415582ad04fa) (w 0x23345d38998807b 0xf416886cb0d92 0x1b2c36189a51756 0x11fc4d1403d807a))) (q (q (w 0x3165ba89a6816b 0x17c405a899709d6 0x15bc2b984151346 0x2e244cc40b58a66) (w 0x2d42f48af7092e 0xafc44c8a9311e6 0xf60cf803d1756 0x5b205ac4171179)) (q (w 0x286201ec2d3007a 0x1de2064c5ed082a 0x1d408f40f58eb2 0x240c47088bb0376) (w 0x26a456389a68297 0x87e25a8c94838b 0x198a116c4150911 0x1374631422f882a)))) (q (q (q (w 0x14b4394427d8a4e 0x3c00a883a855b 0xeaa1e4c9f70032 0xe141cf43cb8ed2) (w 0x6a462743e5880e 0x11fe3078ab2881b 0x177610b802b0425 0x1c522f5c49d08d5)) (q (w 0x1adc11e46558d4e 0x91c1228166847b 0x7460e8877a848f 0x10408c46578b8e) (w 0xf8c32e404181fe 0x21bc53086310e46 0x17aa08cc87708ce 0x17ae361853b070a))) (q (q (w 0x1712391c0071549 0x20123bdc1fd0722 0x149c3fa478f815e 0x1b245e647938a56) (w 0x94612886348f37 0x1e7624e84a713a1 0x37a3d7c3670795 0x11413147b389d6)) (q (w 0x170c02885c08f77 0x1b8429681288f7f 0x1ffe544844a8fb3 0x11ba306c60d1565) (w 0x158405c481f81d2 0x284c16589a09223 0x2a965b6845e9427 0x2aca553c02503bd))))))))) (q (q (q (q (q (q (q (q (w 0x3dc6894ac7860e 0x2c2607d811695d7 0x2c96275848f0add 0x192084ca890211) (w 0x27da2fec5ff0bfa 0x23722fec5fd0176 0x15aa2fec5fd16e2 0x17fe20a84970a5a)) (q (w 0x167441fc83f073d 0x17f42f4896e91bb 0x17f416389a08bfb 0x25be3038ab28bfb) (w 0x2d3c5a649a18c12 0x2052594c6fd13ef 0xdac2284815836e 0x2cee27581ca9657))) (q (q (w 0x2cf62d18c850b39 0x2cfe1b584e3184d 0x198a5a1c3251831 0x9dc3324b518c62) (w 0x374071876896b3 0x2d6e274857481bb 0x1eda5b3c6050cb9 0x1fca5b6c32d064a)) (q (w 0x1ea40e447f3885a 0x2dbe03981168f53 0xdfa5b8c0ef0ec1 0xdac5434b73805a) (w 0x17f62fe8a12950f 0x2b7a509c03f0f1d 0x208427e4b858e9e 0x2cfc1d544fd8f7a)))) (q (q (q (w 0x2cfe30886fe9043 0x19925c5c6e50dfd 0x1fcc1d54b8d84f6 0x2f2e29a853b0dc2) (w 0x2e2a59fc307167d 0xe141e54b8b85f6 0x13dc1e54be586da 0x2b7a5f7c0d309ca)) (q (w 0x1bac4cd88f10e86 0xf841f5865c95bf 0x2fce1b383aa87c3 0xeaa199c6e90665) (w 0x1ca439383eb0dce 0x1b9c1f584fc97ff 0x1c9a1f5cb810e52 0x16aa16ec6e905ba))) (q (q (w 0x138c3fa45ab870a 0x2fcc2254c0b89ea 0x11ac0138a1297e7 0x21bc5448a3f0896) (w 0x1ad43688ae510e2 0xc249842d0d8a 0xd9c1c38be49427 0x30660db88e6981f)) (q (w 0xa6260dc0c717dd 0x7c1d34c1d8c8e 0x18e43228966983f 0x17f411449678532) (w 0x78e2fe81e28453 0xc6a53ac5fd14e9 0x17f45b5431b8bfa 0x2c762fe8b1c96d7))))) (q (q (q (q (w 0x2efa591c5fd1645 0x17f40074bbf8bfa 0x562fe8014801f 0x3ca00cc5fd0031) (w 0x17f461b40f38bfa 0x30ae2fe8c3e984f 0x11da616c5fd1879 0x17f463c44778bfa)) (q (w 0x25862fe89609863 0x195a24dc5fd0935 0x17f40e846578bfa 0x17f61e08c1e83a3) (w 0x1c8a60fc2031449 0x150a619c003015e 0x2cc1f485ab0a22 0xc619880508e2))) (q (q (w 0x3c4244511947e 0x2b643f98ab2900b 0x1ad45238bfb0926 0x30de60d8450986b) (w 0x18a261cc1af121d 0x29ec38d83db048e 0x6441b4c3d82ce 0x1bac61e4c3f801e)) (q (w 0x2a245a64c3d8632 0xfa41f1839e988b 0x1ad420a875c988f 0x7a42f68ba49897) (w 0x6400a8804974b 0x2eec17a886a900b 0x862435c1e9056e 0x2f42627c37f00e6)))) (q (q (q (w 0x31565918bd18676 0x316e12f8c070421 0x2efa632c29d1291 0x7841ec862900f2) (w 0xadc54e871918ca 0x1e63758cdf0566 0x319e4bc80cf1199 0xb2c635c2db1199)) (q (w 0x31ce16588cc98e3 0x21ae4d3886b1339 0x264263ac2cb1351 0x18243324c7985a6) (w 0xdac4354c7b84ea 0xd945238c1f12be 0x1b444388a890896 0x124c35a842d0d8a))) (q (q (w 0xb2c4d3486b8596 0x32162f184949907 0x2d32435c86b1271 0x1b444388a89085a) (w 0x322e36284930d6a 0x323616d82d31195 0x312a648c38708e1 0x268c625c8f10352)) (q (w 0x267466f8ba50632 0x322c51282cb06ca 0x1b444388a890896 0x124c36286b5085a) (w 0xc444a44c9590d6 0x319419d8bb09953 0x2b8c66f82b51646 0x26743a18bb183d2)))))) (q (q (q (q (q (w 0x307c4d4895f1336 0x63619d818c98cb 0x2ec45dd870f0b69 0x3192657c1e919be) (w 0x149464a8c8b0596 0x33c4c5486b90d6 0x33c46c4c6591be 0x2043144c8b930a)) (q (w 0x1fe0b3871b00fe 0x20da040c33b14bd 0x20da52fc017001a 0x4c409782290106) (w 0x20e52f816702ca 0x32420c6c18d177d 0x306447d4a5f81de 0x21ac49c4bbf959e))) (q (q (w 0x6bc0da889e90d7 0x239c0dd88a0913f 0x1d4090489f913e 0x30661658c389143) (w 0x306464ac2cb11e1 0x30f466f80b89833 0x32542978c190632 0x136c60f8c711906)) (q (w 0x306643584ed09d6 0x30f63a08c5514f5 0xe9262acca510ed 0x28fc3f6847115fa) (w 0xfa41f1886f10f2 0x269c27a85430da2 0x1b1435a842d15be 0xc43584c70926)))) (q (q (q (w 0x31c44cd890f036e 0x31543684afd9832 0xfbc38a89a30c06 0x1bac3a18c3d07c6) (w 0x13e427b89a70a86 0x266c487892f15fa 0x149424986c50d6a 0x306443584c709b6)) (q (w 0x266a1f1c2cb0006 0x131e60c83ef8596 0xadc4ce8b131829 0x99c39e4afd99be) (w 0x191c40180a90d46 0xc545b581d104fe 0x22ac08a8afd061e 0x101420c83950b0e))) (q (q (w 0x268c1c181bd125e 0x337c5ab8afc84cf 0x178c5b3899c8b0f 0x7441248a550712) (w 0x161c187831516d6 0x24bc35a89a304ce 0xbb419e42678706 0x18e45b5873b02ca)) (q (w 0xe0c1338749059a 0x24bc21680db08e2 0x21c451d8c1f12be 0x21dc233886f147e) (w 0x124c35a81bd0da2 0x1d242c542678d8a 0x15f41d389a3080a 0x20dc495899d16ae))))) (q (q (q (q (w 0x1cc03a806d1156 0x119c133811700aa 0x1b4443c88770fda 0x1ad44af88f1037a) (w 0x99e60f84930d8a 0x32122c3c6050b4d 0xb2c1334afd83d2 0x13e427a853710ae)) (q (w 0x149426d81690a7a 0xc63883e3098e 0x32a4551426790d6 0x136c29289a70e86) (w 0x131c1f1816910d6 0x20e2133c2cb04ce 0x9fc05043e385b6 0x58c0b3817d0636))) (q (q (w 0xb2c4bc417d80fa 0x99e1698267098f 0x14f614082870451 0x20e497831b0105) (w 0x2392098c1310451 0x99c4d4486b85b6 0x1a9c0f4807e84cf 0x2d9e18c82b3056e)) (q (w 0x1fc38d83db0109 0xadc35381e1170a 0x28b41598cdf02ce 0xb2c133407f8632) (w 0x35e06b8c3284cf 0x113c4b481a91425 0xf6e24986b5085a 0xf6a4b4c1910339)))) (q (q (q (w 0x2a4c4388a8905a6 0x124c35a86d110f2 0x106c45543db8d8a 0x6440dd89a3150a) (w 0x118c55c819d0e82 0x305637585650d9e 0x6ec486802f1151 0x111460a819d035e)) (q (w 0x36c2b286cf08c6 0xbe4d388f10926 0x14a60ac1af0339 0x6a047c1f9011e) (w 0x6e0078019002a 0x21e454982cb005d 0x1b1424986b50da2 0x13b427584db15ca))) (q (q (w 0x99c638810f07b6 0xffc466402f85a6 0x126e097849a87ff 0x1c041e386e317c9) (w 0x2bc50983090e0e 0x43c001844f0896 0xfc4388a471512 0x1b444378a3f08d6)) (q (w 0x10b436284930d6a 0x26c44cd43c795ca 0x111447d819d159e 0x19fa4d8c6cf08c6) (w 0x179c31c8c130416 0xe9c0de8405022e 0x82e3a4838311e2 0x268c08b84191641))))))) (q (q (q (q (q (q (w 0x23c410583a7037a 0x1e3c00f895f0926 0xfc08780030892 0x82e06d8c1f09f2) (w 0x2dac32385e30b81 0x23c40f48cdf1776 0x257c497838316ae 0x10b41058451183e)) (q (w 0x82e27c84930d6a 0x1cc45b892b10a5 0x82a509c06d00ea 0x2a2406d89b10596) (w 0x11ac43c87ed10e2 0x1ad4368886f147e 0x2b9421686c50926 0x82e26383c709f2))) (q (q (w 0xd944d18ba516ad 0x26c660f895e878f 0x2c861b28afd16ad 0x1b444388a890896) (w 0x124c36286b5085a 0xc5c0c649b19362 0x1d0c2aa81b700f2 0xb2c4d8407995c6)) (q (w 0x2c8461b418d898e 0x2a2451f846b070a 0x243c438886f01d6 0x269c56f80790da2) (w 0x124c36286b5085a 0x2b9406d8a250006 0xbc105818d07de 0xbe1658c7104ce)))) (q (q (q (w 0x10b41c28c0f186d 0x1e627284930d6a 0xb4c165802f12f1 0x188c3128086805f) (w 0x5461f4035806a 0xbe0178c74810f 0x2ab20c6c6030b3d 0x2d9c0f080850d4e)) (q (w 0x28b415b81670566 0x16c417a8b2e810b 0x306c3b48bf28417 0x131e0368b0884cf) (w 0x99a24dc0f70935 0x169a133c0d3018e 0xdb43d746258c06 0x26c63d681c88f5f))) (q (q (w 0x30e06180cd0ed1 0x144c042874f16a5 0x2eec10540cd8632 0x18cc392420b856e) (w 0xdac5b68613155b 0x112456c8c350f86 0x21345308a470d8a 0x1ad424987f30f96)) (q (w 0x233c58946138dc2 0xbd45b585970dfe 0x740398a2d0a22 0x23c4263849b106e) (w 0x43c292892f121e 0x291c2388387177e 0x14fc29a86e1147e 0x406c45118a5a))))) (q (q (q (q (w 0x13e428880af01e2 0x10b4309844b09b6 0x14fc5128a8910de 0x1b843f9853b0a6a) (w 0xc5e5878d0f06 0x1b444388c71021e 0x1ad424986c5005e 0x7a42f1820a8003)) (q (w 0x126a105c6b516ae 0x82c228449b802e 0x2a2421686e10002 0x1ad43688871148e) (w 0x289401786c50926 0x23c406689a68003 0xe9c02a81210986 0x1b3c2168463088a))) (q (q (w 0x21e43f688711512 0x1b1424986b50da2 0xc5df84fd0782 0x11c401c83a2819b) (w 0x1fb44378a3f070e 0x11240668c1b10f2 0x124c35a86d1085a 0x14d429f852d0d8a)) (q (w 0xc512802f0a76 0xf1a105c00118e2 0x219c1ca87211192 0x36405780b308e2) (w 0x1f2c3d885930efe 0x21bc51f836706d6 0x14ec29a887708ce 0x31c40878003144a)))) (q (q (q (w 0x82c22580270002 0xbc36888711512 0x124c35a842d0d8a 0x344c20c88aa8003) (w 0xe41d2890f078e 0x99c607847101b6 0x21e43f6886f147e 0x289429d85350a7e)) (q (w 0x82c2258c710006 0xbc36888711512 0x124c35a842d0d8a 0x1142000c001018e) (w 0x2a2421680011642 0x124c35a86d110e2 0x852000ca250d8a 0x1b40fe80398bc6))) (q (q (w 0x616580008167 0xcb43c38c0b0edd 0xbf43708a7301e2 0xd5c5308c0110e2) (w 0x28fc216846b007e 0x124c35a86d110de 0x3660178ae50d8a 0x164c31a86510b4d)) (q (w 0x2aac4338bff04ae 0x7dc3fd83a90992 0x1d9c22580cd074e 0x943c287890f1a) (w 0x3c41b680d3003e 0x21c451d8a890e46 0x300451288790fda 0x11ac01f835714c2)))))) (q (q (q (q (q (w 0x17ac57280af01b2 0x1b444378a3f085a 0xbc36284930d6a 0xfaa066c001021e) (w 0x99c225878f0bfa 0x2f0419786e70f5e 0x29844388a89019a 0xfc1ab88790fda)) (q (w 0x2b9405780d908d6 0x21bc51f842d0bd6 0x1b1424986b50da2 0x336000810f005e) (w 0x105c5e08ab11425 0x7c0128b0d01e2 0x11243c6811d0322 0x28d4261819d0f1e))) (q (q (w 0x3342b2897107b6 0x1b3c2318445015e 0x2a4c53088711476 0xfc1ab80db10f2) (w 0x43c0008ae508d6 0x28fc21685eb144a 0x124c35a86d110de 0x20da057c02f0d8a)) (q (w 0x6dc08b84c700e6 0x36c39180ad121e 0x1e41f540cd821e 0x33417e832f01ce) (w 0x1e601f83571336 0x1e42b289691509 0x11441e2836d072a 0x118c22280af1376)))) (q (q (q (w 0x29844388a890d9e 0x10b423588791526 0x1ad4368886f147e 0x2b9406d86c50926) (w 0x31ac512802f0002 0xbe0f484948003 0xb2c4bc82cb0001 0x7ec0fe80828003)) (q (w 0x6169800080f3 0x20e3a7841d0b15 0x2057c6330cbd 0x1712000c2cb133e) (w 0x2382066c5e907fa 0x2a0a065c9030196 0x17a423940d98e9a 0x6f4260811a81e3))) (q (q (w 0x82e430866283ef 0xd9e5048bc70b45 0x2a0a1b6c4c51721 0x11141b643958e7e) (w 0x18144c543a388c6 0x25c42768c608753 0x1843f443c1885a 0x18c437b406186d6)) (q (w 0xf1634a86e70c66 0x1b5c36d874d0989 0x1d4402643c78bd2 0x17c414085dc809b) (w 0xfae3dd821687b7 0x21fa1feca891521 0x22ec50c857d14da 0x842224c27f0502))))) (q (q (q (q (w 0xbd45b5844903f6 0x271c0f38a2d00e6 0x124e4a980f701f6 0x124c24ac2c911c1) (w 0x13e44fb828c8993 0x132448144fd8612 0x247c370842d09fa 0x132600089a5172e)) (q (w 0x144607b80fb138d 0x14b409bc1371465 0x177631e85c28b27 0xad45b5820f040e) (w 0x4bc06086a90566 0x1fa44e38a19053e 0x45c45d805500e6 0x17ae4a984c71a26))) (q (q (w 0x247c0d9836b092a 0x44d28001172e 0x39460a88e08bfb 0x11142fe89fb0b26) (w 0x2e5c48f84630d8e 0x13262648001134a 0x10b426484fd1205 0x2045b544c98002)) (q (w 0x124c28886df145a 0x1554249c49512a6 0x164e0008a21134a 0x190414085e714e9) (w 0x22ea2fec5970e92 0x119c108857d00ea 0x1124417888903ae 0x1eb4410444990fe)))) (q (q (q (w 0x28cc52f81c907d2 0x28fc56482bd08e2 0x211c41e884508fa 0x10b434c86950b3a) (w 0x7ec224461386d6 0x181411e84f50c26 0xc5412485fd1432 0x80c21682f516d6)) (q (w 0x112637c800112a6 0x339c10284810b8d 0x18e42f38b4714ea 0x165c4a987490bfa) (w 0xbb45e744818002 0x9c41148b470cbe 0xe2464b45fd8492 0x14dc42b85fd0c26))) (q (q (w 0x11c451983e90a4a 0x28fc42e888902ca 0x28ec42184db09ea 0x18142c38a37107a) (w 0x75c0f084811432 0x6f41948449056e 0x10b42c98107123e 0x254c4d280030406)) (q (w 0x288437c84630d8e 0x41e000836b01b6 0x5961148b4705e5 0xaca083c4c9020d) (w 0x3b4194829f0892 0x1cc036891f138e 0x40de81170bd6 0x4510849506d6)))))))) (q (q (q (q (q (q (w 0x1b1c4d28003020e 0x41e00084c908c6 0x14942978493123d 0x1b1c4d280db1466) (w 0xdac62b880f08c6 0x732179c4eb0002 0xb240a581cd835a 0xdac62b882905e6)) (q (w 0x118c4d284450986 0x44fd84eb028e 0xbce14082188297 0xfa6297819f1959) (w 0x112614081f9042d 0x52a240c0ed07d1 0x42648a21020e 0x1d2436f8ce6820f))) (q (q (w 0x18144458a190e02 0x10b45a6823d1592 0x13e40008a210aaa 0x9bc49e414b8612) (w 0x1f4c50c83510e92 0x8f462b86030c0a 0x64c000842d06d6 0xc240a5891f0652)) (q (w 0x448184f91442 0x408384c9134a 0x14942028c308297 0x2864414840d0aea) (w 0x8f419a8c570c06 0x44a9842d06d6 0x27ec18481a909f2 0x132451089030296)))) (q (q (q (w 0x3302249c001020e 0x6a4249891f01da 0x118c36389a5085a 0x27ec083890309f2) (w 0x247a083c0010296 0x1fc50f414b832a 0x2afa249c1910002 0x1524046887d1646)) (q (w 0x1d3c21282390aa6 0x22211cc95319b6 0x2a405080290846 0xc5c046827f03f6) (w 0x7840e840299646 0x1a9c37789cf0562 0x1c9431981c88993 0x167434e8695057a))) (q (q (w 0xa4264871b0c06 0x150c3fa832b0f56 0x11c45198c470706 0x29843f5884314be) (w 0x2004403847d147e 0x10b41b584511016 0x27ec0b489530406 0x1d411c8a190002)) (q (w 0x6940d088bb11c2 0x240c0a784f709ca 0x27ec50f81910926 0x1fa0a7c4db0002) (w 0x136c4fd8a1f0366 0x6865cf867e82d3 0xad4107863d0cae 0x1cc03689c7053e))))) (q (q (q (q (w 0x2c8c1888281119e 0x20a249c95308c6 0x187c43e80838aa6 0x124c38c871d0dda) (w 0x13260db874f099a 0x2a2452f826708a1 0x1f443e98a3f07da 0x254c0144537885a)) (q (w 0x9ec45d80750a87 0xd422a4ca19036e 0x162a29bc32b0a6e 0x1554468871507a2) (w 0x14da2a9c6eb0e86 0x286448182f50a92 0x9642dc454986d6 0xfb423380991566))) (q (q (w 0x202c40088070efa 0xc1417c815308a2 0x106413d853702a2 0x54e27284f7085a) (w 0x162e15b81e70a21 0x54c45d85939a26 0x240c272836b0a92 0x13242a98a211432)) (q (w 0x165c4fd84db036e 0x53c0b484950002 0x24a0a7c001143e 0x83c49d40938276) (w 0xa7c04982b510fa 0x45c039806d138e 0x6dc4a98b230502 0x21f2049ca1f0e9e)))) (q (q (q (w 0x1c6438e86ed0c3e 0x287c3a780830126 0x54c5104083836e 0x6940418a190aa6) (w 0x240c1b58d131176 0x39447081b700fe 0xc26d814f01b6 0x165c23186c7134a)) (q (w 0x24e00089fb143e 0x124c14e82050561 0x110432b867f0b8e 0x11c41c185e70c76) (w 0x10745a68801147e 0x1324281850f10fa 0x164a09dc42d0e9e 0x6dc03f80750a86))) (q (q (w 0x14d4319896e829f 0x16e4332830505f2 0xfb423383511466 0x2004403857f147e) (w 0x10b45a684191016 0x5a6195827b034a 0x53c4818a211176 0x2694001807f0aa6)) (q (w 0x4ec50c81b70b2e 0x53e00084630d8e 0x2c8c1a88c1d17d1 0x2a72102c95305ea) (w 0x8140b48a210e86 0x9ec20c86650c06 0x119c405857f034a 0x28fc5198525100e)))))) (q (q (q (q (q (w 0x42168b4d1002 0x1d4014859282d3 0x144c48181691176 0xc09d8a19029e) (w 0x118c3638953134a 0x20a0a7c001036e 0x20e0db8a1f0472 0xa040b4c6430cf9)) (q (w 0x2bfc102cb230e26 0x140c287887d083a 0x287c4a9874f0106 0x22ec02a8bb28473) (w 0x8e450c8d13022e 0x1fac421814f01b6 0x6dc1b58b4d100e 0x44fd8a1f085a))) (q (q (w 0x44d284950126 0xc642c58c148127 0x14944a980f2829f 0x10b4656852d1442) (w 0x15940a7890309da 0x2d32079c44508c6 0x3cc50c823987fa 0x240c0d484ed085a)) (q (w 0x11142318565029e 0x1b44e340f38002 0x2d3420b8ac487fb 0x150e2ac887c8883) (w 0x6740da84411175 0x240c0d484ed085a 0x11142318565029e 0x3ce07980db0002)))) (q (q (q (w 0x136c2768ab91205 0x24c0798494833b 0x287c23186c7134a 0x1d3c24940938002) (w 0x14fc5b18bc081e7 0x1c6451086df0883 0x1d3c26680f31546 0x14fc4b38a208927)) (q (w 0x240c0c9879f0a4a 0x124c28985030a1e 0x424a864f0002 0x1802249c32901da) (w 0x5ac394827507e2 0x1e8444c835102de 0x28cc40b869f0afe 0x27ea1f8c1930a7e))) (q (q (w 0x14943cf4549983a 0xfc451085498a92 0x118c363800309ee 0x28644d2832901da) (w 0x254c591824905ea 0x247c18c89030326 0x181c3b8880e8aa7 0x14fc1f88a3306e2)) (q (w 0x118c363854886e3 0x15264d2891f01da 0x28822c5c27b0de9 0x64c2a983710a92) (w 0x2c8c18c82491206 0x3b44a9800305ea 0x27ec2498a190652 0x269423186c7123e))))) (w 0x3718002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,67),(2,314470019017617729175188652064),(3,1769950938648330244),(7,119860593524869),(8,9445818463007429746864),(10,119860593524871),(12,119860593524883),(13,981897982155915292),(20,344403143695194776251340884541390340628616),(23,1044961020786155689),(26,5132036482520728922799481616924805),(28,1031417234541805704),(30,572010483016966175),(32,8191327264454791602311),(36,113260906021007),(38,136905372737705),(48,37783101282029766648733713),(49,99135754527527676150095889),(50,1121527164670066785),(55,140754200338601),(59,99136086627472197265522758),(60,626464157034232909726766833718),(63,76472860116349899764924573),(64,1148555358832550047),(65,337600155543030885495379303684439607836792),(66,626470203544993465528732614813),(67,119860593524790),(71,59848285192545700758487175),(73,2765538797134614650125497482435815128267677781),(78,14020088508101866258461),(79,14093884498192760496183),(81,11806425148020893155345),(83,1153058409375604889),(85,62870636594536924620849285),(87,111225861386506744799559727),(88,86441664369572614550757395),(89,1031417234407497863),(90,1134986279256858705),(92,1376296),(93,136904768757913),(94,1720444885033271351),(97,15089819494548301324294),(98,1121528813936672822),(100,74961998030262588937085009),(101,9150287705672744869909),(102,9187496479882229366918),(104,1121515609998917656),(107,210466129132569437224426446854),(108,139104932864169),(110,15089828501747556081668),(111,12986944728738600517663),(112,711616573504430103),(120,140204444491945),(121,344406966280476902043149586892776557969495),(122,1193490186344906756),(128,968373436358566035),(130,75566313316602463133253778),(131,337590185197012332567005652920628138401877),(132,69290796503428599239371169098795491410),(133,1121520012474843160),(134,7896021713497137275014),(136,9482747975546707083364),(137,534854476883373740126638669841),(140,933445177517486532621052477519),(145,77380144848956864486310063),(148,314474553411778489919564587063),(150,1270082716897075218),(152,6420241645857945133211),(155,2576175540340363551792045413031958),(157,12706374328357345246508365746669438875510875574062971844468758),(159,1062977070777671849),(160,118761551708365),(161,120960709206169),(162,13872496543863466139736),(164,2353017033360305989219557738840072),(165,337586362672669043451474984309222462119965),(166,2576175538829464527169595507990557),(167,344406965935648711051530360587447088390264),(169,6378258787859984637350011254411522507732421197232345639526417),(171,999919528296767638),(172,16107044917),(174,1013428673951506582),(178,631406246227570903356657623197),(180,77380144848943670346776751),(182,16643981365),(185,13171484235866900856912),(186,17181909097),(190,344402312522002174164200278620030905680005),(191,1693419988264484949),(192,34155733468828174500749334),(193,1139528917520195737),(194,5152286701149998147341654684778638),(197,9187550532977187938430),(198,107603142224867673034735652),(202,2393564521407059343750801230389277),(204,106389051217826615440695321),(206,5192923331761720157141988404863061),(208,633898146676441614016524451974),(209,35062427820024499074736153),(226,9187550527472918298678),(227,106390084249003342497579037),(228,1324083581899038726),(229,54708505568580830419976277),(230,1585320401323098129),(232,102266125492391),(233,12617949347),(234,124804368744580),(236,309521885896220996390659399721),(237,9445872500154570547388),(239,10773132750418941878276),(241,636377351706831180215142916232),(246,115154464377298079441371204),(249,1026915284316102788),(251,1121520012810723478),(256,2535588435189964738085235238404156),(258,42540427911500931567403969048862859426),(261,13023910283276955811888),(271,139104932864215),(276,102266259734690),(278,314470926191642827008533577776),(279,13577312605488242499632),(280,307042983687519092713074475045),(281,287233524912174886024647409672),(282,1080961229026295973),(284,279804977834523941363451052064),(285,1153060604975915181),(286,309517654545131346151762182204),(287,68916889132202542184530077),(291,1067474069577007261),(293,13577312602188096593959),(294,86441664311034065799340054),(295,520009949623907065356184682592640187359264),(296,1648379043718479921),(297,1139547609352544445),(298,14093884491595489370191),(304,118761685950660),(305,117661570228358),(307,3791284592382553828425722691992752995136872454),(316,4169450597801190039569),(318,2352999701897524548000900513529876),(326,14020097521899197399100),(327,118757994471559),(328,968366839288701063),(330,1148557009375502556),(332,1148557009174143198),(333,11953940565911115702276),(337,12081062043),(339,139104932995241),(342,14093884489946423287870),(343,15033761888),(349,128106796458149),(352,140204713124056),(358,132504440135849),(366,14093884494344268259387),(368,3449173),(369,126035017979635242799349786),(372,127243907112951499488690244),(373,140754200207513),(375,968373436022988947),(376,140204444623017),(377,8892375574860164006024),(382,1720444885033213983),(389,4612235505416387600413),(390,279807093712985204193801535505),(397,1139514621251829917),(399,140754200338648),(401,9445872508951535780027),(409,14093884494344268242975),(410,2535588436701454094533093818335264),(411,945889557857612048679974658079),(415,76774980683611986398986382),(416,139104932995301),(417,4686035998007800537158),(423,2576168112700238546999185020272672),(425,80273342496835),(426,9335065929974743187652),(430,887298196832829572),(431,896305396087570564),(432,950348591616016516),(433,1026940575633997924),(435,7221161809593141535622651500470308),(438,9187487472685860331672),(440,23112760189983066795117873056245764783594921451605),(442,6653437518338680291284817728274438),(445,77380144857966262831538351),(447,116561924366468),(448,125358017388676),(452,1648386740299874350),(454,8302007728900203028615),(457,981902380739747986),(458,140204713124009),(465,9187487447942821503061),(468,8855247872040303894580),(469,15053020595190753755202),(471,923326993851793540),(473,1157562001888608368),(474,932334193106534532),(476,77078319244940828349309135),(477,986377388634980484),(478,119860593524899),(480,314471832406320128971765948436),(482,3969705529220080230447902867665616723513917476),(483,9335174015266221007000),(484,1008926177124515936),(485,262470492037476332790507159556),(486,1044961022799282245),(493,9187564012436163182725),(494,138554573168781),(496,13577312604388730724423),(497,684627416702812281),(498,99135754568064472118321220),(500,292183169117072673797705031702),(501,70125593671962976278880422),(502,15237582624165078949967),(503,15033376864),(504,778596043165829896815620701272739221513178899223469596694),(505,14130714927699797540944),(510,74959636504734939191738488),(511,702645110458204181),(518,12987070831177568550941),(521,123314603042287727034376258),(531,2495028564418346339810553052266518),(542,1139534415481462938),(544,314473646569812802011329191958),(545,1144046262788145326),(547,14093884498192559169598),(548,8892375574860163776647),(550,12544200349672429617172),(553,309517654471344368206515503124),(554,2352999702199755993894608833871892),(556,1148557009039925461),(563,3481969),(566,12617996333166656798742),(569,140204444549345),(571,815249400767201437),(572,810727104274112564),(573,972885831676248197),(574,3547447),(575,20771398479259925572409333558976823340),(576,292183169117072673797705228319),(580,314470926191642825358326612016),(585,189339732056220550038045032819838454670446247746658335),(586,136349643374647),(589,67103500276667713489936531),(611,761196308627398791),(612,344406966280476911412324675389856221691991),(613,945889557857576023181557948438),(614,9445872508950931742893),(616,1148549309438312606),(617,1013428673683005576),(619,9408852908469007302810),(620,136903493230745),(638,314474553190449084033284063261),(639,16711876661),(644,9335169515514481582200),(648,9150301217023463555192),(653,1071980970558218406),(654,12080021545),(656,140204713124069),(660,119688342092277903713206338),(667,6378258787859984637330954611076165221704234295031641575522333),(670,1085469776657326242),(673,77078171589909150117912696),(688,1843241),(691,139100368961693),(692,3121495),(699,9335178524913900683425),(702,1657393389933207569),(703,3547457),(705,1013396238090027144),(707,881451091183207301929778053156),(709,15975389308679251820561),(710,77380144799408473029337248),(720,107598714970261185723138084),(724,136905171443809),(725,262473515126851682402793218114),(732,1657386792662138897),(733,77380661366793178665238679),(734,62870599741582824055120008),(735,102763306749625409193877524),(750,1085495068713148582),(764,1720444884563615838),(765,76171182140357687318487176),(767,12987079847173117673559),(774,20771479616327491572077834781940203566),(778,307042983687519092713074475052),(779,307042076661112988414421516332),(781,1026919676791791668),(782,8892375604550803300525),(786,107603142224867673034489892),(787,76473118411324070242320516),(788,1080994217999302828),(789,1135039063399170220),(790,1135037413527748780),(794,1648379043718479918),(795,12618144956902162473030),(806,118211795779737),(810,1153060608667254963),(811,8781695123063431332009),(824,99136086640987944151203908),(825,139649252048951),(826,9445881522748665897167),(827,4612194980717128228900),(828,981901280825409620),(833,130306356584580),(835,940942028867007175288410374204),(841,1720444882952634419),(847,3514711),(848,846786653651262990050518048787),(861,1135039063399170237),(863,1121528813467664553),(867,16644751479),(891,32519705027659348935003224510071125509804759826468),(898,2535603290470878943056945564057636),(900,9335097462319832473764),(916,1720444884026638398),(917,99135754586078869486370821),(919,16912449561),(940,1751936540138848260),(941,1148548761762881695),(942,2454463750953809599533818548191264),(943,140754200305877),(944,1787965337157812228),(945,127243722573444371188432916),(946,1823994134176776196),(948,1842008532686258180),(949,945855437886111891),(950,16712081633),(952,1032474637598514425730978979908),(953,136904567210150),(954,1148536666665402575),(955,12080971828),(957,1044959372793684103),(958,3547409),(960,13134590744420476936269),(965,130306356584585),(969,119687567288493311217205314),(970,3350811),(971,8117414164280642871441),(972,3547421),(973,14093884482799195054142),(974,117661972242521),(975,19608161693956502602497815978887585814),(976,3547423),(977,3219749),(979,3350821),(980,1765436345381347334),(981,3252519),(982,3350823),(983,262470492295739758674184388614),(985,106390084249006641569767455),(986,14499618272979467206722),(987,1819512527466643500),(988,1842030525603495980),(989,117661570228361),(990,14794766178158820032578),(991,130857454813319),(992,107598678076773038304280653),(995,17047027838),(996,623994323909329235071697453192),(998,125358017388709),(999,80273342496875),(1002,10200981528),(1004,38388006895682650913808439),(1005,38388006850629059836379167),(1006,26374602851),(1007,3252549),(1008,1765458338164301830),(1009,3252551),(1013,3481929),(1014,3514697),(1015,8191327264454925795460),(1016,126035018123768025208995866),(1018,14610298737421724516418),(1019,26643038307),(1020,756685010740740136),(1022,126035018231867610875183154),(1023,126034796753829742013726788),(1025,77077359820568918949675170),(1026,981897982156111924),(1028,3579060210201847570461),(1030,16643981353),(1032,12148162733),(1034,1013428677843869849),(1036,1026900988382969956),(1037,954843394345042004),(1038,1134987379439861884),(1039,846786653651262990050518294547),(1041,972895727750684819),(1042,1143994578694602878),(1047,37783433377473435774976036),(1048,1080944183911415920),(1050,963850593599782998),(1051,80273342496822),(1052,684627416702812184),(1053,1008886589873487968),(1055,13171443691373747290180),(1056,3449189),(1057,3481957),(1060,810728206269186100),(1061,2454463750953809599533818547798033),(1065,657604719426961424),(1066,38387896309796549677416479),(1068,8412706206641659936900),(1071,309519165702405850142901403680),(1073,16711983320),(1075,124826092412252981700476978),(1076,240186967199489082207850774559),(1077,139648178307193),(1078,972895731106128007),(1081,37783396443447944108728380),(1082,9408852906269715611798),(1086,1117012568181407864),(1087,14020088513050473963580),(1089,115759001083088888255889430),(1090,7969957318475283374213),(1095,11806488197315359408159),(1096,9298244506566039773340),(1099,136905372639385),(1103,725163654659670032),(1104,972870438983245969),(1105,115457101795695841518559319),(1106,140204444623074),(1107,17181909221),(1110,1031427681311695017),(1111,9445872513899875238061),(1122,14093884498193632993367),(1124,500916249433740747871160036878566971506754),(1127,132502896582792),(1128,77380587633869427754893516),(1134,2353026940507877405001654595010628),(1140,9372081033455855272160),(1141,77380587588826834210062549),(1142,15200585539481797967880),(1145,1245237),(1146,140204578349212),(1156,711649014467035166),(1157,19275996696640531701773557191911440404),(1160,1843368),(1161,689133764974657566),(1170,72544293960510362747142301),(1171,12544240887017348177940),(1172,9445746396616225054880),(1173,125906229469331),(1174,17114800369),(1176,1032479775975951629076266516540),(1177,981897982155882520),(1178,125358553636981),(1179,136905037226053),(1180,1474681),(1181,77380587593332632860598448),(1183,8892393620595224207441),(1184,959366236768223379),(1185,140204713058494),(1187,9408924968811891458255),(1188,9445881522747390509214),(1189,8052963399303364421297108204830724),(1190,139102919524565),(1191,17046167583),(1192,14093884489946423025695),(1194,15385147562958430838861),(1196,1148557009912176828),(1200,77380587633858430155210914),(1201,99517749076101),(1202,2393564522011669845528404686012438),(1205,1135037410910355612),(1206,716156463458951304),(1208,12987079838376353505309),(1213,126035128795223068785541180),(1214,1080989263015518262),(1220,8302007728900404797638),(1225,1445725307562287135),(1226,1026907584580100126),(1232,2292182188181463838263381710028846),(1237,2535603292888472296343975930101789),(1238,125352446599222),(1239,309521886338924840862032855069),(1240,1841997539046645766),(1241,16711491673),(1242,98966516506685),(1244,138553766912117),(1246,279805884528888652334325039112),(1247,77380144799411771899838671),(1248,103065538353158300222816316),(1249,36574359997423613681319968),(1250,1121513419298078873),(1251,1116972980930379896),(1252,107598678058756990325923876),(1253,7859263343234412232836),(1254,77682819084263437972709545),(1260,72846082459332233862955144),(1268,981902380337037398),(1275,14056873898312483905618),(1281,1144031963700273247),(1287,125358822826131),(1289,6678482547141717557264),(1298,1376377),(1299,1008923978503233625),(1300,103367843486943064869191750),(1301,38388006855147505152417814),(1302,103366241099909),(1303,14093884498194169839678),(1304,14093884498192558907423),(1305,103367511432038939215175702),(1306,123314344747336099095494722),(1307,37783101282031965873807396),(1308,1720444882952806462),(1309,3416421),(1310,1153060607123431581),(1311,3383639),(1312,129359674934286682879205468),(1313,3383607),(1314,1139534415213011097),(1315,3416445),(1316,2535588435190149223542019976560672),(1317,2535603292888878138225496202870864),(1318,309521885785522518650746675232),(1319,131401304367238),(1320,130857454428326),(1321,131956697145449),(1322,1148545461617287334),(1323,12617996333166656643094),(1324,9445872506202152960213),(1325,1153061709319864540),(1326,102762421305909871135719444),(1327,103367511405016791359348743),(1328,3383679),(1329,3137917),(1330,38388006981251043833643039),(1331,12618104422856248696854),(1332,977398225181523992),(1333,12617964806318856790047),(1335,8302007698110253547656),(1336,14161453220),(1337,38388007003775639510253630),(1338,633901471333153050184327233708),(1339,1245225),(1340,277332120402534598015944507438),(1341,1148557009375428796),(1342,1720444882952609847),(1343,3137889),(1344,63145550647122476797166260155119534116),(1345,17181909161),(1347,107598678058756989453492260),(1348,3416405),(1349,2892117),(1350,2892119),(1351,103668968123693699798007840),(1353,3514721),(1354,11843246595068828188704),(1355,240188780625111996147993804832),(1356,9335097462319832539309),(1357,2292179711696774792755625400336416),(1358,1153061709319864508),(1359,1720444884831944759),(1360,12987232960764019671120),(1361,1148557008301686972),(1362,7221082576900328287710876795682852),(1363,10773132750418941878293),(1364,972870438983245957),(1365,14093884494345342246999),(1366,115457101795695841719599151),(1367,6235751688772047282326),(1368,107598936367218867256721444),(1369,262470492037476332793191841836),(1370,12617949331),(1371,15348127969073642995744),(1372,9445872513898734067869),(1373,139654620700759),(1374,1139529467276443805),(1375,9445872508950931939516),(1376,103065206253218178899132484),(1377,19275915559573569796066474858350149652),(1378,12581116358017210253344),(1379,2535563670948496279326199804018734),(1380,3514709),(1381,140204713124072),(1382,9335178533710866424028),(1383,725165861937872926),(1384,127554691555464),(1385,3449209),(1386,215421516141055859897210675204),(1387,14093884494344268505150),(1389,77380587521269540660576461),(1390,2393564522011669832017055712854048),(1392,2576128491667288936085707345477676),(1393,1482915),(1395,124809335447748),(1396,7969808689242353901701),(1397,761195758468882577),(1398,1139534415280120018),(1399,7748194942241508022846698342170668),(1400,262468981064678267941168398340),(1401,1715941285405900855),(1402,2576175541550174941234547688718396),(1403,116554742833206),(1404,12080021529),(1405,1026913082138239016),(1406,125907236200617),(1408,103366625961301253502320695),(1409,309054892208587513470924364779992073607717573655773228),(1410,12986944725439730024479),(1411,3449175),(1413,3449161),(1414,257520848090868998546137546760),(1415,257520848017082022251433558024),(1416,257520848090868998546271764488),(1417,1080989263283986486),(1418,1153061709319880926),(1419,9187523506980572004504),(1420,841868142127126952721036771348),(1421,12987016787981905887264),(1422,76171182117838041390874820),(1423,38388006967745192619638820),(1425,1139514621721690274),(1426,106390084249006641502658592),(1427,972894631594369157),(1428,2535603292888878156238794932265042),(1429,102762974766780527046967316),(1430,9335097462319832735908),(1432,15827743316089602965536),(1433,2535603292888472296343975930331168),(1434,9445818464106941382829),(1435,98966247497752),(1436,2535603292888472287334577115463712),(1437,54708505568580830420017237),(1438,59156568563266547544185103954687098884),(1439,14020088513050675290157),(1440,12148162621),(1441,1720444884563640379),(1442,99136086640987944151187464),(1443,1148555905367113890),(1444,106389641527148872540094481),(1445,1474585),(1446,12544240884268300673106),(1447,3121493),(1448,111225861386504544165945392),(1449,56497382744171945496208457852261122116),(1450,2031657),(1451,125350030385206),(1452,13577312604388730732585),(1453,106389051190801168849281056),(1454,257520848017082022251299340296),(1455,1376281),(1456,8560320698775009263749),(1458,107598936367221066481573956),(1460,131956697014313),(1461,851279847053607069),(1463,761196308224721029),(1464,119989097627488584571437060),(1465,116561924366473),(1466,139104932995304),(1467,34155881083315910609518624),(1468,12147204133),(1469,8458230324885248585012813404741700),(1470,102765963206876661629493330),(1471,1153061709319880894),(1472,14093884496545103724606),(1473,702614874425565238),(1474,9335178533710127866013),(1475,240188780625143531241661005846),(1476,136904768676053),(1477,1711436585663037499),(1478,13577312604388730732561),(1479,240186967199489090452979965974),(1480,16711876777),(1481,138548934582326),(1482,7748434239113395355795),(1483,38388006855147505353941023),(1484,127558516547719),(1485,136904768675993),(1486,1134993975838171159),(1488,2535603292889062655211326757535792),(1489,136904768659609),(1490,1085493417432490153),(1491,136903627448473),(1492,124807187701924),(1493,1376309),(1494,17046683701),(1495,16912449589),(1496,77380661434350473758285993),(1497,99136086640982995006267400),(1498,114852565098911132782731356),(1499,53199193175658590463164552),(1500,1135011022027194523),(1501,15235195044),(1502,4686035992510107934751),(1503,725163659088871452),(1504,1720444884831887391),(1505,1153061709118578878),(1506,12617998517),(1507,1135032458745126981),(1508,1026920232789540996),(1510,14093884494344469831742),(1512,9445881516150320652447),(1513,1139540462862303411),(1514,1013430876733325465),(1515,2576175540340474259280834415018016),(1516,314472436869243447634991497248),(1517,102762974748767778006278212),(1518,1080994217999442092),(1519,21103847432788343848839105142306635796),(1520,77078171589914098054824056),(1521,1153060607593251003),(1523,9445872513899875115196),(1525,13577871053491706593360),(1526,435807185773826451725500874887),(1527,2150165700526935801809428260470790),(1528,115758115495227372037423126),(1530,106390084249003342833516576),(1531,14020097521898996146236),(1532,1711436585663029340),(1533,1711436585662906427),(1534,14093884496544902029359),(1537,1148557009375576286),(1538,13134604256868827963428),(1539,1139542110049312935),(1540,9445881516150992011440),(1541,119688268305299409180672066),(1542,108312969494662),(1543,262470492369558261266127536146),(1544,77078319285482020820205758),(1545,1148550411701502118),(1546,614085967227608349674151551126),(1547,13134604256868827963460),(1552,1837530228068040750),(1553,1148557009375109293),(1554,1148548762098712766),(1555,633901773896662832675353378978),(1556,115154464449364470646194244),(1557,8412697201091874013390),(1558,1026940575633998021),(1559,1026939476592181380),(1564,725165861937528862),(1565,12101951378660568645640),(1566,631425893485965129097560735903),(1568,1148554810352189537),(1569,14093884496544365264951),(1570,15385039471619571621970),(1572,1148557009912430780),(1573,25922400381555906636859060522133921846),(1574,111225787599528250737033264),(1575,574468258824014910867908100249),(1576,8560289167529297100950),(1577,1134960438653132854),(1579,8458212976799737115084156371116100),(1580,8458074323888559693652228924153924),(1581,626469900169808900805520294024),(1582,14020088509751603462235),(1583,1044959371652825222),(1585,2352999702804366491168061698342932),(1586,8855247886883912065045),(1587,810731501515096085),(1588,14093884498194169970782),(1589,10201538614),(1590,8117490733720645378193),(1591,9445881522748665798861),(1592,1245305),(1593,10201538584),(1594,17046683769),(1595,13134644787616005505101),(1596,139650057355385),(1597,13577312602189506150445),(1598,130307430326404),(1599,107900909459610304393134148),(1600,12101960385859823468612),(1601,16912449657),(1603,102762421323925919113617413),(1604,1148554810150944994),(1605,8412526029114077519893),(1606,12080840825),(1607,108314513285254),(1608,103367511405016791359078407),(1609,12986944728738331623441),(1612,16980582641),(1613,140204444491929),(1614,9335178533710396661980),(1615,139104932864153),(1616,1139534415280120004),(1617,9445872513900143747292),(1619,136904566497377),(1621,14093884494345812033598),(1622,2393564522011669832017055712542742),(1623,77078356084380280533983401),(1624,13872496543863466238040),(1625,972865490711093381),(1626,127558516785263),(1627,8117526774614171492486),(1628,139104932995288),(1629,1049447026616762533),(1630,972864941223780502),(1636,2292184663456931934276724996833312),(1639,140204444623077),(1640,720660063086321797),(1641,136905037226180),(1647,125906699329705),(1651,1153061709118578910),(1653,1148536116774953113),(1655,14020097521899197399069),(1658,9445881516149314142367),(1659,9335178530960543547549),(1672,990895282651758625),(1673,761195758468907153),(1674,1148557009912316094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2737993 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xccc39481d70789 0x28ec44c82b71782 0x14fc519880f0d3e 0x15441118948878b) (w 0x140c287887d0c52 0x28843a18aa3153a 0x118c3638003078a 0xca40768a1f0b2e)) (q (w 0x28644fd89a5123e 0x27ec24983710002 0x247c50f84630d8e 0xdc600089a50126) (w 0xccc09580b11655 0x67c1948a7b1442 0x212058c9030632 0x1254042c3190376))) (q (q (w 0x2c450c841b1176 0x2c141f38a350f2a 0x2264481816f02d6 0x13743d08a89104e) (w 0x28fc34f84db09da 0x28cc6568817101e 0xca41b8852f033e 0x10b4049891f01da)) (q (w 0x118c36389a50006 0x28d2049c001143e 0x18c431982bd1362 0x24a058c7290d26) (w 0xa046274093820e 0x2e945b585b107aa 0x17b40f482b71776 0x4ae4a98495020f)))) (q (q (q (w 0x7243fe87c50579 0x5be52f84710b56 0x5bc40787f70ff9 0x4da0b7c6e10f56) (w 0xcac0b78c0b0a76 0x4de27184f5085a 0x1cc132825f0421 0x131c19d89c70e7a)) (q (w 0xe0c0fd880282df 0x8421b8c95314d6 0x7a445d8a1304fe 0x66c05143c5940e) (w 0xca415e81f5078a 0xf1640b857f08fa 0x15540b7437186e2 0x5be5108371123e))) (q (q (w 0xa4c3538249026e 0xbd45b5830f062a 0x6f415b82b51776 0x7a44a982031256) (w 0x125427c8903140e 0x13e4481812b1432 0x1b1c4d28003088a 0x44fd8a0708c6)) (q (w 0x2ce05989c68257 0x254c22281071121 0x1f743d441078df2 0x28fc43382bd14be) (w 0xa34446888108fa 0x5bc1b8c6e10656 0x2eec12482930d4e 0x2dac1878315056a))))) (q (q (q (q (w 0x254c101842d037a 0x41c50c892b03d2 0x99a083c2f5140e 0x178c2d8416f8a6a) (w 0x2eec14e8321048a 0xf9e37c81e9056a 0x1b1c50389a5020e 0x12545038cdf08c6)) (q (w 0x44fd89a50256 0x45c03989c6820f 0x6dc495812b898e 0x39448f88e10927) (w 0x27ec08380db01da 0x41e0008a07134a 0x6bc28884c31551 0xf9c15b4535982a))) (q (q (w 0x118c222853503d2 0x13ac1f4891f0aca 0x25ea1f3c495085a 0x15d42da882906ca) (w 0x22ec190841b048a 0x2eec6898a19053a 0x7a444882b7056a 0xc240d484eb0df2)) (q (w 0x247c4708c151206 0xf9c06d80ed01ca 0x269422281070aca 0x24c50384630d8e) (w 0x297c13341078002 0x1ae0358bec87cf 0x14d61f6838511d9 0x6dc4a980291175)))) (q (q (q (w 0xd9401a85b48053 0xa404b81a502a6 0x6dc095851100e6 0xadc49585671206) (w 0x1a9c64e8a191776 0x281c26d81e9056a 0xfc448f40358002 0x92464e8a19006a)) (q (w 0xad417a8b230d4e 0x136c1958953056e 0x7a42b3890309ee 0x450f8001140e) (w 0x18642f685b0806b 0x297c0b7844e812f 0x28fc1f68a891466 0x9ec1a887d10fa6))) (q (q (w 0x14440398029034a 0x240c21681b70256 0xbd4195892b0ace 0x2eec04b8a19056e) (w 0x28ca095ca0703d2 0x4ac48f853f078a 0x2c8c14980971432 0xadc15a8bbb05ea)) (q (w 0xd450381e912a6 0x195201ac001143e 0x151c43e850f0c46 0x7a415a8bb10aa2) (w 0xd4095ca210e86 0x118c36389a50006 0x12540008a07143e 0x2b1201ac001134a)))))) (q (q (q (q (q (w 0xd942d8844b0192 0x2eec5d88caf0e1e 0x159c48184ed056e 0x14942968a2103d2) (w 0x240c27681a9195a 0x118c363842d0ace 0x281c01a89fb03d2 0x2df201ac001143e)) (q (w 0x180c41485b51512 0x286420d830d0aea 0x2eec68980971176 0x159c48181a909da) (w 0x1c2411440c983d2 0x27ec21680c882a7 0x238400080db0926 0xd407680e5123e))) (q (q (w 0x24c5038107143e 0x217a01ac001134a 0x124401a409384f6 0xaf40fa8038806b) (w 0x9ec1a887d11486 0x25c50c8029034a 0x1cc15b8bbb05ea 0x240c24980db0a22)) (q (w 0xcac50381e90ace 0x247c07684408053 0x1b1c4d2812b0052 0x54a014ca0708c6) (w 0x96c59188ad1752 0x32b201cc2150432 0x47409080db0322 0x7a429680b300e6)))) (q (q (q (w 0x316c39e40c99256 0x484591817702f2 0x2cc03982b7023a 0x10b40648a210dd6) (w 0x240c27689531256 0x13b40a581e90ace 0x240c01489fb0986 0x269421684450ace)) (q (w 0x281c0f484630d8e 0x2ce24a89a48053 0x1a2c4d280290929 0x1af435c8a1f0d0a) (w 0xa601a84910002 0x131c01ac0f7106d 0x1c02064c1b703ee 0x2aa4064410793ee))) (q (q (w 0x432064c4c1036e 0x6f40fb82b5051e 0x29ba064c4c10192 0x2e42086c06d01f6) (w 0x52e014812b8982 0x1b8c372861108fd 0x2dac083823d0492 0x13f20a9c2b705ea)) (q (w 0x2d945da416f885a 0x165c4d18b1302ef 0x26a42968aee82f3 0x1a3c34a8611125a) (w 0x54c0eb85a30b4e 0x224c49780290006 0x193c62b87e707ca 0x210c564888b02f2))))) (q (q (q (q (w 0x13ac2168b4d100e 0x5bc17889a883eb 0x222c0bc81f511e2 0x2d344038ac91086) (w 0x269c5ab899b09d6 0x52c2cb8029085a 0x5e62f882f282df 0x5e40fac7531505)) (q (w 0x131c41d807305e7 0x41c2758acf1232 0xadc5b582f5085a 0x1c7c15a829f15c6) (w 0x17721e2cb970dc2 0x1dac5b582070d52 0x3dc0978ab5022e 0x2b3c48c84c71076))) (q (q (w 0x13ac3ec43f183ce 0x20bc1f889f88837 0x2ad408b82f5041e 0x2464263883b01ee) (w 0x2e5c370841b159e 0x52c1e281e703ae 0xf160148ae302de 0xfc62f486471911)) (q (w 0x1f9c1f2444193fe 0x1104275893102a6 0xbd45dd842d06d6 0xc57182b716d6) (w 0x9fc10b41538052 0x22d42f481fb00ea 0x27e45718b6b0afa 0x8a2227c9ff05e2)))) (q (q (q (w 0xacc355829d0882 0x161c51d885d089e 0x2b8c4ff82f113f2 0x18f4032444186d6) (w 0x8a41f88a1d0be2 0x41c17a82b3053a 0x210c2d186950b22 0x13ac33b8b4d100e)) (q (w 0x2b8c216836b0882 0xf140a981d703c2 0x23ea0a9c14b0052 0xf16216841b09fa) (w 0x2b24421888b02ed 0x27e45a68605100e 0x27fc47d82f109f2 0x1d4429417786d6))) (q (q (w 0x105c2f4821900da 0x8dc00e80210466 0x9243d3822903be 0x183c2d18ab30756) (w 0x1a5437186e50c22 0xa7414f8107047a 0x2b8c15b82b505ea 0x210c01480030406)) (q (w 0xf942168b4d100e 0xdac2758c570fce 0x8640368824803b 0x8f62f882f10a7a) (w 0x11061788309120d 0x41c22083091201 0x75c51b85a30d2a 0x2d344038843003a))))))) (q (q (q (q (q (q (w 0x10b41b5817709d6 0x52c0a983c50052 0x1b440e401d82de 0xa7c179815380e6) (w 0x255c15b82b516d6 0x6bc55741778e3e 0xe0c06d8b9d0b8a 0x168c5148a330b22)) (q (w 0x224c44a8a3b160e 0x14b4366842d153e 0x171a179c5f103ae 0x36c31781af155e) (w 0x28cc39489210706 0x28fc53083371452 0x1a541b3832b107a 0x1b3421685f105e6))) (q (q (w 0x75c2968597178e 0x27f438f817703ea 0x2eec1f88b6a82ef 0x2f1411442f3856e) (w 0xe0c41f43c596d6 0x7ec2c88a5506ce 0x75c0f083c507e2 0x286c20a85e905e6)) (q (w 0x255c0bb8a2305e2 0x5de4fe8597178e 0x286c11cc1a90471 0x20a44b88a2305e2) (w 0x24142768b4d1512 0x5bc00e89fd02ee 0x76014842d0296 0x13ac1b286030401)))) (q (q (q (w 0xbd44cd85b30b62 0x7a466f80c91776 0x10b4231899d0bde 0x92409b83708193) (w 0xad417a8b6b0526 0x1b34571842d056e 0x206407b891a826f 0x52c0f481368297)) (q (w 0x4de06d8203172e 0x4dc505892b1049 0x6f40fb828f1552 0x1b5a09bc4c11936) (w 0x2eec41d807303c6 0x17bc0f4892b098e 0x106c4f98acf1232 0xf54315416f972e))) (q (q (w 0x5e20bbc5b30b62 0x2b720bcc23d00e6 0x1cf445b8525035a 0x80612f825d04fe) (w 0x8f657182f31415 0x5e411e85ef02ed 0x2dac1878315053e 0x2b8c15b8bbb056a)) (q (w 0x284c0d68b0e82ef 0xe0c100821700aa 0xfc40fd8a550d46 0xbc450284150bd2) (w 0xf1450589f309d6 0x10b40bb81e103d2 0x1b3409b816f15c6 0x7401480030192))))) (q (q (q (q (w 0x16c414e896a8193 0x17bc66f8bbb056a 0x5be4ce813783d2 0x2a2451f83e70b7d) (w 0x20a441385270a56 0x1b34216857515ba 0x1b8c133417789f2 0x2a2452385bf0e02)) (q (w 0x5dc4148385070e 0x281420a81a90aea 0x27cc20d8a0b05e2 0xbd447e84f90256) (w 0x5e621682b7026e 0x2ea100c6830b61 0x2c6c502423d8bde 0x282c41482f10352))) (q (q (w 0x13e42df841b1512 0xbce21688fd13e6 0x3240b7800302f1 0x46a0bcc029003a) (w 0x6dc48d84c70296 0x326c5058b971236 0x1b8c4d5414b8982 0xe1c54482670a4e)) (q (w 0x15d40bb8829070a 0xbc40d48a05082a 0xbcc4f9841b1416 0x79c47e84f90296) (w 0x3240b7817903d2 0x740148003085a 0x52e5b582b68193 0x86410a825b026e)))) (q (q (q (w 0x17bc0f4892b02a6 0x32409bc9571412 0x4da00ec029003a 0xa400e86b90d7a) (w 0x3262768238803b 0x4de478899b1346 0x7ec10a806d0199 0xadc5dd8b230bd2)) (q (w 0x85a0b7c46315c6 0x3340bbc25f00da 0xacc0fd86ab0b86 0x4dc0bcc319078a) (w 0x327c21684630bd2 0x18a46244239854e 0x31fc2d142f392b2 0x6521b3c6bd061f))) (q (q (w 0x73c0bc41958d9a 0x2fba0bcc5e903c2 0x20f451f83ed14be 0x16440568ac30b46) (w 0x10b423180cd1076 0xdc61b586cd0d7a 0x9fc29b81a51169 0xdc4036821704de)) (q (w 0x17a436686bd09ca 0x32d4392437186d6 0x200434a859114c2 0x7441b88b4d06ce) (w 0x10b417a83111646 0x79c0f081d7039e 0xa9c4fc836b0d9a 0xcac231817911f6)))))) (q (q (q (q (q (w 0x17a436b873f13fe 0x97c10b4367993e 0x20ec0bb8a5086e3 0xa7414f822903a2) (w 0x7840e783670566 0x5de2f48c9f03ce 0x25c41b3ca8b1699 0x10b448083c589da)) (q (w 0x2c0c42e8c7a87cf 0x3202220c83d1476 0x164458185c50fca 0x11042d385a30c12) (w 0x10b427484dd0656 0x14b41b586cd0d7a 0x2a2c2ff444f882a 0xf9c227847f969a))) (q (q (w 0x324483444f885a 0x74422743b38766 0x113e0f081d70622 0x97c32483eb0b89) (w 0xa74032822903a2 0xecc22782b30d56 0x73c37c842d02ee 0x1b5c39f82a703c2)) (q (w 0x8e423181790bd2 0x5bc0f081cf0006 0x5e20bbc029003a 0x2a34514423988c6) (w 0xcec68a43b38bfe 0xbcc56e8b230a4a 0x28141d98a0b0352 0x11346558266889f)))) (q (q (q (w 0x3a45448a610f5e 0x32b4414882717b2 0x14b42ff832b0352 0xe1c2f486d70222) (w 0x65448d844f070a 0x1b3437c842d09da 0x23f2088c2a7140a 0x327c4f981110472)) (q (w 0x2674088c1e1039e 0xa4001816f02ee 0x1c3c2d8416f803a 0xe20bbc2b71776) (w 0x189a01cc1e915a2 0xe4039806d03aa 0x17bc0cac1e91256 0x74014844502de))) (q (q (w 0x9fc109401d8922 0x23c40b7c14b03f6 0x233403084fd1156 0x1db449789a71346) (w 0x237a030c6bd0bd2 0x72415e41cf8592 0x77c56a821b0656 0x11443d387ad004a)) (q (w 0xfb41708a5f0756 0x13d4271847d147e 0x2234440888709f2 0x1b8458f887f020e) (w 0xdac35e86c9085a 0x77e16488e2804b 0xbd414981cf004a 0x10b403082b7056a))))) (q (q (q (q (w 0x1db400e80030406 0xb2446c40258052 0x740128061933a 0x3c607889a8804b) (w 0x239211cc6bd1215 0x17a423982678592 0xa401280f1089f 0x181446e4025803a)) (q (w 0x941b64473882a 0x740148463088a 0x30c0718c90804b 0xfb456483ab08a2) (w 0x138c41e8845147e 0x28dc36485a709ea 0x23340788b131346 0x1af4001842d134e))) (q (q (w 0x2ff405740e386d6 0x2c0c5708a6110ba 0x20f451d84f509c6 0x28dc19582fb060e) (w 0x237c3028b1f0b0e 0x1b341b586bd085a 0x30c1d540f18dc2 0x138c51f83ed14be)) (q (w 0x161c51b883d09ea 0xdac35e842d039e 0x73a061c0f10d9a 0x114440388430b0e) (w 0x74001842d0186 0xa4227836b0d7a 0xa407181df003a 0x18401281d7003a)))) (q (q (q (w 0x9600e8029009a 0x942628b910051 0x9600e844508c6 0xa42318445078d) (w 0x16c2012c025003a 0xbc54181e30f16 0x11140f485ef0b2a 0x1b6c36b84c50e9a)) (q (w 0x118c22280250bde 0x84a00ec01d0052 0x1945918c0704be 0x8a2012cbbb056e) (w 0xacc15b829d03c2 0x1aa017cb6b0053 0x182c306404d850a 0x1ae248801c80c3))) (q (q (w 0x131c061c0f71091 0x2efc2608aa903ee 0x2ef427e890d11de 0x17a436e87471322) (w 0x263421689830982 0x38e4c286b90002 0x3c600085e91319 0x2294317822f1315)) (q (w 0x73e10c826f00ca 0x263433b88a51315 0x11e411941df8002 0x73a109c05500ea) (w 0x44c681df03ae 0x3c4233841b1322 0x25e42168b4d100e 0x1ae446584eb0426)))))))) (q (q (q (q (q (q (q (w 0xea42ce40f180d6 0x210c078859105e2 0x106c5a68991100e 0x10b446580e309d6) (w 0x1ae44bc8001131a 0x2be4035861b130a 0x38e035898f00d6 0x182078c4c110c5)) (q (w 0x18bc117865d04e2 0x15ac5fd85270b52 0x119c414888b07ca 0x201c5448ac90fd6) (w 0x44c6842d0896 0x73e20a84eb0d72 0x15d417a8d111369 0x21945238a930e0e))) (q (q (w 0xf741ec865d10ba 0x334c3178b1d0c06 0x73c1b285a90b2a 0x2644667898b082a) (w 0x3c44c184eb0836 0x1ae44bc80031196 0x263407185ef131e 0x25e4164800100d6)) (q (w 0x2b0422540e380d6 0x2b2434a8a4081e3 0x181435c844b01e2 0x77e5a588ca839f) (w 0x1ac4c680d901c5 0xe1c05842138002 0x262c20a832b00ee 0x1fac44c8b4d054e)))) (q (q (q (w 0x204c34f847d1512 0x10b45198817101e 0x25e436680030406 0x2614000898d01c6) (w 0x1ac10989830a5a 0x2c340d688a88163 0x1bda119c01f1a26 0x86c0ee825f8d2a)) (q (w 0x29845818a9f043a 0x1da41198b191002 0x36c30d86bd146a 0x3b448680ef01d2) (w 0x105426e84410162 0x260c274832b0a5a 0x26144bc86cd0426 0x2c6216800300d6))) (q (q (w 0x7761f687e507c9 0x262c0ee80b108fd 0x2634071842d054e 0x232c10989830002) (w 0x2c6035861b130a 0x38c05883951321 0x2c60358001131a 0x232210ec3411315)) (q (w 0x13a426e85a90c5e 0x28fc23388270bfe 0x165c000898d1026 0x22a20eec1dd082a) (w 0xcfc11681b504f6 0x110c20084030656 0x16a448681fb0c5e 0xe0c06d80ed0ee6))))) (q (q (q (q (w 0x25e436686371466 0x44c6821d0c9e 0x2faa119c9910a5a 0xea62d48cd30c5e) (w 0x204c0ee846706ca 0x1be400189910466 0x44c6821d082a 0x232c05885ef1596)) (q (w 0x260c0718001131a 0x1ac5a5806b0426 0x192c39e406b8922 0x38e26086be8163) (w 0x4ea0eec41d0409 0x3ca09dc4c909b6 0x203c5448b53062e 0x4ec48f853f1466))) (q (q (w 0x752079c6bd085a 0xe404b807300da 0x25e0f4892b0bda 0x1e7c102c52519cd) (w 0x4ec48f83290326 0x240c04b8a070d9a 0xa6209dc6eb170a 0x81451942138c8a)) (q (w 0x10b45a68801147e 0x8762af8542840b 0x147a119c2810cfd 0xdac0784299899e) (w 0x1ac000816c81e3 0xc0c155882e878f 0xb8421686c11656 0x1ac181887f110e)))) (q (q (q (w 0x2be13880ae8557 0xaae03582ab02b1 0x1ac15586e11759 0x238a155c7510e8e) (w 0x1ac09583e585a2 0x1aa155c3c70556 0xafc4ce444f85a2 0x1244155806b08f3)) (q (w 0xe1e1c383ca8557 0x3ec07b8aa9106d 0x23320d9c1b30982 0x23c40d983cb85a2) (w 0x28ac15f890f0616 0x36c035842d0dc2 0x130422788e48367 0x6ce0d985ef0db6))) (q (q (w 0xafc18581f711e1 0x1ac479806b0dc2 0xaac03581b3175a 0xf920d9c3c70e8e) (w 0x1ac1e381b3047a 0x3ec01a41b38556 0x3ec07b8824806b 0x6ce24881b283ef)) (q (w 0x8f64ff8a2b1231 0xfa40cf868d1665 0xa342b48a328557 0xaac49186c907cb) (w 0x118c11e84eb1406 0xafc4cd423d885a 0x13ac29683e4889f 0x1b2436689a887cb)))))) (q (q (q (q (q (w 0xaae29782aa88fb 0x1d8a0acc15900d5 0xa3401f888701ae 0x1b042168343007a) (w 0x2bcc249c4eb0606 0x2eb429683e5051a 0x43c03583030d82 0x1ac227847d09d6)) (q (w 0x14bc06f447d8366 0x13263f3807681bf 0x562267c44f00d5 0x13ac216836b039e) (w 0x73e0d6830c82b3 0x133c035815908f1 0xf1c0d9847d0e8a 0x1b0424983e482b3))) (q (q (w 0x23cc035430d8606 0x3541e0415982b2 0x5645d744798d82 0x6bc5b7415980d6) (w 0x1ac0d9844e88fb 0x86433585a8889f 0x3dc412807303d6 0x17bc3a9823d01f6)) (q (w 0xafc487423d81b6 0x30341d78b1c8927 0x7ac24980fb01ee 0x45456885950f92) (w 0x6cc11e87450db6 0xaac1e381590bde 0xc0c1f2842d09d6 0x1ac36080db089e)))) (q (q (q (w 0x6ce03582d10faa 0x165403981eb0f91 0x233448780350e8a 0x6cc36486cd1352) (w 0x1b0421680db0556 0xc0c1e381590bde 0x1ac22782d109d6 0xafc18689a88367)) (q (w 0x4bc082423d85a2 0x6bc0c482a30266 0x1b8c6078930820b 0x2ccc56e882901ce) (w 0x14bc0cf87b307d2 0x1cb43998105121e 0x202447885a90e62 0x118c22289a3082a))) (q (q (w 0xc0c36082a5085a 0x8f43a284eb0006 0x4be03582bf00d6 0x23c406f8105121d) (w 0x2a4c398872d0e66 0x26a444585a90616 0x1a3436486cd0e02 0xa942318445025e)) (q (w 0x13ac03583030d82 0x113c16881b30faa 0x37e0ac83c700d6 0x4161b287ff1125) (w 0x124403580df175d 0xa34531809e81bf 0x4be20e87ba813f 0x37e1e380df1505))))) (q (q (q (q (w 0x8a2099c92d1351 0x21f20acc28504fe 0xf20d9c5030a1e 0xcec5bf423d8552) (w 0x154410942858c8e 0xc6c29e81228427 0x14f400841238626 0x17b430c81230646)) (q (w 0xf1c3a684ce8023 0x1cfc4d4412381be 0xf1c091852d0557 0xc2e03582bf01be) (w 0x2c5a186c1ad1691 0x136c0be43138bde 0x6d468980350bfe 0x2334478890f00ea))) (q (q (w 0x268c18688ab125e 0xf1c3a582a9007a 0x1ac06a812301be 0xc2c5198a3f104e) (w 0x344c45542a98d92 0x209c18680db121e 0x35c01f846b147e 0x8f4633842d0d92)) (q (w 0xf1c3a582a51346 0x1ac185812301be 0x1d2c4d140d78552 0xc6e06f83c70553) (w 0x1d4497817d0069 0x2d5c20a83a882fb 0x119c09183c70636 0x2a2422883651026)))) (q (q (q (w 0x1b241858a33101e 0x35c03586c1085a 0xdcc30b80ae8637 0x104c20587690f72) (w 0x209c42d84510ae6 0xbdc2748b031002 0x39c13e8bdf05fe 0x67c01e832f01d6)) (q (w 0x1be403586c1085a 0x1b24185812301be 0x9f401f87ae815f 0x14d45868b11015a) (w 0x22ac02a8837035a 0x10b46898117098e 0x105423e830b0d82 0x1ac23c88f1035e))) (q (q (w 0x48c06d80af121e 0xf1c3a589a3119a 0xc6c06b800301be 0xf1c06f873f1352) (w 0x1ac168806b057e 0xfc54183c6807f 0x2b61a68664807f 0x21a057c4c50db1)) (q (w 0x2542043c5590abe 0x14b436680ed1106 0x1004201833e81af 0x6143b940df8c92) (w 0x110c132826904d6 0x3ae1b3856a81cf 0x11fa031c41700c5 0x37c0734123885a))))))) (q (q (q (q (q (q (w 0x1c3449b844a81cf 0xdac11c418589b6 0x240a13eca010473 0x18c412f42f789da) (w 0xccc39487270c66 0x281c2e78a1884bf 0xb5616a80b885ff 0x15aa185c6470b85)) (q (w 0x744185431b9052 0xce4114430b8452 0xcce1248ab28647 0xd4073c0e70b51) (w 0x1c541e888d0806b 0xd3636f8714867f 0x2cc21b3cbab0eed 0x8bc1168865068a))) (q (q (w 0x13541c9422d882a 0xe3c2e240bf817e 0xe4e3a1867486e7 0x1e021d4c6c91555) (w 0x1d3c49d43d18b9e 0xfa61ac8af087cb 0x2ed2200c6b11961 0x1adc2c3440b8d66)) (q (w 0x5965b581648827 0x2ed203fc1bd00fd 0x1b3452f444f8d6e 0xbe571802e88fb) (w 0x24c2014c1d30051 0x1b2419b41d38d72 0xd6e1ad85aa866f 0x37a1e0c48f0781)))) (q (q (q (w 0x17cc03040df8c8a 0x11fe2f989a080c3 0x2b0a094c6e10251 0x1d3c0ee44938d7a) (w 0x1206366848083bb 0x5f21d9c4970765 0x17e4577417d8362 0x135660286f6899f)) (q (w 0x2ad227bc6c91605 0x2463e44fd8632 0x1ab422f85ad196e 0x146415986a70e36) (w 0x1d7a004c319056e 0x144c03f451f8e9a 0x1360d8804c80ff 0xd6a29ac4b71029))) (q (q (w 0x1adc19a435b8bee 0x962f48024866b 0xbca29bc2c71351 0xc642b38c490482) (w 0x118c22280ae8483 0x268a057c73f0ac2 0x2672179cc99058e 0x150e327853b826e)) (q (w 0x150a2a4c36b14b9 0x2bc64d8241058e 0x148421682f30c9e 0x2be1b380b90a6e) (w 0x2e2179c2d71199 0xce4613452194ee 0x14de0dd81208673 0x48a1f3c3e713f1))))) (q (q (q (q (w 0x8fe4ce823f09b6 0x159c11f81f10069 0x266c23183191872 0xd6487871f1346) (w 0x8e211fc3e71409 0x18cc34a86e708fe 0x200453087290e4e 0x159c11f42398a92)) (q (w 0x1ba4249823903ae 0x11ac39383850d2a 0x15244008a3f14c2 0x2d5c4ce86c9085a) (w 0xf9e296899a8473 0x32642168035026d 0x26741978911058e 0x8e416382d7119a))) (q (q (w 0x32645b4800307ce 0x8b211cc2c71222 0x176413b899b194e 0x244464c83e71346) (w 0x2bc05c8239058e 0xafc4c840af86ce 0x1d3436b42399596 0x11140878b1687cf)) (q (w 0x9f2249c3e708c6 0x9f601f85f30bee 0xfa2a1cc17007d 0x285c50e85518b9e) (w 0x2b2c2e585428aa7 0x152440388430aa6 0x15a6216836b0d7a 0x172c2c3ca01007d)))) (q (q (q (w 0x26a439f8acb00de 0x15a22c9c2a70ad2 0x164a2b4c0af054e 0x161a11cc0af0472) (w 0x15a411c85cb0bde 0x17bc13e4239815e 0x124c13ec42d0b96 0x173c15486d68927)) (q (w 0x39c48742a984fa 0xc3458280db113e 0x2a2451f882914ce 0x1c7c36484631002) (w 0x268c4cd84150a5a 0x15cc1a387288ad3 0x119c41388990cc2 0x180c4098a3f0d3e))) (q (q (w 0xd941cb8cd30c6e 0x14b420a856908a2 0x266c3608479194e 0x26741a089791346) (w 0x10b42318445098a 0xf9c154827d0db6 0x267c01f434784fa 0x32644c54347868e)) (q (w 0xd1c2e782bf08f3 0x152440388430a86 0x161e216836b0d7a 0xd042c9c2bf1309) (w 0xd0415f898a8683 0x39a1a0c587068e 0xc344b880db113e 0x22645838a9314ce)))))) (q (q (q (q (q (w 0x35c394890d112a 0xafc06bc5a90c5e 0x10b4231852d0b26 0x193c19586c90e3e) (w 0x39c15f898281cf 0x118c222836d0682 0x2bc11c8587068e 0x1d340538b3681cf)) (q (w 0x8e4249834701ce 0x154a053c0af04fa 0x5dc03740e7854e 0x39c505417783d2) (w 0x159c64c890081cf 0x86c30a85a503ae 0x13a43da884f0c6a 0xe141cd86950ad6))) (q (q (w 0x1e6c2fc8a9f0e52 0x1be429683c11452 0x298435e836b0d92 0x2a2441488071086) (w 0x28fc001832b0b9e 0x86e21685491002 0x173c10d8c9913f1 0x2b2c0bb80e70552)) (q (w 0x201c421854304fa 0x10b41b586bd0a92 0x280408880248437 0xdb4088c9b7128a) (w 0x5dc10d89f3133a 0xf9c13e844508c6 0x1244057827d014e 0x1d040088508814f)))) (q (q (q (w 0x2632008c953052a 0x86e05380af82da 0x125411cc0a71349 0x2d544b9427d814e) (w 0xa422489c6852b 0xa9e18c8a2d156a 0x29840a78337123d 0xf044008903147e)) (q (w 0x25c50386bd0a92 0x111423182c712e6 0x9f411c821b085a 0x53e0538a2113f6) (w 0x2bf401c8b2d16e5 0x281c2ca81e904fb 0xf1c154c5cb0b9e 0x53c50c82c712e6))) (q (q (w 0x8e410d8a11088a 0x8cc014414f814e 0x21f420e81dd0c76 0x247c041850f0a06) (w 0xdac07980db01da 0x1be43a78097140e 0x28441e385cb12a6 0x173c0ca8a068107)) (q (w 0xf1c2e580831432 0x53c164891111c2 0x11145108abb0472 0x3ce10d80a71422) (w 0x250a0a7c5551879 0x1d0437582850672 0x26944a980ed123e 0x7765f38a9c832b))))) (q (q (q (q (w 0x812119c0a70529 0x4ec50389fb033a 0x1b1c16488e1012e 0x28643a08195134a) (w 0x1bac11983c70552 0x1114231821b01e6 0x29e24880a71422 0x3ce0d481ab1181)) (q (w 0x2ac210dc2c70171 0x75c19788550882 0x159c01a84dd09d2 0x1af409b8123082a) (w 0x26745ab89a316d2 0x1b24001842d133e 0x326416384910a5a 0x9dc11640358172))) (q (q (w 0x14b44d18ca70bb2 0xd405c82c70922 0xd9c15787c71932 0x14ea01ac2950a42) (w 0x10b464c8241058e 0xd9c36b85e1091e 0xd605c80350e7e 0x2c62af833b0161)) (q (w 0xd615780350529 0x16542f086451911 0x25e406a88f08247 0x8b6172833c826f) (w 0x319201ac9110069 0x1ac119c5cf1972 0x8e601a80a7130e 0x33c46d8233007d)))) (q (q (q (w 0x118c64584c50472 0xc4c01a80a7088a 0x8ce01a844508c6 0x33c4c3817500d5) (w 0x29c119874d006a 0x236c0ba803e819f 0xd4119874d019e 0xaac54140cf8922)) (q (w 0xd20bac035057e 0x131c06642339506 0x243c0c281af00f2 0x118c2ca81370ad2) (w 0x35401a80cf085a 0x1d2c0ba86c1014e 0x8f44cd40798466 0x268c2e7899d00f2))) (q (q (w 0x8cc3a58175014e 0x10541f985f880f3 0x17d44fa8a0d0a5a 0x336364803f0be6) (w 0x1d2c0ba803500f2 0x11e203cc2bf0466 0x35c4c240d58c9e 0xcac06a898b0b9e)) (q (w 0x2644364852d12f2 0x261c03585cb1596 0x10b423180791306 0x33c64f8035019e) (w 0xe8c01a40798922 0x3342e789a2819f 0x39c4ce86d70e96 0xd403c8acb02ee))))))))) (q (q (q (q (q (q (q (q (w 0x8fc0bc8566819b 0x118c0bb80e716ea 0x5e401240d59596 0x173c064801d11fe) (w 0xa94216811101aa 0x118c0bb80cd15c6 0x7601a8079019e 0x27e44f985cf00d5)) (q (w 0x5dc5ba801d13ea 0x17a401a8079054a 0x124401a80d9006a 0x9616489a4803b) (w 0x1ee203cc01d0165 0xa2066c27504e2 0x740b640cf9646 0x13f451683fc81ab))) (q (q (w 0x240a06bc319054e 0x25c50380d7078a 0xf1c2e5842d00f2 0x26344fd8a11006a) (w 0x32a03cc01d01aa 0x81450380970022 0x1d040ca819d0d8e 0x263403c8a210dd6)) (q (w 0xd4053846301aa 0x2ba008c01d13f6 0x28641548079803a 0xd41e384450022) (w 0x2ca008c01d1422 0x4400e803500fe 0x20c4d240af80f2 0xd40088a211576)))) (q (q (q (w 0x1e405380af0196 0x4ec4d24083803a 0xd43a78083032a 0x2bc06580790022) (w 0x2862008c0a7003a 0xf1c03c80110552 0x745088035088a 0x176c57d40118922)) (q (w 0xd65128010803b 0x26b203cc9390021 0x20e00880010596 0x29e5918be30451) (w 0x18f446787bb0cad 0x174c4a240af844a 0x195c097867e8197 0x894140863d119e))) (q (q (w 0x3ec06140d5814e 0x11142ca827c8187 0x7a400880010b96 0xd601a808300f2) (w 0x234203cc43b1729 0xe0c61d40838dda 0x366105857281af 0x39e37588af14b5)) (q (w 0x21f2088c32d1559 0x8a2097c5050a2a 0x104432e413784ba 0x5d6169897e8277) (w 0x5de2ca81eb16c1 0x5e617c83050f6d 0xea41d586070275 0x10cc1e887f48277))))) (q (q (q (q (w 0x20e20c2c46f1296 0x2d2c466419580e2 0x81620f8678833b 0x82e5a58b370339) (w 0xef400a801906b9 0x117a119c37d06ee 0x3c616801906c2 0x2b9a11cc3bd002a)) (q (w 0xda41c3423d86ca 0x38211fc3a7074a 0x10d440f40e181ca 0x1724201805281cb) (w 0x24e40b64241871e 0x97649c898c82db 0xd741aa416d82da 0x3c00c83bd06c2))) (q (q (w 0x24a44a68421002a 0x1d3c25e850b0b1e 0xa163dc8c2084fb 0x12fc28f84ff1305) (w 0x27720b6c20b02da 0x327c01a816d02ea 0x82c01a816d13a6 0x10ac34d8aa482db)) (q (w 0xa9e63e845e82eb 0x88e11082230679 0x115c11986ed1945 0x18642d48cd30c76) (w 0xf5423042a99972 0xaae3758a5b11a2 0x2f42157c54719cd 0x1a240ba43138abe)))) (q (q (q (w 0x296430f823882eb 0xb9c26b4339929a 0x39c402831d0872 0x9f40de8c6f1546) (w 0xb1428588cb1322 0x142c25e833881cf 0x39e07388cd058b 0x135c09e800b10b1)) (q (w 0x31bc0a782390872 0x13340538225147a 0xb14435400b8a16 0x251c63c400b8016) (w 0x53e646850b097a 0x328435689630701 0x8e628584bd17aa 0xa0432185e70cfd))) (q (q (w 0xb16266841d014e 0x53c162839312b5 0x12f4155414f8a16 0xe3c2e442ab8a16) (w 0x29a0ffc64903fe 0xc4c19142c5899a 0x13c42ba431399ea 0x9bc054431d881e)) (q (w 0xa0e14182288153 0xc8e1ab835908d5 0x33da034c069022d 0x61219cc519124a) (w 0x5f46894185870a 0x1d446780ce82fb 0x289449788ab12f2 0x15cc20b82d30596)))))) (q (q (q (q (q (w 0x15cc20a89a30932 0x267219ec2cb0932 0x2b4c36883418d66 0x1b14165833d1056) (w 0x5f4454433d8932 0x23c428c8009121a 0x5f60d481ad05a6 0x289419e82cb033e)) (q (w 0xb4c04b8978867b 0x178c0fd85c4868f 0x7a457180cf1776 0x28fc23583831272) (w 0x10543448573104e 0xb2c1a389a31386 0xcf451284990d8a 0xb2c0be819f067b))) (q (q (w 0x2dc20beca25067a 0x8c14d433d81d2 0x33a011c3a5073e 0x1bac4bc8ae30102) (w 0x14bc16582d3121e 0x26a4512817d0a4a 0x31c4165817d0a5a 0xa6e35986d082fb)) (q (w 0x26b21a3c5d71345 0x289416588cd012e 0x25e16d893902fa 0x5f404b82cb068d) (w 0x1d3c0a780e6812f 0x1d3c0a7800a81cf 0x17c395400b81ce 0x53e21a86a081cf)))) (q (q (q (w 0x98a0bec7430555 0x1462e085c300a2 0xfba0c2c18508d9 0xd5648882ab812e) (w 0x31bc005894d0779 0x1c7c0be87430426 0x2e15584bd021e 0xb1204bc09702d9)) (q (w 0xce20b6c227044a 0x231c06a417d8d4a 0x179c566861f0472 0x8963a7850b099a) (w 0x17745ea88c7014d 0x179c11286a30d4a 0x142c266816d03a2 0x179c06a40a78e9e))) (q (q (w 0x29a06ac74f099a 0x25c155846305b6 0x2c63a41d186aa 0x1222005c35518e6) (w 0x14fc13d84190c5e 0x243c45585c9065e 0x6dc0df89a3009e 0x7ec036828f023a)) (q (w 0x33c3548379075e 0x8e45078ca115c6 0x233428584bd17aa 0x7441aa80970556) (w 0x2e16d82cb0016 0xaac23180a7012d 0x13e005801d14a6 0x43c10580cb01a9))))) (q (q (q (q (w 0x118c529801d009e 0x2e00582ab0a16 0xd8411981fd06e5 0x2bb4650843b0872) (w 0x2b8c2f181770b2a 0x25c1558c71097a 0x27ea005c00b06aa 0x2c14a401d892e)) (q (w 0x13c1758520809f 0x29e56b825e812f 0x1ab422e81410f99 0x32e25f82b70566) (w 0x11843568cbb0569 0x32c18b871108b6 0x2eac5d18979097e 0x25c29080b9058e))) (q (q (w 0xdac62c404f809e 0x2edc10840978b9e 0x1f40f3814b04fe 0x1f603a81bb001a) (w 0x2442065c4b90581 0x1d2c15440d59722 0x7462ec822e82ef 0x28aa112c4f30669)) (q (w 0x1244216891f01da 0x460088a1f134a 0x2dc173815b0279 0x10f40ab871902e2) (w 0x140c2c486ed02b7 0x8be4a689dc844f 0x27b421e817102ad 0x140c2c4822f006a)))) (q (q (q (w 0x10a433786dc845f 0x140c38a83b1076e 0x161411782338dda 0x6e628185890372) (w 0xd400582db11a5 0x8e616d88d4845f 0x6dc0dc822f02ae 0x5c6281858902e2)) (q (w 0x8bc0b8843d0471 0x140c2c481b70372 0x4f40b6893882e3 0x5c421e8157016e) (w 0x16240df8429037a 0xec428183b70b0a 0x4f61658998816f 0x8e205bc035016e))) (q (q (w 0x1bb405b815b006a 0x8ca05bc5030b12 0x1bc4884157884a 0x1c5412281570c52) (w 0xec411389ed0e32 0xd428185850dda 0xb2c4cb406f816e 0x55e037894d016f)) (q (w 0xcfa0adc43915d9 0x161436a866f063e 0x55c0ad89dd0e2a 0x1be03785030dda) (w 0x55e4bf80351301 0x56e00580351035 0x5b64f480350cf1 0x1c1a037c54500dd))))))) (q (q (q (q (q (q (w 0x17020b8c7030d0a 0x2b820dcc6450716 0x1d52113c30705f6 0x8be38e871b0dd6) (w 0x8ce2ca85e10b81 0x7c60f88bbb16c1 0x120a09cc1390641 0x265a11cc35f06c2)) (q (w 0x244212fc999006a 0xf214ac0bb0bd2 0x17842d9403d8602 0x1b9437180608553) (w 0xb162f78baa8557 0x17ea173c4b50d7d 0x18b433d4317805a 0xce66208a22863f))) (q (q (w 0x3400b82bf106d 0x5c57188490026 0x20da006c013001a 0x136c0b840138596) (w 0x5e1b2859b08c2 0x1fe219fc1410701 0xb2441b42d785ae 0x13ac04b831a86ab)) (q (w 0x137c62e4357882a 0xd9e286846086b3 0xf8a1b9c4b50905 0xdcc1bcc9c7096e) (w 0x120c006835f06c2 0xdf6006836106be 0x12dc09080751221 0x65c0cd893310a6)))) (q (q (q (w 0xeec1be854f1212 0x64400683af076a 0x2ae41698848832f 0x2e042b586df09b6) (w 0x21e440e8a611526 0x175c0bf8a7310de 0x206c4e386c3082a 0x12cc25c88250eaa)) (q (w 0x121c292855d091a 0xf241b0835f0916 0x341dd83af076a 0x242400d89130c9e) (w 0x6ac0cf81a91266 0xed41dd81970792 0xd14231800d075e 0xdcc1bc82388037))) (q (q (w 0x341b0835f0a9a 0x66e1aa8838832f 0x4c4e343458196 0x12841ab4345868a) (w 0x206c292881906af 0x1b6c32684830bde 0xb1c49987f90972 0x4c43e88370592)) (q (w 0xd7c1ae8345103a 0xed40cb83c906c2 0x65e00683bb075e 0x271a1a2c2c91071) (w 0x1ad44e1437385a6 0xf244e3881b0d86 0x6c25b84b90966 0xd544998197104a))))) (q (q (q (q (w 0x341dd83b5075e 0xb2c06a887c8037 0x121c07e8563106e 0x24cc0cb836106be) (w 0xeec1da83af06aa 0x356292801b001a 0xd841af801b0905 0xf2200dc0d5001a)) (q (w 0x8e448984b70a66 0xed41af83bb0916 0x6c2318361075e 0x24cc0cb882501aa) (w 0xeec1da83af06aa 0x994221401b801a 0x117206ac5c50b82 0x15843fc41978962))) (q (q (w 0xd8c57e87f88473 0xd741dd85cf0bb2 0xd5600683af076a 0x17a441b8ba30689) (w 0x6c4f4806b1036 0x341dd83af076a 0xd161aa82a50f9e 0xb5a04eca470139)) (q (w 0xd844e28839068a 0xd8a16bc00d06ba 0xde6301860519a6 0xf221bec6b91651) (w 0x10b41be84eb0ac2 0x75462f85e11032 0xde41a287f906be 0x12441ae816d103a)))) (q (q (q (w 0x6c4f482d71036 0x341dd83af076a 0x13ac11c83c8870f 0x16744228ac90896) (w 0x20641b583870d2a 0x7541bc8c5f0bc2 0xd141aa835f06ba 0x1ae44f48491085a)) (q (w 0xeec00d816d103a 0x206c00683b5075e 0xfc3fc423985ae 0x105404b84c885af) (w 0x1f3c16782d6868b 0xed400d89e90922 0x173c00683bb075e 0x193c1628b1c85af))) (q (q (w 0x8e4424835d03aa 0xed400d89e9006a 0xb1600683bb075e 0x212416282d71031) (w 0x136410542c58472 0x2e8c161883885af 0x8e442485e9106e 0x2122161c2c51036)) (q (w 0xb0c3fc8239059e 0xf2425e84608473 0x1172161c4db09be 0x149c2b542c5897a) (w 0xb0c16283c9082a 0x440d836106ba 0x100443c8a930bae 0x1274362815b103a)))))) (q (q (q (q (q (w 0xebc1da801b13d2 0x8e44e3800d0776 0xb5442442c38336 0x1bcc124822903de) (w 0xa4c16f86af00c2 0x11941ad88670bc6 0x2c742da87df0046 0x182c412852b0f26)) (q (w 0x17fc2b583630c06 0x193c20587010dfa 0xd741a987cf03aa 0x175c00086b106c2) (w 0x1fb44388a4710de 0x207420088791526 0x27a424e86c502b6 0xeec1d783b50036))) (q (q (w 0xb0c11c89c7001a 0x136c22f4023882a 0xd841ae802300c3 0x27a42eb80011036) (w 0xeec1d783b50036 0x8e11c89c7001a 0xd7401182c50791 0x175c000881b06c2)) (q (w 0xebc1da801b13d2 0x8e44e3800d0776 0x8e41b940238336 0xb0e25e83668527) (w 0x592056c6fb0159 0xd8c12485b503de 0x5c430186050556 0x14ac2978909015a)))) (q (q (q (w 0x148c20a85750ad6 0x117422f84bd0792 0xd4c0ea82931092 0x440d836106ba) (w 0x2a4c4388a470bae 0x100443b846710f2 0x20940cd849d0d8a 0x56c40e80230dc2)) (q (w 0x6c4f48239138e 0x341dd83af076a 0x175c000881b00c2 0x6c4f48239138e) (w 0xd741da83af06c2 0x3c2011c00d0776 0x18634b86950d0a 0x13e40e540ad8dfa))) (q (q (w 0x1b4039883481e3 0x50415d845c82b7 0x13ac511419b856e 0x2a1c22541cb806a) (w 0x8e635e8a891476 0xa4e25f833f1389 0x2e1a019c03308c1 0x65a15dc52b080e)) (q (w 0x141c0074197886e 0xe2c4c442c58a2e 0xb7e0d4875c85ab 0xcfe35884f31095) (w 0x59a1a9c1af0935 0xcfa0b1c1631772 0x16541544167834e 0xaa6283845a834f))))) (q (q (q (q (w 0x8ca19fc43b08b5 0x272a0c5c5950316 0xa3c090845b005a 0x8ce0de850d0586) (w 0x121a161c7491811 0x12945fa435581f2 0xd76398875286b7 0x2521b1c4db08b5)) (q (w 0x298c227409584d6 0xdf2135c6e11462 0x2e443bb406180c2 0xdce134822886cf) (w 0x55c10585e11745 0x13a1bcc98f08c6 0x118c0ab837905ae 0x2e9c0ef4157931e))) (q (q (w 0x55e3bb81571302 0x1a0433f824506e5 0xf5418b42d785ca 0x7ae0f585b10b66) (w 0x59a18bc69b1851 0xa8406041678952 0x25620180948183 0x16602f80590ec1)) (q (w 0x17e21b84b30905 0x310a150c4370905 0x12c415043738656 0xde63028b588543) (w 0x300a07ac0f500cd 0x15aa1c3c63f0ab6 0x2aa1c9c531080e 0x90c04440ab80e2)))) (q (q (q (w 0x66629981988487 0x31a412b82dd158d 0x61a16ec6e10e4e 0x22c026808f0262) (w 0x31ba026c1b10206 0x9a458a408b8e82 0x23e375873912c2 0x1a1a02cc0590fe9)) (q (w 0x16e2098ca3b148e 0xf5c1bf41878b9e 0x1b2412740318062 0x14b42b98a61147e) (w 0xb9411b8136849f 0x8de0d489ae826f 0x2bc1d683f5063d 0x11dc134c281059a))) (q (q (w 0x17c45c480650d56 0xd6635b8358863f 0x27b2011c0231061 0x23521d1c49f095a) (w 0x27b21d3c8d3006a 0x2daa1d4c9dd006a 0x337c44885c303f6 0x206a1d7c5e70b2a)) (q (w 0x6bc51684c7156a 0x1a8c379830a876f 0x62e2f0818a8617 0x31a2034c0fb00d1) (w 0x7212bc44704ae 0xa94035401d893a 0x39636680e4854b 0x25a1aac43f06a9)))))))) (q (q (q (q (q (q (w 0x173414d40978942 0xeee35e89c88537 0xb5a1a2c4a10689 0x17d41424137826e) (w 0xaee1c282ba850b 0x2ba11cc36b0471 0x1af405640af8442 0x6161918184815b)) (q (w 0xb7209dc5cf0275 0x301405342d78bf2 0x18f40178890814f 0x26b42eb89a3075e) (w 0x3416982cb12f2 0xb764888001006a 0x91e1ee824702c5 0xabe3a486f1055d))) (q (q (w 0x1a8c5a3825b0b85 0xc8e007802284b7 0x165457e81e90401 0xb433482188403) (w 0x7a410083af0b62 0x2d6a1d7c59515fa 0xafc56a43bd881e 0x20a4544844b004e)) (q (w 0x10b45928c63195a 0x113a013c4eb091e 0x88c19043c18dc2 0xc8609589748447) (w 0xc86190872f11c5 0x16540f582011695 0xf1e0df88a0878b 0x287a190c5610641)))) (q (q (q (w 0x287a1e4c32105ba 0xb2c50f43d79906 0xf8e163897487bb 0x27f4292852d0671) (w 0xab219cc3d70792 0x304c2e38a230c5e 0x28fc5308b010706 0x17941e489fd091e)) (q (w 0x3aa156c33907ae 0x7bc0a54339882a 0xf8c4d341ef82ca 0xc40f2816287c7) (w 0x16541238cd30b62 0x18dc1cd856c8063 0x20045448a3f1052 0x18da0b1c52d091e))) (q (q (w 0x112c1cb839d151e 0x14b4247842d02c6 0x16540f5820082c7 0x172c2e78a0903cb) (w 0x285403584451436 0xf5c1f18baf02ae 0x81c1568826848f 0x2d415a81ad0ae6)) (q (w 0x54c03a829f117a 0x123c164832b11c6 0x91c1788a230a5a 0xf5c5d783e302ae) (w 0x2d64d383c913fa 0x6a450486bd02c5 0xbc482889109da 0xbc451180b5119e))))) (q (q (q (q (w 0x2ebc0ab806b048e 0xf244fe83d707c6 0x1ab45e440b5942a 0x2f520a9c8630526) (w 0x287a0b1c4390a02 0x91e1f18c831722 0xae593802b14e1 0x269c12384bf07b9)) (q (w 0xa4e0da8068848f 0x277c05a8ba713dd 0x91e6418a1f048e 0x12dc07c843f10e9) (w 0x91e12383e2855b 0xd6a12bc52d04ad 0x13d41be42f18356 0xa540ef435b8c1e))) (q (q (w 0xa0e1448282852b 0xd3a144c2e71221 0x112a173c19f0a66 0xcbc173439d879a) (w 0x6a4184822485cf 0x55c20d8978844b 0x12fc4bf82951306 0xf261b384b91302)) (q (w 0x28fc22583971601 0x15ac41488271512 0xa8c3574397885a 0x12c2e240bf817e) (w 0x63c0da8a4f0092 0x243406180bf0312 0x1ccc39689790902 0x16542d481eb06ba)))) (q (q (q (w 0x262c2e789850246 0x2a0c03586d30e8a 0xf244c8851d12ba 0x26044bf84eb085a) (w 0x1be44c384b9097e 0x12340ab82951306 0x20a41de404986ce 0x12602481de8097)) (q (w 0x1ae20383851621 0x2b72025c9550095 0x11ca05fc5270866 0x1bac3ab40c38d6e) (w 0x55e20385728247 0x1bf20c4c1ad1925 0x63e277856b0786 0x29e2024c04904b9))) (q (q (w 0xfa45a641df89be 0xa561c8880284bb 0xa8e2ca85df0c39 0x1ba414b833105c5) (w 0xcc63a78ada85c7 0x1221aec55b17c1 0x2d44ef436791ea 0x1b8457a43bd93de)) (q (w 0x62e31c818a8787 0xf26005803513b5 0x23da130cc8f04c1 0x28ba1e6c8f905ba) (w 0x91c47143d78a66 0x16c41bb862a87bb 0x69e2f08595034e 0x266a1f1c8c51331)))))) (q (q (q (q (w 0x16543a8866700ca 0x2e6405243e78bc2 0x70c4568235106e 0x8a415b8ab50112) (w 0xeb41fc840301be 0x171406a8265180e 0x36c34b8a290706 0x28fc53084cb1146)) (q (w 0x15cc1978827121e 0x26a4364852d000a 0x6ac565800903e2 0x18bc2b2848d125e) (w 0x268c20a88cd00ca 0x26641058a9902ee 0x178443184bf0962 0x12e40ce40898b2a))) (q (q (w 0x296431808904be 0x12e42ca89cd0a41 0x294431808904be 0x12d412f4089914e) (w 0x218c044899b0976 0x296488899a8113 0x12ec04485e10789 0x218c4cd84c1119a)) (q (w 0x3564cd876d014a 0x74c5d3889307c5 0x1241688303119a 0x16bc2d8836503d2) (w 0x123445289a90cce 0x18bc04489a710c6 0x17842ca80d500ca 0x2a8401840df914e)))) (q (q (w 0xdfc0e983d31052 0x178410084eb06ca 0x29240c8803082ef 0x334c58e860307b2) (w 0x202418188f102ee 0x266410084150092 0x13ac35c848d174e 0x218c0f580d5134e)) (q (w 0x268c2f085950112 0x802018c99701be 0xc41e541778bc2 0x37c0f581770092) (w 0x2244cb85e10b2a 0x63 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,67),(2,314470019017617729175188652064),(3,1769950938648330244),(4,139102516584605),(5,139102516093015),(6,163),(7,119860593524869),(8,9150296699128104280149),(9,80273342496889),(10,119860593524871),(11,940899719710024179782427050021),(12,119860593524883),(13,968354193227153521),(14,136354474958935),(17,131951194325124),(18,16643981337),(19,170160791926406762044994645076101789122588),(20,103366241140905),(21,972894629648212101),(23,99517480640669),(24,1121522215525097526),(25,990910679572848773),(26,16979255381),(28,9335097462316812542088),(30,572010482547023901),(31,6235476935654840655957),(32,8191327264454791602311),(36,1474612),(37,37782658542157599110438944),(38,36890438091371539232572340068531896455),(39,1139536064345866327),(40,1071984269831356622),(44,262470492037476332790977019913),(47,999917329072046233),(48,309517654655852345189890433106),(49,99135754568064470842941457),(50,1121527164670066785),(52,720663361822531719),(53,257520848090869002395166441480),(55,9445872500154771898583),(59,99136086627472197265522758),(60,7859114703555652665491),(62,6678482549341814923397),(63,9335065910730336477337),(64,1148555358832550047),(65,77380587588826833874542796),(66,626470203544961933733465890961),(67,1148540514217484342),(68,139104932896822),(69,1148557009375371469),(71,9445881522747390787746),(73,309519165702405850142901272593),(74,131402243891334),(75,15385147569556373119061),(78,15385147569556373078045),(79,314474553190431071833931874359),(81,11806425148020893155345),(82,11275075638),(83,34897321296803696484846055595743661010020081106975),(84,7674566190327676338225),(85,62870636635070971340005509),(86,940872212773717115899065598037),(87,8892375596303123865769),(88,1148555357825917087),(89,16644243576),(90,138546787311701),(91,14228070484),(92,1376296),(93,136904768757913),(94,1720444885033271351),(95,292183169117086185146678820896),(96,945858736420995219),(97,2535581006341135292624877187022916),(98,1121528813936672822),(100,34155881083313711586361373),(101,1148557009912258713),(102,1842034377115516977),(103,1139510223205376162),(104,1121515609998917656),(106,136904566374454),(107,12101960436988187967496),(108,2292184663456931943283924251574304),(110,15089828501747556081668),(112,86867257270295),(113,1121528813467279513),(114,12617996333166656675859),(115,99135754586078869486510085),(117,250093207855174735694440054864),(120,54708505568580830419918877),(121,85772108308513),(122,163420175329391131706479656964),(128,968373436358566035),(130,115761915767733925257584722),(131,2535603292888619861287167127601212),(132,69290796503428599239371169098795491410),(133,1121520012474843160),(134,8302007703608214364295),(136,14093884496544902553647),(137,534854476883373740126638669841),(140,933445177517486532621052477519),(145,9482775009797043257568),(148,38388006882171852031696951),(149,136904298537113),(150,1270082716897075218),(151,9335169515514951745656),(152,126035128867289459990233148),(153,136905371926582),(155,77380144830929270763659426),(156,76169300279688057769386131),(157,555404300916011507175164883964768922746946),(158,14362288214),(159,1062977070777671849),(160,118761551708365),(161,120960709206169),(162,13872496543863466139736),(164,2353017033360305989219557738840072),(165,815247201072857245),(166,2576175538829464527169595507990557),(167,103367511432038939214684179),(169,75263602223816746359529604),(171,12986944728738332008480),(172,837766848812695697),(173,7895967656007152246870),(174,1013428673951506582),(177,123709756711065),(178,77075699505508196780597405),(179,37783396506504936565219345),(180,77380144848943670346776751),(182,9335034403677772824780),(183,70124376020201682842656913),(184,1711436585126035516),(185,13171484235866900856912),(186,107602515472418330764795940),(187,9187509989582405181572),(188,1819512527667970077),(190,626470203840253977192719188125),(191,1693419988264484949),(192,34155733468828174500749334),(193,1139528917520195737),(194,484618917385840316845448570179879553908740),(195,1657386792662114321),(196,1585320401457315857),(197,1148554810352246910),(198,107603142224867673034735652),(199,7708187196958725059795520710180941),(202,51082724346521759719145496),(203,136903627808964),(204,106390158035981836895903769),(205,8597155632980245840053),(206,12080840758),(208,633898146676441614016524451974),(209,35062427820024499074736153),(211,76171514195260164309090468),(217,9335169517714511872120),(220,1148545463496663247),(226,9187550527472918298678),(227,106390084249003342497579037),(228,1324083581899038726),(229,9371513496330056687701),(230,1585320401323098129),(231,34156139369260889183813649),(232,13577312605487772336169),(233,126035128817741066922393660),(234,124804368744580),(236,309521885896220996390659399721),(237,9445872500154570547388),(238,9445881522749269713084),(239,20771459338869648335870904060812476462),(241,636377351706831180215142916232),(242,76171182117838040451162281),(245,76171182117838041390588037),(246,115154464377298079441371204),(247,77077470424465569800773789),(249,1026915284316102788),(250,9372081033455855206569),(251,9371662145907978174590),(255,124258706907271),(256,8560320691076280426628),(258,68010121088617062100770900),(261,1474712),(265,140204712927439),(269,1376311),(270,9408956492908697215096),(271,139104932864215),(273,9298019304594774147228),(274,4612194980717128253469),(275,2576175536713622981926657091674158),(276,102266259734690),(278,105016045453470),(279,76473708756679523212951740),(280,307042983687519092713074475045),(281,8302007727797671534745),(283,37783433390982036238041117),(284,126034354072506568855429156),(285,1153060604975915181),(286,124809335447621),(287,29961965646353279914393993900064471592527015772164),(288,8338860657709115572359),(289,918838238302544004),(291,16912687228),(293,13577312602188096593959),(294,86441664311034065799340054),(295,1022644862607760086704482541600),(296,1648379043718479921),(297,1139547609352544445),(298,14093884491595489370191),(299,115457101809206639528173615),(301,77078282337941878625108130),(302,56494340006368608151984496298453680132),(303,139102583947318),(304,7969961830873017262214),(305,117661570228358),(307,139648178307127),(308,5111763979158803083386220359024809),(309,314474553079768622890031177759),(316,4169450597801190039569),(318,9335137992516583030937),(321,1085469776657268881),(322,4132570614954423861292),(324,136905372737751),(326,14020097521899197399100),(327,118757994471559),(328,968366839288701063),(329,87421443252359),(330,631417732277289882541863747719),(332,8265145769249046364316),(333,13872496543863264813144),(336,1121518367436087494),(337,132506520559789),(338,6678482521300979605589),(339,8744783632613942902916),(340,986407079945846941),(341,37783470270965980770877486),(342,1148541614467260563),(343,140203907621083),(349,3579064714900919287830),(352,140204713124056),(353,9408924972660517634224),(354,995412629462950021),(358,132504440135849),(362,1013428677844287695),(363,63473212974270073294717581424648011837),(366,123703179010133),(367,2454463750953809599533818548191261),(368,3449173),(369,15385156547615750807578),(371,38387896309796549945917471),(372,127243907112951499488690244),(373,140754200207513),(375,968373436022988947),(376,12987070831176964505625),(377,10200989737),(379,9150287688079015387221),(382,1720444885033213983),(383,1117024664285020265),(389,9408970008653234249890),(390,12987016787982040104977),(391,19275915559573569943653939897115901988),(393,77380661380295180246335647),(395,115154464449364470646071364),(397,15348127970173423124560),(398,12986944725439058542621),(399,2810232856300132921614409684774733823568224353),(400,138555177050236),(401,8855419053362740609158),(408,76473450434700799750308045),(409,433311053604868139712348897324),(410,309519165702428384635591819296),(411,115465033918149040544342047),(412,279804977834532950761930399826),(414,14647106643980540108804),(415,120960776315027),(416,125352446697526),(417,4686035998007800537158),(418,4612194980717128228934),(419,131949516365878),(422,1153060608667254907),(423,2576168112700238546999185020272672),(425,8191345248066774179987),(426,972895730300821651),(427,4612194980717128302677),(428,14020088505353087230043),(429,37783433323423093421129805),(430,9408956492909435781240),(431,896305396087570564),(432,950348591616016516),(433,118761551708253),(435,140204578144308),(438,9187487472685860331672),(440,8818588598565325815944),(441,1720444884832075831),(442,6653437518338680291284817728274438),(444,111225787599528250737033257),(445,77380144857966262831538351),(446,309521886043794948981678317650),(448,125358017388676),(451,1148557009375387855),(452,1648386740299874350),(454,8302007728900203028615),(457,12987079838376689074255),(458,140204713124009),(459,19275935832078444355221708115712540727),(462,56496895906931820138517072593331855442),(465,136353803870233),(467,1139528367697231896),(468,1139547059529613432),(469,15053020595190753755202),(471,623994626140784131033215082658),(473,38387564173824881884545094),(474,932334193106534532),(475,524943402849005674570034913364),(476,77078319244940828349309135),(477,13134550210374361849892),(478,138552828133500),(480,14020097521898996146268),(481,314474553264303625318252920892),(483,1013428674756812945),(484,1139542655241158743),(486,8301998720048258031644),(488,1603343596529541197),(491,115457101809206639527968799),(493,9187564012436163182725),(494,16912449560),(496,13577312604388730724423),(498,9335137996365679403184),(499,9482747982700982607926),(500,32039670540121858879045636),(501,70125593671962976278880422),(502,15237582624165078949967),(503,15033376864),(504,1148554809345171625),(511,702645110458204181),(518,12987070831177568550941),(521,107599010140684363212816420),(525,4686035998007800537143),(531,2495028564418346339810553052266518),(550,12544200349672429617172),(553,309517654471344368206515503124),(554,2352999702199755993894608833871892),(556,1148557009039925461),(563,3481969),(566,12617996333166656798742),(571,815249400767201437),(573,972885831676248197),(574,12617969311018801094663),(575,279807395833728110513388732462),(576,29319845722928921511911455),(586,136349643374647),(611,761196308627398791),(615,945824577910340334819348168748),(616,1148549309438312606),(617,1013428673683005576),(618,3969690555134157295794631275832246199942234148),(635,37726427264749282296679796433267189246678419357740),(638,139100368904339),(644,9335169515514481582200),(648,9150301217023463555192),(653,1071980970558218406),(655,139104932864213),(656,1376408),(660,119688342092277903713206338),(666,123709487833241),(667,972863841443651720),(670,1085469776657326242),(680,51081285320315832734769237),(688,1843241),(691,139100368961693),(699,9335178524913900683425),(702,1657393389933207569),(703,3547457),(705,1013396238090027144),(709,15975389308679251820561),(710,77380144799408473029337248),(720,107598714970261185723138084),(724,136905171443809),(733,77380661366793178665238679),(734,62870599741582824055120008),(750,1085495068713148582),(786,107603142224867673034489892),(794,1648379043718479918),(806,118211795779737),(824,99136086640987944151203908),(825,139649252048951),(827,4612194980717128228900),(861,1135039063399170237),(867,16644751479),(898,2535603290470878943056945564057636),(940,1751936540138848260),(941,1148548761762881695),(942,2454463750953809599533818548191264),(944,1787965337157812228),(946,1823994134176776196),(948,1842008532686258180),(950,16712081633),(952,1032474637598514425730978979908),(954,1148536666665402575),(957,1044959372793684103),(958,3547409),(969,119687567288493311217205314),(971,8117414164280642871441),(972,3547421),(973,14093884482799195054142),(974,117661972242521),(976,3547423),(977,3219749),(981,3252519),(985,106390084249006641569767455),(986,14499618272979467206722),(988,1842030525603495980),(990,14794766178158820032578),(991,130857454813319),(992,107598678076773038304280653),(1005,38388006850629059836379167),(1008,1765458338164301830),(1009,3252551),(1013,3481929),(1014,3514697),(1015,8191327264454925795460),(1016,126035018123768025208995866),(1030,16643981353),(1032,12148162733),(1041,972895727750684819),(1042,1143994578694602878),(1047,37783433377473435774976036),(1051,80273342496822),(1052,684627416702812184),(1056,3449189),(1066,38387896309796549677416479),(1073,16711983320),(1076,240186967199489082207850774559),(1078,972895731106128007),(1081,37783396443447944108728380),(1086,1117012568181407864),(1090,7969957318475283374213),(1095,11806488197315359408159),(1099,136905372639385),(1103,725163654659670032),(1107,17181909221),(1122,14093884498193632993367),(1134,2353026940507877405001654595010628),(1140,9372081033455855272160),(1141,77380587588826834210062549),(1160,1843368),(1161,689133764974657566),(1171,12544240887017348177940),(1173,125906229469331),(1174,17114800369),(1178,125358553636981),(1183,8892393620595224207441),(1184,959366236768223379),(1191,17046167583),(1202,2393564522011669845528404686012438),(1206,716156463458951304),(1213,126035128795223068785541180),(1214,1080989263015518262),(1225,1445725307562287135),(1226,1026907584580100126),(1238,125352446599222),(1241,16711491673),(1244,138553766912117),(1246,279805884528888652334325039112),(1247,77380144799411771899838671),(1248,103065538353158300222816316),(1249,36574359997423613681319968),(1251,1116972980930379896),(1254,77682819084263437972709545),(1260,72846082459332233862955144),(1281,1144031963700273247),(1287,125358822826131),(1299,1008923978503233625),(1300,103367843486943064869191750),(1302,103366241099909),(1303,14093884498194169839678),(1308,1720444882952806462),(1309,3416421),(1311,3383639),(1314,1139534415213011097),(1315,3416445),(1317,2535603292888878138225496202870864),(1318,309521885785522518650746675232),(1320,130857454428326),(1321,131956697145449),(1322,1148545461617287334),(1323,12617996333166656643094),(1324,9445872506202152960213),(1328,3383679),(1329,3137917),(1330,38388006981251043833643039),(1331,12618104422856248696854),(1332,977398225181523992),(1333,12617964806318856790047),(1336,14161453220),(1338,633901471333153050184327233708),(1340,277332120402534598015944507438),(1341,1148557009375428796),(1342,1720444882952609847),(1343,3137889),(1344,63145550647122476797166260155119534116),(1345,17181909161),(1348,3416405),(1353,3514721),(1354,11843246595068828188704),(1355,240188780625111996147993804832),(1357,2292179711696774792755625400336416),(1358,1153061709319864508),(1359,1720444884831944759),(1363,10773132750418941878293),(1369,262470492037476332793191841836),(1370,12617949331),(1371,15348127969073642995744),(1372,9445872513898734067869),(1374,1139529467276443805),(1375,9445872508950931939516),(1380,3514709),(1381,140204713124072),(1382,9335178533710866424028),(1385,3449209),(1390,2393564522011669832017055712854048),(1395,124809335447748),(1396,7969808689242353901701),(1397,761195758468882577),(1398,1139534415280120018),(1403,116554742833206),(1406,125907236200617),(1410,12986944725439730024479),(1411,3449175),(1413,3449161),(1414,257520848090868998546137546760),(1417,1080989263283986486),(1418,1153061709319880926),(1425,1139514621721690274),(1427,972894631594369157),(1434,9445818464106941382829),(1436,2535603292888472287334577115463712),(1437,54708505568580830420017237),(1438,59156568563266547544185103954687098884),(1439,14020088513050675290157),(1440,12148162621),(1441,1720444884563640379),(1442,99136086640987944151187464),(1443,1148555905367113890),(1445,1474585),(1446,12544240884268300673106),(1447,3121493),(1448,111225861386504544165945392),(1450,2031657),(1451,125350030385206),(1454,257520848017082022251299340296),(1455,1376281),(1461,851279847053607069),(1466,139104932995304),(1467,34155881083315910609518624),(1468,12147204133),(1469,8458230324885248585012813404741700),(1472,14093884496545103724606),(1473,702614874425565238),(1475,240188780625143531241661005846),(1476,136904768676053),(1477,1711436585663037499),(1478,13577312604388730732561),(1479,240186967199489090452979965974),(1480,16711876777),(1481,138548934582326),(1483,38388006855147505353941023),(1485,136904768675993),(1488,2535603292889062655211326757535792),(1489,136904768659609),(1491,136903627448473),(1492,124807187701924),(1497,99136086640982995006267400),(1501,15235195044),(1503,725163659088871452),(1505,1153061709118578878),(1510,14093884494344469831742),(1513,1139540462862303411),(1514,1013430876733325465),(1515,2576175540340474259280834415018016),(1516,314472436869243447634991497248),(1517,102762974748767778006278212),(1518,1080994217999442092),(1528,115758115495227372037423126),(1531,14020097521898996146236),(1532,1711436585663029340),(1534,14093884496544902029359),(1539,1139542110049312935),(1541,119688268305299409180672066),(1542,108312969494662),(1544,77078319285482020820205758),(1545,1148550411701502118),(1553,1148557009375109293),(1554,1148548762098712766),(1557,8412697201091874013390),(1559,1026939476592181380),(1566,631425893485965129097560735903),(1570,15385039471619571621970),(1573,25922400381555906636859060522133921846),(1574,111225787599528250737033264),(1576,8560289167529297100950),(1577,1134960438653132854),(1580,8458074323888559693652228924153924),(1587,810731501515096085),(1589,10201538614),(1590,8117490733720645378193),(1592,1245305),(1594,17046683769),(1595,13134644787616005505101),(1598,130307430326404),(1601,16912449657),(1603,102762421323925919113617413),(1604,1148554810150944994),(1607,108314513285254),(1612,16980582641),(1615,139104932864153),(1616,1139534415280120004),(1625,972865490711093381),(1630,972864941223780502),(1636,2292184663456931934276724996833312),(1640,720660063086321797),(1647,125906699329705),(1651,1153061709118578910),(1653,1148536116774953113),(1655,14020097521899197399069),(1673,761195758468907153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2737993 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199c2d881e91695 0x1942b280890ea6 0x23342f0859501aa 0x37e4318031097e) (w 0x218c01884bf0339 0x16c412281a68387 0xfc40e181e90052 0x17842ca80df125a)) (q (w 0xc645380310112 0x12401882cf12bd 0x69e5af88cc81bf 0x70e01888630972) (w 0xf9c46281050b5d 0x18bc431848d0266 0x17842ca80d500ca 0x10b404489a70d72))) (q (q (w 0x42442e4105914e 0x17645d081d10c06 0x4144d18277082a 0x1943178863091a) (w 0x257c2f0859501aa 0x2244d386b90062 0x70c4cc8997085a 0x41425f8520820b)) (q (w 0x243a082c03110c6 0x6a40cf88f103de 0x24bc20a85d91992 0x268c13b8647091a) (w 0x41437089a90316 0x18bc06f803112be 0x269c06a859500ca 0x37e2f088630112)))) (q (q (q (w 0x13ac4cb84bf034d 0x2244d3886301be 0x27f2018c03101aa 0x173c4de40898642) (w 0x884185808081ab 0x2e1c4788525005e 0x23340d58415044a 0xe0c2468031133a)) (q (w 0x266c4d389a30bd2 0x265a06fc999001a 0x17a45d18105868a 0x412084c031133a) (w 0x42406f41058962 0x266c4d38383020a 0x37e018899d1346 0x123406f8181121d))) (q (q (w 0x269c1c181051332 0xc44ce89a31336 0x37e2f486d70ea6 0xbc084c1fb14a9) (w 0x60411288f08303 0x269c018899d091a 0x6062f489a31336 0x17a436b80df0ea6)) (q (w 0x249c5a780ac81bf 0x123425c8c670b9e 0x173c03040ad8c0a 0x266421680618c0a) (w 0xcd2056c48d015a 0x2e8c46683030356 0x26742f480ad132e 0x2b6024848d0062))))) (q (q (q (q (w 0x13ac4cb8ba30339 0x269c2f480df015a 0x2662056c9a31336 0x2e8c25c8997007e) (w 0x2b9a06fc48d133e 0x30c04383650a2e 0xcec18585910e7a 0xbc11083f10c8e)) (q (w 0x4144cc84c501c2 0x23345a581810706 0x173c11288f101be 0xc44ce85e9001a) (w 0x269c4cd848d1346 0x21e2f488e9015a 0x18bc2e381fb019d 0x1ee2067c65d015b))) (q (q (w 0x9c4329813b1686 0x362070c6090d92 0xc06780e1015a 0xfb453085cf133e) (w 0x15cc4168467104e 0x162056c4150a5a 0xecc06a80bf07a2 0x53c1f688291476)) (q (w 0x10542b98827147e 0x11b202cc6c90a5a 0xda427083ab01ba 0xe0c073839f00b2) (w 0x28fc1f68b0b015a 0x14b42b988271056 0x2b2c00489a911e2 0x34231820b04be)))) (q (q (q (w 0x173c4cf80030bd2 0x268c20a8031133a 0x6a02cc8cd0356 0x2b627e8319145a) (w 0x2fe3bd86ab0565 0x23c40ce8319015a 0x265c35e836b0346 0x233402c89990962)) (q (w 0x21c2e7841501be 0xc44ce85e91336 0x266202cc48d1346 0x12ec25a89970aa2) (w 0x26744cf848d00b2 0x1665c889a30062 0xe0c292842b0905 0x13ac1a2835700c2))) (q (q (w 0xc4a780a6810f 0x1f4c51d87d114c2 0x33e2758060814f 0x18206ac05916bd) (w 0x2d421684eb091e 0x294018899d006a 0x2442052c9a300b2 0xcb423f40dd80b2)) (q (w 0x298451c8255064a 0xe0c03b88dd0fca 0x3f424284870a4a 0x1a6c2178855121e) (w 0x1af400186910d2e 0x3f44874077882a 0x6440cf811b01c3 0x39e3f5882d0ae6)))))) (q (q (q (q (q (w 0x18c02a85371155 0x4162e88063968a 0x149429980e10909 0x324478810501ce) (w 0x1de20a85d100ee 0x14cc48780fd1979 0x384073806281c3 0x1dc21580c911e2)) (q (w 0x21c4d380cb1352 0x3744cd8af7082a 0x2944cc84b916ae 0x174422280d5119a) (w 0x26744d1805912be 0x1dd43a940638062 0x1de21b8183058a 0x17441608379134d))) (q (q (w 0x66c01e8048810f 0x26a41e089a704a6 0x119c03b88f1010e 0x15c4414882d148e) (w 0x116c09084db0322 0x3f441b890f164e 0xc44ce80ff01f2 0x266c20a805912be)) (q (w 0xbac25f8ba31346 0xf60318997086e 0x65a052c437185d 0x12fc01880a508f6) (w 0x23c404e885c8197 0x16dc03b8087038a 0x14cc15084db1352 0x294487852508b6)))) (q (q (q (w 0x10dc06580fd007a 0x1644af8031133a 0x2e8c4d1899b082a 0x18c4cb82eb097e) (w 0x4840da88aa807b 0xd94593888504f2 0xca03bc45d185e 0xad41598ae902c2)) (q (w 0x89402488f102a6 0x181403b86ad059e 0x26640278497134e 0xc44ce84bf007a) (w 0x268c4cd805912be 0x1640d38063132e 0xd447c403d81ba 0x1a34213405991ee))) (q (q (w 0x3aa031c4f3046e 0x8e418d40778942 0x291c54040878942 0x27630286b71476) (w 0x29635c86b713a9 0x32e4cd876d0079 0x356216852d00ed 0x16c3f587e306e9)) (q (w 0x52440385310a52 0x1adc1ad844b00ee 0x354370836b0baa 0x2e6c179405b89d6) (w 0x37621680779332 0x1dc364852d099d 0x16c400840714c2 0x1b840ec80dd0896))))) (q (q (q (q (w 0xc01e85e50c9e 0x2bdc2ea86b7133e 0x265c1b580cb09d6 0xf40998031133a) (w 0x1de44b88cc80b7 0x2d7a035c49700d5 0x16c01e80770406 0x3541cd834280b7)) (q (w 0x2e6c36d899901be 0x4cc5d1899709d6 0x32c01e85e5119a 0x16c4af8031133a) (w 0x15bc52681de80ef 0x1b244628257049e 0x220453086e10a5a 0x20da06ac88b1526))) (q (q (w 0xdc14581b10156 0xfa4455890f0202 0x6641c983ff080a 0xbc45a68c87039a) (w 0x13ac1b5804b089a 0x3544cc8b89132e 0x221c44582e11526 0x12ac087899f0006)) (q (w 0x4cc16880490356 0x2fc41b40378c9e 0x1c0417a8a2d156a 0x1adc5c4899709d6) (w 0x4cc16880490dc2 0x16c4af8077006e 0x17940658031133a 0x18f418f4037807a)))) (q (q (q (w 0x23c4055c02f0442 0x2664262852d046e 0xb440248b91006e 0x159401e81330dc2) (w 0x267435b86f9125e 0x43c02d895f0062 0x31406580770956 0x282a018c03d0bca)) (q (w 0x2874067803783ca 0x10b401a80b5088a 0x79c0fb8d12807b 0x22fc14580750432) (w 0x248c5448829039a 0xebc5058481169a 0x15940e584c5007a 0xd4222895b0062))) (q (q (w 0x17a44f8848d085a 0x28742e78036807b 0xa9401e89ff0ea2 0xd42228a170dae) (w 0x12201bc9f10bd2 0xc401b803d857e 0x16e15f8030806f 0xdc36d40778092)) (q (w 0xde01886730bd2 0x19ca05fc2c90061 0xde01b8031174e 0xde01b80bf11c9) (w 0x2bf44e6802d03c5 0x17842ca86d70402 0x17a45d18266805b 0xdc4f0803112ee))))))) (q (q (q (q (q (q (w 0x30aa01bc031058e 0x2eec1f840bf85aa 0x9fc1f540c5805e 0xc2c0fd81090162) (w 0x3406281e1005e 0x1aac1f840b18bd2 0x5da065c02f0566 0x33e2f4859503d6)) (q (w 0x1f457584c70045 0x22e448e8901113e 0x4b4069815480fb 0x11c43c880e9067a) (w 0x149c3c9839b0f7a 0x15d418e87010a56 0x1f40d48309081a 0x222c51f882b039a))) (q (q (w 0x200456482e10f32 0x33c5028b4d1016 0x120401f805b0092 0x2a0c3a28a0d11be) (w 0x123c21686b909d6 0xc43668003088a 0x2e8c4ed407d8df2 0x1f449680d591be)) (q (w 0x3cc0e3407d8bd2 0x136c11e40dd9182 0xbd41c181710186 0x230423b80cb0212) (w 0x164430282250b9e 0x16a464488d90d56 0x4fa061c5e9001a 0x8940b888d90c06)))) (q (q (q (w 0xa446082f509e6 0x17a40618647005e 0x23642be889c8187 0x31446181e90162) (w 0x119c54980dd160a 0x12406188891116 0x118c24b841500b6 0x15940fa40b191a6)) (q (w 0x235405886f90c9e 0x12ec46b85e91712 0x13da058c8d31722 0x28e42c886850f82) (w 0x29840328a9f0f36 0x9d431786531476 0x2a5c0028829104e 0xdc296832b0ae6))) (q (q (w 0xf74004873f01e6 0xc20a85cf0162 0x2e2446a88db0062 0x235c2468a830bd2) (w 0x30e4698b910976 0x1adc11b80ab1181 0xdc1ee852d0dc2 0x30c46f874516ea)) (q (w 0x235454188c70b2e 0x235c24685e91712 0x2ae4698b910976 0x16c4333870f0d75) (w 0x2bf40f48cdf06ee 0x2ac46c85950b52 0x12ec46b8a830bd2 0xc401e88d31722))))) (q (q (q (q (w 0x15413782168157 0x1f9c42e83a50cca 0xe0c5a081d7013a 0x7ec08486ab1776) (w 0x1d4c47b802f07e2 0x105430285cf044a 0x2e4424686f90c9e 0x12405d89d30dae)) (q (w 0x18f413440c38bd2 0x8dc47b802f0442 0x1f401b86e10a5a 0x275405280c301aa) (w 0x344231848d0df2 0x234c05d89d31722 0x2962f4805b0092 0x3405283af019d))) (q (q (w 0x16c02485e90df2 0x7ec35585dc814b 0x237c460802f0566 0x2ac05882f50612) (w 0x16c02480a51746 0x1a142cf40a58bd2 0x1e6c54f81d708fe 0x28ec53085911752)) (q (w 0x18c4414882700ca 0x142b9862f0c66 0x173c46080f305f2 0xcac29688d9082a) (w 0x235c66f88df0012 0xbd43a5820b006e 0x235439f848d0976 0x2a0c5c880ab11c6)))) (q (q (q (w 0xc40018ba31712 0x8fa055c0a50bd2 0x28a42ce839906de 0x28e42e7847f0d0a) (w 0x3943cd8a9f14fa 0x298458589d50b22 0x16a40328a3b147e 0x18c441488271056)) (q (w 0x142b9862f0c66 0xcac20a89d70006 0xeda032c52d0062 0x245402c803d0632) (w 0x344032819f0352 0x35401b89d3091a 0xe5464f8b91174e 0x2ac46989df1932))) (q (q (w 0x1962f48031014a 0x2962f480bb0215 0xed2055c6b9020d 0xb341ed83fb06a6) (w 0xbc26381fb015e 0x136c27c88fb177e 0xba057c9190bd2 0xc2411388fb0492)) (q (w 0xd6c05781290156 0x12341d78b9713e6 0x1b8402d80491722 0x278c216892d006e) (w 0x2944fa88d713f2 0x11142f480310006 0x29637c800d00ca 0x2be4fa855100c9)))))) (q (q (q (q (q (w 0x2bc4f980cf0079 0x278c03284450062 0x26cc052864f0df2 0x23542a888d8815f) (w 0x2ec067848d11b6 0x11142f480771722 0x29432786f900ca 0x4ac4f140a5815e)) (q (w 0x2940448035074e 0x562052c065088a 0x79c15a8219053a 0x344c03480f70046) (w 0x22dc034c075036a 0x2a4c03081cd1236 0x2be21684eb1116 0x23f40d48a9506a1))) (q (q (w 0x204155802f064e 0xe5c48d85250a56 0x1b7c302865b0cb2 0x2fe43808171007e) (w 0x24b403e80cf015e 0x1114001809f006e 0x120435c86f9001a 0x1942758031085a)) (q (w 0x2e44246805b0092 0x23f201fc5e9014a 0x1f406780610196 0xc420d8037125a) (w 0x13ac37c848d088a 0xbd41848065085a 0x2e4402d8049007e 0x5bc459403f814a)))) (q (q (q (w 0x8940e781d711f2 0x279430285cf0cee 0x123422289eb019e 0x16e2f484eb0df2) (w 0x8640f389131a25 0x245c2f480750516 0x14c4199802880fb 0xd3c17a830705f6)) (q (w 0x105c59c804b17b2 0xb9c03e88b3035a 0x279436586e10656 0x16c49683af006e) (w 0x13ac01f89e700ee 0xc400186f90d72 0x3403284450bd2 0xfe5c8848d014a))) (q (q (w 0xe601c892b02b5 0x2d7427e84ed00b1 0xd4222805502b6 0xec544825c8097) (w 0x20a4303863100ba 0x2ddc54d8cc916ba 0xdac2e78415039a 0x294202dc27b035a)) (q (w 0xbc15981fb06e2 0x16c27680590632 0x279c22281ad0096 0x27941b585cf082a) (w 0x162025c0350072 0x111426d84ed010a 0x1a4501808680ef 0x173c20a856703ae))))) (q (q (q (q (w 0xd44f5803913ca 0xec07a406980ee 0x2d7422a8431003e 0x6a403ec0c916ee) (w 0x22cc03b806900b2 0x1af42e7836b0096 0x1114101803913ca 0xf401a89eb082a)) (q (w 0xef41ca8c99006e 0xc5c8848d007e 0x19422285e90062 0x9a01cc0a5001a) (w 0xc296809f0696 0x9e27586b90d9a 0x194222856506d9 0x24fa01cc039014a))) (q (q (w 0xdcc14585750c06 0x1b8444e834b06fa 0x222c01b81cd051a 0x2b244968a611052) (w 0x2d3446f88011512 0x236435e803100c2 0x1942758445005a 0x2e6c5c884b511ae)) (q (w 0x314201fc0390bd2 0x20e41c8810303fa 0xd3c0808a2d0a4a 0xbd4184834b1182) (w 0x372025c2e71186 0x19ec1248405005e 0x22743178a790516 0x224c1c981cd06e6)))) (q (q (q (w 0xcac02581d31052 0x183c46f892d006e 0xc400186030c0a 0xb446c836b11b6) (w 0x12d446b84eb088a 0xe42f48b9b1722 0xfc21786970d22 0x65410c402f80ca)) (q (w 0x2eec145829f0ef6 0x75c44e88df056a 0x16742d281cd0b9e 0x221c44588411526) (w 0x1a5c34d802f0dfa 0x23641b586bd007e 0x1942758445005a 0x2e6c5c884b511ae))) (q (q (w 0x1f82017c0390bd2 0x14c400f803b000e 0xd3c5ae84550862 0x230407980c916ee) (w 0xb9c4618291015a 0xdac35e84630006 0xcac36585cf082a 0xdc02d889d0062)) (q (w 0x238c64c88df1596 0x111401688d9005e 0x2e4425a88d711b6 0xe42f48b9b00ca) (w 0x230c1c8804c800f 0x14942998055015a 0x32419c81491182 0x16c44e80070d2e)))))))) (q (q (q (q (q (q (q (w 0xdac35e88db001a 0x235c20a8acb006e 0x237c2e78b91096a 0x236401788e31932) (w 0x2e6c0328445005a 0xeea003c0390bd2 0x1c6c0eb860302e6 0x1a8c2c88ba90c5e)) (q (w 0xe440fe877b0b8e 0x13b44608319015a 0x10542e7800709b6 0xbc4718c9911be) (w 0x12d401688d711b2 0x11142f48b911736 0xc401e803900ca 0x3fc01140079366))) (q (q (w 0x18141b58130803f 0x6400d816c805b 0x143c285800f002a 0x7e00f87ee8037) (w 0x1fba017c2610091 0xaa200fc01f01f2 0x5c04e40378872 0x5e52386050262)) (q (w 0x74a01cc2b30091 0xee2758b7b05ea 0xb2401880070435 0xcc53840078062) (w 0x54191403188b6 0xc5c03040338032 0xf630286bd0782 0x1f9c20483e1073d)))) (q (q (q (w 0x18c4002403f90ba 0xb45bc84128097 0xb62e7836b1476 0x136322855b1629) (w 0xf61b585cf0079 0x149c26f86e31495 0x149c270896480b7 0x141428a803280cb)) (q (w 0x1de13d888e80d3 0xcc2041c3b10105 0xdec39b40858842 0x14ac0ab409d8c82) (w 0x2b614f8048814b 0x122057c4230409 0x78402440b1862a 0x30e15880488177))) (q (q (w 0x122062c2b50091 0x79c02440cb856e 0x34614e8048819f 0x12206ac3110091) (w 0xc6402440dd83d2 0x38655c804881bf 0x122072cb6b0091 0x204402440e78476)) (q (w 0x3ce591804881d7 0x12207acbbb0091 0x308c02441018202 0x41660380488207) (w 0x122083c4770091 0x323c024410999be 0x4a617780488217 0x122095c9410091))))) (q (q (q (q (w 0x30f4024412d9676 0x4ce0b280488263 0x12209dcab50091 0x52c024407f80fe) (w 0x5262b38048827f 0x122004c0090091 0x13f402440298052 0x53e5a080488297)) (q (w 0x1220a9ca710091 0x3c4024402b8056 0x556151804881e3 0x12201dc03b0091) (w 0xb402440318062 0x12600389dc805b 0x55e4f680111441 0x48e39e81230e75))) (q (q (w 0x56e00580351229 0x32a0b2c6ad0071 0x1e5c099416d83ae 0x12f4119416f81ca) (w 0x142c1c383a882e7 0x1a5c11b41778366 0x1acc0a241818d12 0x1bc42ab8734828b)) (q (w 0x2d601a80b48307 0x240a0c5c1bf1965 0x6cc2c74195879a 0x1c4f641978b1a) (w 0x66e21d8c2e8333 0x1e20cec0df0071 0x4f40cc4079815a 0x69e0c782d68347)))) (q (q (q (w 0x120d5c6b10df9 0x24402941b3882a 0x9e01380b48123 0x2afa00dc5030035) (w 0x151443e41c38a1e 0x71e64f83a6838b 0xea20e5c51f0592 0x74e0e581d18596)) (q (w 0x2f5446a800b11c1 0x74c28587190d4a 0x7420e5c2c90396 0x2f520e8c1cb0e9a) (w 0x27b20e9c0390d5a 0x2c24a41d98596 0x74428581d303b2 0x23820e5c1cb0e9a))) (q (q (w 0x28620e8c3a70a3e 0x1620ecc9db0a3e 0x7420efc9030a3e 0x32ca0f0cc710592) (w 0x6c12180830b02 0x107c21180af0792 0x23405085bd13b2 0x56c458807502b2)) (q (w 0x3cc06f80d50016 0x12f41e3401b806a 0x22c2041c8bb0752 0x20c28f84c1078e) (w 0x6440c981a50036 0x147c458401b806a 0x4341b040a18106 0x2f54018891f067e)))))) (q (q (q (q (q (w 0x2be285851f097a 0x4360578c9f0751 0x32820acc74311d5 0x12f41f280310702) (w 0x173c02481d90a16 0x14f40ec415b8b96 0x28820adc5cf02b6 0x12428f84bd02b2)) (q (w 0x1f4451f8a61066e 0xd4165832906a2 0x327c57683a882b3 0x9ec0ac415382a6) (w 0x566165803503b2 0x142c6508c7d14b1 0x5643a780e30752 0xf1c0508153019e))) (q (q (w 0xbd400d82cb021a 0x78400681a3006a 0x13041d4401b8396 0x784165801b097a) (w 0x16400581de8037 0x72c06f81a30036 0x9f40be401b857e 0x6f428984bd08b6)) (q (w 0x127c0e383a880b3 0x28600d89d10f3a 0x238418080591205 0x16447c40e385ea) (w 0x38c24e88d50602 0xbd40ed874d0746 0x127446a4059891a 0xe8c02c81d303a2)))) (q (q (q (w 0x28428581db0e9a 0x16617a801b091a 0x28601a84a70331 0x2844e8851f13d9) (w 0x1da071c13d0036 0x288450c853f014e 0x1a940eb8459159a 0x32840c9808318fa)) (q (w 0xc45ea81df02a6 0x142c03f80af0a3e 0x2be15f80ae814f 0x2864342899300ed) (w 0x116456680a71442 0x31f4352815b034a 0x35404181df1942 0x74c03f803117aa))) (q (q (w 0x16424680af057e 0x142c00686cd0142 0x38c24e851f140e 0x127405080490036) (w 0x127c0e8801b01c6 0x244400d80e3093a 0x16603a804e8037 0xafc06580cf009d)) (q (w 0x32a027c3a913da 0x7fc4e34077857e 0xe4014813b0d56 0x13c15f807703e6) (w 0x188430c8713070e 0x4bc14c8ce68053 0x1c340bb80290a12 0x2e2014c3d90e16))))) (q (q (q (q (w 0x13e2e585d50ef6 0x1de38b8bdd0e31 0xbf203fc41b0169 0x512041cbf714c6) (w 0x31c447040a1893a 0x2be6298996814f 0x1c50f84eb0091 0x4365c1899681c7)) (q (w 0x51600382f70091 0xd64f0803513e1 0x1a3434881ed0355 0xb744cc41538d6a) (w 0x6620acc99b132e 0x10645c6415b8d9e 0x5f65f8872682ef 0x2e20c8c13d13d9))) (q (q (w 0x1aac01c41ab8432 0x37606e80b8838f 0x11520e5c0ad0189 0x1af4250836b082e) (w 0x3e407f89c683a3 0x13e027823883a7 0x4740228165090d 0xa454e404581fe)) (q (w 0xa6123874114f6 0x18920b2c0450331 0x136c375871b1476 0x15cc04382471052) (w 0x286417f841506ae 0x21e503836b0d7a 0x13ac3d9804f1051 0x26940eb80870052)))) (q (q (q (w 0x42406581c7140e 0x247c0cf880d0172 0x122a014c5250aba 0x3fc01c86ad0722) (w 0x12cc4fd89dd0052 0x6640b2848d096e 0x13e35380388053 0x21e23182dd02ad)) (q (w 0x2e2036c06d0171 0x141400a4109842a 0x6cc50c41578a2a 0x67c47341659442) (w 0xb7445841998352 0x70a0d9c8b31176 0x1bac0ee41c38e9e 0x2664005825e83b3))) (q (q (w 0x43e0878c7083b7 0x2820eec1bb19a1 0x125c15d40a18d8a 0x78635b8b3e83bf) (w 0x7a0f1c6c904ad 0x125c052401f801a 0x7960038c10814b 0x53a064c4a10191)) (q (w 0x17d453c414f8606 0x1ae295806a83cf 0x5ba091c0070245 0x17c405c416f8362) (w 0x7a614380b88363 0x2e205dc0bb0171 0x178c05c41eb8bde 0x7be2f380b883db))))))) (q (q (q (q (q (q (w 0x2e20f8c28b0171 0x9fc05c41f38502 0x7de10680b883eb 0x2e203ac0750171) (w 0x1c405c407380e6 0x33e06780b880e3 0x2e20fcc1f90171 0x7f405c41fb83f6)) (q (w 0x7fe10780b883fb 0x2e2100c2070171 0x84405c42038412 0x2e610b80b8840b) (w 0xc3a0d8c1b10dad 0xdac2e9868f0d22 0x81e25186b1025a 0x271a104c9c10895))) (q (q (w 0x27a009c013000e 0xd7c2e0409f8612 0x7540118639001a 0x8e01181ef104a) (w 0x48e19d86470245 0x7560f481f30451 0x4a0e2c54b0389 0xbf44d3420b80da)) (q (w 0x1404019420d83b6 0x3ec07b80128067 0x30609a80c081ef 0x3ee1f7800713f5) (w 0x70209ac3ef13f5 0x83e08e811b00ea 0x32a108c1f10355 0x3740624215819e)))) (q (q (q (w 0x48210bca0f015a 0x7a40d5421980e6 0x7fc0e5801283d3 0x8420ffc06d00e6) (w 0xf3c04e407180e2 0x187c0ec871501e6 0x2ec0d5409d8dd6 0x10e0fc80430452)) (q (w 0x7660f781fb0bb9 0x3c00a80190025 0x562878503001f 0x23a00cc54b137d) (w 0x34026808f802a 0x2cd412d404d8a9a 0xca108c6390586 0x3a019c45b0282))) (q (q (w 0x434625421b883a 0x266c57b89971346 0x89e06780c48443 0x64cb80011331) (w 0x4fa066c0cd0755 0x1cc009413f8176 0x6f402081210467 0x4fc0994041896e)) (q (w 0x4fe02e8bb28267 0x7a211ac4a301f5 0x13e40b841e98176 0x48211dcb9311e2) (w 0xb2c0ac423d837a 0x8fe1a3800082b3 0x822026c7430099 0x266c5ab80af10e6))))) (q (q (q (q (w 0x82637c86b5135a 0x8440dc8421001d 0x1d242a68ce70d46 0xa5401141b9855e) (w 0x71c06880bb0406 0x6740a58149042a 0x322121c71f01be 0x90c47882210d22)) (q (w 0xd1c4cd81ed133a 0x32a121c2d3001a 0x191c3df42458e1e 0x34405d80230452) (w 0x52c0a48215038e 0x8e38f80df033a 0x2a242ca80dd0739 0x15d40648829133a))) (q (q (w 0x43411081a90d22 0x1054121802311e2 0x34123899b068e 0xb4c4d182350d6a) (w 0x54c096402398d6 0x2c4c5ab899d015e 0x32a064c6f91336 0x16c42d983d50d76)) (q (w 0x4b62ca81ed01ba 0x8d416986f90192 0x60c00740238046 0x2761c38741013a) (w 0x76411480d10189 0x342ca815501ba 0xbd40b682068193 0x2bc0648209133a)))) (q (q (q (w 0x27464182351336 0xb4c011800d0c72 0x2be06880c28047 0x2e2011c2cb0045) (w 0x30e0f781f303f6 0x54e01182cb047d 0xb4c06489ad0001 0x616581530046)) (q (w 0x15343a18213011d 0x340008c830047 0x4011812c811f 0x1020a9c00d05a6) (w 0x8ec638854d055a 0x2c4c4ce82e9110e 0x129c0118a5316ae 0x23c006800102a6))) (q (q (w 0x416e813d0596 0x7bc0dc813c8047 0x416e800d0046 0x2340fa826c8003) (w 0x8e32381fb0676 0x10625b818b003d 0x31b2000c001016d 0xb64000408d8376)) (q (w 0x79426887348003 0xba047c6a701a2 0x12cc0a18711008a 0x4f6282800e808b) (w 0x12cc3ba806908b5 0x23c1134153886e 0x1d5c67584b3003e 0xb4c3678c7102a6)))))) (q (q (q (q (q (w 0xb54019408f8002 0x40478437095e 0x1c40e081208067 0x4c606803700e6) (w 0x1dd40a08217001e 0x10dc259886d0c9a 0x7645a3403783de 0x3431c81e5184a)) (q (w 0xb4c01b8c70811f 0x31c201bc0010066 0xde01b800119d6 0x54e00681ef0371) (w 0xce16c8033006e 0xde21b84b30281 0x156c2ab800f18e2 0x12a019c0010066))) (q (q (w 0x1c50c404b8a62 0xafc00389a48283 0x5b60f685b082ab 0x60e14981dd0025) (w 0x65c2c484210389 0x64007418b8e9e 0x2163a7808500de 0x8a20cbc07303a5)) (q (w 0x3407241b9801a 0x3ce00680f281cb 0x1fba083c00d020d 0x3409841dd801a) (w 0x4de00681368263 0x5ca103c00d0505 0x340b74173801a 0x826006831282df)))) (q (q (q (w 0x752099c00d0265 0x3410841d5801a 0x10e00680428423 0xe32006c00d0139) (w 0x16540b6409d896e 0x13cc0c08adc82db 0x1cc28841818352 0x88628583a88427)) (q (w 0x1d3436e81eb0035 0x4a0f5c9970982 0x1d440d8419b8336 0x55616981548363) (w 0x197432f84050151 0x197c20480cc8153 0xcc4d442278cba 0x35c57342299332))) (q (q (w 0x27fa06bc5c30b8e 0x86a11dc9e30066 0x76c4d3421b8842 0x4f628a813c83b7) (w 0x278201ac0010069 0x2ecc455423f8002 0x4a121c05500ea 0x91e436838b06aa)) (q (w 0x1e2127c2cb11c1 0x5540e5407982aa 0x78c26f81e684a7 0x23140c7856f014a) (w 0x291c24e86b10a5a 0x2a4c4378a6110e2 0x8a20c7c6e110f2 0x55406441e38596))))) (q (q (q (q (w 0x3cc05781b88193 0x6ac08480e703f2 0x3ca057c15500da 0x1cc10a810903f6) (w 0x5540e580af0026 0x39e0aa812c815f 0x7b40b68245015d 0x55406480dd01ce)) (q (w 0x2f5a064cb55014e 0x14b419580270352 0x9e05a84eb091e 0x32206ec10f0191) (w 0x32600380dd004a 0x6ec1478cb30025 0x39e05a815a81bb 0x2c2084c2cb13b9))) (q (q (w 0x55406240b182aa 0xe60aa8038818b 0x2b2065c1550195 0x55406840ad82aa) (w 0x3560aa80d481a3 0x38206fc15501bd 0x55407240e182aa 0x3ae0aa80ea81cb)) (q (w 0x3d2079c15501e5 0x55408040f582aa 0x4b60aa83668203 0x412081c1550205) (w 0x554083410582aa 0x42e0aa810a820f 0x4aa094c1550251 0x554098412b82aa)))) (q (q (q (w 0x4ee0aa813a8263 0x52a0a4c1550291 0x554004414b82aa 0x56e0aa8b3c8013) (w 0x3c2015c1550055 0x55401740f182aa 0xee0aa803a805f 0xb2018c1550061)) (q (w 0x5540b7402d82aa 0x5be0aa819c82db 0x13a0cec155038d 0x554067404f82aa) (w 0xa60aa8028819f 0x7fa05dc1550175 0x55410a41bb82aa 0x4ce0aa8132838f))) (q (q (w 0x2a9a0e5c15503d1 0x55410b41e982aa 0x10e0aa804283db 0x112006c1550019) (w 0xb2c50c404582aa 0x37606e88ba82ab 0x287a0fcc0d10371 0x49417140898112)) (q (w 0x49c3f841ff85f2 0x1b9c29c84e5085e 0x8562048b50824f 0x39e1de80e70751) (w 0x27ea10bc23f13b9 0x65c08d42298476 0x65e25b81bd047a 0x7d603a81f50409))))))))) (q (q (q (q (q (q (q (q (w 0x39a0d2c1a50145 0x269201ac3bd006a 0x482073c6c30d96 0x30bc01581c702c2) (w 0x3240a184b3086e 0x26e45c9828c82c3 0x33ba11dc0c90596 0x8ec50389030d6e)) (q (w 0x253c1eb423b8192 0xb2c48f423f8e3e 0x2204530823f121e 0x50c26d80e70476) (w 0x9145aa8160848b 0x81c0e0424587ba 0x1c4c09083f70cfa 0xbc015805f01aa))) (q (q (w 0x91c31d838b008a 0x91455e813d10da 0x29c21b81430966 0xac0aa89a28057) (w 0x2772015c1350346 0xae015802f816e 0xac022c10f0049 0x3f423d8c2e8057)) (q (w 0x32421b864d0966 0x35616588cd00bf 0x6bc067820b022d 0x43e07e81490202) (w 0x238205bc0d5016d 0x68c05b89dd00be 0x3562d085a6816f 0xae0158045016d)))) (q (q (q (w 0x31205bc1c70025 0xb2c1a040c5819e 0x294c25484150eba 0x136c02f81610332) (w 0x2d54064864f0286 0x66601580e718e2 0x1a40fd86490a35 0x42c1ee80f501e6)) (q (w 0x3fc07c826b181a 0x17c48f820f0a66 0x281c4d2864f02c2 0x23840a184db0c9a) (w 0x269453482c70192 0xac0cc89a50592 0xae09a8191005e 0x2f4a017c60301a9))) (q (q (w 0x5bc06f81d7031a 0x1a5426d810d0292 0x8fc5c0856f07ba 0x1c7c0cf894f0a66) (w 0x29844388a3b133a 0x1b4443c8a9310de 0xc7411840698192 0x1dc411c83930352)) (q (w 0xf74087810d11e2 0x243c5ab8bdb0076 0x21e45448a9300d2 0xc22286d110e2) (w 0x26b4064899d0d6a 0x39c5aa8c710596 0xfbc064802b046a 0x43416f88f08077))))) (q (q (q (q (w 0x316420a83dd021e 0x1a4438890f16ae 0x26744cd897d0536 0x193c5aa8c710596) (w 0x8d407384450076 0xee064802b0d6a 0xea034c7a502b5 0x1a5c622403b85b6)) (q (w 0x12841a7856f1052 0x3f4080818281ab 0x3d60d6891f1176 0x52402780bb00ed) (w 0x269416380c901be 0x10c05c40778c9e 0x3840ea866d00da 0x13c0688bd30026))) (q (q (w 0x37c0b7814b038e 0x10e26d84eb07ba 0x1da027c19f01e9 0x10c1ee8a190eaa) (w 0x27ec470871f09d6 0x45c039820a8087 0x3f408081af00ef 0x10c06a8533123e)) (q (w 0x281c073802b009e 0x23844fd89a50656 0x10e0648b550076 0x1dc43b2859900d1) (w 0x31c02b8a3b0472 0x7445ae882901a6 0x13b435e8417039a 0x1a61b584a10352)))) (q (q (q (w 0x262070c07512d9 0x1ec31a825104b2 0x15c3b083e910a2 0xdcc24583830742) (w 0x2c2c5a686970856 0x31c3be8a8914c2 0x20a4413882b01a6 0x105c0e681d11066)) (q (w 0x13b450880e11176 0x281c1b584a10352 0x22ea02bc0c901fa 0x26602a807b92da) (w 0x10542e78b5d00d2 0x14c448f80fd00ae 0xdac06a85250a66 0x240c27681a90942))) (q (q (w 0xc4708b550086 0x281c4d2832b01ce 0x32401d89fb0056 0x15cc53f8a7c8057) (w 0x2694164802a8087 0x2ec0dc402b8076 0x4c09480cb05da 0xac0c8403b838e)) (q (w 0x15e09d80b68057 0x2aa063c0cf0355 0x1c01540d38612 0x3241658a068057) (w 0x283c0c480dc81ab 0x27a06ec0c9003a 0xe204fc90309e6 0x72c07981b901a2)))))) (q (q (q (q (q (w 0x98a070c1ef0186 0x9cc2e3828507be 0x2a5c12481fb0c7a 0xbd40798043000a) (w 0x1b445d8057082e 0x7bc00e80e100b2 0x2c48181a90656 0xac29684630012)) (q (w 0x42400588e10192 0x1601580b507ba 0xf7400283c91431 0x7e408340058056) (w 0x3d60f780c30396 0x1d424681891175 0x2a4c04f80f501ba 0x14b416580bd1132))) (q (q (w 0x9c024409f8056 0xac364809f0596 0x1435b824f02aa 0x76a002c2c901aa) (w 0x1401589a508c6 0x27e064899c804f 0x26b40d6818f0da1 0x1b2407a80751156)) (q (w 0x268c06486b10932 0x1ac4296823711e2 0xc63886e10932 0x140158027134a) (w 0x160038b55000e 0x30ba013c1db1349 0xda406640dd8d5a 0x1a5423f86650b3a)))) (q (q (q (w 0x119c54f8bcd0d0a 0x209c4168a3b14c2 0x15cc02186331052 0x10542e781650096) (w 0x284448181a9092e 0xf7406a800b0012 0x193c29686c90e3e 0xac1958003000a)) (q (w 0xac05a81090592 0x10e0158463004e 0x53c1e086ad06c5 0xcac44983c3148e) (w 0x14b4364848d017a 0xe02025c6050d6e 0x136c45d845f011a 0xf0418681c70d5a))) (q (q (w 0x291c54982f5029e 0x224c44c83c31206 0xb2c05e832b046e 0x35435b86050096) (w 0x1b8429686c9049e 0x1401582c90192 0xd640d3404b8086 0x291c5308a9317ee)) (q (w 0x21c443788790232 0x14b4364829b0b9a 0x181435b80030dc2 0x7406ac9a5011b) (w 0x10c002802b013e 0x27e163804b8096 0x3e606482d9140d 0x3e44d284990119))))) (q (q (q (q (w 0x14015804b013e 0x1fc084404b8086 0x123c51389dc80ff 0x1fc4ce408d88c6) (w 0x1fc04680d50192 0x1401580430096 0x2fa002c0fb000e 0x32425b843702c6)) (q (w 0x208c14782328057 0x3da021c1bd047a 0x12e08d812100e6 0x1fe06482cb1339) (w 0x281403f876d140d 0x4a03fc0c9000a 0x71c09d800f013a 0x12dc3a7806f0386))) (q (q (w 0x27e06489ac813b 0x54389841d02d1 0x47200ac0f30e9e 0x41410280cf03a6) (w 0x187c1f2867d0376 0x62c04281c50af6 0x27407981f3002a 0x12dc10f8a190e9e)) (q (w 0x33e0cb88e0817f 0x10e2b084b70085 0x10c2b08c71019d 0x10c638802481ab) (w 0xd32021c00501aa 0x14940078b810c3e 0x5453080850032 0xcbc0bf81f310de)))) (q (q (q (w 0x265c487806f01e6 0xb2c25b8a45013a 0x142b0874f18e2 0x6605f88e0802b) (w 0x158400c86c30029 0xac4cb4015800a 0x31c416588f101e2 0xac4ee406f87ba)) (q (w 0x1e8c11581e8810b 0x31dc427870508a6 0x14e40f382510c1e 0x2f41b98bfd0a82) (w 0x15fc530884106a2 0x8ec4468881110e 0xc2404284f906d6 0x240c4d28193065e))) (q (q (w 0x39c03788e1123e 0x1fc02180050ac2 0x541ee86e10006 0x14d46384015808a) (w 0x5429a80b3000a 0x15840d88191000a 0xb2c04f4015800a 0x74c0ee4043802a)) (q (w 0x1bc03980c680df 0xd4405e826f0a4a 0x2234440857f14c2 0xcbc04284f90476) (w 0xc2448f89a50326 0x240c25b853507ba 0x158406788e10032 0x10c01285cb000a))))))) (q (q (q (q (q (q (w 0x68c0028289002a 0x5416589a2802b 0x243a00ac0150282 0x12a00cc463041a) (w 0x31f2012c1b7097a 0x8846508a590062 0xc606484bd0e9e 0x10e11e821302b9)) (q (w 0x14442c1813b0415 0xd4c009404b838e 0x29d4039806d0af2 0x7cc0f7863d0186) (w 0x2c405584db0192 0x10c02582f501ca 0x1be27c80d28087 0x4c07581390255))) (q (q (w 0x9a042c0c500ae 0x9e23180b50212 0xc6231800b0061 0x6444a8ad30141) (w 0x6600a807f0596 0x10ac559838508e9 0x2c1c5ea824d03c2 0x13ec09287a1148e)) (q (w 0x224c44a84db09ce 0x29943ed817d1136 0x14fc07682fd0326 0x240c48f832b0612) (w 0x1adc00c8a11134a 0x5cc01883dd0dc2 0x1584364807f004a 0x1140538003000a)))) (q (q (q (w 0x1bc0ca4019802a 0x10b400884910086 0x56437c86e113ba 0x1140538019004e) (w 0x54231807f0aca 0x15840d880050ac2 0x268c0aa8011800a 0x1142008c0070022)) (q (w 0x2aca00ac44b02a2 0x85434b83d10222 0xd2418282f9002a 0x21c451d8a89094e) (w 0x21dc233886f14c2 0x22aa00ac01102fe 0x90c00a80a309a6 0x21e42bf81270fda))) (q (q (w 0x5fc253887b10e2 0x25f4197819316ae 0x2674478890f132e 0x193c1658935133e) (w 0x14d425b80030022 0x141ee8a450ac2 0x1a942bb40158192 0x1b408f801f10da)) (q (w 0x4ec0e381d30026 0x193c00284b70ac2 0x8640e940198022 0x85423f401f8236) (w 0x49c0ff846702ee 0x9ec05187d30fae 0x92400f81bf1176 0xbfc00c82f501e6))))) (q (q (q (q (w 0x247c4ee832b0326 0x5450389a51206 0x4432783dd148a 0x12dc06a80e70006) (w 0x32400285610a6a 0x22ac2928040802b 0x15fc53081a5145e 0x2fdc197888d1102)) (q (w 0x26744788b93121e 0x1429a80110c9e 0x223200cc0c90df2 0x6fc5fb88bb0b16) (w 0x247c00f83090326 0xb2c1958a071206 0x12dc29a80150032 0x142b0801101aa))) (q (q (w 0x68c05380c901ce 0x1c0224015800e 0x75c0fa4015802a 0x118c16581da8033) (w 0x2e4c0414027802a 0x26740128173121e 0x118c008856502b2 0x158401386f9002a)) (q (w 0x32463882cb000a 0x9c0038a06804f 0x6c4d240318192 0x9c00a84630a3e) (w 0x2692021c0c9000a 0x247c4818193029a 0x44470802502e6 0x10c0448031002a)))) (q (q (q (w 0x1c01380050aca 0x142b08007008a 0x27740f588d2804b 0x142b280b50112) (w 0xc6013801508c6 0x20bc0fd80190365 0x217417a80e50afa 0x1c7c043802d0096)) (q (w 0x1b8400a8463000a 0x9c50389dd11c2 0x32401280310022 0x13e4248803c8033) (w 0x281c4ee8019032a 0x542318011000a 0x3240128031004e 0x15840038045000e))) (q (q (w 0x460f18005800a 0x32401c81c701b9 0x52c01480b6802b 0x660028a2101be) (w 0x4f400785590261 0x22c3a081030412 0x6bc03c8076801f 0x9e0028c74804b)) (q (w 0x940af899501ad 0x39408a812b03f6 0x1b402b819b0026 0x18e407a805500e6) (w 0xc6064800103de 0x191c0fd85bb0245 0xf609980250676 0x3dc00980ad0109)))))) (q (q (q (q (q (w 0x5b2021c07300da 0x1d407a404b8046 0x6244e188ab1346 0x2c4dc852f033e) (w 0x28443c8a93093a 0x22aa037c0c9133a 0x4cc4d180230afa 0x119c037890f0062)) (q (w 0x21e443b80fb0fda 0x23c424e80a102e6 0x1b1c165899d119a 0x4400583dd0066) (w 0xc606480270002 0x7bc31c81f10cf5 0x22ac4d184050c06 0x59c112875d02e2))) (q (q (w 0x267418484f30352 0x4dc5e1406f8192 0x268c3a481ef0436 0x12f40b18015002e) (w 0x4b4523806f01f6 0x26b4050849d10e2 0xc24165899d119a 0x26e41ee8031028e)) (q (w 0x1b1c00080110016 0x11406480270066 0x10fc06081b88003 0x74c00980bb03b2) (w 0xa40e380cb033a 0x1447089ed1442 0x1d40e688ba8017 0x3944bd80c31052)))) (q (q (q (w 0x12841b5800b05ea 0x281c0b0804901c6 0x18e40068a1f11c2 0x28844f6815301f6) (w 0x1c2005c0c9000a 0x30bc0e0886d181a 0x17c21b864d03da 0x1234250801f042e)) (q (w 0x28840a980fb03de 0x4600280c911c2 0x7c60680710381 0x19340f68c2f10da) (w 0x7bc02f843714d2 0x23844f68a2102a6 0xea00bc0050192 0x6e404781fd05ca))) (q (q (w 0x7c406181cb0172 0x15bc45d852500ea 0xdac4bd8829039a 0x13cc00880170092) (w 0x2c48183090352 0x18e407d800d143e 0x288450381ef02a6 0x32400288e113da)) (q (w 0x79406882228017 0xd7409680c5025e 0x50c00a8c2f0eea 0x58421b8a69006e) (w 0x23844f68a2100be 0x2ada006c0050192 0x13c50f80e3012e 0x286420a8a070032))))) (q (q (q (q (w 0x27b400580490942 0x1f2008c0c911c2 0x240c0a281a900d2 0x1af4250836b0022) (w 0x159420a800d0092 0xbfc50c8a070006 0x3606480010016 0xca40c983090125)) (q (w 0x247c50f84f91176 0x13402489030082 0xac0cb854d0a6a 0x2c50c800d0452) (w 0x26945108a0711c2 0x324002800113da 0x3b45c7400b808a 0x94609891f0706))) (q (q (w 0x4540d684170402 0x4c0cd88bb04a6 0x3d4039806d00ea 0x7bc47089a51442) (w 0x2c2b28001003a 0x14a006c0050192 0x2141c1817b03fa 0x14942888181022e)) (q (w 0x6e4068875b018a 0x287c02180c30396 0x23844d286cd001e 0x74510863903de) (w 0x34481800b0aca 0x304a007c0050002 0x1b410081f70342 0x7bc3a080e1015e)))) (q (q (q (w 0x1adc03140118c72 0x3b42978011143e 0x240c0d4800f123e 0x2884503801d001a) (w 0x2c2b28463134a 0x324002800111c2 0x31341e880cc801b 0x28fc2338b8b08de)) (q (w 0x209c4168a3b148e 0x67c58281df1052 0x16c36680ed0a5e 0x3e35b84150c0a) (w 0x1d5c007803d123d 0x28440018009143e 0x23844d28a21140e 0x2c2b2801d1432))) (q (q (w 0x324000800d05fe 0x8426a4009800a 0x1a2434d8b450496 0x11bc092836f10d2) (w 0x119c0b5818514ae 0x1e8451d8a3f1616 0x20a4413882b105a 0x2c140ef80651066)) (q (w 0x1b3407683290a5e 0x262007c1a9082a 0xa4c02b4011827e 0x73c04088bb01e6) (w 0xefc2788607043a 0x144708a21140e 0x75c01740138192 0x1f9c065871b1476)))))))) (q (q (q (q (q (w 0x11a4040839f01e6 0x17403d40178a4a 0xdbc00b8b0d00aa 0x1406d8a21140e) (w 0x166c0ba40178192 0x119c235867102ee 0x19c51d8a3f1616 0x20a4413882b105a)) (q (w 0x1e4c052838500d6 0x1da43b087790756 0x136c27080170eb2 0x4c0d484150d9a) (w 0xc508800f123e 0x4b45038225143e 0x244818a2111c2 0x28642b2801d05fe))) (q (q (w 0x269407480ef001a 0x14064800b0002 0xdbc0088b5c802f 0x15d44158b0b140e) (w 0x55a008c0c9082a 0x15c11781fd0122 0x6940e782f50c06 0x662b2805500ce)) (q (w 0x61c04d825902f1 0x25b200fc27b034a 0x55a010c0c900b2 0x6402b822f071e) (w 0x73c00f82f50c06 0x1de401088bb034a 0x119c00887590eca 0x20cc416857f0efa)))) (q (q (q (w 0x3a415c80170aea 0x105447080db01de 0x247c1128a1f0352 0xbfc0048903001e) (w 0x3450c8565003a 0x284450389a50016 0x4606480010006 0xe438d86ad054d)) (q (w 0x36200bc0c9038e 0xe2445d852504f6 0x288412480230246 0x660028a190aca) (w 0x7f4036824102ad 0x15c0ce80170a22 0x213c00c80f3038e 0x440ef80650f6a))) (q (q (w 0x287c007891f0026 0x240c09681a9044a 0x7417f84150012 0x2844001800d1432) (w 0x26943668a21140e 0x4470800b0aca 0x47a004c0050192 0x1d40da8cb30a22)) (q (w 0x2a2441481cd1176 0x238450384c3169a 0xd42758481123e 0x26942b2808d08c6) (w 0x2c0048049085a 0x11406480050002 0x1cdc09b80148013 0x7bc31c87490436))))) (q (q (q (q (w 0x134a006c163097a 0x44c50f400f80ea 0xbd4007801b1176 0x3450c801505fe) (w 0x23840b984bd025a 0x118c4d28a21140e 0x400489fb0016 0x3602280050192)) (q (w 0x2f0c09b819d00a1 0xabc10d83b90422 0x28840f786390e92 0x341d4800913f6) (w 0x324000800b08c6 0x7ec116400f800a 0x17042e38c25033a 0x2a402380948023))) (q (q (w 0x80c2e440138c5e 0x89a00ac0cb033a 0x7241c482bd052e 0x4400a80e50492) (w 0x299c1c185250026 0x247c06d832914d6 0x22ec03a804b0b06 0x15f43d5884f037a)) (q (w 0x302c3da890308fa 0x13e43e2880f10ba 0xfc26d84e309ea 0x28440018061005a) (w 0x27ec4d286cd1442 0x1814470842d0012 0x124423180351432 0xdac00782ff0016)))) (q (w 0x40068049140e 0x1c02280c9000a 0x716aa 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h36 h64 h74 h91 h100 h115 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2737993 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z983 u91 91),Z4142,(R Z983 u91 91),(R Z983 u91 91)⟩,(R u101 Z1998 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z288,Z3873,Z288,Z288⟩,Z1215,Z2214,Z2911⟩,⟨⟨Z551,Z3957,Z551,Z551⟩,(R u32 Z1512 32),Z2356,(R Z3181 u64 64)⟩,⟨⟨Z763,Z4040,Z763,Z763⟩,(R Z1761 u100 100),Z2478,Z3415⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3746,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1060 85),Z4166,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z2051,Z2794⟩,⟨⟨Z400,Z3897,Z400,Z400⟩,(R u121 Z1280 121),(R u36 Z2234 36),(R u57 Z2929 57)⟩,⟨⟨(R (R Z617 u74 74) u92 92),Z3979,(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,(R Z1550 u96 96),Z2378,Z3225⟩,⟨⟨(R u32 Z789 32),(R Z4060 u91 91),(R u32 Z789 32),(R u32 Z789 32)⟩,(R u36 Z1840 36),Z2564,Z3467⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3778,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),(R u121 Z2109 121),Z2841⟩,⟨⟨(R Z455 u74 74),Z3918,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u28 Z1396 28),Z2268,(R u57 Z2956 57)⟩,⟨⟨(R Z668 u69 69),Z4000,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u32 (R u28 Z1607 28) 32),Z2402,Z3292⟩,⟨⟨(R Z827 u96 96),Z4095,(R Z827 u96 96),(R Z827 u96 96)⟩,(R u37 Z1907 37),(R (R u115 Z2641 115) u123 123),Z3569⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3829,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1166 85),(R (R Z2169 u74 74) u122 122),(R Z2883 u64 64)⟩,⟨⟨Z519,Z3937,Z519,Z519⟩,(R u21 Z1467 21),Z2333,(R u57 Z3106 57)⟩,⟨⟨Z713,Z4020,Z713,Z713⟩,(R u101 (R u65 Z1703 65) 101),Z2429,Z3321⟩,⟨⟨Z920,Z4123,Z920,Z920⟩,(R u37 Z1959 37),(R u115 Z2675 115),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1019,Z4146,Z1019,Z1019⟩,(R u36 Z2017 36),Z2766⟩,⟨⟨(R Z298 u69 69),Z3877,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1224,(R Z2221 u123 123),(R u57 Z2917 57)⟩,⟨⟨(R Z562 u91 91),Z3962,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u32 Z1516 32),Z2365,Z3188⟩,⟨⟨Z773,Z4045,Z773,Z773⟩,(R Z1791 u51 51),Z2484,Z3427⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R Z1075 u69 69) 85),(R Z2060 u100 100),Z2802⟩,⟨⟨Z404,Z3901,Z404,Z404⟩,(R u28 Z1300 28),(R u36 Z2240 36),(R u121 Z2942 121)⟩,⟨⟨(R Z639 u5 5),Z3983,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u32 Z1559 32),Z2385,(R Z3235 u64 64)⟩,⟨⟨(R u32 Z793 32),(R Z4064 u91 91),(R u32 Z793 32),(R u32 Z793 32)⟩,(R u37 Z1875 37),Z2580,Z3500⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3797,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,Z2135,(R u115 Z2851 115)⟩,⟨⟨Z469,Z3922,Z469,Z469⟩,(R u32 (R u28 Z1400 28) 32),(R u37 Z2284 37),(R u57 Z3011 57)⟩,⟨⟨Z677,Z4007,Z677,Z677⟩,(R u32 (R u28 Z1617 28) 32),Z2412,Z3298⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4099,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 Z1913 37),(R (R u115 Z2646 115) u123 123),Z3579⟩⟩,⟨⟨⟨Z172,Z3835,Z172,Z172⟩,(R u85 Z1170 85),Z2188,Z2889⟩,⟨⟨Z528,Z3941,Z528,Z528⟩,(R u85 Z1482 85),Z2340,(R u57 Z3118 57)⟩,⟨⟨Z724,Z4025,Z724,Z724⟩,(R u36 Z1724 36),Z2444,Z3327⟩,⟨⟨Z924,Z4128,Z924,Z924⟩,(R u37 Z1969 37),(R u115 Z2682 115),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1036 u92 92),Z4156,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u36 Z2023 36),Z2771⟩,⟨⟨Z344,Z3881,Z344,Z344⟩,(R Z1233 u96 96),(R u36 Z2225 36),(R u57 Z2921 57)⟩,⟨⟨(R u28 Z579 28),Z3967,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1533,Z2370,Z3200⟩,⟨⟨Z777,Z4049,Z777,Z777⟩,(R u115 Z1811 115),Z2488,Z3446⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1083 21),(R u57 Z2074 57),Z2814⟩,⟨⟨(R u1 Z411 1),Z3907,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1336 u92 92) u122 122),Z2252,(R u57 Z2947 57)⟩,⟨⟨Z647,Z3989,Z647,Z647⟩,Z1566,Z2390,Z3245⟩,⟨⟨Z805,Z4084,Z805,Z805⟩,(R u101 Z1891 101),(R Z2589 u122 122),Z3519⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3821,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1133 21),Z2141,Z2862⟩,⟨⟨Z476,Z3927,Z476,Z476⟩,(R u32 (R u28 Z1406 28) 32),(R u101 Z2311 101),(R Z3073 u64 64)⟩,⟨⟨Z690,Z4011,Z690,Z690⟩,(R (R u32 Z1630 32) u64 64),Z2416,Z3307⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4114,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 Z1934 101),Z2660,Z3614⟩⟩,⟨⟨⟨Z179,Z3859,Z179,Z179⟩,(R u32 Z1191 32),Z2194,Z2899⟩,⟨⟨Z533,(R Z3945 u91 91),Z533,Z533⟩,(R u85 Z1493 85),Z2344,(R u121 Z3143 121)⟩,⟨⟨Z751,Z4030,Z751,Z751⟩,Z1729,(R Z2459 u64 64),Z3335⟩,⟨⟨Z929,Z4132,Z929,Z929⟩,(R u37 Z1974 37),Z2691,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1041 u92 92),Z4162,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u36 Z2030 36),Z2790⟩,⟨⟨Z377,Z3885,Z377,Z377⟩,(R u57 Z1251 57),Z2229,(R u57 Z2925 57)⟩,⟨⟨(R Z613 u74 74),Z3972,(R Z613 u74 74),(R Z613 u74 74)⟩,Z1545,Z2374,(R Z3207 u122 122)⟩,⟨⟨Z784,(R Z4055 u91 91),Z784,Z784⟩,(R u36 Z1822 36),Z2548,Z3458⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1105 85),(R u121 Z2096 121),(R u115 Z2837 115)⟩,⟨⟨(R u65 Z446 65),Z3914,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u28 Z1347 28),Z2259,(R u57 Z2952 57)⟩,⟨⟨Z656,Z3996,Z656,Z656⟩,Z1595,Z2398,(R Z3260 u123 123)⟩,⟨⟨Z812,Z4088,Z812,Z812⟩,(R u101 Z1896 101),(R u115 Z2627 115),Z3525⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3825,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1145 21),(R Z2164 u122 122),Z2871⟩,⟨⟨Z480,Z3932,Z480,Z480⟩,(R u32 (R u28 Z1412 28) 32),Z2325,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z697,Z4015,Z697,Z697⟩,(R u37 (R u1 Z1677 1) 37),Z2424,Z3317⟩,⟨⟨Z896,Z4119,Z896,Z896⟩,(R u101 Z1939 101),(R u36 Z2666 36),Z3618⟩⟩,⟨⟨⟨Z247,Z3863,Z247,Z247⟩,Z1201,Z2201,Z2907⟩,⟨⟨Z542,Z3951,Z542,Z542⟩,(R u32 Z1503 32),Z2348,Z3158⟩,⟨⟨Z757,(R Z4034 u91 91),Z757,Z757⟩,Z1756,Z2467,Z3351⟩,⟨⟨Z968,Z4137,Z968,Z968⟩,(R u101 Z1987 101),(R u37 (R u21 Z2720 21) 37),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3708,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z989,Z4143,Z989,Z989⟩,(R u101 Z2000 101),Z2753⟩,⟨⟨Z290,Z3874,Z290,Z290⟩,Z1218,(R Z2217 u123 123),(R u57 Z2914 57)⟩,⟨⟨Z556,Z3958,Z556,Z556⟩,(R u32 Z1513 32),Z2358,(R Z3182 u64 64)⟩,⟨⟨Z764,Z4041,Z764,Z764⟩,Z1765,Z2480,Z3420⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3752,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1062 85),Z4167,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z2052,Z2796⟩,⟨⟨Z401,Z3898,Z401,Z401⟩,(R Z1282 u91 91),Z2235,(R u121 Z2939 121)⟩,⟨⟨Z618,Z3980,Z618,Z618⟩,Z1553,Z2379,(R Z3232 u64 64)⟩,⟨⟨Z790,(R Z4061 u91 91),Z790,Z790⟩,(R u36 Z1842 36),Z2565,Z3489⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3780,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1110 85),Z2112,Z2842⟩,⟨⟨Z463,Z3919,Z463,Z463⟩,(R u28 Z1397 28),(R Z2270 u100 100),(R u57 Z3000 57)⟩,⟨⟨(R Z669 u69 69),Z4001,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 Z1609 32),Z2406,Z3293⟩,⟨⟨(R Z829 u96 96),Z4096,(R Z829 u96 96),(R Z829 u96 96)⟩,(R u37 Z1908 37),(R (R u115 Z2642 115) u123 123),Z3572⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3830,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1167 85),Z2170,(R Z2884 u64 64)⟩,⟨⟨Z521,Z3938,Z521,Z521⟩,Z1470,Z2335,(R u57 Z3111 57)⟩,⟨⟨(R Z719 u74 74),Z4021,(R Z719 u74 74),(R Z719 u74 74)⟩,(R u101 (R u65 Z1704 65) 101),Z2432,Z3322⟩,⟨⟨Z921,Z4124,Z921,Z921⟩,(R u37 Z1960 37),(R u115 Z2677 115),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1021,Z4147,Z1021,Z1021⟩,Z2019,Z2767⟩,⟨⟨Z331,Z3878,Z331,Z331⟩,Z1227,(R Z2222 u123 123),(R u57 Z2918 57)⟩,⟨⟨(R Z563 u91 91),Z3963,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1519,Z2367,Z3192⟩,⟨⟨Z774,Z4046,Z774,Z774⟩,(R u115 Z1808 115),Z2485,Z3428⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),Z2064,Z2803⟩,⟨⟨Z405,(R Z3902 u91 91),Z405,Z405⟩,(R u28 Z1302 28),(R u36 Z2241 36),(R u121 Z2943 121)⟩,⟨⟨(R Z643 u5 5),Z3984,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u32 Z1560 32),Z2387,(R Z3236 u64 64)⟩,⟨⟨(R u32 Z796 32),Z4081,(R u32 Z796 32),(R u32 Z796 32)⟩,(R u37 (R Z1888 u5 5) 37),Z2583,Z3501⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1130 21),Z2138,Z2852⟩,⟨⟨Z472,Z3923,Z472,Z472⟩,(R u32 (R u28 Z1401 28) 32),(R u37 Z2296 37),(R u57 Z3012 57)⟩,⟨⟨Z678,Z4008,Z678,Z678⟩,(R u32 (R u28 Z1618 28) 32),Z2413,Z3301⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4100,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1931,Z2647,Z3591⟩⟩,⟨⟨⟨Z173,Z3840,Z173,Z173⟩,(R u85 Z1171 85),Z2191,Z2894⟩,⟨⟨Z530,Z3942,Z530,Z530⟩,(R u85 Z1484 85),Z2341,(R u121 Z3132 121)⟩,⟨⟨Z747,Z4026,Z747,Z747⟩,(R u36 Z1726 36),(R Z2456 u64 64),Z3328⟩,⟨⟨Z925,Z4129,Z925,Z925⟩,(R u37 Z1970 37),Z2684,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3721,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1037 u92 92),Z4157,(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z2025,Z2776⟩,⟨⟨(R Z349 u69 69),Z3882,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1235,Z2226,(R u57 Z2922 57)⟩,⟨⟨Z598,Z3968,Z598,Z598⟩,Z1536,Z2371,Z3204⟩,⟨⟨(R u32 Z780 32),(R Z4051 u91 91),(R u32 Z780 32),(R u32 Z780 32)⟩,(R Z1813 u100 100),(R Z2511 u51 51),Z3447⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1085 21),(R u57 Z2076 57),Z2815⟩,⟨⟨(R u1 Z414 1),Z3908,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2253,(R u57 Z2948 57)⟩,⟨⟨Z648,Z3991,Z648,Z648⟩,Z1569,Z2392,Z3246⟩,⟨⟨Z807,Z4085,Z807,Z807⟩,(R u101 Z1892 101),(R Z2591 u122 122),Z3521⟩⟩,⟨⟨⟨Z139,Z3822,Z139,Z139⟩,(R u21 Z1141 21),Z2142,Z2863⟩,⟨⟨Z477,Z3929,Z477,Z477⟩,(R u32 (R u28 Z1407 28) 32),(R u101 Z2317 101),Z3095⟩,⟨⟨Z691,Z4012,Z691,Z691⟩,Z1659,Z2417,(R Z3314 u96 96)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4115,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u101 Z1936 101),(R u36 Z2661 36),Z3615⟩⟩,⟨⟨⟨Z181,Z3860,Z181,Z181⟩,(R u32 Z1196 32),Z2195,Z2900⟩,⟨⟨Z534,Z3947,Z534,Z534⟩,Z1496,Z2345,(R u121 Z3144 121)⟩,⟨⟨Z753,Z4031,Z753,Z753⟩,Z1732,(R Z2460 u64 64),Z3337⟩,⟨⟨Z932,Z4133,Z932,Z932⟩,Z1983,(R u37 (R u21 Z2710 21) 37),Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3737,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 Z1044 21),Z4163,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2031,Z2791⟩,⟨⟨Z378,Z3886,Z378,Z378⟩,Z1256,Z2230,(R u57 Z2926 57)⟩,⟨⟨(R (R Z614 u74 74) u92 92),Z3973,(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,Z1546,Z2375,(R Z3209 u122 122)⟩,⟨⟨(R u32 Z785 32),(R Z4056 u91 91),(R u32 Z785 32),(R u32 Z785 32)⟩,(R u36 Z1824 36),Z2560,Z3460⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1106 85),(R u121 Z2100 121),(R u115 Z2838 115)⟩,⟨⟨(R u65 Z447 65),Z3915,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1353,Z2261,(R u57 Z2953 57)⟩,⟨⟨Z657,Z3997,Z657,Z657⟩,Z1599,Z2399,(R Z3262 u123 123)⟩,⟨⟨Z814,Z4091,Z814,Z814⟩,(R u101 Z1898 101),(R u115 Z2630 115),Z3546⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3826,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1156 85),(R (R Z2166 u74 74) u122 122),Z2872⟩,⟨⟨Z512,Z3934,Z512,Z512⟩,(R u32 (R u28 Z1413 28) 32),Z2329,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z700,Z4016,Z700,Z700⟩,(R u37 (R u1 Z1678 1) 37),Z2425,Z3318⟩,⟨⟨Z898,Z4120,Z898,Z898⟩,(R u101 Z1941 101),(R u36 Z2667 36),Z3619⟩⟩,⟨⟨⟨Z262,Z3864,Z262,Z262⟩,(R u32 Z1202 32),Z2203,Z2908⟩,⟨⟨Z543,Z3952,Z543,Z543⟩,(R u32 Z1504 32),Z2349,Z3167⟩,⟨⟨Z759,Z4036,Z759,Z759⟩,Z1757,Z2470,Z3395⟩,⟨⟨(R u115 Z969 115),Z4138,(R u115 Z969 115),(R u115 Z969 115)⟩,(R u101 Z1995 101),(R u101 (R u85 Z2736 85) 101),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1016,Z4144,Z1016,Z1016⟩,Z2011,Z2764⟩,⟨⟨(R Z296 u69 69),Z3875,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1220,(R Z2219 u123 123),(R u57 Z2915 57)⟩,⟨⟨(R Z559 u91 91),Z3959,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u32 Z1514 32),Z2361,Z3183⟩,⟨⟨Z771,Z4042,Z771,Z771⟩,(R u36 Z1770 36),Z2482,Z3424⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),Z2057,Z2797⟩,⟨⟨Z402,Z3899,Z402,Z402⟩,Z1288,Z2236,(R u121 Z2940 121)⟩,⟨⟨Z621,Z3981,Z621,Z621⟩,(R u32 Z1557 32),Z2382,(R Z3233 u64 64)⟩,⟨⟨(R u32 Z791 32),(R Z4062 u91 91),(R u32 Z791 32),(R u32 Z791 32)⟩,(R u36 Z1843 36),Z2566,Z3495⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3782,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),Z2117,(R u115 Z2849 115)⟩,⟨⟨Z465,Z3920,Z465,Z465⟩,(R u28 Z1398 28),(R Z2271 u100 100),(R u57 Z3002 57)⟩,⟨⟨(R Z670 u69 69),Z4002,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u32 (R u28 Z1612 28) 32),Z2409,Z3295⟩,⟨⟨Z830,Z4097,Z830,Z830⟩,(R u37 Z1910 37),(R (R u115 Z2644 115) u123 123),Z3574⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3831,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1168 85),Z2181,(R Z2885 u64 64)⟩,⟨⟨Z522,Z3939,Z522,Z522⟩,(R u85 Z1475 85),Z2336,(R u57 Z3112 57)⟩,⟨⟨(R Z720 u74 74),Z4023,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1712,Z2435,Z3325⟩,⟨⟨Z922,Z4125,Z922,Z922⟩,(R u37 Z1961 37),(R u115 Z2678 115),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1027,Z4154,Z1027,Z1027⟩,Z2020,Z2768⟩,⟨⟨Z334,Z3879,Z334,Z334⟩,(R Z1230 u96 96),Z2223,(R u57 Z2919 57)⟩,⟨⟨(R Z564 u91 91),Z3964,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1525,Z2368,Z3198⟩,⟨⟨Z775,Z4047,Z775,Z775⟩,Z1809,Z2486,Z3430⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1079 21),(R u57 Z2067 57),Z2804⟩,⟨⟨Z406,Z3904,Z406,Z406⟩,Z1313,(R u36 Z2243 36),(R u121 Z2944 121)⟩,⟨⟨(R Z644 u5 5),(R Z3985 u91 91),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u32 Z1562 32),Z2388,Z3239⟩,⟨⟨(R u32 Z797 32),Z4082,(R u32 Z797 32),(R u32 Z797 32)⟩,(R u101 Z1889 101),Z2586,Z3506⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1131 21),Z2139,Z2856⟩,⟨⟨Z474,(R Z3924 u91 91),Z474,Z474⟩,(R u28 Z1402 28),Z2299,(R u57 Z3015 57)⟩,⟨⟨Z681,Z4009,Z681,Z681⟩,(R u32 Z1620 32),Z2414,Z3302⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4101,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u101 Z1932 101),Z2658,Z3602⟩⟩,⟨⟨⟨Z175,Z3854,Z175,Z175⟩,Z1180,Z2192,Z2896⟩,⟨⟨Z531,Z3943,Z531,Z531⟩,(R u85 Z1487 85),Z2342,(R u121 Z3137 121)⟩,⟨⟨Z748,Z4028,Z748,Z748⟩,(R u36 Z1727 36),Z2457,Z3331⟩,⟨⟨Z926,Z4130,Z926,Z926⟩,(R u37 Z1971 37),Z2686,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1039 u92 92),Z4158,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u36 Z2028 36),Z2777⟩,⟨⟨(R Z352 u69 69),Z3883,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1239 57),Z2227,(R u57 Z2923 57)⟩,⟨⟨Z600,Z3970,Z600,Z600⟩,Z1543,Z2372,(R Z3205 u122 122)⟩,⟨⟨Z781,(R Z4052 u91 91),Z781,Z781⟩,(R u36 Z1819 36),(R u121 (R u115 Z2516 115) 121),Z3449⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3767,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1103 85),(R u57 Z2080 57),(R Z2829 u51 51)⟩,⟨⟨(R u1 Z417 1),Z3909,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2255,(R u57 Z2949 57)⟩,⟨⟨Z650,Z3992,Z650,Z650⟩,Z1571,Z2394,(R Z3258 u123 123)⟩,⟨⟨Z808,Z4086,Z808,Z808⟩,(R u101 Z1894 101),(R Z2592 u122 122),Z3522⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,(R u21 Z1142 21),Z2143,Z2866⟩,⟨⟨Z478,Z3930,Z478,Z478⟩,(R u28 Z1409 28),(R u101 Z2320 101),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z694,Z4013,Z694,Z694⟩,(R u37 (R u1 Z1666 1) 37),Z2418,(R Z3315 u96 96)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4116,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 Z1937 101),(R u36 Z2663 36),Z3616⟩⟩,⟨⟨⟨Z184,Z3861,Z184,Z184⟩,(R u32 Z1197 32),Z2196,Z2902⟩,⟨⟨Z536,Z3948,Z536,Z536⟩,Z1500,Z2346,(R u121 Z3150 121)⟩,⟨⟨Z754,Z4032,Z754,Z754⟩,Z1737,(R Z2461 u64 64),Z3339⟩,⟨⟨Z936,Z4135,Z936,Z936⟩,(R u101 Z1985 101),(R u37 (R u21 Z2716 21) 37),Z3665⟩⟩⟩,⟨⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨(R u21 Z1046 21),Z4164,(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z2045,Z2792⟩,⟨⟨Z379,Z3895,Z379,Z379⟩,(R u121 Z1268 121),(R u36 Z2231 36),(R u57 Z2927 57)⟩,⟨⟨(R (R Z615 u74 74) u92 92),Z3977,(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,(R Z1547 u96 96),Z2376,(R Z3210 u122 122)⟩,⟨⟨Z786,(R Z4057 u91 91),Z786,Z786⟩,(R u36 Z1830 36),Z2562,Z3462⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3775,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1107 85),(R u121 Z2102 121),(R u115 Z2839 115)⟩,⟨⟨(R u65 Z449 65),Z3916,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1367,Z2262,(R u57 Z2954 57)⟩,⟨⟨(R Z665 u69 69),Z3998,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1600 u91 91) u96 96),Z2400,(R Z3263 u123 123)⟩,⟨⟨Z816,Z4092,Z816,Z816⟩,(R u101 (R Z1904 u69 69) 101),(R u115 Z2636 115),Z3555⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3827,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1157 85),(R (R Z2167 u74 74) u122 122),(R Z2880 u64 64)⟩,⟨⟨Z516,Z3935,Z516,Z516⟩,(R u21 Z1449 21),Z2330,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z701,Z4017,Z701,Z701⟩,(R u101 (R u65 Z1692 65) 101),Z2427,Z3319⟩,⟨⟨Z902,Z4121,Z902,Z902⟩,Z1957,(R Z2669 u51 51),Z3620⟩⟩,⟨⟨⟨Z284,Z3866,Z284,Z284⟩,Z1205,Z2205,Z2909⟩,⟨⟨Z545,Z3953,Z545,Z545⟩,Z1507,Z2353,(R Z3179 u64 64)⟩,⟨⟨Z761,Z4037,Z761,Z761⟩,Z1758,Z2471,Z3399⟩,⟨⟨(R u115 Z972 115),Z4139,(R u115 Z972 115),(R u115 Z972 115)⟩,(R u101 Z1996 101),(R u101 (R u85 Z2742 85) 101),Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3712,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1018,Z4145,Z1018,Z1018⟩,(R u36 Z2016 36),Z2765⟩,⟨⟨(R Z297 u69 69),Z3876,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1221,(R Z2220 u123 123),(R u57 Z2916 57)⟩,⟨⟨(R Z561 u91 91),Z3960,(R Z561 u91 91),(R Z561 u91 91)⟩,(R u32 Z1515 32),Z2362,(R Z3184 u64 64)⟩,⟨⟨Z772,Z4044,Z772,Z772⟩,(R u36 Z1774 36),Z2483,Z3425⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1069 85),(R Z2058 u100 100),Z2798⟩,⟨⟨Z403,Z3900,Z403,Z403⟩,Z1294,(R u36 Z2237 36),(R u121 Z2941 121)⟩,⟨⟨Z622,Z3982,Z622,Z622⟩,(R u32 Z1558 32),Z2383,(R Z3234 u64 64)⟩,⟨⟨Z792,(R Z4063 u91 91),Z792,Z792⟩,(R u36 Z1844 36),Z2567,Z3496⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3783,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1112 85),Z2122,(R u115 Z2850 115)⟩,⟨⟨Z466,Z3921,Z466,Z466⟩,(R u32 (R u28 Z1399 28) 32),(R u37 Z2278 37),(R u57 Z3003 57)⟩,⟨⟨Z671,Z4006,Z671,Z671⟩,(R u32 Z1614 32),Z2411,Z3296⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4098,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u37 Z1911 37),(R (R u115 Z2645 115) u123 123),Z3578⟩⟩,⟨⟨⟨Z162,Z3833,Z162,Z162⟩,(R u85 Z1169 85),Z2183,Z2887⟩,⟨⟨Z525,Z3940,Z525,Z525⟩,(R u85 Z1481 85),Z2339,(R u57 Z3117 57)⟩,⟨⟨(R Z723 u74 74),Z4024,(R Z723 u74 74),(R Z723 u74 74)⟩,(R u36 Z1723 36),Z2439,Z3326⟩,⟨⟨Z923,Z4127,Z923,Z923⟩,(R u37 Z1962 37),(R u115 Z2680 115),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1031,Z4155,Z1031,Z1031⟩,(R u36 Z2022 36),Z2770⟩,⟨⟨Z343,Z3880,Z343,Z343⟩,(R Z1232 u96 96),Z2224,(R u57 Z2920 57)⟩,⟨⟨Z565,(R Z3965 u91 91),Z565,Z565⟩,Z1532,Z2369,Z3199⟩,⟨⟨Z776,Z4048,Z776,Z776⟩,(R u115 Z1810 115),Z2487,Z3445⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1080 21),(R u57 Z2070 57),Z2806⟩,⟨⟨(R u1 Z408 1),Z3905,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1319,Z2250,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z645,(R Z3986 u91 91),Z645,Z645⟩,(R u32 Z1563 32),Z2389,Z3241⟩,⟨⟨Z804,Z4083,Z804,Z804⟩,(R u101 Z1890 101),(R Z2588 u122 122),Z3517⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3820,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1132 21),Z2140,Z2859⟩,⟨⟨Z475,Z3926,Z475,Z475⟩,(R u32 (R u28 Z1405 28) 32),(R u101 Z2304 101),Z3052⟩,⟨⟨Z684,Z4010,Z684,Z684⟩,(R u32 (R u28 Z1623 28) 32),Z2415,Z3304⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4102,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u101 Z1933 101),(R u36 Z2659 36),Z3613⟩⟩,⟨⟨⟨Z178,Z3858,Z178,Z178⟩,Z1182,Z2193,Z2897⟩,⟨⟨Z532,Z3944,Z532,Z532⟩,(R u85 Z1490 85),Z2343,(R u121 Z3138 121)⟩,⟨⟨Z749,Z4029,Z749,Z749⟩,(R u36 Z1728 36),(R Z2458 u64 64),Z3333⟩,⟨⟨Z927,Z4131,Z927,Z927⟩,(R u37 Z1972 37),Z2688,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3724,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1040 u92 92),Z4160,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u36 Z2029 36),Z2778⟩,⟨⟨Z353,Z3884,Z353,Z353⟩,(R u57 Z1248 57),(R u36 Z2228 36),(R u57 Z2924 57)⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z3971,(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,Z1544,Z2373,(R Z3206 u122 122)⟩,⟨⟨(R u32 Z783 32),(R Z4054 u91 91),(R u32 Z783 32),(R u32 Z783 32)⟩,(R u36 Z1821 36),Z2541,Z3454⟩⟩,⟨⟨⟨Z88,Z3769,Z88,Z88⟩,(R u85 Z1104 85),(R u121 Z2093 121),(R Z2832 u51 51)⟩,⟨⟨(R u65 Z443 65),Z3910,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2256,(R u57 Z2951 57)⟩,⟨⟨Z651,Z3995,Z651,Z651⟩,Z1572,Z2395,(R Z3259 u123 123)⟩,⟨⟨Z810,Z4087,Z810,Z810⟩,(R u101 Z1895 101),(R u115 Z2626 115),Z3524⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3824,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1144 21),Z2154,Z2869⟩,⟨⟨Z479,Z3931,Z479,Z479⟩,(R u32 (R u28 Z1411 28) 32),(R u101 Z2322 101),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z695,Z4014,Z695,Z695⟩,(R u37 (R u1 Z1672 1) 37),Z2420,(R Z3316 u96 96)⟩,⟨⟨Z883,Z4118,Z883,Z883⟩,(R u101 Z1938 101),(R u36 Z2664 36),Z3617⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3862,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u32 Z1200 32),Z2198,Z2906⟩,⟨⟨Z539,Z3950,Z539,Z539⟩,(R u32 Z1501 32),Z2347,Z3155⟩,⟨⟨Z756,Z4033,Z756,Z756⟩,Z1755,Z2465,Z3341⟩,⟨⟨(R Z959 u51 51),Z4136,(R Z959 u51 51),(R Z959 u51 51)⟩,(R u101 Z1986 101),(R u37 (R u21 Z2719 21) 37),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3742,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4165,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z2046,Z2793⟩,⟨⟨Z391,Z3896,Z391,Z391⟩,(R u121 Z1271 121),(R u36 Z2232 36),(R u57 Z2928 57)⟩,⟨⟨(R Z616 u92 92),Z3978,(R Z616 u92 92),(R Z616 u92 92)⟩,(R Z1548 u96 96),Z2377,Z3211⟩,⟨⟨(R u32 Z787 32),(R Z4059 u91 91),(R u32 Z787 32),(R u32 Z787 32)⟩,(R u36 Z1839 36),Z2563,Z3463⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3776,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1108 85),(R u121 Z2106 121),Z2840⟩,⟨⟨(R u65 Z450 65),Z3917,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 (R u28 Z1395 28) 32),Z2265,(R u57 Z2955 57)⟩,⟨⟨(R Z666 u69 69),Z3999,(R Z666 u69 69),(R Z666 u69 69)⟩,(R (R Z1601 u91 91) u96 96),Z2401,Z3291⟩,⟨⟨Z821,Z4093,Z821,Z821⟩,Z1905,(R u115 Z2639 115),Z3564⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3828,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1159 85),(R (R Z2168 u74 74) u122 122),(R Z2881 u64 64)⟩,⟨⟨Z518,Z3936,Z518,Z518⟩,(R u21 Z1452 21),Z2332,Z3105⟩,⟨⟨Z707,(R Z4018 u91 91),Z707,Z707⟩,(R u101 (R u65 Z1698 65) 101),Z2428,Z3320⟩,⟨⟨Z904,Z4122,Z904,Z904⟩,Z1958,(R u115 Z2674 115),Z3635⟩⟩,⟨⟨⟨Z287,Z3868,Z287,Z287⟩,Z1214,Z2209,Z2910⟩,⟨⟨Z547,Z3955,Z547,Z547⟩,(R u32 Z1511 32),Z2354,(R Z3180 u64 64)⟩,⟨⟨Z762,Z4039,Z762,Z762⟩,(R Z1760 u100 100),Z2477,Z3412⟩,⟨⟨(R u115 Z981 115),Z4140,(R u115 Z981 115),(R u115 Z981 115)⟩,(R u101 Z1997 101),(R u101 (R u85 Z2745 85) 101),Z3680⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
