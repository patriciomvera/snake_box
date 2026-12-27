import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (lf 12684992677) (lf 14966972559) (lf 69826572574799)) (node (node (lf 1204243) (lf 11275624488) (lf 1204243) (lf 1204243)) (lf 11363446580124630417428) (lf 9076798001593970114710) (lf 16980549813)) (node (node (lf 120407060603027) (lf 15772074038) (lf 120407060603027) (lf 120407060603027)) (lf 12684992669) (lf 105785658228184424664121374) (lf 141304224686305)) (node (node (lf 30239321546759) (lf 17047576702) (lf 30239321546759) (lf 30239321546759)) (lf 127008023109831) (lf 9076870068535266394278) (lf 3277119))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 123709085556881) (lf 9372026984762365821102)) (node (node (lf 46732801122309) (lf 15302156388) (lf 46732801122309) (lf 46732801122309)) (lf 11437260579666835849238) (lf 16846119067) (lf 8523833435)) (node (node (lf 121506572181645) (lf 1597547) (lf 121506572181645) (lf 121506572181645)) (lf 12819325087) (lf 140202699514015) (lf 3547567)) (node (lf 127005338427527) (lf 127556637982856) (lf 132506789404901) (lf 3293515))) (node (node (node (lf 11208417415) (lf 92369446043676) (lf 11208417415) (lf 11208417415)) (lf 11216124826914795126800) (lf 14698602707) (lf 141303419314385)) (node (node (lf 30238650327047) (lf 13087604776) (lf 30238650327047) (lf 30238650327047)) (lf 3825655849) (lf 123709890978005) (lf 1711436585126035516)) (node (node (lf 53328528793617) (lf 139652204838996) (lf 53328528793617) (lf 53328528793617)) (lf 140750240579760) (lf 140752589668560) (lf 3326247)) (node (lf 97318121824393) (lf 1053962173398220994) (lf 1941739) (lf 3514795))) (node (node (node (lf 42333143965709) (lf 92369580261406) (lf 42333143965709) (lf 42333143965709)) (lf 3557187603) (lf 1098999269653250196) (lf 2007267)) (node (node (lf 118208171532423) (lf 123157382692916) (lf 118208171532423) (lf 118208171532423)) (lf 33539064504349) (lf 8265136760400524181660) (lf 1720444884831944766)) (node (node (lf 55528088969221) (lf 126459138850916) (lf 55528088969221) (lf 55528088969221)) (lf 11953868503918561476612) (lf 9003074085041039229124) (lf 3424565)) (node (lf 1433763) (lf 15906480269) (lf 132507057823949) (lf 3211631)))) (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218125) (lf 62127843434513) (lf 110620845065368920025317422)) (node (node (lf 10134659219) (lf 12215148598) (lf 10134659219) (lf 10134659219)) (lf 103915996881045) (lf 189122443133012) (lf 17114783975)) (node (node (lf 981886983952629915) (lf 14227767363) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100905971869) (lf 123710025162959) (lf 1157564759124345056)) (node (lf 56628540137479) (lf 14027382981) (lf 9076870067985174806694) (lf 3227973))) (node (node (node (lf 2617319431) (lf 9663963152) (lf 2617319431) (lf 2617319431)) (lf 11745419407) (lf 8855446076609906966672) (lf 62129856946225)) (node (node (lf 14295408787) (lf 1925155) (lf 14295408787) (lf 14295408787)) (lf 105015642742935) (lf 53332555816989) (lf 16980599003)) (node (node (lf 990895282651873420) (lf 16912449603) (lf 990895282651873420) (lf 990895282651873420)) (lf 17114325175) (lf 9371954918370892693662) (lf 3178773)) (node (lf 8486285992611741450374) (lf 745549) (lf 132506789404841) (lf 3490133))) (node (node (node (lf 1122313) (lf 13087506460) (lf 1122313) (lf 1122313)) (lf 16174686383) (lf 1744981) (lf 9445818464107210014896)) (node (node (lf 10671546515) (lf 125355600674856) (lf 10671546515) (lf 10671546515)) (lf 4094124083) (lf 121510733455517) (lf 139104127525053)) (node (node (lf 319523) (lf 14362173526) (lf 319523) (lf 319523)) (lf 17181409456) (lf 106993846205060452603936802) (lf 3522857)) (node (lf 792726454291169416) (lf 7315529805) (lf 1941613) (lf 3391845))) (node (node (node (lf 43432789811215) (lf 13087522846) (lf 43432789811215) (lf 43432789811215)) (lf 12550840499) (lf 52232641470535) (lf 2023651)) (node (node (lf 10134659209) (lf 15772057652) (lf 10134659209) (lf 10134659209)) (lf 68723570810925) (lf 69825498701915) (lf 9445881521099734106334)) (node (node (lf 88255274414894044026257412) (lf 138553766936676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 125908377247941) (lf 9003074083391570215076) (lf 3359031)) (node (lf 1925307) (lf 6376005711) (lf 132507057627309) (lf 3375473)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 16174948559) (lf 132507192058031)) (node (node (lf 10403111059) (lf 1597603) (lf 10403111059) (lf 10403111059)) (lf 1098981675319574676) (lf 8255168603) (lf 16577781943)) (node (node (lf 33537051025429) (lf 15033172035) (lf 33537051025429) (lf 33537051025429)) (lf 69823216705591) (lf 123710025097375) (lf 3252619)) (node (lf 100617059377319) (lf 14027382921) (lf 57731273498665) (lf 3162439))) (node (node (node (lf 4765048839) (lf 116557896908816) (lf 4765048839) (lf 4765048839)) (lf 16040452239) (lf 5704933395) (lf 13577312604388730732592)) (node (node (lf 14295474325) (lf 16107462768) (lf 14295474325) (lf 14295474325)) (lf 855784546461073558) (lf 53332555767837) (lf 9372081034554964132026)) (node (node (lf 86441664369572614550765582) (lf 117661971955796) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 140200551866551) (lf 6510338129) (lf 3440925)) (node (lf 31338833174565) (lf 1679555) (lf 15638241449) (lf 3178841))) (node (node (node (lf 9731907719) (lf 125354795368476) (lf 9731907719) (lf 9731907719)) (lf 16174686381) (lf 117112149942421) (lf 9445818463007429755056)) (node (node (lf 12282224791) (lf 131952670539816) (lf 12282224791) (lf 12282224791)) (lf 94905178124558541550665754) (lf 123709890928797) (lf 9445872513899808129212)) (node (node (lf 1368227) (lf 139652339056726) (lf 1368227) (lf 1368227)) (lf 680003) (lf 59930162520101) (lf 3260715)) (node (lf 1044931881915957384) (lf 14027432133) (lf 68727060930637) (lf 3359079))) (node (node (node (lf 927828394321764486) (lf 125354929586206) (lf 927828394321764486) (lf 927828394321764486)) (lf 12550824083) (lf 118211661586583) (lf 2056403)) (node (node (lf 10067542152) (lf 12214362166) (lf 10067542152) (lf 10067542152)) (lf 11658900734477227884572) (lf 53332689936415) (lf 9445881518900173848766)) (node (node (lf 125906229502117) (lf 131956831289446) (lf 125906229502117) (lf 125906229502117)) (lf 56630687883271) (lf 13208364209916567371846) (lf 3506487)) (node (lf 7315267629) (lf 7449862223) (lf 139104127393965) (lf 3482023)))) (node (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 15101206733) (lf 140203773452495)) (node (node (lf 1220629) (lf 14362632278) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 16846135515) (lf 2056315)) (node (node (lf 51131384602653) (lf 15435874371) (lf 51131384602653) (lf 51131384602653)) (lf 69823216672799) (lf 140202699612319) (lf 3350935)) (node (lf 127005875314855) (lf 15637979273) (lf 7584161893) (lf 3162443))) (node (node (node (lf 13355786375) (lf 15771762704) (lf 13355786375) (lf 13355786375)) (lf 26941055115281) (lf 102157552558725185994768402) (lf 132507192074417)) (node (node (lf 1237015) (lf 17046986878) (lf 1237015) (lf 1237015)) (lf 1107989974220062870) (lf 68725718556749) (lf 1711436586065690716)) (node (node (lf 999903581552459926) (lf 14227955796) (lf 999903581552459926) (lf 999903581552459926)) (lf 17248542909) (lf 141302345474257) (lf 3227941)) (node (lf 89464347826474012186542088) (lf 1794255) (lf 893035) (lf 3211615))) (node (node (node (lf 11342520455) (lf 138548935098396) (lf 11342520455) (lf 11342520455)) (lf 8855234388183685070992) (lf 990909030104334484) (lf 811059)) (node (node (lf 14429905047) (lf 12080144436) (lf 14429905047) (lf 14429905047)) (lf 16845873339) (lf 139103053717709) (lf 69827243663455)) (node (node (lf 29140078370853) (lf 15772418144) (lf 29140078370853) (lf 29140078370853)) (lf 1728707) (lf 13134550210374361710628) (lf 3178801)) (node (lf 1433773) (lf 15906480325) (lf 110016382146554406048989228) (lf 3539303))) (node (node (node (lf 936828446616682632) (lf 131951999451166) (lf 936828446616682632) (lf 936828446616682632)) (lf 31339638579237) (lf 999917328870719638) (lf 1728691)) (node (node (lf 32437673631771) (lf 123157516910646) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021045) (lf 69825364418639) (lf 17249067261)) (node (node (lf 1026919682631049378) (lf 16108052592) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 13893165191) (lf 131407277777063) (lf 3522875)) (node (lf 11879686309) (lf 14966972615) (lf 1957999) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 286725) (lf 286725)) (lf 11611185293) (lf 16040714383) (lf 69826572574767)) (node (node (lf 1543675923) (lf 12080021539) (lf 1543675923) (lf 1543675923)) (lf 11363464594523139899412) (lf 712789) (lf 16443547861)) (node (node (lf 120409073901723) (lf 131953610063926) (lf 120409073901723) (lf 120409073901723)) (lf 16980091053) (lf 123710025195735) (lf 17249050865)) (node (node (lf 56628540153895) (lf 138554572243056) (lf 56628540153895) (lf 56628540153895)) (lf 118211393151111) (lf 8781695141208057757862) (lf 3350935))) (node (node (node (lf 78582687194285503361908741) (lf 3539327) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12819243183) (lf 16175079633) (lf 9372022478413690945710)) (node (node (lf 10182981046450943836164) (lf 15435874339) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11437260579116744491030) (lf 9224371956933029675162) (lf 8523833403)) (node (node (lf 846763051944411276) (lf 1925315) (lf 846763051944411276) (lf 846763051944411276)) (lf 17114325179) (lf 8265145767599913156766) (lf 3383707)) (node (lf 127005875298439) (lf 127557309087880) (lf 15638257893) (lf 3342667))) (node (node (node (lf 13355901063) (lf 98966515908636) (lf 13355901063) (lf 13355901063)) (lf 11879702697) (lf 14430134419) (lf 141303419314353)) (node (node (lf 47832447049751) (lf 116559507521576) (lf 47832447049751) (lf 47832447049751)) (lf 3825639465) (lf 139103322218715) (lf 141304224653533)) (node (node (lf 53328528777233) (lf 123159664394326) (lf 53328528777233) (lf 53328528777233)) (lf 17181425852) (lf 140752589652176) (lf 3375401)) (node (lf 128104984289447) (lf 1679437) (lf 1958123) (lf 3228003))) (node (node (node (lf 112161729937549) (lf 98966650126366) (lf 112161729937549) (lf 112161729937549)) (lf 3959873587) (lf 1761367) (lf 2007251)) (node (node (lf 118209782210711) (lf 125356405981236) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860085) (lf 9298167940976811278492) (lf 1720444884026638398)) (node (node (lf 55528894341157) (lf 15301697636) (lf 55528894341157) (lf 55528894341157)) (lf 14295867589) (lf 9003074085041039229092) (lf 3473717)) (node (lf 1532079) (lf 8707854109071898083468) (lf 132507057823917) (lf 3244399)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 8707709976289488437388) (lf 62128917192721) (lf 110621361578709332567638062)) (node (node (lf 10403094675) (lf 548899) (lf 10403094675) (lf 10403094675)) (lf 134702859460757) (lf 1794139) (lf 17114783959)) (node (node (lf 981886983818403986) (lf 14228676692) (lf 981886983818403986) (lf 981886983818403986)) (lf 9298010295745849426076) (lf 140202833862871) (lf 3162371)) (node (lf 88858040197222780681601030) (lf 15637995717) (lf 1908841) (lf 3260741))) (node (node (node (lf 4764803079) (lf 10939924496) (lf 4764803079) (lf 4764803079)) (lf 16040452263) (lf 1728595) (lf 13577312605488510992464)) (node (node (lf 117108525670547) (lf 1335403) (lf 117108525670547) (lf 117108525670547)) (lf 135802505322663) (lf 68725718605909) (lf 16980598971)) (node (node (lf 990895282651824268) (lf 16913031292) (lf 990895282651824268) (lf 990895282651824268)) (lf 12819226783) (lf 9371950412022486253726) (lf 3227925)) (node (lf 8486322024707295297670) (lf 647235) (lf 15638257833) (lf 3408215))) (node (node (node (lf 22541129293831) (lf 116558702215196) (lf 22541129293831) (lf 22541129293831)) (lf 11879686313) (lf 51132995510293) (lf 8892402629997261095088)) (node (node (lf 12282159251) (lf 126455112319016) (lf 12282159251) (lf 12282159251)) (lf 8254890043) (lf 139103053766813) (lf 9445872513900345131228)) (node (node (lf 417827) (lf 15772336214) (lf 417827) (lf 417827)) (lf 1597507) (lf 15504023779) (lf 3162411)) (node (lf 1044931881915957412) (lf 5436448781) (lf 68727060930661) (lf 3424613))) (node (node (node (lf 113809185431687) (lf 116558836432926) (lf 113809185431687) (lf 113809185431687)) (lf 12148170899) (lf 52232641470487) (lf 2023635)) (node (node (lf 10067542152) (lf 131953475846196) (lf 10067542152) (lf 10067542152)) (lf 68723570810909) (lf 69825498701911) (lf 9445881521099734106302)) (node (node (lf 99517413531813) (lf 139653278580836) (lf 99517413531813) (lf 99517413531813)) (lf 1026937276964839618) (lf 9003074085041038983332) (lf 3408183)) (node (lf 1053944579064430754) (lf 7449747535) (lf 139104127590605) (lf 3408241)))) (node (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 14027448465) (lf 140203907735759)) (node (node (lf 12013723795) (lf 14227767331) (lf 12013723795) (lf 12013723795)) (lf 1098977826827436180) (lf 104576584825608357357961242) (lf 16577650871)) (node (node (lf 51129237069845) (lf 15033983072) (lf 51129237069845) (lf 51129237069845)) (lf 69823216705567) (lf 140202833862815) (lf 3260675)) (node (lf 96218610196615) (lf 15637995657) (lf 7584161895) (lf 3211591))) (node (node (node (lf 9597689991) (lf 117657408552976) (lf 9597689991) (lf 9597689991)) (lf 1450033) (lf 6107619411) (lf 132507192107241)) (node (node (lf 14295670933) (lf 16912449571) (lf 14295670933) (lf 14295670933)) (lf 1107989974220161190) (lf 68725987057741) (lf 2072701)) (node (node (lf 122606218043535) (lf 123159530176596) (lf 122606218043535) (lf 122606218043535)) (lf 140200551833775) (lf 6510321745) (lf 3490079)) (node (lf 26940786663433) (lf 1794253) (lf 16175145129) (lf 3391835))) (node (node (node (lf 9731907719) (lf 126454307012636) (lf 9731907719) (lf 9731907719)) (lf 11879653521) (lf 121510330671253) (lf 1007715)) (node (node (lf 14429708439) (lf 138549740404776) (lf 14429708439) (lf 14429708439)) (lf 12819341499) (lf 139103322218701) (lf 9335178535360133824700)) (node (node (lf 1466531) (lf 125359358771296) (lf 1466531) (lf 1466531)) (lf 811075) (lf 59930162274341) (lf 3309867)) (node (lf 1044931881915941000) (lf 14832771277) (lf 68727060930605) (lf 3408231))) (node (node (node (lf 927837190414786694) (lf 126454441230366) (lf 927837190414786694) (lf 927837190414786694)) (lf 6863008549520194945170) (lf 135804653068487) (lf 2056371)) (node (node (lf 1228936) (lf 13087719478) (lf 1228936) (lf 1228936)) (lf 12685107381) (lf 69825498701855) (lf 9408965512754617893054)) (node (node (lf 810742502202319010) (lf 138553901154406) (lf 810742502202319010) (lf 810742502202319010)) (lf 12027664488512300269574) (lf 13208364209916567371814) (lf 3522871)) (node (lf 4094009381) (lf 14027448519) (lf 8855504637150434525356) (lf 3359091)))) (node (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (lf 4228243471) (lf 16174948557) (lf 140203773452463)) (node (node (lf 29139004465171) (lf 15033172003) (lf 29139004465171) (lf 29139004465171)) (lf 11437260579666835947558) (lf 14832853147) (lf 8523849851)) (node (node (lf 85837127663781805736280084) (lf 15436636262) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823216607263) (lf 140202699579599) (lf 3391749)) (node (lf 127004935774343) (lf 127557309087940) (lf 62129454227497) (lf 3195211))) (node (node (node (lf 10134610055) (lf 86871887822876) (lf 10134610055) (lf 10134610055)) (lf 62125695672361) (lf 14430150867) (lf 141303419363537)) (node (node (lf 30238650327059) (lf 98967321215016) (lf 30238650327059) (lf 30238650327059)) (lf 9076653868811560468630) (lf 68725718556701) (lf 1711436586065690684)) (node (node (lf 999903581552427150) (lf 15772319828) (lf 999903581552427150) (lf 999903581552427150)) (lf 17248542897) (lf 1153045214564942032) (lf 3309861)) (node (lf 89464347826477860678582280) (lf 1925327) (lf 909419) (lf 3318163))) (node (node (node (lf 1187977) (lf 139648446742556) (lf 1187977) (lf 1187977)) (lf 1466419) (lf 1098999269653364884) (lf 1666398938913718322)) (node (node (lf 100615985488019) (lf 13087703092) (lf 100615985488019) (lf 100615985488019)) (lf 12819325083) (lf 121510330736797) (lf 69826438225983)) (node (node (lf 55528357437477) (lf 131956428636256) (lf 55528357437477) (lf 55528357437477)) (lf 1859779) (lf 13134568224772871192612) (lf 3211569)) (node (lf 1417379) (lf 13758931085) (lf 110016824881924623630434348) (lf 3178861))) (node (node (node (lf 7674638247921714299016) (lf 138549069316126) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 33538661834773) (lf 1108007568553951382) (lf 9224480056518695862450)) (node (node (lf 50029859676187) (lf 125356540198966) (lf 50029859676187) (lf 50029859676187)) (lf 12685058221) (lf 69825364418591) (lf 141304358904033)) (node (node (lf 1368103) (lf 16912449643) (lf 1368103) (lf 1368103)) (lf 15503909063) (lf 128108608413863) (lf 3178813)) (node (lf 12685025453) (lf 16040714439) (lf 69826572574823) (lf 3375481))))) (node (node (node (node (node (lf 286727) (lf 3506553) (lf 286727) (lf 286727)) (lf 15906218149) (lf 1712209) (lf 69826438291535)) (node (node (lf 5570207763) (lf 12080930868) (lf 5570207763) (lf 5570207763)) (lf 11363464596172608667668) (lf 794711) (lf 16443547829)) (node (node (lf 837756402579759250) (lf 138550679928886) (lf 837756402579759250) (lf 837756402579759250)) (lf 16980091037) (lf 140202833862875) (lf 17249050849)) (node (node (lf 56627600613383) (lf 139654083887216) (lf 56627600613383) (lf 56627600613383)) (lf 127008023044231) (lf 9076843046387410583718) (lf 3547567))) (node (node (node (lf 1105927) (lf 85771570872336) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 15101206673) (lf 1974385)) (node (node (lf 10537312403) (lf 15436374118) (lf 10537312403) (lf 10537312403)) (lf 105015642841239) (lf 1810525) (lf 8255135803)) (node (node (lf 990878240020267148) (lf 16107044931) (lf 990878240020267148) (lf 990878240020267148)) (lf 12819292335) (lf 9371954918371161194654) (lf 3178761)) (node (lf 6715398561535624495238) (lf 127557309071496) (lf 128108608659625) (lf 3211601))) (node (node (node (lf 13356032135) (lf 100066027552796) (lf 13356032135) (lf 13356032135)) (lf 132503030849705) (lf 14698569875) (lf 132506789224625)) (node (node (lf 47832446984199) (lf 117659019165736) (lf 47832446984199) (lf 47832446984199)) (lf 1531963) (lf 123709890977949) (lf 141304224522429)) (node (node (lf 1335331) (lf 125358687682646) (lf 1335331) (lf 1335331)) (lf 140750240579760) (lf 1859683) (lf 3408169)) (node (lf 97318121808009) (lf 5436448837) (lf 1925347) (lf 3309923))) (node (node (node (lf 112161730035853) (lf 100066161770526) (lf 112161730035853) (lf 112161730035853)) (lf 3691405331) (lf 5839151175) (lf 2007219)) (node (node (lf 118209782145159) (lf 126455917625396) (lf 118209782145159) (lf 118209782145159)) (lf 68723570860061) (lf 9298154428528259072156) (lf 140204578824383)) (node (node (lf 55528894275589) (lf 15772450916) (lf 55528894275589) (lf 55528894275589)) (lf 15369609413) (lf 8707908163813707907236) (lf 3506485)) (node (lf 1925295) (lf 1695823) (lf 139104396091597) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 12396644407632502292496) (lf 140203907735783)) (node (node (lf 12013707411) (lf 1597475) (lf 12013707411) (lf 12013707411)) (lf 846776247694688404) (lf 6376104027) (lf 17114783927)) (node (node (lf 981886983952621714) (lf 14362001475) (lf 981886983952621714) (lf 981886983952621714)) (lf 1564735) (lf 123710025162911) (lf 3187075)) (node (lf 88859811084653856798556166) (lf 13356277897) (lf 62129454243941) (lf 3293509))) (node (node (node (lf 2617434119) (lf 98965710602256) (lf 2617434119) (lf 2617434119)) (lf 12819226767) (lf 5839167571) (lf 13577312605488510992432)) (node (node (lf 117110136283283) (lf 1925283) (lf 117110136283283) (lf 117110136283283)) (lf 135802505322647) (lf 68725718605853) (lf 17114816731)) (node (node (lf 1302559) (lf 17046683715) (lf 1302559) (lf 1302559)) (lf 17114325167) (lf 1843297) (lf 3277077)) (node (lf 1384489) (lf 12175328519692063703106) (lf 16175145189) (lf 3473751))) (node (node (node (lf 22541129293829) (lf 117658213859356) (lf 22541129293829) (lf 22541129293829)) (lf 132503030833321) (lf 12544200348022960848916) (lf 9445818464107209818288)) (node (node (lf 14429642899) (lf 11275165736) (lf 14429642899) (lf 14429642899)) (lf 4228341811) (lf 123709890928845) (lf 9445872513900345131196)) (node (node (lf 811043) (lf 131955757547606) (lf 811043) (lf 811043)) (lf 565315) (lf 8634112179769926238370) (lf 3195179)) (node (lf 8560081976655523119240) (lf 6241755205) (lf 62129722662989) (lf 3457381))) (node (node (node (lf 96217938911367) (lf 117658348077086) (lf 96217938911367) (lf 96217938911367)) (lf 12550856883) (lf 12617996332616565440534) (lf 2023603)) (node (node (lf 10067542152) (lf 138550545711156) (lf 10067542152) (lf 10067542152)) (lf 68723570745373) (lf 53332690001951) (lf 9445881521099733975230)) (node (node (lf 125905692598437) (lf 15435915366) (lf 125905692598437) (lf 125905692598437)) (lf 1630279) (lf 1892455) (lf 3424567)) (node (lf 1417261) (lf 6375989319) (lf 139104127590573) (lf 3441009)))) (node (node (node (node (lf 106663500726406) (lf 3473789) (lf 106663500726406) (lf 106663500726406)) (lf 4228243495) (lf 132506252353743) (lf 140203907735727)) (node (node (lf 14161207443) (lf 14228414548) (lf 14161207443) (lf 14161207443)) (lf 9002857884217955877012) (lf 14967087323) (lf 860217)) (node (node (lf 51131384569883) (lf 15301640259) (lf 51131384569883) (lf 51131384569883)) (lf 34638307647519) (lf 140202699612375) (lf 3293443)) (node (lf 127005338443943) (lf 15638077637) (lf 62129454243881) (lf 3227975))) (node (node (node (lf 10134560903) (lf 123154966773776) (lf 10134560903) (lf 10134560903)) (lf 26941189333009) (lf 5839151123) (lf 132507192107217)) (node (node (lf 117110136348821) (lf 16912769148) (lf 117110136348821) (lf 117110136348821)) (lf 1107989974220161174) (lf 53332555702301) (lf 68727732019261)) (node (node (lf 855771350710796430) (lf 125358553464916) (lf 855771350710796430) (lf 855771350710796430)) (lf 9371806279240076607646) (lf 12986944728738600452128) (lf 3522847)) (node (lf 89464347826477860678582308) (lf 1925325) (lf 1080992019110461608) (lf 3440987))) (node (node (node (lf 11342520455) (lf 15771861020) (lf 11342520455) (lf 11342520455)) (lf 16174686377) (lf 134705007206549) (lf 1007667)) (node (node (lf 12282159239) (lf 139649252048936) (lf 12282159239) (lf 12282159239)) (lf 12685107379) (lf 123709890863261) (lf 9445872510601273245884)) (node (node (lf 1859747) (lf 126458870415456) (lf 1859747) (lf 1859747)) (lf 1614019) (lf 13134568226422340206660) (lf 3326251)) (node (lf 385059) (lf 15906513101) (lf 68726792429645) (lf 3424615))) (node (node (node (lf 927837191354310790) (lf 10604077086) (lf 927837191354310790) (lf 927837191354310790)) (lf 1482805) (lf 122609976533143) (lf 1859795)) (node (node (lf 1212552) (lf 116560447045686) (lf 1212552) (lf 1212552)) (lf 12685107357) (lf 69825364451415) (lf 141304359002353)) (node (node (lf 1026915284316102818) (lf 139653412798566) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 14430101703) (lf 13208337187768711561254) (lf 3391803)) (node (lf 7315234853) (lf 14966989007) (lf 9298240007368015970476) (lf 3391859)))) (node (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 14027432081) (lf 9372026984762366017742)) (node (node (lf 29139004465157) (lf 15033720928) (lf 29139004465157) (lf 29139004465157)) (lf 11437260579666835947542) (lf 14967070931) (lf 8389615707)) (node (node (lf 85837127663781805736230924) (lf 876611) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11732412989545260630046) (lf 122609976598687) (lf 3416479)) (node (lf 100617059360903) (lf 114362498449544) (lf 7047258153) (lf 3244363))) (node (node (node (lf 11208351879) (lf 10469269532) (lf 11208351879) (lf 11208351879)) (lf 62125695639569) (lf 14698586323) (lf 132507057856721)) (node (node (lf 47830836371475) (lf 100066832859176) (lf 47830836371475) (lf 47830836371475)) (lf 31339772813353) (lf 68725718491165) (lf 1711436586065559612)) (node (node (lf 18144022470673) (lf 131955623329876) (lf 18144022470673) (lf 18144022470673)) (lf 17248526513) (lf 123709958095056) (lf 3211559)) (node (lf 89464347826477860678565896) (lf 1794243) (lf 876643) (lf 3473761))) (node (node (node (lf 1384585) (lf 10603487262) (lf 1384585) (lf 1384585)) (lf 3691421747) (lf 1098995421161226388) (lf 2023669)) (node (node (lf 118208171532435) (lf 116560312827956) (lf 118208171532435) (lf 118208171532435)) (lf 16845889723) (lf 139103053717661) (lf 1720444884832075870)) (node (node (lf 29139809902597) (lf 138553498501216) (lf 29139809902597) (lf 29139809902597)) (lf 1613893) (lf 13134568226422339960868) (lf 3375413)) (node (lf 1532077) (lf 15906611405) (lf 110016824868412175078228012) (lf 3309933))) (node (node (node (lf 936845489248256136) (lf 139648580960286) (lf 936845489248256136) (lf 936845489248256136)) (lf 11363464596172608782372) (lf 1108003719927611542) (lf 16980549861)) (node (node (lf 87421711769747) (lf 126456051843126) (lf 87421711769747) (lf 87421711769747)) (lf 12685058205) (lf 69825364353055) (lf 17249067249)) (node (node (lf 30239724216359) (lf 16913358972) (lf 30239724216359) (lf 30239724216359)) (lf 14430036103) (lf 131407143297191) (lf 3277117)) (node (lf 11879686285) (lf 13893165199) (lf 62129856897103) (lf 3408249))))) (node (node (node (node (node (lf 286739) (lf 3539321) (lf 286739) (lf 286739)) (lf 15906349229) (lf 62128917192783) (lf 69826438291503)) (node (node (lf 82814444134824463330082835) (lf 12214255651) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103915996995733) (lf 794709) (lf 16443416757)) (node (node (lf 981871590655615122) (lf 139650191573046) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905971885) (lf 123710025195679) (lf 17248952545)) (node (node (lf 56628540203047) (lf 139654889193596) (lf 56628540203047) (lf 56628540203047)) (lf 8486466157489704943750) (lf 9076870068535266164902) (lf 3178821))) (node (node (node (lf 1543577607) (lf 86871082516496) (lf 1543577607) (lf 1543577607)) (lf 12819226791) (lf 16174948497) (lf 62129856946257)) (node (node (lf 12147925139) (lf 876579) (lf 12147925139) (lf 12147925139)) (lf 100617327796375) (lf 68725987057755) (lf 17114833147)) (node (node (lf 990895282651873428) (lf 16107724912) (lf 990895282651873428) (lf 990895282651873428)) (lf 12819292319) (lf 9371954918371161129118) (lf 3490067)) (node (lf 8486322024707362447522) (lf 647245) (lf 16175145191) (lf 3277139))) (node (node (node (lf 7305658333200028598407) (lf 10469531676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702673) (lf 8043744303020015894674) (lf 9445818464107210014928)) (node (node (lf 10256777031044682629126) (lf 123156577386536) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 4228358203) (lf 139103053766869) (lf 139104664395965)) (node (node (lf 303139) (lf 126458199326806) (lf 303139) (lf 303139)) (lf 17181425840) (lf 6913040483) (lf 3457321)) (node (lf 128104984289445) (lf 6241787981) (lf 2056427) (lf 3375461))) (node (node (node (lf 25840603766799) (lf 10603749406) (lf 25840603766799) (lf 25840603766799)) (lf 12282405043) (lf 5839052823) (lf 2056439)) (node (node (lf 7896026205551422750854) (lf 12080472116) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33538661785629) (lf 1826911) (lf 140204310257855)) (node (node (lf 88255274378863047984037892) (lf 131956697071716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15369674949) (lf 9003056068993060733092) (lf 3522869)) (node (lf 1532067) (lf 5436465223) (lf 139104396091565) (lf 3342703)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (lf 3288719399) (lf 15101206735) (lf 132507192058063)) (node (node (lf 14161191059) (lf 1335363) (lf 14161191059) (lf 14161191059)) (lf 1098981675319574692) (lf 6376087635) (lf 16577781975)) (node (node (lf 1286173) (lf 14362894422) (lf 1286173) (lf 1286173)) (lf 34638576148511) (lf 140202833862863) (lf 3227907)) (node (lf 88859811120685952352403462) (lf 15638077639) (lf 7047274597) (lf 3342661))) (node (node (node (lf 4764917767) (lf 13087408144) (lf 4764917767) (lf 4764917767)) (lf 16040583343) (lf 6107603027) (lf 13577312605488242360368)) (node (node (lf 12147990677) (lf 16107044899) (lf 12147990677) (lf 12147990677)) (lf 135801968320663) (lf 68725987057749) (lf 17114816699)) (node (node (lf 86441664369572614550798358) (lf 17047249022) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 17114325151) (lf 53332690051153) (lf 3277079)) (node (lf 26940786663461) (lf 1695949) (lf 132506789388457) (lf 3539287))) (node (node (node (lf 1188959098322862084) (lf 123155772080156) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11879686289) (lf 121510330785941) (lf 9445818464106941382832)) (node (node (lf 10671546503) (lf 15771959336) (lf 10671546503) (lf 10671546503)) (lf 8254906427) (lf 139103322218709) (lf 9445872513900345000124)) (node (node (lf 1351843) (lf 138552827412566) (lf 1351843) (lf 1351843)) (lf 581699) (lf 1876069) (lf 3244331)) (node (lf 1044928033423917192) (lf 7315497029) (lf 62129722662957) (lf 3539301))) (node (node (node (lf 113810124955783) (lf 123155906297886) (lf 113810124955783) (lf 113810124955783)) (lf 12282388627) (lf 122609976631447) (lf 2056419)) (node (node (lf 1228948) (lf 139650057355316) (lf 1228948) (lf 1228948)) (lf 11658617006051033448476) (lf 69825498701903) (lf 9445881521099197104318)) (node (node (lf 125906229469349) (lf 15772467302) (lf 125906229469349) (lf 125906229469349)) (lf 56630687948871) (lf 57731273482279) (lf 3473719)) (node (lf 4094042157) (lf 7449731143) (lf 130307497500845) (lf 3457393)))) (node (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (lf 3154436111) (lf 123709085573265) (lf 132507191861423)) (node (node (lf 7748434236364146507923) (lf 14362001443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1098981675319459988) (lf 14832853203) (lf 25233784888)) (node (node (lf 33537319477269) (lf 15302418532) (lf 33537319477269) (lf 33537319477269)) (lf 69823216672815) (lf 122610245099679) (lf 3326211)) (node (lf 100616656707719) (lf 14027366537) (lf 7047274537) (lf 3293511))) (node (node (node (lf 11208302727) (lf 125353990062096) (lf 11208302727) (lf 11208302727)) (lf 62125695688745) (lf 6107586579) (lf 132507192107185)) (node (node (lf 954862087519248530) (lf 17046683683) (lf 954862087519248530) (lf 954862087519248530)) (lf 1107986125593821334) (lf 68725987057693) (lf 68726792364093)) (node (node (lf 999886538786652302) (lf 126458065109076) (lf 999886538786652302) (lf 999886538786652302)) (lf 12819341489) (lf 123710025212113) (lf 3178789)) (node (lf 89464347790445215167578120) (lf 1695939) (lf 1925227) (lf 3178845))) (node (node (node (lf 1122439) (lf 131951865233436) (lf 1122439) (lf 1122439)) (lf 16174686353) (lf 1098999269653364932) (lf 811091)) (node (node (lf 14429642887) (lf 100067638165556) (lf 14429642887) (lf 14429642887)) (lf 12685107355) (lf 139103322218653) (lf 2089087)) (node (node (lf 1351717) (lf 15033262176) (lf 1351717) (lf 1351717)) (lf 1630403) (lf 13134568226422340206628) (lf 3457327)) (node (lf 10994736881380318609442) (lf 14832738501) (lf 68726792429613) (lf 3457383))) (node (node (node (lf 1187857) (lf 15771877406) (lf 1187857) (lf 1187857)) (lf 33538930286643) (lf 1108007568553951430) (lf 1859763)) (node (node (lf 17044376608787) (lf 117659958689846) (lf 17044376608787) (lf 17044376608787)) (lf 16980091067) (lf 69825364451359) (lf 141304359002337)) (node (node (lf 1026919682362613922) (lf 16107044971) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 15503843527) (lf 13208364209916567142438) (lf 3440955)) (node (lf 7315365933) (lf 16040730831) (lf 9298226494919463764140) (lf 3539315)))) (node (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (lf 91277957943850287122137102) (lf 132506252353741) (lf 8855513644349823500462)) (node (node (lf 46732801187861) (lf 15301640227) (lf 46732801187861) (lf 46732801187861)) (lf 11437233557518980268054) (lf 14967070875) (lf 8389615675)) (node (node (lf 121506572230805) (lf 1925187) (lf 121506572230805) (lf 121506572230805)) (lf 12819325111) (lf 140202699579551) (lf 3482023)) (node (lf 127005875364007) (lf 1044949476048404616) (lf 7584161833) (lf 3260747))) (node (node (node (lf 13355835527) (lf 10940022812) (lf 13355835527) (lf 13355835527)) (lf 11215841098488869093392) (lf 14295916691) (lf 132507057660081)) (node (node (lf 47832446984211) (lf 11274838056) (lf 47832446984211) (lf 47832446984211)) (lf 3825655861) (lf 105180088500219139439820828) (lf 14020088513050138345532)) (node (node (lf 53328528793629) (lf 138552693194836) (lf 53328528793629) (lf 53328528793629)) (lf 12752224432) (lf 140752589668572) (lf 3227943)) (node (lf 92919941079177) (lf 1925339) (lf 1007723) (lf 3490145))) (node (node (node (lf 24740957921293) (lf 10940039198) (lf 24740957921293) (lf 24740957921293)) (lf 3959857203) (lf 9003002017000365523092) (lf 2056437)) (node (node (lf 118209782145171) (lf 117659824472116) (lf 118209782145171) (lf 118209782145171)) (lf 1548349) (lf 139103053652125) (lf 1720444884832075838)) (node (node (lf 55528894308389) (lf 139653010145376) (lf 55528894308389) (lf 55528894308389)) (lf 55531042021381) (lf 130307497435301) (lf 3391797)) (node (lf 1925293) (lf 14832738445) (lf 139104396091621) (lf 3342701))) (node (node (node (lf 936845489248239752) (lf 11274616867) (lf 936845489248239752) (lf 936845489248239752)) (lf 11363464596172608782356) (lf 1108007568553853078) (lf 16980549845)) (node (node (lf 120407194837147) (lf 12214689846) (lf 120407194837147) (lf 120407194837147)) (lf 16980091061) (lf 105784551419033653416149022) (lf 17249067233)) (node (node (lf 56628003282983) (lf 17046683755) (lf 56628003282983) (lf 56628003282983)) (lf 15503777927) (lf 9076870068535266394310) (lf 3211583)) (node (lf 15906250925) (lf 16040845519) (lf 62129856897071) (lf 3424633))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x262647b848511f1 0x262e49884851265 0x263624384831285 0x14400a498f9316) (w 0xac433682b89323 0xa3433282968563 0xae613382b4851b 0xc644c9c69b0dc1)) (q (w 0xc8c19681ea932b 0x266602b8014932f 0x1f224cdc6ff0a85 0x26763f587c99022) (w 0x1b424cfc3db00c5 0xa42368c6d50cbe 0x146c23b46d585fa 0x196414f49a18d16))) (q (q (w 0x206c3b449a38aea 0x269e2798994934b 0x15aa4d4c811101d 0xa6a2b2c5650cc2) (w 0x59c0eb831702fa 0x1c3438887370e9e 0x15ae004870b0e1e 0x1b7a4d5c1c1067d)) (q (w 0x1ac03d49ad8bf6 0x1ba203dc3c100ca 0x4124d7c66b0ce2 0x195414e49b18116) (w 0x141c1e049b38dc2 0x198c22c49b58a22 0x19c422d445988c2 0x26de33f86cb08c3)))) (q (q (q (w 0x30c4dcc25d0539 0x19fc35386ca9377 0x26fe345847a937b 0x29c00a49c181a6) (w 0x271640d88189387 0x1af437089c7901a 0x272e34d84fb1393 0x273606480cf0029)) (q (w 0x11e623c866b08fd 0xa4223fc50906ea 0x26a43f549cf8cba 0x274e31586b913a3) (w 0x23ac47685df11c5 0x24fc2ef893493ab 0xcac0f549d7927a 0x151c2b843218642))) (q (q (w 0x206440d87fa93b3 0x1a9c37c86ce93b7 0x277e059845a93bb 0x27724f0c80b0f35) (w 0x196a4f1c2ff0d02 0x14fa3f9c7230fe6 0x20043b049e58dfe 0x279e2c9862e8ec3)) (q (w 0x1d72023c37d008d 0x27ae14d89e9934a 0x15824f6c3670741 0x16c42b049ef8bbe) (w 0x27ce15f828093e3 0x1efa4fac37b0b09 0xdec23e47bf8f82 0x27e6286847a93ef))))) (q (q (q (q (w 0x115a4fdc5170945 0x1a9c36649fd86c6 0x280634389de93ff 0x254a501c37d08f1) (w 0x2cc4254a058b1e 0x92c0f54a079086 0x24ec4cb89409413 0x85c14d4a0b912a)) (q (w 0xd8c22c42178436 0x283612a83488437 0x150a3b4c7690535 0x9744f94a0f8846) (w 0x230c05988ba93e7 0x284e40d87e89423 0x285646b80b311e9 0x237250bc5df0da1))) (q (q (w 0x2cc4a04a198cfe 0x1a0450c4a1b91de 0x23ac059893c9433 0x1d4c3dd87a0943b) (w 0xd0250fc1d7075a 0xdf400a4a2184aa 0x289633f86ce9447 0x289e34082ff0d9d)) (q (w 0x1d52514c32f068d 0x27ca3aac1d70e32 0x1ff24f5c2bf13d6 0x116a515c75f1022) (w 0x9744f54a2d8876 0x28be34682b493d7 0xad2518c1970561 0x19642ac4a3384de)))) (q (q (q (w 0xc2434086ce946b 0x28e635581ea946f 0x23724e0c51f1381 0x281e50380af0162) (w 0xe8a51dc2670521 0x7aa51ec3a107a2 0x20443af4a3f83f2 0x1ea43e087649483)) (q (w 0x1ea61be847c8ecb 0xac2521c26f0029 0xcc40f54a458322 0x288e1ab8a228663) (w 0x73a523c25503a5 0x1b42524c14f02a2 0x20043ff4a4b8b92 0x293e2818a02949b))) (q (q (w 0x11e2528c1ff03d5 0x206c3e84a538a1a 0x295e35086e094ab 0x29663358679056d) (w 0xada52dc08b0269 0x1d4c0eb4a5d84b6 0x297e25285428ea7 0x2062530c5130a81)) (q (w 0x1b8c4f38a139426 0x89c19a4a638bf6 0x284c36f4a6585a6 0x16ac0cd81d094cf) (w 0x1a5c38f880294d3 0xf64323471f8fde 0xdfc52182b694d7 0xf02521c1990d22)))))) (q (q (q (q (q (w 0x150c1fc849507ae 0x19943654a6d8a82 0x111408084a294df 0x92c0b581d2888b) (w 0x29ce12a834694e3 0x29d606b80cd0029 0x1d7c14e871d0ed5 0x29de4f982bf04ba)) (q (w 0x5253cc0af01e9 0x334434c85f10d2 0x21b253dc0d301ae 0x29ec44c890f139a) (w 0x22544e6886a94fb 0x1a4c15b49cd9216 0x5440a9888914ff 0x29d406c88889503))) (q (q (w 0x354065801494eb 0x16cc12a81d09507 0x24bc5418906950b 0x2a261828348950f) (w 0x204a3b0c7611025 0x1d8435e4a8b9002 0x2a3625b86bc8ec3 0x3b2547c4db0435)) (q (w 0x12407a4a9180b6 0x2a560a185349527 0x264a54bc05b01e5 0x272240cc7231032) (w 0x88419f4a998d36 0x2640784a9b844e 0x1eba54fc0b9153b 0x1ebe3b9846d0e42)))) (q (q (q (w 0x9f2550c3670acd 0x2a8e17584b70ec2 0x2a961d689e10fc1 0x1db2553c6a70dd1) (w 0xa6c3b6c81f1002 0x1fe43874aa98dc2 0x2ab6004874f1557 0x15842b382050be9)) (q (w 0x2ac6358867a955f 0xbe617c830703d5 0xeb40048aab0f39 0x2ace12e827c9557) (w 0x158255ac6530aad 0x1aac33d4ab78bd6 0x97414d427184e2 0x2aee0af85589573))) (q (q (w 0x6d238bc7190e2d 0x2af62cd871982be 0x1ae255fc26d03d5 0xc645544ac18d36) (w 0x2b0e0ab82809553 0xd12562c31f0685 0x172c4814ac785be 0x17a41e04ac991f6)) (q (w 0xd5c327864907e6 0x193c0ff86469597 0x7aa566c6470bee 0x1c3c0044acf8d5e) (w 0x1c8c3b4470f8e22 0x89c11083408e23 0x1da616f86bc8e47 0x1ae2568c7550fcd))))) (q (q (q (q (w 0x2afc15a4ad3879e 0xa3a56ac151033e 0x1c843a44ad784ce 0x1dce39087728e93) (w 0x9ac00a4ad98536 0x2b760ca81ea95b7 0xcfc56fc30d0dbd 0x1c86390876695c3)) (q (w 0x1ae23b3caad03ad 0x5c456b4aad8b92 0x1d3e3a781d695c7 0x1552572c6590535) (w 0x1e741d64ae78ca6 0x2ba617981ea8f3b 0x1ef43f7c7f10fdd 0x9c6221827095d7))) (q (q (w 0xa42576c7c90e89 0x17b42b14aef8402 0x2bce32a86e095e3 0x1c2e386870b0011) (w 0xcfa386c7f10e8d 0x1baa57ac23305be 0x171c5674af78652 0x2be635386ea959f)) (q (w 0x272a57dc25d053d 0x203c35c4afd8632 0x195435e4aff8e3a 0x203c581c27f1603) (w 0x19ea38ec71d0ebe 0x25a3afc43f04de 0x9fa407c0ab01fa 0x206c3a14b058caa)))) (q (q (q (w 0x2c1e26e845a9037 0x3ba584c0ff024d 0x172c35c4b0b8132 0x2c3e21d847a961b) (w 0x2c462e982e90d75 0x1ee2589c04901d5 0x1ca4f0c3ad13c2 0x17407a42298452)) (q (w 0x2c5e3f88814962b 0x18b2574c2fb15d1 0x8dc58cc6dd1426 0x143429e4b1b8c06) (w 0x159c1ec8562963b 0x2c861ae8458963f 0x155a591c43b08b9 0x2c9e1408b258cb2))) (q (q (w 0x2ca632783d50c91 0x2ba2533ca670c59 0x2cae1a38343048e 0xd0c1a4824f132d) (w 0x19cc0fc828e965b 0x1b72597c1ff0d9a 0x108c3264b318bf6 0x3e407d8a1e9667)) (q (w 0xe8421185b4966b 0x200440f4b37873a 0x8940fd82589673 0x1f2a59dc3470686) (w 0x142423b4b3d9516 0x11042818476967f 0x2d0e221847c9683 0xa325a2c69301be))))))) (q (q (q (q (q (q (w 0x1bb25a3c34903f2 0x2d2634983290a16 0x2d2e17f897d15d1 0x2d3617a830103d5) (w 0x7741348175051d 0x10c02282b6969f 0x2d4e1fd862096a3 0x2d563028607143d)) (q (w 0x1fb25abc54b0b01 0x1f543168b599002 0x2d7611381a896b7 0x3ca5adcb5b0ae5) (w 0x2d445ae4b5f806e 0x36423e82b7056a 0x89c5af81a896bb 0x2d6a5b0c2b7056a))) (q (q (w 0x2d6e2a385fb0b96 0x18b25b1c4fb1329 0xd1a5b2c557133a 0xc945a64b678492) (w 0x2b125b4c3470692 0x94412481eb169a 0x10642a14ac596d2 0x1f2a5b6c4d316d7)) (q (w 0x2cf42ab47cb9002 0x1afe2eb815b0d7e 0x2d6c2e581b116c9 0x1f520d8c5fb0a8e) (w 0x139c2a04b399672 0x18bc36e8405167b 0x23a44da886296b7 0x94419049b591b6)))) (q (q (q (w 0x1f5a5b2c3430692 0x10542a047d78fe2 0x2dc6286854096df 0x2a0235fc2ed0d7d) (w 0x2d765ae8b7381b2 0x2dd620a85090a81 0x107c5bbc4d50a85 0x140c262853e96f3)) (q (w 0x1f4640d87d096f7 0x54411080d50351 0x2cd240dc2b3056a 0x12ec4e5406780ce) (w 0x172c35d49cb85d6 0x2dfe186899296fb 0xca437585790565 0x11363b2844c8af3))) (q (q (w 0x36423e857b056d 0x1f363f887cc8ecb 0x26425c0c4a508b1 0x2e0e07980ef014e) (w 0xa425c2c221068d 0x9440f54b878ce6 0xd0c1a4831f064a 0x2e2e0cf82b29713)) (q (w 0x52545ca8b0ffd 0x15d25c6c45b012a 0xc7c0f54b8f86da 0x2e4e1ae839c9723) (w 0x2e5634683290565 0x2e0a5a4c6ff1691 0x9640d4800f01aa 0x2e5e241890e9707))))) (q (q (q (q (w 0xae44e180d91216 0x2cc5c186910346 0x99c56b829103f2 0x1045af4b83835a) (w 0x1c1c5c181a51733 0x6b454d833f0686 0x270c0ce8ae89707 0x2e76241894a9737)) (q (w 0x2e5c4e1819d15d2 0x270a5cfc2b90d26 0x2e7c4798ba196be 0x24ec5cd88f4973f) (w 0xb045cf80b31216 0x2e7e4918ba09737 0xd1c33d86ff0d61 0x2ba44798221055e))) (q (q (w 0xd641ad83bd0582 0x2e6c02089c31246 0x2e0c17982ff050e 0xd6c1de8ab08d63) (w 0x7945418ab186b2 0x2a0a5cdc2af04ce 0xbfc5cd8ae91246 0x170c3754b9b85e6)) (q (w 0xd1c1108ae9159e 0xbec1578b9b0dfe 0x29d447b4b9b81de 0x2e964798ba38906) (w 0x12943a38b170d79 0xa4c0ab8b8d036e 0x1245d288f515b6 0x1a6c07780f50082)))) (q (q (q (w 0x1bfc48189070b3e 0x2ba411083470e0e 0x2e6c4798901120a 0xbfc16f817b0582) (w 0x6920dbcb830d62 0xa440758267006e 0xaa402081a48d63 0x177c36642a9844e)) (q (w 0x89c5af81a48e8f 0x25f258bc1ad0552 0x7ac2e385c10d9a 0x2d2c56b834903f2) (w 0x7e45cf81ea96bf 0x2e0e3588ad70692 0x2ba44918ba101dd 0x17ec49b4b839706))) (q (q (w 0x2ac45d04b8d927a 0x1c1419c86b1173e 0xca418f82ab1706 0x89c1548b1704ce) (w 0x25320dbc1ad036e 0x1c14383894f0362 0x7e40b88349128a 0xc940f58ae915ae)) (q (w 0x24da0d8c94b063e 0xb0448042ab8906 0x1ac61118a3e8673 0x1ac251fc0390b09) (w 0xd24148829704d2 0x3644878a82852f 0x6c62cb81b0962f 0x25440d88691128d)))))) (q (q (q (q (q (w 0x2c5c15882b70d26 0x2d7a0d8c267172a 0xc9418f86b30e0a 0x29c4cc80f296bf) (w 0x120c4854b8381de 0x3bc0598b831737 0x248c5584b9f8362 0x2d7c5cf8a83055a)) (q (w 0xab61338b95063e 0x2e6c558c0b308b9 0xacc541866b06aa 0x99c0d882ad0562) (w 0x1ae44e886308363 0x2d7e56d8290855b 0x270a5cfc335067d 0x2e8c50a4ba180ae))) (q (q (w 0x23cc13a80f301ea 0x2e9e0ba82929747 0x2e9447a868715b6 0xd407488f305f6) (w 0x23dc24188f495b7 0x2d7c53a86871753 0x29d601a80e911e6 0x2545afc36708b9)) (q (w 0x1a145d288f5002a 0x3a401a8a7515b6 0x19dc1474a7591e6 0x1a242c24adb8cc2) (w 0x2b6e56d8562974b 0xd1a5d5c68f0b11 0x10ec5584bad844a 0x8943754baf8d0e)))) (q (q (q (w 0x150a5d8c997068e 0x1c5c0044bb387aa 0x47402f8b348e2f 0x160202fc13d0236) (w 0x11e208dc54b0d12 0x8bc3264bb58a06 0xab25dbc249068e 0x29d407742ad8d36)) (q (w 0xd0a53acba3035a 0x2ba25dcc2df061a 0x2e8453a4bbb8492 0x29d616088f31746) (w 0x2e861928b850565 0x6c653a81b70361 0x6de5418b9b162d 0x2c5e32f865d15ed))) (q (q (w 0x259a5cdc0d91739 0x3ba5d1c59f0b3a 0x11f45cb4bbd836e 0xdc4e183571216) (w 0x99c0db80f3056e 0x198c3438bbd172f 0x29d40d88bbd8cba 0x2efe0d182b68363)) (q (w 0xd241a3832515d1 0x248c5418b829783 0xd5422e4b839782 0x6dc54180b306b2) (w 0xdc1ac89c2836f 0x3cc13382b7172e 0x20ca4e1c0ef0166 0x243c4a68991047a))))) (q (q (q (q (w 0x264411e8830972f 0x2e5c241890b127a 0x29c05989c30d26 0x2ef40db80ef01e6) (w 0x6c41198b830e0e 0x6de02d80f48363 0xcc20d8c1b114e9 0x12ec35e43318666)) (q (w 0x270e2c583a49323 0xada53ac22b0565 0x2e0e13382b9044e 0x2e2a5cbc5470ae5) (w 0x1a4415c4b8b8d22 0x2f0e1bf83a2977b 0x1ffa577caef0525 0x142c4df47ff96b2))) (q (q (w 0x2f162fd862c96b3 0xae25e3c2210561 0x151c2ba4bc98662 0x2f263468bc89797) (w 0x2f36194868d0571 0x5d25e7cacf0dd5 0x2f46149845d06ce 0x2f4e418823d1279)) (q (w 0x2f5621185a70745 0xd1a5ebc233067d 0x1041594bd98642 0x2f7659c86e297b7) (w 0x2dca3eac8010fa9 0x120c44a48018532 0x54c14980b316e7 0x1a1c5b94bdf829e)))) (q (q (q (w 0x200444c8bdf97be 0x2f84160888897c3 0x133c22d41b18362 0x2a0e46d8a8297c3) (w 0x3bc07980a91331 0x266646e88db1506 0x2662541c0370029 0x266616181b10906)) (q (w 0x2f8e18182f703d5 0x9bc23e80390029 0x3ca5f2c6930cf2 0xdec0d44a839506) (w 0xc945418037168a 0x3cc5f282b5056e 0x266446f869301b2 0x6c40d682c311b6))) (q (q (w 0x2a0e20286309333 0x2f960ec81e30615 0x2f9e5f1822515f1 0x15fa5f4c6730dd5) (w 0x2f1c1a34beb8a96 0x17e42c44bc7864a 0x2fbe19382b097db 0x3ba39ac7850e69)) (q (w 0xb0446b4bf181a2 0x6c44cc8bf38586 0x266416188849333 0xdfc5ea41b18362) (w 0x1bb430a8ace9333 0x177c5d34bd58de2 0x277c4db86790bce 0x17ca5d3c0b3099e)))))))) (q (q (q (q (q (q (q (w 0xf641498aef0abe 0x277c22c89b70cf2 0x26da2afc0b3099e 0x2cc267855f0b82) (w 0x2eec5c4455f974e 0x9441a449df9782 0x17043664ba785f6 0xd0c14882970ce6)) (q (w 0x199c378429785fe 0x28e436746ef8dde 0x9ac07346f1965e 0x13ec4c94bbb84ce) (w 0x2fd610181749783 0xaa201ec03d0451 0x53c5fa42a982a2 0x69e0a881a697eb))) (q (q (w 0x188a139c15304e5 0x170c30e46238b86 0xe1e1ab83868c3b 0x153230fc5c30c3d) (w 0xd64223454d86b6 0xdae1aa836a888f 0x6aa0d2c1510349 0x5440d441ab82a2)) (q (w 0x18862e186208353 0x17d22f9c5c10be5 0x17042fb45f58b82 0x5d60a781748bef) (w 0x5da0b9c14f02e5 0x53c0bc4177829e 0x1ac60a786b082f3 0x1b525a9c5c316a5)))) (q (q (q (w 0x16e42ee46d5815e 0x176e2dc85da8bbb 0x273a2ecc5b90bb1 0x5240c549cf8cda) (w 0x63e0a4818e8317 0x10e20c6c1490319 0xd3c1b9443986a2 0x182e2dd860a86e7)) (q (w 0x18221b0c34d06c1 0x16f42a446098b76 0x59e0a381668a93 0x29a20b4c14702d1) (w 0x22e45434a6980b2 0x2a863418aa0950f 0x2ac2578c67d15e1 0xc1c5974ab18d0e))) (q (q (w 0x29b61aa8a6c965f 0x2b2a56ac69115a9 0x79c5a74acb83be 0x290e1ab8a42969f) (w 0x2f9a3b2c68f0ec9 0x1a342bc4be7867a 0x2d562dd8b548af3 0x1ea5aec29916b9)) (q (w 0x51c2b5407b801e 0x1c5638a80088ad7 0x8a004c7130011 0x1c9c04340238e36) (w 0x1c4e3a581d6810f 0x75a38dc74d03ad 0x1d5c10f41d78ea2 0x1c9e3ba82d0843f))))) (q (q (q (q (w 0xb423a5c77705a1 0x1e641d642d18ef2 0x1d463cd83ac8e9b 0xeb23abc79f0759) (w 0x1e8c1d647758f42 0x10e63d38438875b 0x124a3bbc7b30925 0x1f0c2a444938f6a)) (q (w 0x15263e285488ef3 0x196a3ccc7f50cb5 0x2044011465b8fee 0x1c9e40887268047) (w 0x1e623bbc8110eed 0x1fc410f47999022 0x1cce3e08732843f 0xb42043c7c1010d))) (q (q (w 0x20243c842d18f0a 0x1c4e40487128f0b 0x1c6a3a6c8090e99 0x202c3a8471b9016) (w 0x1cae3fc872a8ea3 0x1cfa39cc7f90e71 0x1fe43c4473f8ff2 0x1e463fc87948f13)) (q (w 0x1e2a3bcc7f90ef1 0x1f94004478b8fca 0x75e3f281d68013 0x1e323abc7e50ead) (w 0x1eec3cb478d8f76 0x1c563dd87148f2b 0x1d023bac7bb0ee9 0x248c00a47418f06)))) (q (q (q (w 0xede1db80148f07 0x521acc3590029 0x223400a435586aa 0x1e6e49080148f2f) (w 0x521a5c34b0029 0xd6c00a435786ae 0xec61d8801486b7 0x521dec3bd0029)) (q (w 0x245c00a479f9182 0x1e8e48580148f43 0x523d3c92b0029 0x249c00a47b3925e) (w 0x1eee48780148f6b 0x523e0c8f30029 0x244c00a47c39236 0x1f9646d80148f8b))) (q (q (w 0x523f8c82f0029 0x4c1e040159092 0x1fd644883c08027 0x1fd2007c00f0781) (w 0x22b43c143c1915a 0x15360aa854c8f07 0x1e6a3cbc1450f2d 0x223c1a5479b9156)) (q (w 0xd6e0aa835a8697 0x1de22a4c14d0a91 0x22043cf4779829a 0x1e8645087a08f3f) (w 0x1e9a3d1c8950f45 0x22e43d947a7916a 0x1ed645887b48f67 0x1f023ddc8990f75)))))) (q (q (q (q (q (w 0x22943e147c19112 0x1f1644e87c48f87 0x1fc23f2c8850fc9 0x20fc00a47f19056) (w 0x1fd63408b2e802b 0x2f9a3fbcad50561 0x1a4c5ae47f9866e 0x202e0af8b269013)) (q (w 0x26c00e81590ecd 0x9f418a830f0302 0x9744dd829f04fe 0x204639087730186) (w 0x19d436085c90ad1 0x1a0c22c845d094a 0x20be0af855c9057 0x21260af8a3504f9))) (q (q (w 0x1d9a446c0571331 0x574448c26104be 0xe92460c28504fe 0x236e21185ad06ce) (w 0xa4c479caef02e9 0x29043e488489217 0x35406583549093 0x1f2c592827c921f)) (q (w 0x1aec40b88130e42 0x244e0af859b0b96 0x161248bc05d11b5 0x24860cc891b8d22) (w 0xafc41187730539 0x30c12e831916c6 0x178420f86469247 0x1414287800e924f)))) (q (q (q (w 0x24be10386ce9257 0xf643388a358be6 0x26dc33f845b08b2 0x45435c4ad5899e) (w 0x1cd44d4812f16fa 0xc645b18823103a 0x4562e5869b09f6 0x29a40e781f902f1)) (q (w 0x26ea593c19b0b56 0x9fa597c319057e 0xafc12e86971456 0x2f9e1988a2e96bb) (w 0xe8a5fbc0a90f3d 0x287a5fcc4230b66 0x15642dc81f1079e 0x18343244bfb8aae))) (q (q (w 0x17ec4724bfd8b52 0xd5c1d04bff91d6 0x300606580d5121e 0x300e475859911c5) (w 0x30164b585991309 0x301e49a85991279 0x30262c7859912e1 0x302e52c819706b1)) (q (w 0xd5251aca350d95 0x303622c8a01087e 0x303e22b83d91469 0x1a409780670261) (w 0x32c3cf40678262 0x32c3f2406981aa 0x1ffc318413181aa 0x178c0ca8ace8fff))))) (q (q (q (q (w 0x18345fe86eb0b02 0x16be2d7854b0d12 0x194c3b187cd0aad 0x57c2cd891304fa) (w 0xcb41a34c118b96 0x2e423fccbe30ff2 0xd241a18247049e 0x304e1928346849f)) (q (w 0x30561278be3048e 0xd0a60bc35d08bd 0x195460847f98ff2 0x17e436f49139226) (w 0x304633786990b12 0x1fd41118b4f03d5 0xd8260cc3490686 0x2fd409547878f0e))) (q (q (w 0x194c35c4bf5851a 0x306e3e489a90aae 0x2aae218842f1555 0xf7460ec2050be5) (w 0x1b34367828f183f 0x28e2610c6670cda 0x28e636886cf03fe 0x308e0bf81850ecd)) (q (w 0x3062612c6a70dd9 0x15ca60cc2ff0d02 0x309e2a385fb0306 0x11f2614c4e914ad) (w 0x60c5cb4c2b8ce2 0x5240a381b4985b 0x110c06e8096985f 0x30ce1bd85889863)))) (q (q (q (w 0x30d63ba87dd0bb9 0x99c07183270569 0x1a2c6124c378d26 0x30ee2fc862e9873) (w 0x30e261ec0490379 0x30fe37c851f065e 0x192620c1f902e9 0x60c2ba43db87b6)) (q (w 0xc6427986e29887 0x311e056834a988b 0x26ca624c3790739 0x11dc23e84e70172) (w 0x31361ee86ce9897 0x27f2627c3751341 0x195414d4c5189b2 0x31560c0829e98a7))) (q (q (w 0x315e4c0800f0f65 0xd1262cc6f91849 0x17ec2b84c5b865e 0x1b8262fc54718bb) (w 0x16ec3154c618626 0x155c44f4c638b72 0x214a632c147029a 0x3845014c6786f6)) (q (w 0x31ae2e5855498d3 0x16e42df86bb12f5 0x31be34d8b7c98db 0xbba638c93f126a) (w 0xb2c38982ef8ef6 0xb2e36086b90b7e 0x1ae23bdc30d0689 0x3843d44c738b7e))))))) (q (q (q (q (q (q (w 0x31de28e847898eb 0x31e6172869f0d79 0x1b7a63dc68b0de5 0x27fa63ec2110426) (w 0x1f6c2ed4c7f8df2 0x6e2640c5b90e9a 0x314c63e4c8382ae 0x1d62629c211041e)) (q (w 0x1572120c2410e26 0xdec23b4759803e 0x7c42ed4c858d1e 0xd8438b878e8bb7) (w 0x2a9a3c7c34d003e 0x16f42ab4c878dea 0x30e637a8c389913 0x31ca645c2110535))) (q (q (w 0x51c0dc4c738b72 0x2b9c35c4c8d8292 0x15d2647c5d5078a 0x83c5cb402f805e) (w 0x1f3440142138426 0x1a0417f8a3a9923 0xbe016802e9927 0xa6a64ac3c506c1)) (q (w 0x18343274c97861a 0x326e2a385549933 0x27fa3acc1610eb1 0xbfc56b4c9d85fe) (w 0x1c0c4814c9f8d02 0x1c0c4924ca1920a 0x1d543ef4ca39252 0x1b72652c5b90bb6)))) (q (q (q (w 0x1bba2dfc5bf0b76 0x1a1c49f4ca78c1a 0x32ae1bd857e9953 0x155a656c60d0b4e) (w 0x17243654caf8a8a 0x32262dc8c889963 0x175c659c1ef0d75 0x32de57386ba996b)) (q (w 0x6e265cc5e702e9 0x3c3d04cbb803a 0x10ec4fb4cbd8026 0x32a63408ca8997f) (w 0x2d2a660c6930571 0x161a5a5c2ff116a 0x1b82661c68b0c1a 0x53c1aa4cc5861a))) (q (q (w 0x332607182ba998f 0x11ea665c4e708f1 0xdb46654ccd8cf2 0x1b82667c0b91997) (w 0x1a8c36f4cd189de 0x11741eb84e299a7 0xc1c2f389fe99ab 0x17e456f43078d02)) (q (w 0x335e009835695bf 0x17663ba87dd0bb1 0x16023eec9970dd5 0x1eea66cc611033e) (w 0x336e4a58013001e 0x15fa66ec3250681 0xdec30684810cea 0x19bc3794cdf8b4e))))) (q (q (q (q (w 0x330c66f857f0552 0x330e1bd868f0c1a 0x9ac0568aef17a1 0x39423e4bd18d0e) (w 0xe7266fc69306fa 0x2f746164ce186c6 0x1bf44cb8bd499c7 0x1f463e881ba97ab)) (q (w 0x9441248997179d 0x2bb40dc4ce58dfa 0x2bb62a381830ab2 0x1a1c17e80b51475) (w 0x330e2d38cc299cf 0x164461683ef0ae9 0x2ca2674c1830a8e 0x183467285a70c1a))) (q (q (w 0x10ec6424ceb8dfa 0x33b61bd83a2990b 0x29545c74cef8b4e 0x33c635586cc971f) (w 0x1f62679c00f198d 0x13a43ba4cf58ee6 0xddc2c344e989de 0x1c443a14cf78c1e)) (q (w 0x26040098c568e23 0x250428f886a98af 0x60c3e8857499f3 0x7aa3e8c5910a8e) (w 0xa3a67dc2510492 0x265a67ec153029e 0x19cc1494307860e 0x340667d834099ff)))) (q (q (q (w 0x335a681c2fd0519 0x1ed266bc37506fa 0x34164bc8013001e 0x14d2683c0ad06ad) (w 0x11e2575c63115d6 0xdac1d04d0986f6 0x8ac0d24d0b947a 0x1f42686c5850afe)) (q (w 0x109c1d147d18466 0xfd41d1405380a6 0x15362e2854c9a1f 0x1172688c36b0735) (w 0x8bc30f4d13815a 0x345e01a839c9a2b 0x155c5cb81af0c59 0x39423c4d198fde))) (q (q (w 0x110c1ac4d1b86fa 0x347e1b5839c9a3b 0x1b72690c4050a69 0x18543754d238d36) (w 0x179426c89bc9a4b 0x34065a78d009a4f 0x19b43668cb9051d 0xfdc3104d298cce)) (q (w 0x61c568860a9a57 0xc6018837295a3 0x15c2696c189053d 0x11da697c3eb07ce) (w 0x169c2bf4d318a2a 0x1a2c6564d338c1a 0x34d63df8804995b 0xa4269bc58f0d2d)))))) (q (q (q (q (q (w 0xd9c0ba4d398166 0x34f620785409a77 0x1a6c4e94d3f8a22 0x8b40394d418bf6) (w 0x141c6a1c139026e 0x1e6440e4d458772 0x17ec34d8b189a8f 0x35264d48b7c9633)) (q (w 0x1d208ac0c30229 0x100411680758076 0x1d62008074845b 0x7f41ef812100c9) (w 0x8b4090c07900fa 0x15042a180f501e6 0xe1a0fec42500b6 0x1a6c533422d87f2))) (q (q (w 0x4c05b4a678b96 0x231406c80ef08fe 0x133c26188c30906 0xd240ff86d109ae) (w 0xc9418f8be303d6 0x306445d82bf117a 0x352e5b68881119e 0x29c6a6c0570f3d)) (q (w 0x1b326a7c0ef01e6 0x9640f585df05ba 0xbfc1a482230fea 0x354633e8881119e) (w 0x158c2d1806916c1 0x1b34333866f0ce6 0x7ac1a485ed03f2 0x22f4192831f17c6)))) (q (q (q (w 0x19f46a888bb057e 0x233c3828d4b03fa 0x2946a641fd9102 0x352e03480ef01e6) (w 0x20246a6c37b1689 0x23c46189cb118a 0x15c3cf8bf704de 0x352c42080ef01e6)) (q (w 0x22f419488d500d2 0x23124e5c30d057e 0x1e7c06b8d518906 0x22ec6a78a11014e) (w 0x265c17d8b469aa7 0x120c4614b478dfe 0x2f446abc8c51aab 0x15c3cf8095019a))) (q (q (w 0x22ec6a78d5301ea 0x22040fe88d31396 0x1a0414b41fd90c2 0x35524e5c705052f) (w 0xafc46288bb17a2 0x1e7c45e8095019a 0x3bc07a805700d2 0x2a6a6a9cd531102)) (q (w 0xad434881a917ca 0xac402b879f04de 0x22f46a5806901e6 0x1acc6a98275057e) (w 0x1a45e34a9b83fa 0xbfc45d82bf117a 0x234c382834317c6 0x220446781fd1536))))) (q (q (q (q (w 0x4e4200822883fb 0x22c19381350562 0x3cc02b805b0f3e 0x1e7a09ac0d101de) (w 0x353c114c0c9019e 0x4d445e82bf1176 0x133c22c413583fa 0x2a6e2ef86ca83fb)) (q (w 0xc9c5e38be30685 0x1a343fc4d4b81a2 0xe45fb47f98652 0x10ec07780f308fa) (w 0x304a6a7c69301b2 0x2e2417b8be319f6 0x2efe3488bbe9ab3 0x33926adc0d901dd))) (q (q (w 0x27e26aec6890c1a 0xdc51f49f981a6 0x357e2f08650947f 0x33c6b0c05701e5) (w 0x1b8a6b2c8611ac7 0x12144624bed97da 0xafc45e8d4f1acf 0x3c26a7c135118e)) (q (w 0x234a6b4c2b7006e 0x1e7a6b5c841096e 0x36423d4d6d819a 0x23242cc88d09adf) (w 0xd0431b8c7e9ae3 0x18de57c861517c6 0x2a6625b82eb1531 0x231a6b9c09917e1)))) (q (q (q (w 0x230c09a8d75890e 0x35e637c87f89aef 0x35626bdc6f915f1 0x121c4614d7d8e06) (w 0x4d44638d4f1aff 0x36452c847c826b 0x360620586309a9f 0x2ec61808bb11699)) (q (w 0xd626c1c39308f9 0x33c0794d8580ae 0x36262fd86e29b0f 0xd0a6c5c0b901e1) (w 0x3ca6c6cba7132e 0x29c0774d8f81ae 0x364e01c80f29b23 0x3d2610cd291841))) (q (q (w 0x2ac46638d2980ae 0xa44146867904d6 0x3c26cac6870166 0x4d46a94d9781ae) (w 0x354e06980ee826b 0xa426ccc6a30dc1 0x172c1564d9b8d0e 0x3676052879e855b)) (q (w 0x29d26cfc54b0ac5 0x10ec23e4a75845e 0x368e1ff861e9b43 0x2e5231bc3070c6d) (w 0x2fa60cf861b17d2 0x31aa6d2c0410351 0x284c3154c6b8a8e 0x369e2fd8b311427))))))))) (q (q (q (q (q (q (q (q (w 0x306a6d4c43b08ad 0xd9c22b4dab82ae 0x2b5c18f86b09b5b 0x36c621186509b5f) (w 0x1a6c25d82eb1391 0x36ce59c86de9393 0x155a6dac0e51b41 0x15026dbc5470b1a)) (q (w 0x52c14d4db98846 0x33745c84dbb8292 0x26943fd4cdd8682 0xa441358cc69b7b) (w 0x18543774dbf851a 0x370e24389089b83 0x2440774dc58cfe 0x14ea6e3c34b0116))) (q (q (w 0x32442aa4dc98846 0xd342cc8dcb8d2e 0x373e2e58dcd86a6 0x18646e8c3770afd) (w 0x16742ac4dd38d12 0x1a2430686e89bab 0x270621d89c09baf 0x14f26ecc4050a79)) (q (w 0x37762848ddb881e 0x24226efc68f1955 0x1bba6f0c4830436 0x37963098de38a1e) (w 0xd2a6f3c50b0a81 0x37ae20a8de98026 0x24326f6c4831219 0x9fa6f7c48308fe)))) (q (q (q (w 0x121c4884df1813e 0x37d664885589be7 0x37526fbc6791561 0x37561a9834d02be) (w 0x1e646fcc7fd0d2d 0x1f246fc4dfb8d36 0x5ca6ffcdd51bfb 0x2a84700c561040a)) (q (w 0x380e2a5868306ce 0x1b42415c3671055 0x2e40774e05860a 0x382602e80f09c0f) (w 0x1a3c4fb4e0b917e 0xd4c1a78c4293ef 0x383e18286ce9c1b 0x24226f5c41f1bd5))) (q (q (w 0x9ac1a54e118906 0x373c4924e138522 0x144c3774e158e0e 0x184c29086ee9c2f) (w 0x19fc26e86d28a43 0x1a9c18186cc9c33 0x1a5a70dc5ed0cfa 0x152c5504df59bea)) (q (w 0xd4434c87f29c3b 0x1c843e74e1f86a6 0x388e16d83429c43 0x2942712c37508f9) (w 0x223c1a183490446 0x1d7413f4a51923e 0x27c226827e9c4f 0x1172226c34d06a2))))) (q (q (q (q (w 0x116a714c45b07ae 0xe044d04cd599aa 0x37ae48f8dea9c57 0x38b623b804308f5) (w 0x3582501c0d71405 0xf642f94e2f81ae 0xe0e1c184789c63 0x134c083800f01c2)) (q (w 0x1dc2070c00b09ae 0x1ad42aa47338e66 0x38ce1ff86208ee3 0x6862c2857f0342) (w 0x18aa71ac04108f9 0x14ea4cec555133a 0x2b5271bc40509ce 0x33c09d4e398166))) (q (q (w 0x1ba468a86ec9c77 0x38f61b385609a2b 0xa4271fc05503a1 0x2ac422c86790d8a) (w 0x1a0c5af4e418166 0x391628e800e9c87 0x10ec628c67f18a1 0x1aac250810a9c8f)) (q (w 0x19fc0588b068943 0x41a724c43b160f 0x391c23c849f1c8a 0x3ba722c00b06fa) (w 0x3912725c0d70166 0x391621d80d7160e 0x211c726c2eb04fd 0x1fcc04c80b10eba)))) (q (q (q (w 0x24a434d80f11c9f 0x236412e82bf1c8a 0x121c48480571c96 0xd4c1a8891f125a) (w 0x3c2722c90d01ae 0xe424f81070162 0x10ec4e0847d137e 0x370c34580d70016)) (q (w 0x371c242890d1c8a 0x2cc14b4e4591e2 0x3946242890c9c97 0x38ea729c37f0741) (w 0x414195806d093e 0x1b3c16b8be30216 0x223c267867f0e0a 0x12847228911123e))) (q (q (w 0x2a6a036cdc70016 0x1b4708432b8cfa 0x152c0cd8ba480db 0x388c52844a186fe) (w 0x135c38283050da2 0x1b6722891100da 0x41a528c6710d9d 0xa72083c49f0a1a)) (q (w 0x1b42097c12f0e66 0xb5c38287339766 0x41c086800f09ae 0x247c24f850d0a12) (w 0x1c1429f41078016 0x38648f80e11537 0x41c070849b1535 0x24446e3806d121a)))))) (q (q (q (q (q (w 0x9743cc406d9c8a 0x41e2868c6881c3 0x39325d2c25d04fd 0xd0a711c25d057e) (w 0xa74082830d05ae 0x2c07980b9019e 0x1fcc34d892d0dfe 0xbac13f875d134a)) (q (w 0x2364423825d057e 0xd4404c80b30162 0x15c07a805706a6 0x3cc06b8dec820b) (w 0x41602b81051212 0xe7216bc4190a79 0x24a271dc41906ca 0x3914488806d020a))) (q (q (w 0x150a036c8f11b8e 0x3c6f541058e0e 0x24345008e109b8f 0x10546e38503093a) (w 0x247c2a1853f083e 0x384621d8a009bd7 0xd9c22c4e45921a 0x37aa72bc0b31cab)) (q (w 0xdf41d14deb8e0e 0x25a72cc34b00ae 0x334053826b0886 0x397621181049cb7) (w 0x293e23f8a4f001d 0xe9272fc43f08b5 0x1aac67d4e6180ba 0x37a60078de89cc7)))) (q (q (q (w 0x194432783dd07fe 0x33c2732c495123e 0x39942a04cf18bbe 0x105448f8dc69ccb) (w 0x30c2364dc787a6 0x2dd4288890d10ce 0x11b62738351069e 0xec26f4c91f1bd1)) (q (w 0x120c486888d1cb6 0x399e44784cd1212 0x371c6f4846d0a81 0x39a624a8db888db) (w 0x172448c85a70c8d 0x1f243eb85551c1a 0x37a43d587ad07fe 0x16741a9834d08da))) (q (q (w 0x11b67348dc70a82 0x29543d5c7fb0d2d 0x11b473389191c1a 0x23c41608deb00da) (w 0x245445f87070b3a 0x1c1c12a8e6488db 0x37ac23684230b66 0xe0e06b838288db)) (q (w 0x390c3d6c43f06b1 0xd9c1cd8039188e 0x16b4211888f11b6 0x243472d8e58988f) (w 0x16b462389090906 0x11b6036846d0846 0x293a623c4190739 0x15c06b837d1c76))))) (q (q (q (q (w 0x37ae48f8ded1b8f 0xd9c6f4840f1891 0x242472b84c1099a 0x2ac26f5c0571bd6) (w 0xd2a3d6c3670f5a 0x37b46f5806d1cb6 0x223c6f587ad1212 0x37ae21f8e428f5b)) (q (w 0x3d471dc05d117d 0x14f272ccdcf0582 0x1c1456a4e658a22 0x24544928e591252) (w 0x11b43d688f10166 0x38bc053834a9cb3 0xdf46238a4e9ccf 0x29c1a5805701ae))) (q (q (w 0x399c4864a4f923e 0x311e72c89090906 0x35de1608b151aed 0x35dc6e789cb1251) (w 0x11b449288f1111e 0x311c72c87ad122a 0x1d1e33e874688db 0x1eb628185091bd1)) (q (w 0x311e28286ad0945 0x1bba6bbc50f0a81 0x20aa72cc3f507ee 0x1c844d4827d02ae) (w 0x1a5c04c88070ffa 0x211c175825d16ba 0xafc6e7891509a2 0xe6a733c4cf1252)))) (q (q (q (w 0x164c48c836706ee 0x373c48a8e670b16 0x37a42678929057e 0x22fa733c4cd0982) (w 0x163c2cb8915122e 0x38ea48bc3771232 0xe8c1b389150b3a 0x13046f489170736)) (q (w 0x37ea48bc58b099a 0x35da6fdc35306a2 0x245c6fd892d0df6 0x24a46f48e67124a) (w 0x97426784c1099a 0xbac2264917857e 0x13544948847089b 0xd2a6bbc4a509a6))) (q (q (w 0x37bc71dc0d7019a 0x113442384c51bd2 0x1294241890d1252 0xafc48b89091aee) (w 0x1c142a04def84ba 0x37bc2618de90a12 0x2424241890d1aee 0x245e15f825d122e)) (q (w 0x130c6bbc40f1bd1 0x13146f44def87a6 0x12942268847081e 0x11366f7892907a6) (w 0x113448484c11aed 0xafc12e891707a6 0x245e46c8ddb089b 0x1ebe06187af165d))))))) (q (q (q (q (q (q (w 0x1424433892d121a 0x245c27385110a1e 0x245e46c8351069e 0x1ebe1a8834f0f5d) (w 0x37840548d630695 0x236422685071bd2 0x35de478846d122e 0x37a46edc6ff16d5)) (q (w 0x219c3d7892d0a0a 0x245c46c844d1aee 0x1ebe27388f108da 0xd4434d8d471329) (w 0x391c4944d4786a6 0x219c4968de91a8e 0x2434286850b0a06 0x236412e84e70f5e))) (q (q (w 0x1ebe478846d122e 0xf5422b86710d95 0x116a6bbc67f07a2 0x128c32f86991c9e) (w 0x37861a98351087a 0xda429d8e151229 0x37be15f845707a2 0x249420f8e150a75)) (q (w 0x2d7270ac2bf1b9e 0x10644e1c0571386 0x2c41ac884705d6 0x37bc22c843f0132) (w 0x385448a868306d2 0x1ebc4478de11bd2 0x97415f844d122e 0x1b4478846d11b2)))) (q (q (q (w 0x24a42268a9a922f 0x11b446c87af122e 0xc6414e47af91e2 0x219c05c876b122f) (w 0x1a644fc847b0f32 0x311c251892d0cce 0x1b41a983510882 0x236422682bf04ba)) (q (w 0x120c48688f108da 0x37a2623c7af1212 0x23642268c471bba 0x120c48688f108da) (w 0x24343d687af1212 0x311e3d789090906 0x351c49487050a85 0x974273850d10ce))) (q (q (w 0x120c486850b125a 0x1ebc4848c470832 0x23c423688d9089a 0x113462384190a7a) (w 0x1136478846d11b2 0xd2a236c057070d 0x7e457847af8152 0x22fc7068918988f)) (q (w 0x378622189f69a8f 0x193a6f7c05d1215 0xfdc3244e158822 0xd9c1cd4e4f8ca2) (w 0xdd420885ad1ccf 0x39ae0ab85649cd3 0x162c2d985a71a8d 0x3c406b8e129a8f))))) (q (q (q (q (w 0x236402e80b305fe 0x23c416082bf026a 0xc6453e4e138cfe 0x1a3c4fb8c4b1cdb) (w 0x351c4928c5f1232 0x1fec3b98a55138a 0x390c34b8915100e 0x243421d88f1069e)) (q (w 0xfd41ce4c4b8b16 0x351e06b847900ae 0xdd40548453076e 0x25c02b83b69cdf) (w 0x11f41fa866d0746 0x312c71d837508f2 0x26844968e131cde 0x121448683750876))) (q (q (w 0x223c26384d91bd2 0x312e226891100da 0x1fec52a8e0d1c15 0x27dc48c858f0d2e) (w 0x23c472189151c76 0x2444242890d0876 0x162c1d04e0b889a 0xbac02b837d16ba)) (q (w 0x114c46c834b108e 0x26405980a90162 0x2434625892911e2 0x312e2268911090a) (w 0x11f404b837d0695 0x2b42706c06d1c76 0x1a7c5e5857102c6 0x1f243cc8a550ab2)))) (q (q (q (w 0x1a5c6fd87fd0ff6 0xd441d5834f0b1e 0xd4c1a6891d1116 0xeae478825d1b9e) (w 0x382a48ec6651c19 0x15c0764ad19896 0x373e02a834a9897 0x24440368e5b1ca1)) (q (w 0x12144884dfb889a 0x2cc07a4e0b889a 0xafc46c8dfb1b9e 0x23c456882c1117e) (w 0x373e21d8c4e95a3 0x11344888ad11b85 0x37ce2268df295a3 0x37cc48484851c89))) (q (q (w 0x37ce568844d1222 0x10ec568891d08b5 0x38ec3d4834a923b 0x242421d891d0152) (w 0x24762268911090e 0x24641b383ab1229 0x247432e868f08ae 0x121c4848ad10876)) (q (w 0x23c46f988d9057e 0x394422689111252 0x15521d5c44d1222 0x24761a9834d0b1e) (w 0x174677863f03a5 0x55c2c58599124a 0x156c2aa88bf1232 0xd343e48dd5123a)))))) (q (q (q (q (q (w 0x1724705890d06a6 0x27dc05c829e8ab7 0x161c220863f82f6 0x33bc20886351bd2) (w 0x24942f2805d06f6 0x155445f858b0b32 0xeac1a9834d1baa 0x172447882bf04ba)) (q (w 0x2434347855b0ed6 0x19d431f491d9c16 0x162c1bd857f0b0e 0x1a3c47882bf04ba) (w 0xafc34b8e0b121a 0x18fe3fe876b11e2 0x311422089fb10cd 0x1834307892d1bd2))) (q (q (w 0x1b42f2863f0bf2 0x2434568844d1222 0x387c2ad881d1c16 0xeac12e891d0f8e) (w 0x34dc48c406d91e2 0x1ff46e6892500da 0x23c415f85c90ab6 0x26470f8e2680db)) (q (w 0x19fc21d845b0d96 0x1b4416f84871212 0x113448886251946 0x24341d586b315a2) (w 0x23c415f825d1c16 0x19fc516455b80da 0x26424389090c7f 0x113448882df16ba)))) (q (q (q (w 0x2b44705890d0756 0x3714369486791e2 0x1fec70f8ad110ce 0xafc22689110d2e) (w 0x166447883ab04ba 0x1b6036855b124a 0x370c2adc0b31459 0x245403688d90d02)) (q (w 0xeac568844d1222 0x36a2036ce0b121a 0x121c484886786ce 0x2434568844d1222) (w 0xeac036867d1c16 0xeae02e880880db 0x113603680d901e5 0x9bc22189f71011))) (q (q (w 0x113402e80570696 0x11ea478c06d01b2 0x19c45a449198882 0x159a48ec0d916b2) (w 0x27ee33186751c02 0x2b0a516c4230749 0x2a41db4ac38132 0x37aa651c0ef15a3)) (q (w 0x3546b04cef8152 0x2424677834b1b87 0x23c4486806d0906 0x35a606a8d6891e3) (w 0x242403680d91bd9 0x373602e8a849b8b 0x117407886650755 0x10ec66f89f70f5e))))) (q (q (q (q (w 0x1b406c84871212 0x1b21d5c485121a 0xca41584dd59ab6 0x37ae02e80f29bd3) (w 0x249445f84231cc1 0x23c448a85990b3a 0x37fa6f6c3ab1222 0x244402e88bf0362)) (q (w 0x37ce47889150756 0x3d406a87af1b89 0xad26e2c06d01e6 0x37cc6e24dfb8cf2) (w 0x37126f9cded1b8b 0x1cca6e2cdf30b16 0x223c3828ba117c6 0x37b2399c06d123e))) (q (q (w 0x19fc22b4ded8b16 0x1bdc4de4df3899e 0x66415b46f7899e 0x2cc34382929bff) (w 0x3645278e089c03 0xeac4888483121a 0x382e0368dc511b2 0x10fc3358d690695)) (q (w 0x382c48480b31562 0x1b46e288d904ce 0x242c33189f69c17 0x35a415b8b830352) (w 0x243434980d9149e 0xeac48888f10906 0x1b46e288d904ce 0x55c6fa4a4f9c16)))) (q (q (q (w 0x6c452789091c02 0x99c6f68e0b117e 0xeac4888dc511b2 0xd4c1a688f1122a) (w 0x243c077434d80da 0x1b41a6888f0166 0x23c61c680f08757 0x370c1a58b45014e)) (q (w 0x2424241890d01b2 0xeae1a6806d0756 0x211c4e487331251 0x37543d780a51212) (w 0x24b427387ad07ae 0xad45ac847b061a 0x23641a5826f0886 0x1b406c86930756))) (q (q (w 0xe46a7434b869a 0x11341d5c693006e 0x1b21a5c06d0696 0x1ebc077444d9b86) (w 0x120c484890f089a 0x1b4447834b121a 0x1ebc078434b869a 0x10ec23e8cdf071a)) (q (w 0x2434484869301b2 0xd2c4888485090e 0x149a1a5c34d00da 0xeac079434d8766) (w 0x1cce3498b0e889b 0x324a3d6c4e70a79 0x1a1414947af8166 0x37bc078484784ce)))))))) (q (q (q (q (q (q (q (w 0x24a628586e8922b 0x24b61a9834f18b9 0x211a527c20302e5 0x4c3d1484782de) (w 0x1e8a62ec93b001e 0xe1468e4d4f814e 0x3476347847908f6 0x18826e2c0a50f45)) (q (w 0x9a41474dd5844a 0x90c5044ded82de 0x37be34882b29413 0xe6c1d283fb08d9) (w 0x37d6229836a88db 0x32fa705c6890afd 0x1a242c34cbf8d1e 0xc5c50f4e0d8c1a))) (q (q (w 0x1c0c3684e138622 0xb6c0854e1f860a 0x103c20c800e85b7 0x81c16981ea9c4f) (w 0x1c271dc6cf0d96 0xf4158803b01a2 0x136c2648d04807b 0x2246448827e80e3)) (q (w 0x34c2433c68310cd 0x3b2698c68b0882 0xb6c09b4e45819e 0x1a6c1758a8c85b7) (w 0x27f626689fc951b 0x1ce40628c5502cd 0x39463a9874f0e2a 0x8c611884030c3d)))) (q (q (q (w 0x2ec4737c6731741 0xca437f8343169a 0x32c3cb4bb18d1a 0x2ac44494e7181aa) (w 0x39d606c847c9ce7 0x22bc5988b390ae9 0x11f42d984e706da 0x5340a4880908f6)) (q (w 0x228c34980d90b16 0x15d466586e09cef 0x10ac3cc87d3103a 0x52c0a488a31cee) (w 0x39de06c858b029a 0x1d940d184430f2d 0xae415b830d1cee 0x39de13380d90d26))) (q (q (w 0x99c3438e711229 0x225c24188930166 0x1e5a73cc69b1cee 0x33bc0788e7b80ae) (w 0x224c0598e791ce2 0x1a6c73b88970906 0x2f241988bda9cef 0x22a40a280b315de)) (q (w 0x2f6e343868d04ce 0x2b457780cb1791 0x22a40a28bdb0f2e 0x1a1c73b88b704ce) (w 0x120c44b40ad9126 0x22dc0568bcd01b2 0x1ebc44940ad9cee 0x2f2605688b3090e))))) (q (q (q (q (w 0x33725edc23d185d 0x22a40a2816b038e 0x2f2444d870505fe 0x337605688b3193e) (w 0x20a45ed8d7d115d 0x22a40a28705182a 0x200c34b48298362 0x6c44148bdb8e1a)) (q (w 0x22cc2c58cdd10fe 0x2b65e4889b015a 0x7440e782891b5d 0x1e5c0cb80550562) (w 0x197405688a9014e 0x197413389148513 0x39c414488471053 0x514574828c8513))) (q (q (w 0xa247388b831152 0x211c0b58b90908f 0xae45c188a9028a 0x1e5a423c2891ce2) (w 0x65c4238b91814e 0x99c1448e71056e 0x211e60d87fc8513 0x3540658cc708b9)) (q (w 0xa4c33584831126 0x99c32e8693112e 0x2d7c4144bc98562 0x225c33584831126) (w 0xabe157865d0d26 0xabe15783251791 0xabe1578e711705 0x2d5a414c4230c95)))) (q (q (q (w 0x39c41584b57833e 0x6745c84b5f864a 0x390a0cec2af16be 0x129455642af8876) (w 0x1e5c6a681a8955b 0x99c06c8057056e 0x676349819d0512 0x2e440598b511a15)) (q (w 0x2b413380d901e2 0x226a056c19d0d26 0x2cc6e38893090e 0x3640788b5f9722) (w 0x2b60ce80ad1152 0x19ac21f8d690f2d 0x38045778d3b1562 0x120c44986870166))) (q (q (w 0xa2413380ad112e 0xb743a38258815b 0x7ac02a8051169e 0x1fd411180d701e6) (w 0xa5c1a483431722 0x22a40a282ff0e0a 0x1a3c686419d8d02 0xa5e33c82928513)) (q (w 0x157c5e4c4831125 0x67444b8681028a 0x157e6de8696833b 0x337626985f30d99) (w 0x282437882dd1bda 0xd0c50687f50486 0x5140ce82ff0692 0x36fa0cec6811152)))))) (q (q (q (q (q (w 0x6540cd82f91722 0xbe62a581cf0ace 0x1e5a0cec7050339 0x72a378c00f0026) (w 0x37b40f58a09032a 0x164c43f88a302de 0x177c2f688af0b3e 0xbfc34088a9028a)) (q (w 0x1fd419041958b16 0x22a40a283490686 0x1a2457c4d4d85fe 0x9546804daf8c1a) (w 0x51417f83410e8e 0x1bc2680c6811152 0x10ec72384c7189e 0x121c44b88930ab6))) (q (q (w 0x226c34088a9090a 0x3343cb4e77833a 0x32fc73ec0d71cf3 0x121424388971126) (w 0x3a060ce889b1cff 0x5146808e630681 0x3822680c2ff1152 0x21fc24388930166)) (q (w 0x398e05688870582 0x12147318e7d112d 0x1562741c19d1136 0x390c1ae889f0b1e) (w 0x224c059843b175e 0x1f242428487112e 0xc347418dbb0ed6 0x221c0a681471a02)))) (q (q (q (w 0x228c0ce889b015a 0x39fc4514d019d02 0x340445786970b26 0xbe2740c19d1136) (w 0x228c44f805d02de 0x167c2c9859910fe 0x1a0445481450b16 0xd0217ccd01115e)) (q (w 0x1d24617823305fe 0x201c3b98dbb061a 0xbe405688871d02 0xc646a6885c9d07) (w 0x3272742c0ad110e 0x5340a385570b92 0xbe43fe87c90d02 0x221c6dd8e85116e))) (q (q (w 0x3a044038773015a 0xd046f68a0885f3 0x21fc17c889f05fe 0x1dcc6dd830d1d06) (w 0x22a40a28e81100e 0xbe605688870d02 0x22dc45185fb1889 0x1dcc4118e771cfe)) (q (w 0x67444d8d01115e 0x2b44438d4d10ba 0x2e418c82a2993b 0x52473b8e63116e) (w 0x21740ce889b0296 0x2b444382f91a9a 0xb7c36942a3993a 0x16c456d42f98b92))))) (q (q (q (q (w 0x152c6554adb82de 0x10e63ab8438993b 0x21fc44f819515b5 0x1c0c457859f0b32) (w 0x656151868105fe 0x1ff444f87c90ab1 0x2ebc34b835d06ce 0x121c16088971126)) (q (w 0x221c0a68147090a 0x6540ce889b015a 0x1b1406b8dbe832b 0x1742ad80b301e2) (w 0x121c44b8893175e 0x21fc1518681090a 0x6560ce889b032a 0x1b7a0cecbdd0ae5))) (q (q (w 0x19c424042a38eda 0x52c21687988ab7 0x39e4077442d829a 0xb0434b47579722) (w 0x2f7673e89f68edb 0x28f4655c3ff001d 0x2e4406b805708f2 0x16141158ae90522)) (q (w 0x1a3c45481450afe 0x110433a86790cc6 0x1a5a680c37b17ba 0xb046a6c5cb108e) (w 0x168c43f88af113e 0x34042c585ab0b4e 0x12ec0568887028e 0x198c33c86d5107a)))) (q (q (q (w 0x22cc5ee843b1126 0x32446324bdd832a 0x227c2cc85cb0d2e 0x2c52680c1951166) (w 0x120c4498dbb8166 0x39de5ee88971cc7 0x1e5c5e8c43f17a1 0x120c44d8893111a)) (q (w 0x225c0a28e77090a 0xf7472b4e7997ba 0x22a41b38aaf0ac2 0x22bc6808685032a) (w 0x2f7444b85a31792 0x39e44578d010a96 0xb0473b887e9793 0x2f2605688871792))) (q (q (w 0x2f7634282f31bd9 0x5bc2d8805d03a5 0x22a40a28bdd1412 0x37b673e80ee9a03) (w 0x3d25afc8a916be 0x224c5e880b31cf6 0x5145af88970906 0x265c5b34b5f9a02)) (q (w 0x2d9e6c68ba715d2 0x228c5af8d37113d 0x398c43f4d019792 0x2b44438d010582) (w 0x3d406b8b909b1b 0x2e466c6889701e6 0x225c5c880550ead 0x3404160887f1b1a))))))) (q (q (q (q (q (q (w 0x1e62056c0ad110e 0x1e4c3a8869d085e 0x118c5d7889306e6 0x229c44580050296) (w 0x15641ae8c650baa 0x22cc0a387fd0f92 0x15d42b983ef032a 0x53405687fb14aa)) (q (w 0x228c5af889f0b1e 0x182a002c1491792 0x75434d869d154a 0x172c2ea88a71116) (w 0x22cc3fe87c918ca 0x15d42b983ef032a 0x53405687fb14aa 0x228c5af889f0b1e))) (q (q (w 0x39ca0cac1491792 0x6543cc842d0856 0x15641ae8005112e 0x163c05687fd0f92) (w 0x2f244518b5f113e 0x160a681470296 0x2c414182eb1079 0x220c0a3814b0132)) (q (w 0xaf444340ad800a 0x3bc58a8e7110fe 0xd820cac0051106 0xc2ac85570baa) (w 0x21fa0eac14d028e 0x1e2c0ea859d162a 0x65414080a30e5a 0x1c001814b05d6)))) (q (q (q (w 0x1f240028883028e 0xe4498a41015a 0x220c73882bf110d 0x2b402e80f1000a) (w 0x51c002888304fa 0x21fa003c14b1482 0xc13e80070586 0x51c0a58e43113e)) (q (w 0x290405680051106 0xca453940039126 0x1e642158002800f 0x117a001c14b029a) (w 0x38520a6c68306ce 0x2b458a41958c26 0x178c37e87dc815b 0x1a0c1b3854b0ac2))) (q (q (w 0x227c45786890c1a 0x165c2ce859f1146 0x22a40a280ad10fe 0x162c34d88b70d32) (w 0x2c54617887e815b 0x221c194833f0466 0x22dc0a48e07053e 0xb7c14080990d36)) (q (w 0x1a5c40387490ee6 0x220c0a5814704fa 0xc52080ad000a 0x65c3cb40ad9126) (w 0xca451782b104de 0xafc43f88871ce2 0x1444180ad0586 0xe001869b116e))))) (q (q (q (q (w 0xd9c4578599113d 0x7562cf8696815b 0x5ca215c4851135 0xd9c55085610bc6) (w 0x228c44f854b0d06 0x1443f85970b3a 0xa7c443442d8b16 0x3c405c8e710e5b)) (q (w 0x228c59387970152 0x17446d889f0b1e 0x140a58149085a 0x121444d876b1126) (w 0x2f0442e442d8006 0xc341948327116e 0x10b634a842c8eaf 0x121444d8707068d))) (q (q (w 0x21fc44382550eae 0x1444182c3057e 0x10b434b8003103a 0xe92216c0030ffa) (w 0x174557856107aa 0x228c34183670a96 0x16642c9887f113e 0x22a434b81d50b16)) (q (w 0xc3fe88930d66 0x3ca001c42d115e 0x21fc443805d1ce2 0x220c00182c3057e) (w 0x292a001c483000a 0x8242f9442d85be 0x264590420987c2 0x1a565208df887c3)))) (q (q (q (w 0x35dc28885070de1 0x22a426785430a7e 0x1d5e30a8be28de3 0x30c42e86f10855) (w 0x224c0a58149053e 0x1bc600188b30906 0xc45987050855 0x2b40fe46f18de2)) (q (w 0x1a5c242889b0e02 0x120c44980031166 0x133c5288be0815b 0xb7c056842b0cfe) (w 0x1fec4f9827d0132 0x1bc43b589a51482 0x120c44981470296 0x1444180031166))) (q (q (w 0x7f61fa8542815b 0x10f43548dad1469 0x35646bb83f50a56 0x2a6c6a585430ff2) (w 0x133c33f88a9028a 0x118c242889b0de3 0x120c44980031166 0x22ca056c0ad110e)) (q (w 0x10ac05680030e0a 0x1e2e3488b56815b 0x35ea378c7050de1 0x10aa3eec68d0652) (w 0x2b415f88870de2 0x120c44980051106 0xe23180031166 0x2b633186651011)))))) (q (q (q (q (q (w 0x1cb2215c2330691 0x37aa378c0b901b2 0x3346f0472d81b2 0x28f42208caa8ff3) (w 0x35c51f89f708f2 0xdec2bf87f90f2e 0x225c454868f0a96 0x524378483d8006)) (q (w 0x52600188970296 0x1bc62ce883d113d 0x150a41ec55f1571 0xf742fa485d883e) (w 0x224e2c986969117 0x1743fc808d16c1 0x370c07980ef0f2e 0xc44b81450d26))) (q (q (w 0x51659c8b30811b 0x2323cbc0d91c49 0x236001889701b2 0xe0018ded112d) (w 0x269402e814901e5 0xafc0a389f30eba 0x14441808d110e 0x23404c8002811b)) (q (w 0x2361948a2e8007 0x162c2cb86f11145 0x3c2378c00310fe 0x323402487730292) (w 0x1c8414080990e92 0x21fc1618697100e 0x14441814b0006 0x1522001c6f1028e)))) (q (q (q (w 0xd4c3bc400586a6 0x1d60998074828f 0x386a099c3d71be9 0x1bd46d741498df2) (w 0xd4e0598d4e8297 0x2e5a2a4c58f1795 0x1a0c6d646f18b1e 0x21fe1e98d768ef3)) (q (w 0x36d2441c67d19e1 0x165461348878d26 0x226e2c68c5e912f 0x2b6a44fc01117a1) (w 0x2cc60648a38d0a 0x22a62dc8c34914f 0x3082457c68919d5 0x1bf45b348b38cba))) (q (q (w 0xc1e37e8306916f 0x3902525c69117d1 0x1c1460a4a518d0e 0x2b6e3338c10954b) (w 0x2bb2590c59119c5 0x1bf431b4aed8b22 0x14941dc85288c6f 0x160c33485868a4b)) (q (w 0x160e2c88c2c8a53 0x22ba2c3c059164d 0xccc52548af876a 0x2c9e1e38c8e9497) (w 0x258231bc6810c6d 0x2d0a59cc5970b3a 0x2a046054b438112 0x2a065a2869308fa))))) (q (q (q (q (w 0x33ca55dc5471575 0x2e1c51b4b578026 0x19fc26e80b50612 0x826104812a816b) (w 0xbc3b343098da2 0x9f410882c70106 0x2ae414f81b50502 0x9743b987490e42)) (q (w 0x9f23b3c0030306 0x1c843b381b503de 0x1d9e0c1825d0e92 0x84c10e87110369) (w 0x84e2c181830b22 0x7c01780830e29 0x26941408559053e 0x1d143a18a410f92))) (q (q (w 0x151c14c806d04ba 0xc0c1859102be 0x1d9c00b82808e23 0xa64036825d0e42) (w 0x1a74218865a8ecf 0x18a42ed871506c2 0x155c5fd801b079e 0xac3b387cf0ab2)) (q (w 0x1f6c38881b9036a 0x1b43a987130f1a 0x16442ba8ce90532 0x97410985470306) (w 0xc2c185bb02be 0x1a9421b865a8427 0xd84555865a886f 0x1e7464087890d3e)))) (q (q (q (w 0x1e1a2edc003079e 0x10dc32d870b085e 0x7c410985db0d4a 0x15642ab83cf0c52) (w 0xa6403687670f9e 0x6d42c185bb19d2 0x16442ba81b90056 0x10de00185470306)) (q (w 0x16ec3a785cf0c15 0xa022edc0030fc6 0xf64368460b82ca 0xa0471085588cb7) (w 0x1c4657285728d4b 0x23e44aa8583118d 0x1f8e4b28cbc8fb7 0x1c1c21184d10a85))) (q (q (w 0x2aae1ea85f2946f 0x2b9606b80cd0f65 0x14025afc00b016d 0x116a280c7510f72) (w 0x11042404b619a0e 0x99414f4b678d16 0x3346c84265817e 0x1a1c4798e00970f)) (q (w 0x25425c8c0b311e7 0x21f2276c4f309da 0x13ae276886d09d6 0x3d2276cab516f9) (w 0x50c41d4ab5838a 0x5044124827904e 0x37fa412c827027e 0x1fc2413c6650cba)))))))))) (q (q (q (q (w 0x20e641c800f0026 0x12020fec1fd0a7d 0x18ba5e4c68b0a16 0x202a5e5c20f0432) (w 0x112c4174bd18f92 0x1c843e48c1b1016 0x172c0ea88070ffa 0x112e0af82c30b3a)) (q (w 0x2f86020804508f1 0x2fa601a803908f1 0x26544edc9db0d2d 0x3472605c2bf17f7) (w 0x3036008850d01ba 0x155c1e785cf143d 0x2d02608c0030ab2 0x1b7260ac68f06f6))) (q (q (w 0x4d2610c6a109ea 0x287a613c1b11bd6 0x30b600184f509f2 0x30be330867508bd) (w 0x17a59ac0031669 0xc5aa405f8006 0x2046001881096ab 0x308a460c0031181)) (q (w 0xc3854c238006 0x2600180088e17 0x1c3a38bc0030e2d 0xc38a470f8006) (w 0x1d4e00187528e2b 0x1d52033c00300cd 0xc3a747558006 0x1c4e00187128e9f)))) (q (q (q (w 0x75a38dc0030e35 0xc16541d78006 0x287e0018a1e8597 0x1e3a120c0030481) (w 0xc652478f8006 0x317e0018e12986b 0x3942448c0031121 0x125429340038006)) (q (w 0x251470e894698cb 0x32362d18c9c9903 0x152c0cc85a50b01 0x25140af88c4991f) (w 0x8140fc864a993b 0x17ec2c6819c8c97 0x1c2c3924ca58a8e 0x59c38a873a8e4b))) (w 0x1d3c39f818a82cf 0x4c00787c48317 0x73b92b2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,231979223440663917566649083371293077455485437705601028),(2,222108194734179),(3,1153061708514123945),(4,1805979735667294212),(7,1053962173398220935),(9,1053962173398220947),(10,85771705958428),(17,126033025614159698469126149),(23,13208337187768711176199),(24,1468220762757849127),(30,927845989125062799),(35,7932847631706153353351),(41,1085495066833854599),(47,3166850113202627131669033295454382120826470417),(51,3189150858733424164177580376726053472253952017),(52,100616589467688),(54,1491011),(56,8855432568010047725680),(58,122607224676495),(61,38884340957047103400135936313234882695),(67,129660319644891343849947155),(70,140200014921878),(86,1103508366972870824),(90,1153060607123431581),(112,15385134050509878386741),(130,132506252443856),(131,123709487833223),(138,2576175538829464527169595507990557),(141,9408911461862038347942),(144,8154397711225463095432),(151,1906700024235119248655621244010518),(152,100617394774068),(153,125359158239381),(154,11274756136),(162,13245334269153927553118),(163,218259904036963),(164,140204712960173),(165,1148557009375518910),(166,1031445275242807444),(179,247607956756593339174915981316),(180,10773348927599370608644),(185,98967590600869),(186,125355869667493),(187,125356406538405),(188,125356406571173),(197,262460819745340580137078677510),(198,10847144907794660253702),(199,10847144912193109417990),(202,9445881516150992003248),(206,314470019275912684102266372134),(208,5152341178370962201361577613508743),(210,819750800968704134),(211,1035927981531660455),(212,1035923583082487942),(213,1035927981531652230),(216,15099961385),(219,1212561),(234,206715769782313),(235,1806001728584532012),(254,140752589652175),(260,72544293960510362747117716),(265,7261357684282907819923501408944169),(267,11437233557518980341775),(269,120960574922900),(271,128452426897000134244352014),(276,92369648279592),(278,1035950524204638342),(280,131957436235919),(288,33853833920188962826453008),(295,9445786911418470383761),(306,11437373169657520111635),(312,76473634987712128721838227),(313,837769598330101906),(324,574474002033395896488501248134),(326,103366241058964),(331,1098994319703179412),(337,1400689311288770622),(340,105014636109975),(341,126458065109079),(342,314474553079782137537204191280),(343,125908511531156),(344,104465886920854),(348,1107989974220185750),(357,940872212773663045762414903324),(360,130870721258093759498174490),(363,123709958095053),(365,549711270947250233615007760526),(375,14314948152665208881180),(380,9335178535359059173437),(387,77078356138430072796651682),(388,633901773527669423098173825172),(400,1053947327709200543),(405,9445872513900143747292),(408,9408893424920318804130),(412,129204830543913),(421,67),(422,9371954918370355814558),(425,99515802632276),(426,108312768168070),(427,109412279795846),(428,116009349562502),(429,15234908294),(432,1459212463857246212),(437,125358554316997),(441,1468220762757849094),(449,122060220784775),(451,1035945575865442438),(469,118209782030471),(470,15053020595190753755202),(472,112710814679174),(475,113810326306950),(478,120407396073606),(480,119860593524899),(493,108313439338637),(496,120960573808661),(533,17181409329),(534,1153060607592603709),(539,487333532955966191557898434356806246760452),(540,2150158273189152981948456065581074),(546,9224371956933029240979),(547,981902380739747986),(549,4612194980716322660393),(550,118209782136967),(556,120960574849172),(560,1130537661654278292),(566,8818588628804915822788),(572,122060220711062),(575,123709488226454),(585,126941712488478997090025498),(592,9408884439714383601799),(628,122408425186410819356295234),(629,1144031963700273247),(630,7708197100478707265419444872511524),(640,2555846082366163931527589801771038),(656,9445881516149314142367),(658,1144037465621446814),(660,1071984270166769830),(676,1612345298226036774),(678,15436906723),(685,9261373532570748764310),(687,20871708728),(690,1062977070777794724),(693,231981141728482844655400983932343267865469223761395716),(700,77380661420841874503426226),(705,13208364209366676987945),(707,1040456870329131143),(727,5192928280801167231442936556495010),(735,210015244607582),(748,2271899778577775274351287710793772),(749,980486596373007170792585642030),(750,13429788191944442740780),(761,1080994217999302828),(762,1135039063399170220),(763,1135037413527748780),(772,13503521126143398363182),(773,93091014604860055328292869),(782,1144046262788341966),(783,1080995317645164718),(784,1144046262788145326),(785,1144045712428351662),(795,77078356160951922109882530),(799,1139531666433941652),(805,8892402627796626940069),(813,9445872497405053149372),(842,20737491000),(850,2109620692288900960889202582781972),(856,1053947328648847525),(863,2535603289261842429467073706270749),(872,1153060608667254972),(874,134152566751389),(887,1153061708313116862),(888,1612349146651205670),(891,1148557009039925461),(901,1751936540138848260),(902,3481897),(903,1787965337157812228),(904,7261870194180952373618037546737702),(905,1751958533056086060),(906,1823994134176776196),(907,1842008532686258180),(908,732891939054749636707565772838),(909,1769972931565568044),(910,126035128795207673676472340),(911,24764022840),(912,3547445),(913,140750106255527),(914,1193490186344906756),(915,126035017979635242799349786),(917,3252501),(918,14429905065),(921,999917329071923350),(922,3547423),(924,3252517),(925,1008926177124515936),(927,3252519),(928,3350823),(931,9445872513900143747260),(932,3547433),(933,126941712344346214680379418),(934,14352044320389790793794),(935,1783483730447679532),(936,14499618272979467206722),(937,1819512527466643500),(938,1842030525603495980),(939,77078356138432824461467810),(940,107598382910851807147368453),(943,75566940623001156706558099),(944,1391681012522254396),(946,8597223188074167984306),(947,4828598637445691263816346489817705039756820489),(948,1711471770639220828),(950,206715165794345),(952,881451091441421184915596673085),(953,3547447),(954,14942340130748496445506),(955,126035018123768025208995866),(956,125908847075538),(957,140750106263615),(961,15771779206),(962,3187015),(963,1747442840008957956),(964,3252549),(965,8781695141208258961583),(966,3318085),(967,3099395315889445421062),(968,3252551),(970,3318087),(971,1108003719927685303),(972,1878068121400131634),(973,9798991979),(974,14610298737421724516418),(975,92368775725096),(976,125354124558436),(977,116558031536212),(979,138548264091772),(980,1108003719927218311),(981,27649703992),(982,123709823778911),(983,139102516601013),(985,139647775719550),(986,131951194325104),(989,117657543163990),(991,3514721),(992,100065357119542),(993,126453636186214),(994,123155101302880),(996,3416421),(997,3449189),(998,3481957),(1000,438261907473437279668800921608),(1002,3449191),(1003,3481959),(1005,886434589627921210525738639456),(1006,140204713033911),(1009,1026940575633997924),(1010,98965845491764),(1015,3481969),(1016,80274013601808),(1017,1860053722890649650),(1018,1153060604975915181),(1019,8634116662475879710870),(1020,15503909011),(1023,13909353997715502661680),(1024,14429905059),(1028,8486470663287281696936),(1029,7221300422609028972431230869250068),(1031,64383048328718116948459667),(1032,589386673542742630592715369877881208692765),(1036,1860056473481756734),(1037,74357424264358147099336872),(1042,711654512695975969),(1043,1103508914581086358),(1044,8892402629997261234352),(1045,114856402431532421088256060),(1047,107598382910851808959569961),(1052,981897982155816976),(1054,3837202021298500706342),(1059,113945870671143168243367972),(1060,1032473428561865710277509947433),(1070,1153054010859290829),(1075,125908847091925),(1076,86871217586206),(1087,1153060607123661005),(1089,9445872508951535780027),(1091,968391031162069127),(1093,1135039063399309484),(1094,132506655137927),(1096,419245489656327940694835022079388746301444),(1097,206715770167352),(1099,108203546837467422882455593),(1101,13208440776058035019846),(1103,117110136438931),(1105,1062975418758766761),(1107,990909028157898886),(1108,307042076661112988414421516332),(1111,1148550411634450594),(1113,77380587620352029118341288),(1115,1148550411835580578),(1120,419245489656327940694835022079390155702278),(1133,1085493419378909320),(1144,109414628638868),(1145,8412674663849934520468),(1157,9003038028203050729620),(1159,108314177585303),(1161,37783101282014371540017193),(1162,9003038028203050582164),(1163,93696436745360302324047894),(1164,1108007568822427798),(1165,8560329705973257527462),(1166,140202833797303),(1168,8560329705973257527465),(1169,4686035992508094652447),(1171,77380144857964065217847501),(1172,77380661420849021799112919),(1173,9408893443614701092999),(1174,13208440776058102145091),(1175,77380587633871627382128813),(1220,123159665098806),(1221,123159665344596),(1222,15034138709),(1223,15034138836),(1224,14020088513048594579485),(1225,1720444885033271358),(1226,14093884498192558907423),(1227,1148546560659128482),(1228,1085494518889906311),(1229,140202833838288),(1230,279807698323500494243930701892),(1231,108313439240333),(1232,1148536116574019782),(1233,7261870192367526602085860060217366),(1234,3383607),(1235,14093884498192760234015),(1236,3416445),(1237,855787294636171401),(1238,14093884496544566927422),(1239,1153061708313116883),(1240,837756402579759253),(1241,945879886450947030959788580886),(1242,8302039248048467902494),(1243,9445872506202152935572),(1244,11437260579666835972118),(1245,93694961032856553415680031),(1246,9445881522748330311893),(1247,1148539965200285846),(1248,140202162692255),(1249,62871374351656549964226580),(1250,3383679),(1251,3137917),(1252,38388006882168002063015965),(1253,1139534412930891924),(1254,116558366670878),(1255,135802303979668),(1256,3121521),(1257,309521886228302930912586989648),(1258,8744567407048492089396),(1259,8744711522236567945300),(1260,13208364209916567396422),(1261,25703546936),(1262,1148557009576755388),(1263,9445818461904629571746),(1264,12950091770787864870978),(1265,140204712886453),(1266,140202833854684),(1267,13577312605488175251504),(1268,2548021),(1269,2287643992259098345492),(1270,1044961021927145608),(1271,76473561187228334476247236),(1272,9003074083391570215081),(1273,1387138925356941332),(1274,9076843046387410722982),(1275,127008023134358),(1276,1108009217821393055),(1277,8560320690527531335848),(1278,1099002018432434381),(1279,9445881522748867313852),(1280,120960574963893),(1281,14899929223),(1282,1026943867390058592),(1283,81919253839900),(1284,1053944579265732770),(1285,954868135906754644),(1286,140753663131817),(1287,140753663434972),(1288,756686656652083240),(1289,14130714927699797540944),(1290,819737051435286580),(1291,9445872508951536042172),(1292,139104663273524),(1293,1143996227424780340),(1294,1080945831702069300),(1295,262470492037476332793191841836),(1296,1153054008510218409),(1297,118210855977106),(1298,9445872513898734330044),(1299,1153060609606779061),(1300,140754602557599),(1301,3088693),(1302,1085495068646211720),(1303,1148522370866495638),(1304,855784545856962695),(1305,1107989974219931795),(1306,633901773896676373164203933900),(1307,132506252386461),(1308,5192923329947815094563755007525026),(1309,1098981675453816980),(1310,127557107761288),(1311,9076843046387410083975),(1312,3416373),(1313,8523292078996316242070),(1314,855784546259771542),(1315,1085495064887853192),(1316,127554691555464),(1317,1153061707843035311),(1318,3449209),(1319,98967322140813),(1320,1157564206750924981),(1321,1013428126947205270),(1322,3383655),(1323,1720444882952871998),(1324,116010759012502),(1325,7010478902823754031246),(1326,1107986124788383795),(1327,140752589553757),(1328,1153061707440586911),(1329,38387564200847578690469936),(1330,9371806280889343991966),(1331,314474553079809160784839688240),(1332,127005405552775),(1333,77380144857964063808397509),(1334,9445786931761113522373),(1335,9445872513899808129203),(1336,1044934630963486856),(1337,140753663148201),(1338,1108016912255041711),(1339,2287643992258964013076),(1340,12147990664),(1341,14429642782),(1342,10134143006),(1343,968374537145335958),(1344,7932991765037983121462),(1345,13577744952702006001712),(1346,132502493905032),(1347,139648111198262),(1348,140754468339869),(1349,3121529),(1350,14020097521897922011165),(1351,117111746961556),(1352,10067542161),(1353,1212425),(1354,106389051217826614903808017),(1355,1228945),(1356,38388006895683748747452445),(1357,139103322226908),(1358,10067443733),(1359,9126993941),(1360,1044961022799683748),(1361,309521885637763895933809229853),(1362,9335106467317178187921),(1363,9445881522749001547998),(1364,314473645684224953690660061215),(1365,1080994217999343788),(1366,1711498165360763002),(1367,5111771407403575510474127448834244),(1368,117112082825397),(1369,11363464596172743024676),(1370,97318121808020),(1371,76473561146694288360972484),(1372,11437260579666835972134),(1373,107598235332395619655786537),(1374,732894659137843769623208861734),(1375,8633900483645847994530),(1376,1711437685778645084),(1377,11363937525260974727218),(1378,9445818461904629416093),(1379,140750240481341),(1380,8855464076159572877366),(1381,633898146676441616215547707565),(1382,5192920853161189796119410466488524),(1383,1148555905367113890),(1384,959380530956247174),(1385,14020088513049064480837),(1386,77380587588826834210037908),(1387,1098981675453816996),(1388,15975159621799385645094),(1389,115461677079162465094197310),(1390,70730683680981960566825122),(1391,1720506462113882234),(1392,14094159245809590157422),(1393,9003042535651304448173),(1394,139652406370430),(1395,13134635782615975370820),(1396,1053946228801650850),(1397,2292179711696774801765023678332960),(1398,255046175978743031858834210824),(1399,1098977826827509908),(1400,9335097462319832473764),(1401,1720444882952634419),(1402,12751183921),(1403,9445881521099734106295),(1404,9445881522749001547966),(1405,11437233557519181594646),(1406,38388006873161902185701407),(1407,1878069772278399068),(1408,1711436584052031539),(1409,940927521757099717952000139284),(1410,11363748325148357730324),(1411,139102516822173),(1412,8117553784115361456276),(1413,1228821),(1414,14020088513050473963612),(1415,1108007568553975958),(1416,14020088513050473570349),(1417,10067542025),(1418,1384596),(1419,1153061708783009975),(1420,314474553079800153585719427120),(1421,314473646385435442613234032681),(1422,1013430876867526815),(1423,9003056068993060806820),(1424,314470019239010186554421731369),(1425,1098996520874180756),(1426,13134568226422339821604),(1427,114861087508177387602452557),(1428,9445818464106941358256),(1429,9445786912517847793809),(1430,9445881512299748147345),(1431,11437553330685045284895),(1432,14093884496544566927454),(1433,9445818464107209957552),(1434,2150128559605231334346751075393563),(1435,69521647356557570065367176),(1436,126459138875433),(1437,9445813961054250926224),(1438,140752589553759),(1439,9076811512392852299974),(1440,1108009218089869510),(1441,1108003719121903763),(1442,118210789040275),(1443,77077655090074037624520852),(1444,1148555359034204343),(1445,103915996954748),(1446,1053946228331790493),(1447,9003038032051945513128),(1448,1107994922022486151),(1449,1144046262788087982),(1450,314470321470415540720478142508),(1451,8634058124478226407589),(1452,1148541614467727510),(1453,63478101359357183623363319362843639856),(1454,468407350286786580),(1455,954862087519248519),(1456,604181237950603219490953248902),(1457,14093884498192089145375),(1458,9445818461904964960415),(1459,9408839397120100843670),(1460,9445786908669221552285),(1461,140752589652173),(1462,140754468741325),(1463,1153054010859307215),(1464,1153045214095081631),(1465,14228414551),(1466,1153054010859249871),(1467,1153045213625295005),(1468,1153054010859167901),(1469,1153045214363574429),(1470,14020088513050473963580),(1471,1720480069539831902),(1472,117111142907997),(1473,1107986125795221654),(1474,140750240473255),(1475,14429888659),(1476,9445818461904965132450),(1477,1040435979809603759),(1478,8855473099851636269140),(1479,15237906878391454023718),(1480,1026937825176993960),(1481,114362497957957),(1482,140200014921894),(1483,13208364209916567396390),(1484,1368199),(1485,129204898422869),(1486,15772336213),(1487,76773726359070265446875294),(1488,1153056756819443887),(1489,131956697014313),(1490,11363464596172743024660),(1491,140753663074477),(1492,117661972742198),(1493,8781690634858913120422),(1494,140753528930479),(1495,118211795779765),(1496,9408893443612016394397),(1497,1153051811836035277),(1498,1013430327111630998),(1499,1153054011597389999),(1500,17180385341),(1501,7896021713497137275014),(1502,1040435979809628310),(1503,1040432131183132807),(1504,14093884498192089202719),(1505,1044962121102721159),(1506,111225861386506744800010288),(1507,140749770711190),(1508,9408852905719624155286),(1509,13577312602188096593959),(1510,140200014946454),(1511,633902378211985178799935684770),(1512,8458527408431780868292013197697044),(1513,8855391997672062066729),(1514,77078097884013042943230114),(1515,12752224305),(1516,9445786904820662419615),(1517,19932184632),(1518,125906632220841),(1519,12148039767),(1520,122060220457095),(1521,1139539361270186146),(1522,1135011022027219100),(1523,77077654900915705845399702),(1524,122060220211335),(1525,9076870068535266418886),(1526,7748489604918071411913246125047870),(1527,100616455315606),(1528,12282224788),(1529,100067638190121),(1530,68916889132202542184505492),(1531,959359089606967336),(1532,1085491218543353992),(1533,38388006927208945736409119),(1534,77380661380311127124476073),(1535,8855473082259450224692),(1536,1044935729736769672),(1537,1080989266974941236),(1538,1144046262049292393),(1539,1080989269122424916),(1540,131956831232101),(1541,38388006927208945669283871),(1542,1040455223410417811),(1543,42540427933790804778730348264128422098),(1544,3969686470582679748221268326546125840978395172),(1545,140749770719407),(1546,127008694296791),(1547,9003002017000365129797),(1548,77380587561805233492656290),(1549,126035128867289459990429732),(1550,1080994217999302821),(1551,1080994217999442085),(1552,1720444884026613847),(1553,2150190453584585897409895756611588),(1554,9445881522749001416894),(1555,15100723257),(1556,1720444883154198590),(1557,1130538760830238870),(1558,2576128491667288936085707345477676),(1559,1022438075987951764),(1560,7932901679850289528979),(1561,9076870067985174945958),(1562,307042983687456031321362907180),(1563,118209782390943),(1564,9408979020803647135934),(1565,13577880060690558484528),(1566,89465565527763906139070500),(1567,140204712845471),(1568,125356205211813),(1569,108202698242201285109932073),(1570,14093884489946423025695),(1571,9335097462319832506541),(1572,936862535100989575),(1573,10067542151),(1574,77380587633871627382005948),(1575,140202162667727),(1576,139102516822221),(1577,115463853326510728799461423),(1578,93693817303195486557224967),(1579,1144034165945630846),(1580,1148557009710989502),(1581,1153061704957296799),(1582,981901280825409620),(1583,2576128490155799620174094440783916),(1584,14093884496543291498527),(1585,1657386792460812368),(1586,9371954918371362455710),(1587,968383331761438748),(1588,122060220391559),(1589,107599010140684363347304516),(1590,208924121587772),(1591,14020097521898996146236),(1592,940910600596194861120471334972),(1593,208915598762076),(1594,1108003719927292039),(1595,968387732626989206),(1596,1711436584052023325),(1597,9408965508355497582782),(1598,1720444884831576111),(1599,1148557009576886460),(1600,70125593703468927250366550),(1601,89466598545432033404174344),(1602,127008492937429),(1603,9408979023553701462238),(1604,1603340298196131876),(1605,93693817303195487094300710),(1606,1108016365720871127),(1607,9076870067985376010409),(1608,3088741),(1609,139100503318676),(1610,1459212464192790532),(1611,11437841544018766741542),(1612,77380661380308928101482672),(1613,13134568226422474448964),(1614,8412679160296561352741),(1615,139100503318692),(1616,1157525168114761782),(1617,959380530956255366),(1618,38387564200851427920691238),(1619,9445881516150925017278),(1620,134702322122836),(1622,1148550411634622679),(1623,13135104156977221902372),(1624,9445872513900345000045),(1625,14020088513050137993261),(1626,14020088513049668231213),(1627,940942028867007175288410374204),(1628,9335137999114659496101),(1629,732891937394475107831146151941),(1631,127008023158934),(1632,968378385771700374),(1633,9408924972110560551080),(1634,1720480069539807326),(1635,108312969494662),(1636,74356870862035935812698271),(1637,118207567093831),(1638,1108007568553697430),(1639,118203875909655),(1640,14093884496543492988990),(1641,1720444884026376251),(1642,623995532539951397781544075412),(1643,8634058129426028748962),(1644,74357830281905344559374511),(1645,981902380337037398),(1646,42540427933790804778689814218281549996),(1647,118211594346631),(1648,959381083598143624),(1650,77078097884015242771832994),(1651,117110270763165),(1652,13208332683068297371689),(1654,1044962121573073032),(1655,15369674899),(1658,2941239),(1659,9076883579334148350118),(1660,8228216247351033626654),(1661,1085496165540438178),(1662,134153036538019),(1663,1130537659036631188),(1665,99516809453716),(1666,1080983771162443888),(1668,127008492937366),(1669,1044960472104222856),(1670,609136625549358428175966994566),(1671,1044957722989609096),(1672,8560316187478465282246),(1673,9002970490152766840979),(1674,633902378359595187678180262094),(1675,936857587298787463),(1676,578539513939224389471367449420518606520361),(1677,122060220588167),(1678,1040453574143000726),(1679,8412670175095459201160),(1680,12987449133546267705376),(1681,1720444885033402462),(1682,77380661420849022000152751),(1683,9445881522748665798861),(1684,1212551),(1685,1144046262788169902),(1686,93695551301644764265496583),(1687,13208337187768711651407),(1688,140202431144134),(1689,9408947495606859612358),(1690,3088737),(1691,206715099062328),(1692,1098995419684708530),(1693,959375034069352613),(1694,140752589668559),(1695,140752589545631),(1696,314474553079800153585719410768),(1697,67102983763327300746215558),(1698,68010157743384189075587206),(1699,968387732627292295),(1700,15385147574504980783164),(1702,37783101295547712826441764),(1704,117659019157544),(1705,14429708436),(1706,116559507546152),(1707,117661972627496),(1709,14429905044),(1710,9408924973760431661218),(1711,77380144830940816776732848),(1712,1228935),(1713,1302663),(1714,92368036757534),(1715,117659019255848),(1716,1107986125593673863),(1717,9297915703655429546024),(1718,968366288995926056),(1719,1108007568553951415),(1720,1080989266169634856),(1721,12282224661),(1722,123156577296424),(1724,1148557008905363618),(1725,1148557009711120574),(1726,1139543212580855970),(1727,116559507628072),(1728,111225344855152483302244369),(1729,9076847541189870796937),(1730,116009349562505),(1731,10671423623),(1732,14093884491596093440062),(1733,9933226007),(1735,14429520007),(1737,13355892871),(1738,14295728309),(1739,118207433212039),(1740,1720444882952634427),(1741,959370086871089300),(1742,756691059061342248),(1743,9003074085041173471396),(1744,1108003720128938134),(1745,1080995317645303982),(1746,1035923583082487959),(1747,314473646385435442613838397520),(1748,1098999269787607236),(1749,126036604683378749644513372),(1750,1099004217925476562),(1752,9445818463007429894320),(1753,1616862093402554430),(1755,13134590746619634556964),(1756,140753663434974),(1757,14295670953),(1758,3088695),(1759,9002898420463094104198),(1760,9445881516150320775343),(1761,1499271),(1762,954849442665644116),(1763,1053968221987332231),(1764,1153054010859307228),(1765,3984965149814424109112),(1766,16174620838),(1767,140202162692303),(1768,9076870068535266394319),(1769,1148545463832297679),(1770,1144046262788145329),(1771,9445881521099398504670),(1772,123709958094929),(1773,140202833838285),(1774,123709823836367),(1775,1071984270166999255),(1777,9445881514501254799550),(1778,9445881516150522241214),(1779,1153061707440644304),(1780,140200014823574),(1781,1384598),(1783,1040435979809603750),(1784,93090424327065744601137181),(1785,1139534415078768836),(1787,117111143178419),(1788,27918139448),(1789,1108001519562055830),(1790,23958716472),(1791,9076838516396282683542),(1792,117110136520868),(1793,8560329707623531577512),(1794,1153060608667254941),(1795,1212439),(1796,11342626964),(1797,9408911461862038323398),(1798,9408924972660920205478),(1799,9445872513900345000093),(1800,120960709206197),(1803,9445881514501254660255),(1804,9335178530960543547549),(1807,1139543212715376797),(1809,11363757329598631878676),(1810,1108003719927685270),(1811,1053966022494265479),(1812,1098995421161300116),(1813,1148544913002610895),(1814,1108007568553951367),(1815,1761415),(1816,1080994217999245484),(1817,1144046262788284590),(1818,9076766473646993891463),(1819,1153045214429700177),(1820,77380587588826834210037941),(1821,5192923331761572821935160869372066),(1822,9003074085041039229141),(1823,1044931881915957383),(1825,125908377288852),(1826,87421107634311),(1827,139102651064525),(1828,139102651064477),(1829,1153060607123431586),(1830,93091900048575593386844180),(1831,9445818463007429746864),(1833,1044962120297414791),(1834,125908847075476),(1835,125908847075509),(1836,1153061706366836926),(1837,118209647952019),(1838,16175079644),(1839,1098999269652856979),(1840,127557309071529),(1842,1013430876397756575),(1843,1044961021927227590),(1844,1085493418707820751),(1845,1062977070777794597),(1846,680113368493187127),(1847,1153059509826412719),(1850,1108003719927611575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181c18b82a31571 0xf5c32d42a3830e 0x32ae0af82808cb7 0x29ba3abc7571af5) (w 0x16ac2c04a6f8ce6 0x2b7265ec6770cda 0x2fa40764add82a2 0x2fa40234ce381ae)) (q (w 0xad2023c0d717c2 0x19e43358be181b2 0x1cce06c873299d7 0x33c63a687b7097d) (w 0x9f413f801d02cd 0x1b741f4862a82cf 0x1fbc3fd89c50c02 0xe142c24cf39006))) (q (q (w 0x2afa680c68f0336 0x2afe1588be70322 0x290425d809f1605 0xcc43794b039352) (w 0x341e3488dfe97cf 0x35c2d581a50b11 0x27dc6ef837b0eca 0x7942e1848319b6)) (q (w 0x17141df83bb076a 0x1d9633286630cba 0x352e4bc8255119d 0x2a5a6a7c5990b3a) (w 0x16ac2c482590552 0x377c1bd868f0b4e 0x170c0ef848319b6 0xefc1dd83b503ca)))) (q (q (q (w 0x168c6ef4d598b8a 0xed42e1848319b6 0x35de2e283bf0776 0x17042e184230c8d) (w 0x171c33e86cc9b1b 0x1a446474d918b82 0x36be243873a991f 0x170434185a31c79)) (q (w 0x2e465f4db58b8a 0x1a5c4038773053a 0x1cca6f0c2bf04ba 0xeec19483270a4e) (w 0x37844804ded877e 0xc342428cdb1bda 0xeec39d8d591276 0x1b326f0c3bf076a))) (q (q (w 0x37b62e085c70cfe 0x11ec5ac850d0669 0x201c3b9829d0172 0x240415f825d0d2e) (w 0x197418681e903ca 0x3644134df58cc6 0x264a413c2c3119e 0x1fec4e2873309ce)) (q (w 0xca44c088270d2e 0x2152413c30d1bea 0x26a435e8df585d6 0x14fc40e84a509a2) (w 0x21dc295869b1782 0xeec19483271302 0x37fe4a5830d077e 0x3cc2c083930b11))))) (q (q (q (q (w 0x2ae414e817b0172 0x97434b88070ee6 0x209c6ff8901057e 0xc342e285c30cba) (w 0x2c46fa8b5c904f 0xa7405c80ef0132 0x97434b88070ee6 0x118c6ff8901057e)) (q (w 0x2d6419a4dff861a 0x7941398c0d0126 0xe143c1427383d2 0x9cc3af82a508fa) (w 0x336c347843b0cf6 0xed42e388271bfe 0x9d42e283bf0776 0x24ec6f6897d1bc2))) (q (q (w 0x9ce19d83371ab2 0x9cc6a78db512c9 0x21da139cd591276 0x2cc51d42a59782) (w 0x15fa413c6870672 0x17142e18581008a 0x23a419b8d94981b 0x10c0794d4f84e6)) (q (w 0x3ca6f0c0391ab3 0x16240e180370552 0x30342e285c31bc2 0x19ec0478782981b) (w 0x37862e285c70522 0x37846a787651275 0x9cc4748337181a 0x30363478b9c8ecb)))) (q (q (q (w 0x1d966a7893b0eca 0x336c6f0c0d713ed 0xefc1dd83b50906 0x1d9433c8d4f1276) (w 0x23a43b2826b0f06 0x36415b427384e6 0x171c34086cc8ecb 0x120c49d4d4f8b82)) (q (w 0x5d26ffc0b31bdb 0x37fc14680f5038a 0x1e0a0e2c33703be 0x34a407782910126) (w 0xcdc0e286851bfe 0x2e1c7178782838b 0xeec1da81c519b6 0x2c46f641c5877e))) (q (q (w 0xbac06b88551296 0x3644024897d01e6 0x1c344b2827f0376 0x1dac3b7815f1482) (w 0x9740c1829b13d6 0x165c1618d290132 0x384c6e189009c27 0x157c14e4e13861a)) (q (w 0xafc70dc25d1c2b 0x354710c9011c3b 0x25e407985930172 0x384c467825500aa) (w 0xcdc19d830d0466 0x714474827312de 0x336c0668dea9c27 0x1b3433f893b0906)))))) (q (q (q (q (q (w 0xefc1dd83b50b8e 0x37d413f4e3d8b82 0x2e40778099014a 0x201c3b98721053a) (w 0x97471e897d0d2e 0x38f64b78593057e 0x38f448080cb1bd5 0xcec186825512f2)) (q (w 0x7144748273066e 0x252a19dce130f06 0x3bc40480a91bda 0x38f6065826f14b2) (w 0x3906079808901e9 0x1dbc38681bb0092 0x38f448081831572 0x233c0d482c30b2e))) (q (q (w 0x8cc70987830676 0x9cc4b7830d03ca 0x1e0a0e2c1c511d2 0x2ae2139c0cb01aa) (w 0x165c6a5433b8306 0x1a6c4d64d4b8b26 0xd9c3418560935b 0x299a709c5c50b82)) (q (w 0xeec6d74e3d8bf6 0x384c49d83bf076a 0x24ea728c5ad1b1a 0x5cc731c4871b2a) (w 0x190c19e873b0ac6 0x17040ef8e510e0e 0xed41df83bb0b8a 0x39465ed81bc8c87)))) (q (q (q (w 0xed42d68d8d1b5d 0x2402738c3bf0776 0x5ec0c18e738566 0x39c43838dae9cef) (w 0xed432186831276 0x26b2321c3bf0776 0x21dc4808e718632 0x1bfc4fc881b1302)) (q (w 0x121c241895919b6 0x25f434b87fb138a 0x1994341867d1276 0xeec1da865d0cc6) (w 0x16542b681c5077e 0x259432188cf12f2 0x39ee06b87829cf3 0x336c73ece4101e6))) (q (q (w 0xefc1dd83b50906 0x15a41b3893b0092 0x17040da81bb02ae 0x233c4bc85950b8a) (w 0x3a0613982b09cff 0x39fc0bd81831202 0x190c0e282331cf2 0x16545ed88cf12ca)) (q (w 0x233c4b2864312f2 0x28bc36987089cf3 0x99c36a827309c2 0xb0c4748685104e) (w 0xcf473c81b10672 0x17041df83b50b8e 0x259432188cf038a 0x209e243893a8e13))))) (q (q (q (q (w 0x35ec5cec68b1739 0x39dc2b94e798b86 0x1a4c13f825b0cb2 0x336c480872114aa) (w 0x120c5ae88070ff6 0x39e44c085fb0d2e 0xbfc42a88e9013e 0xefc1dd83b5060a)) (q (w 0x39e616f81b10b2a 0x26045cecb9d0dd5 0x171c25286bd0d36 0xd0c16f893b0b86) (w 0x171c5ce4e7f92fa 0x38dc36e4b9d8b86 0x26042fd869b0c5e 0x27143f78e7f173a))) (q (q (w 0x1ff43fd88031352 0xd0c73c897d03aa 0x165441389590362 0x25e40e282331276) (w 0x1c2446789650c86 0x39fe1b385689cf3 0x3a0e34185c50b82 0xce40c18bdb0369)) (q (w 0x171c375868d1202 0x5ca742c5950b86 0x36460ef8d9105fe 0x1fbc36e85310c5d) (w 0x16543fd8803138a 0x2d6a298c69b0bf6 0x1fec40189c50fde 0x25e446781b10d2e)))) (q (q (q (w 0x33025adc97d0d36 0x23a466d8e8781b2 0x1a5c19c82c3090a 0x25f45ad873b0a62) (w 0x3a144c085fb1b22 0x8cc73c8e8302ae 0x7141df83bb076a 0x259432189790b2a)) (q (w 0xd0a298c709119e 0x287a321c9a90ed2 0xf6c03c47098ba6 0xe942688387007e) (w 0x109402d899b0746 0x7940ef82590b6a 0xbac40843db8776 0x152455887d911d2))) (q (q (w 0x247c2db836d0716 0x2a43c1438b8306 0xe7422e80570ed3 0x4cc1cc80f49023) (w 0x133c4be838b1022 0x108c51b8a0f10aa 0x144c43b83db1b1a 0x120c242893b12b2)) (q (w 0x1a344a589010672 0x1bbc32e866b0d16 0x233c2a7856d0dd6 0x14c42e385c3038a) (w 0x336c02d8e7c8717 0x1bfc12c873b090a 0x7940ef838b0dfa 0xe2e1df83bb076a))))))) (q (q (q (q (q (q (w 0x1e0c05480cd01dd 0x121c49d8e7d00ae 0xb040c181ba87b7 0xefc1ed8cda9023) (w 0x39da1edc3b50776 0x24025adc69304ce 0x57c4748b5b1022 0x2d6e2c881bd0376)) (q (w 0x2d6a6c8c0491cf9 0x25640d88d9117b6 0x16440e2823307b6 0xeec1df8cdb119e) (w 0x84a1edc531076a 0xcec13e831103ee 0x29544d28a4104ba 0x1d143e485570e86))) (q (q (w 0x1d0e2c8854702be 0x1d161598da50569 0x1e0a5adc0d90561 0x24ec059889f1a52) (w 0x3a021edc3db0906 0x7140f28dc30352 0x1d0c0da4d918ada 0x36444808183057a)) (q (w 0x8cc1ed88e902be 0x260446785310b22 0x26458a438b8716 0xb7c298cb5d07b7) (w 0x197434686cd1202 0xe2c2e086f91af6 0x171c2e181c51a96 0x24ec058830a9b23)))) (q (q (q (w 0x1bfc5ce8b150686 0x1fbc318840b12b2 0x25f42e586971006 0x7a40ef82331b22) (w 0xefc1dd82531072 0xe2c12a8979076a 0x2e7613a81c51a96 0x364666d805d1cf9)) (q (w 0x369637f873b090a 0xafc480868d0dd6 0xed41df83bb173a 0x171c2e181c50716) (w 0x1bfc731873a973b 0xed41df83bb067a 0x380273bcb9d11d2 0x120c49d80b3156a))) (q (q (w 0x1bac336868b1296 0x170c0e2838b1cee 0x2ad65ce88e90b8e 0x25f45a586f91a9d) (w 0x16c47094b9d83ca 0x1a2c4a584831276 0x171c2e189650dd6 0x39e6242894a9cef)) (q (w 0xefc1dd8da51ced 0x2ad40e2838b076a 0xd0c3638542956b 0x3696202840b12b2) (w 0x1a5c0bd82bf1ce5 0x1fb452a8a4d172e 0x1f8c6d289e70fd2 0x1994340867d11d2))))) (q (q (q (q (w 0xefc1dd83b50cba 0xac40e080f29b4b 0x1a5c15f890104e6 0x2d745cd89009ce7) (w 0x17449d809901e6 0x102c4ac84cf162a 0x39cc40187ef13ce 0x1b2c16f8b4b11d2)) (q (w 0x171c1198da50d9a 0x20e40e285c103ca 0xed41df83bb04a6 0x25e46a5897d0bf6) (w 0x2ad44c0838b04aa 0xac44d580f29737 0x398c47449ab84e6 0x1a5c4d58901057e))) (q (q (w 0x102c4f387ed149a 0x2e6c19e87050e76 0x20e40e282331a96 0xed41df83bb04a6) (w 0x25e455a89810bf6 0x1fb64be838b04aa 0x1014205854112b1 0x1fbc59889e709ce)) (q (w 0x17ec3fd8803138a 0x120c6c84b9b8d36 0x36461df83bb076a 0x24ec6dd8e7311d1) (w 0x352c5cd8d919b22 0x9544bc8ab51302 0xefc1dd82531072 0x8cc0e2838b076a)))) (q (q (q (w 0x34c66d4b9b8fda 0x17442e98877185a 0x2f1418c8311062e 0x27143f78b310dbe) (w 0x3cc6c887fb1006 0x8cc4d5890100ba 0xeec0e2891f0b6e 0x1a6c2fd83b5077e)) (q (w 0xe2c12a89790fda 0x2e6c19e8ab51302 0xe2c12a89790b26 0xe2e34486ea867b) (w 0x1fb62d585a704b1 0x25f40f28b4b1a9d 0x26ae0b98562923f 0x2d7255ac4350f31))) (q (q (w 0x9cc5194b9b8132 0x1a246bd4d4b8f06 0x364605387829a9f 0x4d26d2c0c901dd) (w 0x39041ab4e638362 0x3ba739c8ad0726 0x1c1c6c64e778152 0x390402e805b04b2)) (q (w 0x22b40ef8e7306ae 0x12144ac48ad83ca 0x25bc1bd894b115a 0xcf44b7837f067a) (w 0x9642128078915b 0x2c401d858700ca 0x3d44cc80f30166 0x77c02b848512b2)))))) (q (q (q (q (q (w 0x25bc6da83b503ca 0x1fb42944999867a 0x390402e805b034a 0x170c0ef86910f06) (w 0xcf44b788ad03ca 0x352c0d24d8d9332 0x36342c4857f0386 0x17140f285c31332)) (q (w 0x22b419e896f038a 0x266602081a4838b 0x15fc23e81c301b2 0x252c347843b0b12) (w 0x17140f285c3038a 0x70e456833d12de 0xb7c5a5869b1321 0x109402d8d1e838b))) (q (q (w 0x121c6bb89590fda 0x70c49d8c0d0afe 0x77c19e896f115a 0x17141da81e50b86) (w 0x33405480f08387 0x22b60458356867b 0x264607680a506ad 0x1b2a606c2671721)) (q (w 0x347e2e085c70cfe 0x1dcc4e28af30535 0x37ca6bbc8070ff6 0x3440794d8d8876) (w 0x3aa739c05d1b6b 0x365c3c14e7d81a6 0x2592740c33d0166 0x24a2709c58f1c26)))) (q (q (q (w 0x24a62e185c70d16 0x13a71ec58d1c79 0x1ce43a7404f8e4a 0x1a7425586b88e4b) (w 0x3a0e06984788e73 0x3a1632e866d051d 0x70601b81c10351 0x6a40d38045110d)) (q (w 0x38d60228e34834f 0x1aea744c5ff143d 0x15c3c14e8b8d36 0x3a3e02e83a09d1b) (w 0x15ca253c4a716a9 0x1f2c68c4e91835e 0x2034409881514aa 0x2c42714d198a8e))) (q (q (w 0x3a5605880ee9d27 0x3a5e2e785cd143d 0x9f274cc0d31a39 0x1a3457b4e9b82be) (w 0x15a257bc5c30b8e 0xb7c13f4e9d82ae 0x3a8612f827c9d3f 0x10fc13780db101d)) (q (w 0x5841af855881b7 0x6141b88548901f 0x3a96212853c9d47 0x3a9e3a781810e1d) (w 0x3aa634e848d0d71 0x3aae34f82e30d75 0x287a68fc4cf1a3d 0x1a6c5984ead83de))))) (q (q (q (q (w 0x2bde37f8af69d5f 0x15a2758c9db1325 0x3ace2e285c10cfa 0x18aa39ec71b0e79) (w 0x26a42e886b9078e 0xf1e40187ef0ffa 0x53625280990299 0x3ad66e18d9101dd)) (q (w 0x247e4be8705123d 0xa9618683270549 0x3ba75ac2731d69 0x33c3c14eb79bfe) (w 0x2d8c43b8eb70192 0x1fec4e28eb51202 0x21da75bc91f0d2e 0x3ae6273850d132a))) (q (q (w 0x2fa60798be90f05 0x252c5c38eb91cf6 0x271475a89011d6e 0x247e48f86970ff6) (w 0x2a442a8b031275 0x3ade3c18eb5814a 0x19ec36383910a85 0x2dc221826f168a)) (q (w 0x1a4c06c80f301de 0x2a241a484831296 0x247c0e185c50b8e 0x1b1e3828d1f1276) (w 0x3aee38284d71c09 0x3af648f8b5d11d1 0xcd432e866313f1 0x3af416f83450d9a)))) (q (q (q (w 0x215404f84831296 0x24ec36389011d76 0x7942e387051a3e 0x1b5c0e185c103d2) (w 0x3ada363c91f11d2 0x9cc15880ef1732 0x70c152833f05be 0x1a5c3fd89c50ffa)) (q (w 0x247c47486c712fa 0x3ad40528df4854b 0x3cc07783ab0f06 0x1ff4152894b01b2) (w 0x23a4363897d0d2e 0x3243c142a5923e 0x2d7404c80ef1a52 0x1b1c4be892310ee))) (q (q (w 0xa94480891f11d2 0x1e0c0288e449a3f 0x49c09580fd133e 0x77c26880b108b2) (w 0xb7c17588551bda 0x25f449188771a3e 0x240448f88e90d8e 0xc6443b4d1f854a)) (q (w 0x37d605c80d3053a 0x26429e839101d9 0x11e435e8b5d094a 0xe4c1c685649c8b) (w 0x3bc0528be89d6b 0x37d472282eb10aa 0x97468f894b1d72 0x26a44e282a51202)))))))) (q (q (q (q (q (q (q (w 0x201c3fe87fb0ee6 0x1b1c4be869b0d2e 0xa964ac891f11d2 0x3bc07980551b21) (w 0x247e6ff8b148d8f 0x252c3638b871cf5 0x247e73186c7923e 0x37b25f4c17b0aed)) (q (w 0x3cc02a87830152 0x2404731827301de 0x9ce48f88e9057e 0x9cc4a580d9184d) (w 0x247c47482bf1202 0x14fa139c959054a 0x111c272867b0dce 0x29c059828b050e))) (q (q (w 0x17141df83b50b8e 0x24ec6dd889e850f 0x34a407780e70906 0xd1c1a482fd050e) (w 0x2bdc37f86b31452 0x26044ac81c3173a 0x21da143c46304e6 0xafc186832f1376)) (q (w 0x60c061829e8517 0xe2c289896f10ee 0x170c2e3828b0dde 0x240412e82bf0dfe) (w 0x2ccc4bc42a595ee 0xa944d287fb03aa 0xafc0e185c10b86 0xa9637f8af71202)))) (q (q (q (w 0x1dac52083db04fd 0xd241a382df0516 0xafc12e82a5119e 0x23a457b86ff1202) (w 0x26044ac81c3050e 0x1bfc494428784e6 0x9cc4c082871296 0x20a44bc427392b2)) (q (w 0x17042e1859f050f 0x9cc2c589590386 0x170c2c982868517 0x162c4ac81c30b82) (w 0x39043c1427384e6 0x25bc0e1805d14d2 0x70e14588cf04e6 0x2cc4139c6530ae5))) (q (q (w 0x16c03e42878bf6 0xa96062870e8517 0x70a1dac65d0d99 0x337c3c143db890a) (w 0x24ec02e843b067a 0xdec0d44447890e 0x33ac158847d1c6a 0x252c0f280d90d26)) (q (w 0x11d42c445c187b6 0x60c34586f312de 0x26646fa829f1302 0x7942e185c70172) (w 0x171e48088cf0b8a 0x24ec740889f1d19 0xf6c4a581c3090e 0x121c157893a8dcf))))) (q (q (q (q (w 0x1c8413e815f12ca 0x2d7434b8099100e 0x240437388e904ba 0x252c18681c30b82) (w 0x23a2414c8cf07b6 0x20a416183391d0e 0xc341ed894b119e 0x209e6dd88268673)) (q (w 0x352a363c6c70671 0x36434982b1032e 0xce41ed894b061a 0x35c06687829053) (w 0x2d7404c8e090f07 0xf6c4a588291202 0xce636388e90672 0x1b9a363c36d0a91))) (q (q (w 0x30ca373c1c3104e 0x5ec413c96f0d1e 0x201c3b98ab90676 0x252c2e285c30d2e) (w 0x9fa414c2c307b6 0x1c844e28af31616 0x260434b88070ff6 0x20a448085c10652)) (q (w 0x23a446782c30672 0x20a448045c18dce 0x252c46785c101b2 0x1b9c474833907b6) (w 0x111e22381c28b83 0x24045ae80991c11 0x23a41ed894b088e 0x1a5a223c5c10dce)))) (q (q (q (w 0x36471045c1857e 0xf6c4a584470172 0xce637388e90672 0x170c0bd8183104d) (w 0x121c0e144478b8a 0xca41938526904f 0xefc1dd87330562 0x6e21ddc1c30a5a)) (q (w 0x1d9e0af85470ece 0x3aca414ce4312ca 0xbac4b2897d06ce 0x27cc0b9885502be) (w 0x23a40ef80990162 0x1c8452a8829119e 0x201c3fd84470e92 0x69c1dd86971202))) (q (q (w 0x16dc0f289f712de 0x1b9c47482c30672 0x233c413893b0876 0x171a0d3c3db1296) (w 0x240405c829d061a 0x240412e855f01b2 0x233c16181a701b2 0x1b9c47483db1296)) (q (w 0xf6c4a587831bd6 0x1974478845c834f 0x24ec21d847908f6 0xf6c4a584e7104e) (w 0xfc09b41df834e 0x2c405487690216 0x2604279887703be 0x24ec21d8479137e)))))) (q (q (q (q (q (w 0x70c1df81e9104e 0x69c27383db1296 0x42e33e8562807f 0xf6c4a58783007d) (w 0x377c73c81c2807f 0x209c49d8e1312de 0x170c2e2803f0b16 0x69e3158976807f)) (q (w 0x70e17881d70ef9 0xe6a0efc1af172d 0x1e9a0f2c5a70846 0x16b432841e980ae) (w 0x8f420642f18bbe 0xbfc38283488673 0xdbc0bf8a1e8777 0xf6e0d18584877f))) (q (q (w 0x199c34c8cc50569 0xc940a881ea881b 0xfc15a82b7063e 0x157e00b8cba888f) (w 0x16de00b801d0379 0x18aa2e1c5a71c19 0x1d3a1f3c3e707de 0x1a8c63043ef846a)) (q (w 0x108c2d6839a8b8b 0x1b9e1888d988b8f 0x57c12e81590ad5 0x1a8c16386e08ad7) (w 0x1df60f781b48ed3 0x1684306854b1c15 0x1600287f28f07 0x1fce346832915f1)))) (q (q (q (w 0x209e11d82370e9d 0x6e21f7c23907dd 0x1d3c1f7820f009e 0x3a82027c34b0e1e) (w 0xce431543ef85c6 0x308c02781b48673 0x278c4ae404f8696 0x1ae2414c95f11c2)) (q (w 0x2d2c14648558caa 0x233e26b8a0e90ef 0x257a474ca4f0ad1 0xaca478c6f90e0a) (w 0x6ea480c15302a2 0xb9c142491f8092 0xca4376492982b2 0x60c2bb493b8d1a))) (q (q (w 0x3dc05e80869297 0x1b642fd8004810f 0x2f606a87a6800b 0x210a07bc5a10ac1) (w 0x2d1c1a146d9860a 0x17b40b94959807e 0x3de2a580f692cb 0x7aa4b7c03f132d)) (q (w 0xfc03d41eb807e 0x25e601f8a6c80f7 0x1fda190c03f0641 0xfc55747f7807e) (w 0x260601f8ae892fb 0x2b324cbc03f1699 0xfc5b44a4f807e 0x2abe01f8b6494db))))) (q (q (q (q (w 0x1ac24efc03f13bd 0xfc19846b1807e 0x2b3601f8b888663 0x2f8a574c03f17b1) (w 0xfc5954af7807e 0x2cae01f8c189617 0x2cb2127c03f049d 0xfc51c4b2d807e)) (q (w 0x3e01f800e9473 0x24aa009c03f0025 0xfc672492b807e 0x2d2e01f8bd49667) (w 0x18da5a3c03f168d 0xfc67d4637807e 0x22de01f88b6969b 0x3572183c03f060d))) (q (q (w 0xfc6be4b65807e 0x2e2601f8d7896d3 0x335a562c03f1589 0xfc6e34b9d807e) (w 0x2a9601f8aa497ab 0x38ea5d8c03f1761 0xfc5044bd9807e 0x2f8e01f8e269413)) (q (w 0x2f9a5abc03f16ad 0xfc56e4be7807e 0x1d5e01f875695bb 0x5a201fc03f157d) (w 0x8cc0da416983ea 0x1c1c4ef4abf82ae 0x306634286d493bf 0xbba611cb950f81)))) (q (q (q (w 0xc3c28042ef8e26 0x2caa280cc5f143e 0x1c4e17f868119fa 0x1e9a619c0130f81) (w 0x3c3e14c5f8026 0x16ac1cd4c618026 0x1bfc37e895a9977 0x335e17d896e998b)) (q (w 0xd0a672c3470692 0x90c125898112de 0xc044b74ce599ca 0x28b267dc3470692) (w 0x1f9268fc05d0b66 0x25ba6a5c013001e 0x35761a183490496 0x3ba6bcc5e30ac5))) (q (q (w 0x5446114d7d950e 0x308e0088153001a 0xd1a6c8c0130f3d 0xbdc6ccc96f1412) (w 0x371e37c8d5d0606 0x28e45ee86ab19b9 0x283412187f51412 0x337634082ff0776)) (q (w 0xd241a1831f1411 0x2bdc5048c129bbf 0x155a609cddf05ee 0xb6c09d4ded8a8e) (w 0x722037c0cf00de 0x195413e42db80ba 0x317e0078c5e9beb 0x2fe26facdf50d79))))))) (q (q (q (q (q (q (w 0x17e43774bf980ba 0x38362d98db09bff 0x1572709c01110d1 0x1a4077455d8b96) (w 0xbd41808d989c43 0x366637f82f59aba 0x1f12518c0d51461 0x308c5c44e27814a)) (q (w 0x38ee44e8dc69713 0x309457c83ff0a45 0xfe198803e9c8b 0xe8273cc0a501dd) (w 0x3c00a4e7b8b66 0x1a743bb4e818026 0x108c2d9864e8eef 0x2f605e89049d0f))) (q (q (w 0xe841ce85b11555 0x9bc6834aab80ba 0x36460078d909d1b 0x7aa619c00f1865) (w 0x19dc4904ea1863e 0x1f92759c5ab1a0e 0x1c1466e4eb78112 0x16cc2368e8699bb)) (q (w 0x327c45a4eb984aa 0x28240e94ebd829e 0x3afe0b78bdd0b62 0xd0c1a4824b0641) (w 0xbdc5048ae89d83 0x3a82760cec10606 0x33f466e4ea1864a 0x1540e44cdd8d02)))) (q (q (q (w 0x180c36f4ec38326 0x141c2888d4a9d8b 0x7d60fa827c9d8f 0x28c2562c7071589) (w 0x180c3164ec9861a 0x5445f78e129d97 0x290c7594bef801a 0x384e0578b149487)) (q (w 0x377c5368243132d 0x3b365a985809bbf 0x32f4158822f16a5 0x32f60cc8eb31a0e) (w 0x341e1338aef088d 0x2b7e1a08adf0c91 0x2df2759c16d15e1 0x64c0e849d193a2))) (q (q (w 0x185c3264193848a 0x3b46380832a9d9f 0x3b4e2d5837f1a15 0x340a76ac0c90f81) (w 0x2b9c5864d03815e 0x3b5e02a87b295cf 0x1b2a6accd59070d 0x3b2a5d9ca351766)) (q (w 0x61c2b94ed998fa 0x17443844edb8bfe 0x3b7606487e48e13 0x3b7e26284d50025) (w 0x25e2770c6531821 0x347e68f8bf90846 0x3b8e2f083650ac9 0x3b9626184d31a95))))) (q (q (q (q (w 0xe841d283f3070d 0x3b560678ed49dcf 0x3ba606780c90f65 0xd5a6d9cdb3172d) (w 0x12ac50f4eeb96a2 0x106c3284eed8972 0x3bc606582b69ddf 0x368a092c0ff0249)) (q (w 0x2e5449d8b170322 0x2c320c8c6650cbe 0x2d4c4904b17938e 0x12862d884a09243) (w 0x28e26d1cba115ed 0x3bce54483050486 0xb1c0f9c1f30385 0x3bde52a84369deb))) (q (q (w 0xa04352875d06be 0x9740af85470e86 0x5742b54ef9857a 0x28e61118a388ad7) (w 0x1f3c3e387491ded 0x9742a3815f0aae 0x3bee0a4896e9def 0x18e45994efd8dda)) (q (w 0x1bac1ff8c249dff 0x1fd41904c258d4e 0x1cf2780c3bb0686 0x36420c6c18d02c6) (w 0x1c8c3a2473d8986 0x8ac1584f038566 0x3c1e49488c09e0b 0x10b6142842d1015)))) (q (q (q (w 0xe7a784c60f0a51 0x179c4b7439f86d6 0x3c3610081729e17 0x3a82787c60f0c9d) (w 0x311e1a18349188e 0x2bdc7508bad0f15 0x2eb62a58c470606 0x1b8430186011dc1)) (q (w 0x159a371c5c50dc6 0x259633e856112ca 0x18340a58f0b0c91 0x174538414b96ca) (w 0x311e020858494e3 0x2d341b28e4f16ad 0x2d5e2b185610d52 0x393e463859d12a5))) (q (q (w 0x35c2770c2c30269 0x28240e84d719746 0x19bc5ab4f0b9492 0x177c33e87471106) (w 0x23542cf898496af 0x353e30d8d4e9e23 0x3c4e4ad859912a5 0x22ea524c05d1491)) (q (w 0x22ea78ac8e30b3a 0x72a78bc8eb0b3e 0x5bc7598a0915ba 0x1fda78cc54b17ba) (w 0x25c278dcea10196 0x3c2a78ec8cb0b3e 0x10da785c05d15ba 0x1f2438687d7101e)))))) (q (q (q (q (q (w 0x57c2a3876b0ede 0x3a841a1480f84ba 0x27141434f1f82e2 0x3445e34f2194aa) (w 0x3c9652488809e47 0x17e08e806100bd 0x353a030c5a70295 0x47657b830312de)) (q (w 0xbc20a5c5ad16ad 0x164c4b042f18846 0x220c5a64b5792ce 0x353e1bb8f089107) (w 0x2ada5d2c2bf1749 0x10447874ab786ca 0x3b4e02c8ed29e13 0x37422f3c5e703d5))) (q (q (w 0x16446f64dd18c1e 0x1cf65b6873c9bdb 0x3be26cfc5a11b3d 0x187c57c4ef98b22) (w 0x17ac26f86ca9e1f 0x1b2c33789aa9e4f 0x3cae1ea8a349e53 0x1b2a787cc251e1d)) (q (w 0x17f47444f2b9e56 0x3cb60ac827c9d13 0x37120e0c2210381 0x14545b34dc58162) (w 0x32363478c8c96cf 0x3b8a76ac0d11da9 0x169c6a74ee38b5a 0x2aee2c88aba9a9f)))) (q (q (q (w 0xbc2467c701119d 0x1a4466c42f18e02 0x37462d38dd099b3 0x30d2793c67d1e4d) (w 0x164c5e24c3583e2 0x20462cb8810978b 0x21a5f3c68d17cd 0x1bf40034087886a)) (q (w 0x10d614c8b88800f 0x3c2a5c4c0111e35 0x1a1c5b04f0b8b56 0x84e15e821296c3) (w 0x1d0a540c2991501 0x143474c4743857a 0x256637f89589d33 0x2aaa037c00b00dd))) (q (q (w 0x16e43844aab97f2 0x3a5e2dc8e968e13 0x203a78cc5a51e31 0x16ec744480f857a) (w 0x1036339840c9d13 0x10da77bc5911ded 0x165468c443782be 0xd3e1a783be9a33)) (q (w 0x15aa033c13d00cd 0x322460843bf857a 0xcee15e833a8ad7 0x2c0a608c2ff19b9) (w 0xee40374b0385d6 0x203e2c8880e80df 0x2b6221bc2bd086d 0x36240ce88230cb2))))) (q (q (q (q (w 0x1aac2f3419d8bf6 0x193a2f3c6cf0da2 0x2eca355c4110c2e 0x10da56cc6a90986) (w 0x3a7a66eca550e1a 0x16b44f74e9f9482 0x3c6e02b83a293df 0x4e2626cc4d13fd)) (q (w 0x8840d24f2f81fe 0x8862d38d4f1e12 0x3c2607a81330739 0x15a41cc890f01e5) (w 0x17b4366866f15e2 0xd0c18f8ea10d62 0x2e8218fc67d0692 0x2f8a1ccc6690cee))) (q (q (w 0x143c69e46778a0a 0x24ac00987e495e3 0x3cc62878ba18a0a 0x232a4cfc99f0255) (w 0x3cce59c88c90b1e 0x3cd6463859712a9 0x3cde2c9859711a1 0x3ce6463859f12b5)) (q (w 0x3cee46a859712e9 0x3cf626185070a7d 0x26aa732c40f1cc9 0x3cfe2a58d9f0402) (w 0x25d27a0c37f06ad 0x23927a1c96b0b1e 0x25527a2c8e30b1e 0x163c4524a05940a)))) (q (q (q (w 0x4c1ad4f479142 0x30245ab4f49801e 0x22c42cc88a096af 0x23ac2c988e49813) (w 0x3b760678edc9e97 0x10b27a6c5051a09 0x10b60af8a410f92 0x63a5e8ca4117a1)) (q (w 0x1aa451a418f8052 0x3d4635486ca9e9f 0x152c2d1836712c9 0x131c26c8d909ea7) (w 0x3d5e1948c249eab 0x2772702c4dd1c09 0x24bc4de4f59823a 0x7aa497c67f0d4e))) (q (q (w 0x16745e84f5b833e 0x130c2698c5c9ebb 0x152c2d18aa09ebf 0x17ac1b485689ec3) (w 0x28e41a44f638cfe 0x135c4254a398686 0x24842c04f65899e 0x664348815503c2)) (q (w 0x3d9e1ec84569243 0x13d421986a10925 0xb8417387528867 0x1a8612f827e8927) (w 0xd527b4c3f70b11 0xda41e0800f0026 0x3dae3828a3886d3 0xc344dd4f6d860a))))))))) (q (q (q (q (q (q (q (q (w 0x3dc622280129edf 0x3dce26384d91a95 0xd2c38587290145 0xc5c0be8ab88e17) (w 0x3a360658e8c8e53 0x3a7bac0a90f89 0xd1a7bbc3d107ee 0x31462a4f79848e)) (q (w 0x1b842358004818b 0xc443518cd3053a 0x3144e283bf0e2a 0x133c507400584ba) (w 0x2c9474d446b8e02 0x254c2e48b2582be 0x305a62ac32b0d96 0x10b44248c178132))) (q (q (w 0x57c2ab4f7b8cfe 0x21241f082849efb 0x254c727815f07c3 0x3a843fb4f7f918e) (w 0x26c04e87148fef 0x19f46cf4f818926 0x3e0e12e8e9a9b3f 0x1dac0888a411955)) (q (w 0x9d45f989bb025e 0x3d5a088c0c304ba 0x15c624412f8d1a 0x182e04e860a9eaf) (w 0x1e3a7c2c4c71469 0x3e1e142878f84c2 0x19fc263843d08ad 0x3e2e05487b49f13)))) (q (q (q (w 0x1f5c655809d086d 0x1dac3b78a410e1a 0x2e927c6c2bd04ba 0x116a7c7c2df0132) (w 0x1aa421e84a31362 0x168479f49b18cfe 0x3e4604c842c9e7f 0x309260bcc17105d)) (q (w 0x77419a48b39166 0x25bc3ab4f9383b2 0xaf409a47578606 0x1c842af8caa9f2b) (w 0x3bdc6f687cf0e92 0x60c12e859102be 0x3e5e16f86cc9def 0x383e33f84dd1c1d))) (q (q (w 0x1b327ccc6a90655 0x30761468673183a 0x31527cdc12f11f1 0x1c8433f8f7b0ce2) (w 0x31563fe87c9100e 0x117c7bdc35d105d 0x1b3c36886710b92 0x10b404c8c5505be)) (q (w 0x315633f87fd0f92 0x1ca44f980c51f01 0x27a45974f9d84ba 0x97443789e984fa) (w 0x2da41a388f90642 0xbdc5a6830305be 0x9744f44f9f913a 0x3e86338845693d3))))) (q (q (q (q (w 0x21ba7cfc15f1f3d 0x2da455788f9165e 0x45c0884fa3913a 0x27a427d8a411956) (w 0x21bc186876b04ba 0x2abc1a18fa311f2 0x3b840af889d16d2 0x44647088c712a6)) (q (w 0x1cec30b84110c99 0x21ba08bc4c709b2 0x16b4794461795d2 0x2d3408b83030bbe) (w 0x227433f82f715ee 0x45e44e814b0bbe 0x3b3a4f4c1730ad1 0xbde17b8af7169a))) (q (q (w 0x1cea767c5051bad 0x278c18384c71166 0xc1e693889d05fe 0x34e2459c89d1655) (w 0x19fc17f87470ce6 0x3ca62d986aa9657 0x26dc4d885e50e76 0x118c0f18e3b0a4a)) (q (w 0x22747798ec104aa 0x2bdc2f345258cfe 0x3dd40bc8ec28bcb 0x17940ec82550a4a) (w 0x14966dd867f113a 0x131c39d82551e51 0x2bdc50645e589b2 0x14822f2c89d0bca)))) (q (q (q (w 0x10441d14521865e 0x28141bb805d0bcf 0x136439d49b18b16 0x11b43f949b7898e) (w 0x3b842da8ef711f2 0x3cac4a98463118e 0x3d644aa86b31052 0x26f41ec85c9113a)) (q (w 0x19fc4af86a7146a 0x20a644e8ec08fe7 0x20a4722866b18a1 0x24bc1d9896f0fe6) (w 0x227433f8463146a 0x21da3f9c95f0d4e 0xd9c7c448298166 0x26f42f5873b10ef))) (q (q (w 0x3dd271dc95f136e 0x19ac1b38e431eae 0x3bec71d8c251cb2 0x37ca71dc95f113a) (w 0xda41e0801306b2 0x133c54d85051256 0x115a495c6f70bd6 0x21fc1e0800f06aa)) (q (w 0x150c56c86710152 0x133c33f8bb315aa 0x341421e877895b3 0x21fe267854310fe) (w 0x14ea5d9c4cf03f9 0x7f456c4e45881e 0x8cc48f4ec3899e 0x3bce1e08358923f)))))) (q (q (q (q (q (w 0x3ca620a85110a81 0x1d9e3a481830ecd 0x31fc16f8f871d35 0x2aec2ab83cf0b92) (w 0x120c2a3815f1d46 0x1ff43e488070e42 0x3cae34b87fb14aa 0x1d9a183c30711c1)) (q (w 0x23e27abc15f1912 0x10fc6c24fa38f5e 0xd527d2c45b01da 0x3e9422c80cf0192) (w 0x25547708f2a9f4f 0x19fc03083071e57 0x393c4a988c7113a 0xb047d188e080c3))) (q (q (w 0x6bc37843079dc2 0x1d7c3cf4fa39bda 0x2c426e8fa68ebf 0x213c7cf81109f53) (w 0x22cc4708c5509ba 0x254c72788c70d2e 0xc1c242806112be 0x26aa030c485118e)) (q (w 0x285c337830305fe 0x45a088c5df0656 0x18624280611656 0x3e8a08bc18f0369) (w 0x1ff43e48bc50bf6 0x200c3f787fb14aa 0x3b8460b842c9167 0x1b62216c7c90cfe)))) (q (q (q (w 0x16c1ce46d985fe 0x2cae02d83a4942f 0x362459882cf0639 0x305e34c8cb0859f) (w 0x158262acdf71a71 0x68c6f74cb18b92 0x19fc7d086ce9bdf 0x1dee119877a9bef)) (q (w 0x22127cfc1831e41 0x75c3c04cfd99fa 0x47479588e083af 0x254c463889d05fe) (w 0x1842428f390cfe 0x1e06242895f1c76 0x3a845988b8b12a9 0x97c2e788f9185a))) (q (q (w 0xf3c12d865504ba 0x24444248e9b164a 0x1f24106889d12ae 0x2cc460b8bc49717) (w 0x200c3f787fb138a 0x19bc1b389e8982f 0x19fc5e285c90d96 0x3cae0b98f6093d3)) (q (w 0x13ec6c4830d1ef1 0x8cc11e88350c2e 0x3cac4aa89e90c2f 0x2e2c4a988030fde) (w 0x201c39087fb138a 0x238477086970ffa 0xc0c44e8af705fe 0x3ce44ad82df0f02))))) (q (q (q (q (w 0x3de624288c700c2 0x26c04e81850e2d 0x22a40ac8929036a 0x308431783c9075a) (w 0x1c843a485fb178a 0x1fbc3fd89c5100e 0x26aa38bc6971006 0x19fc2a589ab8b46)) (q (w 0x255430b87169f43 0x26dc36483e51f42 0x27145c589531ef2 0x201c3fe87fb0e42) (w 0x213c4708ee10d2e 0xc1418182ff15ee 0x22744ab89110d66 0x12144ad8f39118e))) (q (q (w 0x185e3c082df00c2 0x23e44378f6f1849 0x25540978c5b0d12 0x17cc0af81ff1bda) (w 0x1f2471d85c912a6 0x1a5c40387fd0ee6 0xf740308f39118e 0x1a9c36789b713fe)) (q (w 0x121430b867f12be 0x23843598828825f 0x1842f981d9040a 0x1a9c36789ff07ba) (w 0x38ec24286170cfe 0x4be242895f025e 0x26dc09782c11f35 0x19fc4af86a70d9e)))) (q (q (q (w 0x4be30b8485118e 0x19cc2168d3911c1 0x1b4436785c90ce2 0x1ff430b88c70cfe) (w 0x121479c89530d2e 0x17343c741ff80c2 0x2c9474d8849050a 0x1ff43e487210906)) (q (w 0x1d240de8abd0052 0x17ce0af8697100e 0x1e064058ecb1f01 0x151c0bf8c210ad5) (w 0xc3456d478f8bf6 0x1e3c4aa83770566 0x172436686670ce6 0x3e7417088f90f02))) (q (q (w 0x6f40bd80290be6 0x255c488867f157a 0x201c39087490ee6 0x1fec4e287fd0f92) (w 0xf9434b88030fde 0x34e2014c42b02be 0x238433f80b3183a 0x7fc26c89b70052)) (q (w 0x256c79c88c712a6 0x1214097861700c2 0x27a43bd86de8053 0x1a6479589550bf6) (w 0x19fc36886cf0bda 0x185c030848512b6 0x10ac38b41ff825e 0x26dc1f28f5312aa))))))) (q (q (q (q (q (q (w 0x200c4e287ef03fe 0x1acc13a86970ff6 0x3ce446389571222 0x185c030848512b6) (w 0x392a097c54f025e 0xa409788e1113a 0x7fc4a94029890a 0x200c21689c50fde)) (q (w 0x19c434b87fd0ff6 0x2d470785c911c2 0xa442784dd1c0a 0x1842428f39118e) (w 0xa624288c7060e 0x82470c8671160d 0x2d618284dd0162 0x57c74d8f871091))) (q (q (w 0x17f41b789d8825f 0x6d43a0818e83ff 0x8262df897e831f 0x3c846c48215059d) (w 0x395c4b242b3938a 0x87430442cf86ce 0x2c47d243078dba 0x10ae058845886df)) (q (w 0x3732216c70311a1 0x17ec61045f382a2 0x185e33f8fa88c13 0x3c23a0c0a90f65) (w 0x39a3bdc459121e 0x16c41d247818122 0xa923c7c36700ba 0x16ec0d340bf817e)))) (q (q (q (w 0x26c5ae41a78b72 0x16ee33a8ab6854b 0x11a632b84690ae1 0xe8232bc5b11541) (w 0x17467783671e82 0x3142414cf61029e 0xfcc1c3800f0b76 0x1743c78f890742)) (q (w 0x1822ddc3670cfe 0x1a5a030c70308d6 0x2bbc69d48499aee 0x19fc0598e0114a2) (w 0x2ecc49549e984ce 0x1a8c11d81d69257 0x2cc460b82b302fe 0x75e3fd89c51e42))) (q (q (w 0x2392159c0991955 0x133c71c8ad51f22 0x21dc56c49ff92c2 0x1c140fe8b6d1b22) (w 0x12144638061099e 0x23844f488f890ef 0x4ba4f4cee10582 0xd3c4708cd3058e)) (q (w 0x30842e785cd0f5e 0x22cc44d87db172e 0x255c24188f10bf6 0x201c39087fd12b6) (w 0x1fec52a8ea3138a 0x121401489e90d2e 0x254c43b80611e6e 0x194c59845cd890a))))) (q (q (q (q (w 0x1c5c31784f91a5e 0x1fbc3fd89c514aa 0x1c5e2fd86971006 0x17b4315840500f5) (w 0xb7c36985c90bd6 0x8f411b88351e0e 0x1acc2fd87170466 0x213c2a789571222)) (q (w 0x1fbc4038721004a 0x15c47886971006 0x1f1447080990ce2 0x395c72a8dad0856) (w 0x3e2467784850cfe 0xff403e407b86ce 0x20d402d8413073a 0x238438b8233047a))) (q (q (w 0x19fc35988f118aa 0x213c24289571222 0x1ec26e89b70d8a 0x27a42e6854f06ce) (w 0x256c01488771e6e 0x3b0a03dc48500c2 0x18403d85cd8e0a 0x305c71b862e8bdb)) (q (w 0x1ebe2fd88030fde 0x1f6e1d280390735 0x21fe3828bb310fd 0x1eba4f4c1fd18ad) (w 0xa1413f86591d22 0x201c3fd872114aa 0x1a5a528c5fb0d2e 0xf1401147af8f5e)))) (q (q (q (w 0x34bc50f804f0796 0x195432986a3010e 0x75c0c281af0366 0x8247cf82871662) (w 0x18ac202853b09ce 0x29544e287ef1842 0x1fec40288030e92 0x17ec1a588070ffa)) (q (w 0x1a5c3d782370476 0x24ac4f48a510db2 0x1b2c16f85c90bd6 0x398c79b867f1bee) (w 0x1de433883671f12 0x21fc2678e550132 0x3c3436940238e0a 0xde400785eb1ec6))) (q (q (w 0x1f9402b8be3073a 0xd9c7c4867f1cae 0x1de421f86750ce2 0x8c2f6404f899e) (w 0x8e030887700f6 0x1ff4465870513fd 0x398c0308f1d0d2e 0x186242802312aa)) (q (w 0x1b2c2f581fd18c1 0xd9c7c4867f0e0a 0x133c03087790ce2 0x8e242802312aa) (w 0x121438185e50a49 0x1ee6e3895e80c3 0x1dec1868a311ee9 0x2cbc27d88f91b12)))))) (q (q (q (q (q (w 0x22743f98ec110de 0x1844ad8dbb11c2 0x27144038773090a 0x3b246c440878ff6) (w 0x61659784fb11f2 0x3dd40c28d8710dd 0x271404388f101ea 0x238440387fb0ee6)) (q (w 0x1214030895b1b76 0x6166e18f74810f 0x1a5c15f88f90ef6 0x36ec470889d010e) (w 0x15aa043c05d090a 0xdc410a818b02c6 0x2e5c6108d890b8a 0x17ec27d8b2f1136))) (q (q (w 0x1f2440387730a8e 0x1fec4e28a550ffa 0x6b434b807b0317 0x256c4a9889d12ae) (w 0x304c47c407b87ca 0x3b04437807b057e 0x26dc6dd88e1113a 0x33c7ba407b890a)) (q (w 0x17443780f3162a 0x23e40c28b148367 0x6cc0c58697057e 0x26dc1f2807b11e2) (w 0x2384030895b010e 0x255c50289531b76 0xd2c01181ad090a 0x18203dc46b00c3)))) (q (q (q (w 0x3b5a030c07b0b9a 0x24b4492407b8152 0x6162d885ba810f 0x186231802300c2) (w 0x17320c5c50f1e99 0x8c231846b030a 0x8e030848512aa 0x1867ba8e5f0f89)) (q (w 0x3dfc7ce88f91b86 0x201c3fe87730e42 0x19fc770815f0d2e 0x231c4a989571222) (w 0xa438180b5109e 0x19e45004185890a 0x61447082ff1a72 0x1f120c2c4850cfe))) (q (q (w 0x3dd407781b38196 0x3e7474d41d79b86 0x1c840eb88f904ba 0x57c34b88070ee6) (w 0x231c4ab89111dc2 0x365447041d7890a 0x213c0c286c503ae 0x1c0c2428953016a)) (q (w 0x121401488f10052 0x161c7ba8b14816b 0x2d424280231b76 0x18ec31a8f50816b) (w 0x28f41d185290e76 0x26dc030837f0336 0x162c33f89b100ba 0x121405a8f131c9e))))) (q (q (q (q (w 0x11ac2e640618046 0x300465e406180c2 0x16ac490805d0b56 0x20e041870a816b) (w 0xa616786c30051 0x8c2d188291ea5 0x13c014418580c2 0x152c33f83670ac2)) (q (w 0x18401185a31052 0x3a6a011c18504ea 0x1b8a014ccab1f02 0xfec30f404f94ae) (w 0x61606c89f680c3 0x7aa0ebc50b08ed 0x1abc66c857f1596 0x2d941c5866f0d5a))) (q (q (w 0xa1e19486fd0c1a 0x1612167cf7d12c5 0x1e6a1b8c37b0b56 0x337c19482b504de) (w 0x36424389390876 0x25fc47f89490d26 0x149648e88fe8797 0x255a2b5ca8b0d2d)) (q (w 0x25fc4a483cb0a4a 0x149621d84768797 0x36407983ab0f35 0x165c4fb896c8757) (w 0x16fc40f8a4d0d2e 0xeaa2e6c47b09ce 0x1a4c77085cd0886 0xeaa2e6c1ad01b2)))) (q (q (q (w 0x1cb446643ab970e 0x23fc1d588e70b9a 0x17363078bea8757 0xf2a2f2c66308ed) (w 0x192a1d5c9490756 0x7641d7841b0c46 0x13c627885348797 0x1c9a2f6c17d1d4d)) (q (w 0x130429e463b81f2 0x27ec22b464b8a0e 0x24fc46d89688d5f 0x166c31646c392ba) (w 0x61c6d946c58b96 0x1140d246d9862e 0x2d32371c5810afe 0x2e9c5578ae905e6))) (q (q (w 0x1dee1138b848e17 0x1ebe32e866912f9 0x25123f9c4c31535 0x19ea43bc94d1da2) (w 0x1b4243fc15302aa 0x140c3f948f18606 0x237424188de923b 0x24ae282893a9243)) (q (w 0x8c496c4830f45 0x44006889912c7 0x167c2ce88769363 0x25142d18bac90ef) (w 0x18042fd8e97128e 0x171431786310c06 0x150c273886d080a 0x130c245853f1e7a)))))))) (q (q (q (q (q (q (q (w 0x1aa44958951121a 0x23145b4894d047a 0x2a9441987051826 0x27143f7891d1132) (w 0x21dc34b87fb1006 0x231473186a90986 0x247444c87051826 0x29bc3488da290ef)) (q (w 0x18bc2e48b8d0da2 0x1fbc2a184050c62 0x167c5e986971006 0x230c5b4893d154a) (w 0x22544a08c131cc6 0x130c43b84830046 0x21de38286a91256 0x3c7a4f4cb731131))) (q (q (w 0x22524ffcc9f05fe 0xdd423b4a318046 0x295e2848e4494a3 0x17a528c50914a1) (w 0x17e16f8af7041a 0x3d6a537c0630251 0x2a2e2a5858902a2 0x34f2557c31b1d89)) (q (w 0x2e740f24ab78a12 0x4c6828c6106aa 0x165c5b68abd801e 0x17a565c7050b3e) (w 0x21b41f2813d013e 0x336c42688df1066 0x2bdc7918bc701b2 0xd2c43b8aa5063e)))) (q (q (q (w 0x135c252870516da 0x17e14c84830756 0x120c02f88011131 0xe644d5893680bf) (w 0xc0c3648af70e2e 0xc7c498893d17a6 0x237455b8b69154a 0x3d9444a89391186)) (q (w 0x21dc359894118ba 0x1c145b6834b086a 0x19f42a78e63099e 0x1cc45268696827b) (w 0x17e731813d00be 0x1acc02f8ebd13fd 0x1d2461e405f8e0a 0x1a5c1fc88071e12))) (q (q (w 0x327411e813d8a82 0x237c4a68833081e 0xc7e73188c519b6 0x2adc0778013016d) (w 0x120c18f439981b2 0x57c09e431f96da 0x230c49a8bd3081e 0x2da4552831f18ba)) (q (w 0x135c1cc89211cc6 0x1c4c267887716da 0xe644f4870500be 0x2db443b805f0e26) (w 0x17e26b84cf0e0a 0x4f6462859d1289 0x120c5188b69180d 0x21dc3898399027a))))) (q (q (q (q (w 0x135c267870516da 0x167c49e431f80be 0xeae44a88c316d2 0x22642cf8b691299) (w 0x27fc1cc46c9918a 0xeac24186c91002 0x2db443b805f063e 0x17e26b84cf0e0a)) (q (w 0x2c546088e41016d 0x133c26b805f00ba 0xc7e3498e7480bf 0x37cc62e848319b6) (w 0x4c1aa835706b2 0x2db402f81fd0782 0x17e43b87051b86 0xe6666d848318b9))) (q (q (w 0x1a3c23b86750b11 0x1b260c1883c8757 0x2bb238bc67508ed 0x1fbc4f3473182be) (w 0x179241ec23d1006 0xc6470e45e58cba 0x17412181c890ef 0x139c2fc83aa9357)) (q (w 0x60c579862f18c2 0x20e4150829d047a 0x29ec20284250632 0x2e74079839d0172) (w 0xf04009800f06aa 0x1f8c0af8d4a93ff 0x1a3c68685a30e26 0x8f440881bd18c2)))) (q (q (q (w 0x27fc024805b1072 0x1dcc3a489c50fde 0x1a5c40387fb1006 0x26ac7318d911596) (w 0x30cc1ad8b9d0ef6 0x3c00983c100be 0x1c1455b891d16da 0x20445d58c60837b)) (q (w 0x27143f789ff0092 0x1fec40187730e92 0x6945658697100e 0xd6c5ce8e631b22) (w 0x3c009805f1866 0xf0457b83490466 0x1c1448e8ab716da 0x2dc5558eba9073))) (q (q (w 0x20e458a8c110496 0x2e743108af70692 0xf041ac83551be6 0x315c682800f0026) (w 0x1c1455b891d16da 0x90c54480b69073 0x26ae3828b151822 0xeec17f86b10685)) (q (w 0x78c0de89ab02e6 0x37cc62b883903b2 0x4c1e0835906aa 0x2adc48e8d05001e) (w 0x75a0dec70516da 0x2e448b41d78d16 0x78e4fc847d10d2 0xd645ce81d70379)))))) (q (q (q (q (q (w 0x2db400780130782 0x6f63828ab7123a 0x352c7c683191571 0x1c4c3f1818310d2) (w 0x3a047318d910a1a 0x347c6dc85c7157a 0x315c0de8625119e 0xd645ce835503ae)) (q (w 0xf04009800f1866 0x1c1448e8b6d156e 0x199c61541bd80be 0x11f424e85268b8f) (w 0x16c42b2483988f2 0x12545ce456586ce 0x382a48bcb43161e 0xd524d5c6190702))) (q (q (w 0x59a4ffc0e501be 0x281a518c5d30b96 0x155a53dc8df0906 0x207c3e487d503be) (w 0x3abc2fd8b19103a 0x20b20efc5cb0a8e 0x133422b4a8980b6 0x3cb2555c369154b)) (q (w 0x19e47144acb85d2 0x19e423b4ad58cca 0xd6423b4ad98cda 0xd946b84adb86ae) (w 0x2bce28387f295d3 0x17763aa87df0bb9 0x7ac56782d50af1 0x292c1a3834303f6)))) (q (q (q (w 0x9b45a645798652 0x292e4cb83428fbf 0x2b3e24180231265 0x26433a8e9d0509) (w 0x12942e48e551b5a 0xd9c34186bd0d76 0x5440aa8584964b 0x2264347837b170b)) (q (w 0x146c28a8d4a9717 0xe6c71a8354975b 0x2ece1bd868f0ff2 0x2f1e46f80231241) (w 0x1d3a5f5c4c50781 0x6d23c8c3730f22 0x1d240ad8ded03e2 0x304e3fe87c9100e))) (q (q (w 0x3c2c45885fb0f85 0x3400881db0be6 0x5445d54c1783ce 0x177c6cf4bab82aa) (w 0x10ec33f887e983b 0x2fae26a8bea90ff 0x30ae34d89db0dbd 0x13fa43fc6a710fd)) (q (w 0xdec5d549e193c2 0x116425286c09757 0x53c0a98e009867 0xd742a98c32987b) (w 0x21fe345887e8aa7 0x5540a7858b1541 0x162c2cb8f249867 0x145428d83c098a3))))) (q (q (q (q (w 0x327e26a82d698b7 0x2a44752811f016d 0x4e423c83fd00e6 0x34008850d0276) (w 0xff409b407383c2 0x3d1a08fc4791a86 0xf0209bc56d1866 0x2a821fec5170a3a)) (q (w 0x3d8c1fe84790726 0x26413f82eb116a 0x3a5407780f3002a 0x5540a7800d0022) (w 0x53c2d68aa09867 0x9746194aa182aa 0x32f672680149867 0x32f266cc2eb0029))) (q (q (w 0x3400880991b8a 0x34e619d879e997b 0x1e847ab8b151101 0xafc0068011055e) (w 0x37aa6a1c7c9026e 0xcec14e88810172 0x32f46a14d8784ba 0x220460b8c44997b)) (q (w 0xc642798d770306 0x22026a1c7fb138a 0xdb47ab89d9182e 0xff461984790f42) (w 0x29546a1885f14fa 0x1ff43fd87210f92 0x21fc45c8697100e 0x121c3d181371c8e)))) (q (q (q (w 0x258c3dd81bd113a 0xff615f800d0022 0x1fec3908a551979 0x4dc34b88070ffa) (w 0x3400884870f46 0xff445a82bf04ba 0x4465e87a290ff 0x1ff415f825d001a)) (q (w 0x1fec52a88070e42 0x1cc1868d869867 0xafc13a8c330892 0x1dcc42f846314fa) (w 0x314434b4073900e 0xff445a82bf00e6 0x34e2039c87f113a 0x30ac4038c170ee6))) (q (q (w 0x340088c510d2e 0x1cc18c8c33857e 0x1ba2039c3fd116a 0x32f630f83c10932) (w 0x15041e98db9156e 0x34e637f850b0a7e 0x22726c3c68b03c2 0x1cc3d98d8710fe)) (q (w 0x1ce2b6800d0022 0x1304266840f0781 0x2daa43fc53f0a82 0x14141e08b6b899a) (w 0x361e37f887f0a1e 0x1ed46cfc4cd1cb9 0x141c2888eaf0782 0x368e006801109ce))))))) (q (q (q (q (w 0x2c441e38c210a01 0x1c1c45885fb1d5e 0x26a44e28da310fe 0xa8c34b87fd0ff6) (w 0x248c34d8c3310be 0x22746288d871172 0x226424184850f46 0xafc1fe88b500e6)) (q (w 0x22ac447800d0022 0xff62c881de8547 0x1e840e4823314cd 0x195c02e8c171162) (w 0x13ec7588ee10be6 0x240476a830d10d2 0x53c0a981db088e 0x308c45c815502a2))) (q (q (w 0x200444c8963116a 0x1406008800d0f82 0x2c64440823305b5 0x5440a785cb03be) (w 0x4bc6e28cd883bf 0x3a8c1ae83cf08ba 0x1f2452a8abb0aae 0x201c3fe87fb0e42)) (q (w 0x1e7c770815f0d2e 0x1e8c09b8963116a 0x4be2a3800d0022 0x13ec42f8ed517dd) (w 0x4bc2f988b103be 0x19ac32e8963116a 0x120c3d181370a02 0x443e088011132)))) (q (w 0x4be61188b9001a 0xd9c6d6888b0ad1 0x19ac09788a11542 0x53c0ed85010cba) (w 0x1e8c09b896302aa 0x1f0440088990906 0xa8c097c00d0022 0x26f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,231979223440663917566649083371293077455485437705601028),(2,2531914614652254937633266160316485114300921305664575389700),(3,140203907276969),(4,1805979735667294212),(7,119860593524871),(9,119860593524883),(10,85771705958428),(17,16980287575),(20,419245490366227132103114929496340761387014),(23,13208337187768711176199),(24,1468220762757849127),(30,927845989125062799),(31,9408663730893022838934),(35,122060220252295),(39,4259926916113631044250770283098939186424872991),(41,1085495066833854599),(47,16980385975),(48,1080995317645107374),(51,389300641935232441916208542080267184160785),(52,100616589467688),(54,1491011),(55,999912927401312391),(56,8855432568010047725680),(57,968363536994983989),(58,122607224676495),(61,9371905349083815026814),(65,3099179117818564100100),(67,13208949690512576405571),(70,140200014921878),(86,1103508366972870824),(90,1144046262251085993),(94,1134990129024172086),(95,14647106643980540108804),(98,93694961005834405560000519),(109,959367336615452819),(112,15385134050509878386741),(123,9003096605238333579460),(130,132506252443856),(131,123709487833223),(133,9335115478367811158180),(136,633901773675301929082827800744),(138,2576175538829464527169595507990557),(139,402943173672859391873706630938115130556425),(141,9408911461862038347942),(142,1148557008704086178),(143,67103315804720627518144646),(144,8154397711225463095432),(146,8117553768172308562060),(151,89617110319157),(152,100617394774068),(153,125359158239381),(154,11274756136),(155,89617110515765),(158,1026938374059794518),(162,13245334269153927553118),(163,218259904036963),(164,140204712960173),(165,9445872508951535780002),(166,1031441426749825045),(179,419244492735331102007930362238493387800582),(180,10773389486384832880644),(185,98967590600869),(186,125355869667493),(187,125356406538405),(188,125356406571173),(194,127008023134391),(197,9408920465212465315952),(198,17614340000011127101951973209923690502),(199,556751135828122523588120179449039432220681),(200,77380661398327724590162089),(201,8892375574860163776647),(202,9445881516150992003248),(206,2576145825548512402415424417226790),(208,5152341178370962201361577613508743),(210,819750800968704134),(211,1657456611449176144),(212,1035923583082487942),(213,1035927981531652230),(216,15099961385),(217,1008906931979468896),(219,1212561),(222,16980386007),(224,126455716831369),(225,37480611392548597035008028),(226,114854926547896832396795933),(234,206715769782313),(235,1148541614467727558),(241,3456950381010195409896292042418392420541980722),(242,1085494518890414276),(244,138548264116348),(245,102266259734690),(249,37480611392548597034950684),(250,93091309770781282659614765),(254,140752589652175),(255,108203030288100962368938063),(260,210023767433310),(265,886396201694690895436865437737),(267,11437233557518980341775),(269,120960574922900),(271,128452426897000134244352014),(272,77380144826425120776323206),(276,92369648279592),(278,1035950524204638342),(280,131957436235919),(288,33853833920188962826453008),(295,1153024870982107281),(306,11437373169657520111635),(312,76473634987712128721838227),(313,13208422760010325221414),(323,77078097884011944035672226),(324,574474002033395896488501248134),(325,114361021636750),(326,103366241058964),(331,1098994319703179412),(338,3837193013549355737107),(340,105014636109975),(341,126458065109079),(342,314474553079782137537204191280),(343,125908511531156),(344,104465886920854),(345,93092785694954764145934377),(348,1107989974220185750),(357,940872212773663045762414903324),(359,881482220727887451853708238889),(360,130870721258093759498174490),(363,123709958095053),(375,32038784983802034472189980),(376,1139543212245655728),(378,1153061703682113693),(379,633901773564598933446817456290),(380,9335178535359059173437),(387,7748786679091591283086777245089855),(388,633901773527669423098173825172),(399,118211594469559),(400,105014904504479),(405,9445872513900143747292),(408,1148522920622260386),(412,500951473975629049350865408353381369913385),(413,11437445230550093045801),(414,118211795378312),(421,67),(422,9371954918370355814558),(423,17614360255194815450199064448174727207),(425,99515802632276),(426,108312768168070),(427,109412279795846),(428,116009349562502),(429,15234908294),(432,1459212463857246212),(436,1031444175731146949),(437,125358554316997),(439,9003002016997143978134),(440,9076838540038265708710),(441,1468220762757849094),(449,122060220784775),(451,1035945575865442438),(453,9445881521099197178046),(460,981902380739707084),(463,70126110207823587592159368),(469,8781690632659889864870),(470,15053020595190753755202),(472,112710814679174),(474,9445872513900546457788),(475,113810326306950),(477,139103321890992),(478,120407396073606),(479,421971238626495623837783361260723659489286),(480,119860593524899),(483,113945870734198511432958029),(485,76775681921134051743604901),(493,74357498236005667501957255),(496,567642167764620583013916529563527876517924),(499,13577312604388730724423),(503,11363757331797856657444),(510,38388006967746293205286953),(518,14094442976435948740702),(533,120960574849181),(534,1157564203730337832),(537,15495837029652341907482),(538,17114833079),(539,7261835529744121302002566739337220),(540,2150158273189152981948456065581074),(546,9224371956933029240979),(547,1107986125593870486),(549,4612194980716322660393),(550,118209782136967),(556,120960574849172),(560,1130537661654278292),(564,108202919607636519708975187),(565,139104395993301),(566,8818588628804915822788),(572,122060220711062),(575,123709488226454),(585,14905446626656480772125),(592,1148544913941799047),(595,21104030009139818081447655068085469228),(628,122408425186410819356295234),(629,1144031963700273247),(630,7708197100478707265419444872511524),(632,106389051208812818512216095),(656,1153061708514320543),(658,1108007568553976006),(660,1071984270166769830),(664,761165515657240629),(676,1612345298226036774),(678,15436906723),(681,940898810617582739228304310309),(685,9261373532570748764310),(686,107599010140684363212816420),(687,89464347826474012186419205),(690,1062975420436390052),(693,25569329208),(700,9445881511752878186658),(705,13208364209366676987945),(707,1040456870329131143),(727,5192928280801167231442936556495010),(731,89464347826477860678443013),(733,76473118415829319271751849),(735,210015244607582),(736,206715165794357),(737,1148550411634393254),(738,1720444882952609823),(739,138003139313814),(742,74357830281905344760897734),(748,2271899778577775274351287710793772),(749,980486596373007170792585642030),(750,307042076882518952194490089516),(754,134705074331846),(755,1085495067438268552),(758,2150098843603716459575852614696964),(761,16174620835),(762,1135039063399170220),(763,1135037413527748780),(772,14093884491596093415511),(773,93091014604860055328366597),(779,1139527814586032285),(782,1144046262788341966),(783,1080995317645164718),(784,1144046262788145326),(785,1144045712428351662),(795,9408979023553700995234),(797,1032478867289171909012273487901),(799,1139531666433941652),(801,15385737583440367140956),(805,1013430326977495199),(813,1153060606586691772),(827,1148541615004590215),(842,20737491000),(848,11363464597822077575188),(850,2109620692288900960889202582781972),(853,9445818460806728515759),(855,604184865318402917431044898984),(856,105015844151461),(863,2535603289261842429467073706270749),(865,76171218578922891765350484),(866,111225787599531549271654441),(867,1612398074918641702),(868,31435871618513509623963689),(872,1153060608667254972),(874,134152566751389),(876,314473646274736963223181254703),(881,609138438975003871658447847592),(883,1720444882952609847),(887,1153061708313116862),(888,1612349146651205670),(891,1148557009039925461),(900,309519165997544756919495245870),(901,1153054007906025631),(902,3481897),(903,1787965337157812228),(904,7261870194180952373618037546737702),(905,1153060608130064552),(906,1823994134176776196),(907,1108010317802823878),(908,732891939054749636707565772838),(909,1769972931565568044),(910,126035128795207673676472340),(911,24764022840),(912,3547445),(913,140750106255527),(914,1319612968828518444),(915,126035017979635242799349786),(916,93696436745360302525505577),(917,3252501),(918,14429905065),(920,255046175978743031859639558152),(921,122060220833975),(922,3547423),(924,1711436585126027349),(925,1008926177124515936),(926,77380587521268990233346088),(927,3252519),(928,1144031413340782718),(929,89767428043307229095829545),(930,74357424264358147099312296),(931,9445872513900143747260),(932,3547433),(933,126941712344346214680379418),(934,14352044320389790793794),(935,1783483730447679532),(936,14499618272979467206722),(937,1819512527466643500),(938,1842030525603495980),(939,9408979023553701060770),(940,107598382910851807147368453),(943,5071211541165059897263096784273448),(944,1391681012522254396),(946,1108003718115508390),(947,71951726636971403119225102427339792425),(948,1720444882952626235),(950,206715165794345),(952,881451091441421184915596673085),(953,3547447),(954,14942340130748496445506),(955,126035128804232467466305562),(956,125908847075538),(957,17181302951),(958,732891937579010106412285345828),(960,7896026205551691227270),(961,1148550411634647238),(962,3187015),(963,1747442840008957956),(964,3252549),(965,8781695141208258961583),(966,3318085),(967,125908377272489),(968,262469283111634195767028449286),(970,3318087),(971,1108003719927685303),(972,1878068121400131634),(973,9798991979),(974,14610298737421724516418),(975,92368775725096),(976,125354124558436),(977,116558031536212),(979,138548264091772),(980,1108003719927218311),(981,27649703992),(982,123709823778911),(983,76171440408285519812329668),(985,139647775719550),(986,131951194325104),(989,117657543163990),(991,3514721),(992,100065357119542),(993,126453636186214),(994,123155101302880),(996,3416421),(997,3449189),(998,3481957),(1000,438261907473437279668800921608),(1002,3449191),(1003,3481959),(1005,127557309071495),(1006,140204713033911),(1007,1085468127524167842),(1009,1026940575633997924),(1010,98965845491764),(1014,8597223167181031047312),(1015,3481969),(1016,80274013601808),(1017,139103322226907),(1018,1153060604975915181),(1019,1040432130780577942),(1020,15503909011),(1023,13909353997715502661680),(1024,14429905059),(1028,8486470663287281696936),(1029,7221300422609028972431230869250068),(1031,93997782959226897801060393),(1032,10920936392637465042952),(1036,1860056473481756734),(1037,74357424264358147099336872),(1042,711654512695975969),(1043,14610330271413866733609),(1044,1044962122512638121),(1045,114856402431532421088256060),(1047,107598382910851808959569961),(1052,628947897159989211547749826710),(1054,113945427958292047303352337),(1059,113945870671143168243367972),(1060,38387232118904261475491878),(1066,1711436585126035507),(1070,1153054010859290829),(1075,125908847091925),(1076,86871217586206),(1083,4685941399323599429654),(1089,77380587593330981109899426),(1091,968391031162069127),(1094,132506655137927),(1096,419245489656327940694835022079388746301444),(1097,206715770167352),(1099,108203546837467422882455593),(1101,13208440776058035019846),(1103,117110136438931),(1105,1062975418758766761),(1107,990909028157898886),(1108,307042076661112988414421516332),(1110,896305396691673222),(1111,1148550411634450594),(1113,113945944480639660375973929),(1115,140203907260578),(1120,419245489656327940694835022079390155702278),(1127,139104395993245),(1133,1085493419378909320),(1140,604186074244249544311061151885),(1144,1153060608667254957),(1145,8412674663849934520468),(1157,9003038028203050729620),(1159,108314177585303),(1161,37783101282014371540017193),(1162,9003038028203050582164),(1163,4990019996983297098457642131693715),(1164,1108007568822427798),(1165,8560329705973257527462),(1166,139103322202327),(1167,89467041415934979422363686),(1168,117661972725812),(1169,4686035992508094652447),(1171,77380144857964065217847501),(1172,93089354384378223936118804),(1173,9445881521098324664503),(1174,116558031536215),(1175,9445881522747256512685),(1181,1153061709118423223),(1189,108202919607636518030991401),(1196,9408852890874270728340),(1201,139098019905623),(1202,76473118411324069168709800),(1207,140200551743650),(1212,1153045213625245893),(1214,623995533130310267332200071364),(1216,103915996954786),(1220,123159665098806),(1221,123159665344596),(1222,15034138709),(1223,15034138836),(1224,7342533810797765787782),(1225,1720444885033271358),(1226,14093884498192558907423),(1227,103915527094429),(1228,819750800968704151),(1229,140202833838288),(1230,279807698323500494243930701892),(1231,66498188942740944655122576),(1232,1148536116574019782),(1233,7261870192367526602085860060217366),(1234,3383607),(1235,14093884498192760234015),(1236,3416445),(1237,9408884439714182652111),(1238,14093884498193834369086),(1239,1153061708313116883),(1240,16980295843),(1241,945879886450947030959788580886),(1242,8302039248048467902494),(1243,9335061429123894853728),(1244,11437260579666835972118),(1245,93694961032856553415680031),(1246,9445881522748330311893),(1247,1148539965200285846),(1248,140202162692255),(1249,62871374351656549964226580),(1250,3383679),(1251,3137917),(1252,38388006882168002063015965),(1253,1139534412930891924),(1254,116558366670878),(1255,135802303979668),(1256,13614260143428863828028),(1257,309521886228302930912586989648),(1258,8744567407048492089396),(1259,8744711522236567945300),(1260,13208364209916567396422),(1261,25703546936),(1262,1148557009576755388),(1263,1085491217536819362),(1264,2150173131189928875084353894891550),(1265,140204712886453),(1266,140202833854684),(1267,13577312605488175251504),(1268,14363033763),(1269,2287643992259098345492),(1270,1044961021927145608),(1271,9335151512112632447172),(1272,9003074083391570215081),(1273,1387138925356941332),(1274,9076843046387410722982),(1275,127008023134358),(1276,1108009217821393055),(1277,8560320690527531335848),(1278,1099002018432434381),(1279,968382234062241943),(1280,120960574963893),(1281,14899929223),(1282,1035953273654026336),(1283,81919253839900),(1284,102266461036706),(1285,954868135906754644),(1286,140753663131817),(1287,140753663434972),(1288,756686656652083240),(1289,14130714927699797540944),(1290,819737051435286580),(1291,114362498449553),(1292,139104663273524),(1293,1143996227424780340),(1294,1080945831702069300),(1295,262470492037476332793191841836),(1296,1153054008510218409),(1297,118210855977106),(1298,9445872513898734330044),(1299,1153060609606779061),(1300,140754602557599),(1301,3088693),(1302,1085495068646211720),(1303,1148522370866495638),(1304,3434484920534732819563188177372518783377358854),(1305,1107989974219931795),(1306,633901773896676373164203933900),(1307,132506252386461),(1308,9445872510600199241890),(1309,1098981675453816980),(1310,127557107761288),(1311,9076843046387410083975),(1312,3416373),(1313,1040432130579251350),(1314,855784546259771542),(1315,1085495064887853192),(1316,15570641059),(1317,1153025969889755293),(1318,3449209),(1319,633901471333153050184327495884),(1320,1108009217821393103),(1321,1013428126947205270),(1322,3383655),(1323,1153045214430683343),(1324,116010759012502),(1325,7010478902823754031246),(1326,1107986124788383795),(1327,140752589553757),(1328,1153061707440586911),(1329,38387564200847578690469936),(1330,9371806280889343991966),(1332,127005405552775),(1333,77380144857964063808397509),(1334,1153022121733275805),(1335,66498447197157976588894352),(1336,127555496943785),(1337,140753663148201),(1338,1108016912255041711),(1339,2287643992258964013076),(1340,12147990664),(1341,963869286303432732),(1342,10134143006),(1343,968374537145335958),(1344,968382783818113174),(1345,13577744952702006001712),(1346,132502493905032),(1347,139648111198262),(1348,98965240840208),(1349,609138438938101360918879723692),(1350,14020097521897922011165),(1351,117111746961556),(1352,10067542161),(1353,1212425),(1354,106389051217826614903808017),(1355,1228945),(1356,38388006895683748747452445),(1357,139103322226908),(1358,10067443733),(1359,9126993941),(1360,132506520821923),(1361,309521885637763895933809229853),(1362,9003024534998502449348),(1363,9445881522749001547998),(1364,314473645684224953690660061215),(1365,604183958476455246671172452557),(1366,1711498165360763002),(1367,14093884496544566468639),(1368,117112082825397),(1369,11363464596172743024676),(1370,15385134050510213890067),(1371,140752589611215),(1372,11437260579666835972134),(1373,13134545706772720951337),(1374,557138912068617926374031491174),(1375,89467041542035768988737574),(1376,1711437685778645084),(1377,11363937525260974727218),(1378,1085491217536663709),(1379,140750240481341),(1380,8855464076159572877366),(1381,93091900048575593386975273),(1382,1153054008375959714),(1383,139103254085719),(1384,959380530956247174),(1385,14020088513049064480837),(1386,117111747141780),(1387,1098981675453816996),(1388,122060220711091),(1389,9076798001590748463238),(1390,1040433780048076967),(1391,7748514366741540756571276482437242),(1392,14094159245809590157422),(1393,9003042535651304448173),(1394,139652406370430),(1395,7708197100478707265419444872773700),(1396,1080976623732588649),(1397,2292179711696774801765023678332960),(1398,255046175978743031858834210824),(1399,1098977826827509908),(1400,140754602959055),(1401,139103322202271),(1402,12751183921),(1403,139100905914530),(1404,9445881522749001547966),(1405,11437233557519181594646),(1406,38388006873161902185701407),(1407,1878069772278399068),(1408,1711436584052031539),(1409,15385147554160190070813),(1410,11363748325148357730324),(1411,139102516822173),(1412,8117553784115361456276),(1413,1153025970359517329),(1414,14020088513050473963612),(1415,1108007568553975958),(1416,14020088513050473570349),(1417,10067542025),(1418,1384596),(1419,14130768977492731273308),(1421,314473646385435442613234032681),(1422,1013430876867526815),(1423,9003056068993060806820),(1424,314470019239010186554421731369),(1425,1098996520874180756),(1426,7708078289670696604279241527722037),(1427,114861087508177387602452557),(1428,9445818464106941358256),(1429,127557309071505),(1430,1153061704957182097),(1431,11437553330685045284895),(1432,14093884496544566927454),(1433,9408947495607328972962),(1434,2150128559605231334346751075393563),(1435,69521647356557570065367176),(1436,126459138875433),(1437,9445813961054250926224),(1438,140752589553759),(1439,9076811512392852299974),(1440,1108009218089869510),(1441,1108003719121903763),(1442,118210789040275),(1443,9408852892523538170004),(1444,1148555359034204343),(1445,9408947495606255190178),(1446,132503634845858),(1447,9003038032051945513128),(1448,1107994922022486151),(1449,1144046262788087982),(1450,314470321470415540720478142508),(1451,131956832239721),(1452,1148541614467727510),(1453,118210252169382),(1454,468407350286786580),(1455,954862087519248519),(1456,66498779337645340180627590),(1457,14093884498192089145375),(1458,1148550411634221218),(1459,1148538315932745878),(1460,139104395649186),(1461,140752589594829),(1462,140754468741325),(1463,1153054010859307215),(1464,1153045214095081631),(1465,14228414551),(1466,1153054010859249871),(1467,1153045213625295005),(1468,1153054010859167901),(1469,1153045214363574429),(1470,14020088513050473963580),(1471,1720480069539831902),(1472,117111142907997),(1473,1107986125795221654),(1474,1108013067185733795),(1475,14429888659),(1476,127005875339411),(1477,127558852304982),(1478,8855473099851636269140),(1479,15237906878391454023718),(1480,1026937825176993960),(1481,114362497957957),(1482,140200014921894),(1483,13208364209916567396390),(1484,1368199),(1485,671093523109830709),(1486,981902929958592674),(1487,76773726359070265446875294),(1488,77077323039681759478710324),(1489,131956697014313),(1490,1387141674270367764),(1491,140753663074477),(1492,117661972742198),(1493,130857387614371),(1494,9408843898519966613556),(1495,118211795779765),(1496,1148541612319850653),(1497,70126220901799928511389858),(1498,1013430327111630998),(1499,1153054011597389999),(1500,17180385341),(1501,7896021713497137275014),(1502,1040435979809628310),(1503,1040432131183132807),(1504,14093884498192089202719),(1505,1044962121102721159),(1506,13577375657532561612848),(1507,139102583685172),(1508,9408852905719624155286),(1509,13577312602188096593959),(1510,140200014946454),(1511,633902378211985178799935684770),(1512,1032474637598514405937420509204),(1513,8855391997672062066729),(1514,125909182636167),(1515,12752224305),(1516,633901773896676362166604251298),(1517,19932184632),(1518,125906632220841),(1519,12148039767),(1520,1108003718585311410),(1521,123709689569415),(1522,1135011022027219100),(1523,77078245444448234050519202),(1524,13208620918393929523270),(1525,1013431426018992285),(1526,7748489604918071411913246125047870),(1528,12282224788),(1529,100067638190121),(1530,68916889132202542184505492),(1531,959359089606967336),(1532,132506252263593),(1533,38388006927208945736409119),(1534,77380661380311127124476073),(1535,8855473082259450224692),(1536,1044935729736769672),(1537,1080989266974941236),(1538,1144046262049292393),(1539,1080989269122424916),(1540,131956697489513),(1541,38388006927208945669283871),(1542,1026937825311236264),(1543,42540427933790804778730348264128422098),(1544,139103321890985),(1545,933438225492970881168359890982),(1546,127008694296791),(1548,125906229543069),(1549,126035128867289459990429732),(1550,1139543212379906212),(1551,1080994217999442085),(1552,1720444884026613847),(1553,17114095670),(1554,9445881522749001294014),(1555,15100723257),(1556,1720444883154198590),(1557,4686036005155766779960),(1558,2576128491667288936085707345477676),(1559,1022438075987951764),(1560,7932901679850289528979),(1562,37480832969660160073408558),(1563,118209782390943),(1564,9408979020803647135934),(1565,13577880060690558484528),(1566,14295670947),(1567,140204712845471),(1568,125356205211813),(1569,108202698242201285109932073),(1570,14093884489946423025695),(1571,74357498236005667501695111),(1572,936862535100989575),(1573,10067542151),(1574,77380661434362020106969276),(1575,140202162667727),(1576,10939605095),(1577,115463853326510728799461423),(1578,1098995420221636789),(1579,1144034165945630846),(1580,1148557009710989502),(1581,1148540514956050595),(1582,981901280825409620),(1583,1135026966690889852),(1584,1035947774888738918),(1585,1657386792460812368),(1586,9371954918371362455710),(1587,968383331761438748),(1588,122060220391559),(1589,107599010140684363347304516),(1590,208924121587772),(1591,14020097521898996146236),(1592,940910600596194861120471334972),(1593,208915598762076),(1594,1108003719927292039),(1595,968387732626989206),(1596,1711436584052023325),(1597,9408965508355497582782),(1598,1720444884831576111),(1599,1148557009576886460),(1600,70125593703468927250366550),(1601,89466598545432033404174344),(1602,127008492937429),(1603,9408979023553701462238),(1604,1603340298196131876),(1605,93693817303195487094300710),(1606,130857387729111),(1607,1071983720276615337),(1608,3088741),(1609,139100503318676),(1610,1459212464192790532),(1611,11437841544018766741542),(1612,77380661380308928101482672),(1613,13134568226422474448964),(1614,8412679160296561352741),(1615,123709957972125),(1616,1157525168114761782),(1617,959380530956255366),(1618,38387564200851427920691238),(1619,9445881516150925017278),(1620,134702322122836),(1621,93091014604860055328464916),(1622,1148550411634622679),(1623,13135104156977221902372),(1624,9003056068993060733037),(1625,14020088513050137993261),(1626,14020088513049668231213),(1627,940942028867007175288410374204),(1628,9335137999114659496101),(1629,1040445876421034153),(1630,348491517859473674018538291301838105198755),(1631,127008023158934),(1632,968378385771700374),(1633,9408924972110560551080),(1634,141304357847136),(1635,108312969494662),(1636,74356870862035935812698271),(1637,118207567093831),(1638,1108007568553697430),(1639,118203875909655),(1640,14093884496543492988990),(1641,1720444884026376251),(1642,623995532539951397781544075412),(1643,1148522921024987298),(1645,981902380337037398),(1646,8621046651157975999391358970568708),(1647,118211594346631),(1648,959381083598143624),(1649,122060220301447),(1650,1153061704487477410),(1651,117110270763165),(1652,13208332683068297371689),(1653,118211661512887),(1654,1044962121573073032),(1655,15369674899),(1656,2150173130585465956269840052797468),(1657,113945944521174806136946767),(1658,2941239),(1659,9076883579334148350118),(1660,8228216247351033626654),(1661,1153061704151875741),(1662,134153036390452),(1663,1130537659036631188),(1664,8560329705974398263431),(1665,12148048029),(1666,1080983771162443888),(1667,9076897063191639670932),(1668,127008492937366),(1669,1044960472104222856),(1670,609136625549358428175966994566),(1671,1044957722989609096),(1672,8560316187478465282246),(1673,9002970490152766840979),(1674,633902378359595187678180262094),(1675,936857587298787463),(1676,115154353777909426801123369),(1677,122060220588167),(1678,1040453574143000726),(1679,140753663434921),(1680,12987449133546267705376),(1681,1720444885033402462),(1682,77380661420849022000152751),(1683,9445881522748665798861),(1684,1212551),(1685,1144046262788169902),(1686,93695551301644764265496583),(1687,13208337187768711651407),(1688,140202431144134),(1689,9408947495606859612358),(1690,3088737),(1691,206715099062328),(1692,77078097834468498770084003),(1693,959375034069352613),(1694,140752589668559),(1695,140752589545631),(1696,314474553079800153585719410768),(1697,933456058034262942226726707231),(1698,68010157743384189075587206),(1699,968387732627292295),(1700,15385147574504980783164),(1701,981897982156111924),(1702,37783101295547712826441764),(1703,132506654990502),(1704,117659019157544),(1705,14429708436),(1706,116559507546152),(1707,117661972627496),(1708,1035945575865442440),(1709,14429905044),(1710,1153061704957239458),(1711,77380144830940816776732848),(1712,1228935),(1713,1302663),(1714,92368036757534),(1715,117659019255848),(1716,1107986125593673863),(1717,9297915703655429546024),(1718,968366288995926056),(1719,1108007568553951415),(1720,131956697530473),(1721,12282224661),(1722,123156577296424),(1723,113945944395045975534002214),(1724,73753367372096930460311716),(1725,1148557009711120574),(1726,139647909871670),(1727,116559507628072),(1728,111225344855152483302244369),(1729,9076847541189870796937),(1730,116009349562505),(1731,140202833780899),(1732,14093884491596093440062),(1733,9933226007),(1734,1139534415213011140),(1735,14429520007),(1736,981897982156013608),(1737,13355892871),(1738,14295728309),(1739,118207433212039),(1740,1148541611380326557),(1741,959370086871089300),(1742,756691059061342248),(1743,132506252386509),(1744,1108003720128938134),(1746,10671521939),(1747,314473646385435442613838397520),(1748,1098999269787607236),(1749,126036604683378749644513372),(1751,1008926177124515925),(1752,9445818463007429894320),(1754,12282224776),(1755,13134590746619634556964),(1756,140753663434974),(1757,14295670953),(1758,3088695),(1759,9002898420463094104198),(1760,9445881516150320775343),(1761,1499271),(1762,86321663098964),(1763,140204712468642),(1764,1153054010859307228),(1765,3984965149814424109112),(1766,16174620838),(1767,140202162692303),(1768,1108018014988288207),(1769,1148545463832297679),(1770,1144046262788145329),(1771,9445881521099398504670),(1772,123709958094929),(1773,140202833838285),(1774,123709823836367),(1775,1153022121263513757),(1776,127008023134343),(1777,9445881514501254799550),(1778,9445881516150522241214),(1779,1153061707440644304),(1780,140200014823574),(1781,1384598),(1782,13134568225872583925796),(1783,1040435979809603719),(1784,93090424327065744601137181),(1785,1139534415078768836),(1786,940927521757099717952000139300),(1788,27918139448),(1789,1108001519562055830),(1790,23958716472),(1791,1153061707239112815),(1792,117110136520868),(1793,8560329707623531577512),(1795,1212439),(1796,11342626964),(1798,9445818463006959730857),(1800,120960709206197),(1801,12148088989),(1802,3837202021298500681750),(1803,9445881514501254660255),(1805,3837202021298500706326),(1807,1139543212715376797),(1808,100616589443112),(1809,11363757329598631878676),(1810,1108003719927685270),(1811,1008892638194090080),(1812,1098995421161300116),(1813,1148544913002610895),(1814,1108007568553951367),(1815,1761415),(1816,1080994217999245484),(1817,1144046262788284590),(1818,1108003719927357575),(1822,38388006967746293205024816),(1823,1044931881915957383),(1824,1204360),(1825,125908377288852),(1827,139102651064525),(1828,139102651064477),(1831,1026943871617933408),(1832,3837174995301750308872),(1833,1044962120297414791),(1834,125908847075476),(1835,125908847075509),(1836,1153061706366836926),(1837,118209647952019),(1838,16175079644),(1840,127557309071529),(1841,15100870713),(1842,123709823770783),(1843,1044961021927227590),(1844,1085493418707820751),(1845,1062977070777794597),(1846,680113368493187127),(1847,1153059509826412719),(1848,115457101809203891151495199),(1849,12282306719),(1850,1108003719927611575),(1851,14295416979),(1852,10537320595),(1853,1085476375002161288),(1854,118208171507848),(1855,9003074083391570354340),(1856,981897982155915292),(1857,122060220711071),(1858,135802303979684),(1859,9445818464106471358633),(1860,279808000370424893023302664236),(1861,1711437685778645052),(1862,127005875314835),(1863,127556637982889),(1865,76170591772482038597779605),(1866,14295474326),(1867,279807395833728110513388732462),(1868,1040455223410442399),(1869,93091014622876103306788905),(1871,15385435768593221828628),(1872,105015642783906),(1874,123709958094993),(1876,1711436585126060123),(1877,1711436585125765173),(1878,2150158270771006118243477641109550),(1879,14093884498193834369118),(1880,4686036001856560807992),(1881,9335097462319832473769),(1882,1062975419496824969),(1883,810730956054904884),(1884,633898146381262183640384176297),(1887,1031423831812882568),(1890,14093884496544566591535),(1891,8302039248048468779060),(1893,111225861386506744799559727),(1894,5152341178370962201361576002699430),(1895,77380661420846272550281435),(1897,1040456872476614791),(1898,10671546422),(1900,945897415875457571913424764975),(1901,108203030288100962167349295),(1902,98966718046260),(1903,1013431426018943123),(1904,11274756149),(1905,132506520756388),(1906,9335065932723052249140),(1907,8560325195776425787526),(1908,139648648274046),(1909,9076694401208206770322),(1910,2535563671855448907461402672087084),(1911,9445818463007429730480),(1912,1107986125593821331),(1913,8043730788922128744582),(1914,37480611401557445557133340),(1915,32644797613768524266119209),(1916,314467903544966805623409025044),(1917,1148557008569884834),(1918,633902378470293669817414828194),(1919,9408947495606993428642),(1920,77380587521250846613717151),(1921,633899657538379061644565561512),(1922,1076464776828543126),(1923,419245489656327940694835022077740082954246),(1924,1026942225035608200),(1925,127006076666025),(1926,103915929796773),(1927,633902378470275652120437309614),(1928,1144046258022760553),(1929,1080989269927731296),(1930,1026919682362122292),(1931,1080962877890568244),(1932,9335092958717185171618),(1933,127557309087879),(1934,1080990365681262694),(1937,140749770711199),(1939,9445872513899338244253),(1940,1153054010859184287),(1943,8191340761509711290518),(1944,9408852910117267865652),(1945,126459139391593),(1946,1035951070872674400),(1947,131952670482535),(1948,1080987067146379360),(1949,1144040760464621673),(1950,1153060607929049247),(1951,604187585659801015770146046120),(1953,1144040764491153513),(1954,1035953270701236276),(1956,124809201172684),(1957,1080990366486569012),(1959,633901773675297423283573186764),(1962,9335047913926496157736),(1963,71951727255941422761915239876901904425),(1964,9408979022453518598306),(1966,126034501646439364973371412),(1967,9335065932723455115348),(1968,127008962683044),(1970,1139534415614607388),(1971,9003078582042522960077),(1972,74357461319990176701268134),(1973,9335151503315935133858),(1974,9335151503315934920861),(1976,75566055071188231870718099),(1977,9335047913926496256052),(1978,1008923424519667808),(1979,1076480171736342663),(1981,107601666449312979251273769),(1984,262463237855265752723526688774),(1985,93091014622876103441031209),(1986,5192923331761572848961158559473868),(1988,139102919499972),(1989,1080981018557595760),(1990,93997782959210404992327709),(1991,1387212599078608949),(1993,1144019320927789214),(1994,92362802389045),(1995,9445872513900345131069),(1996,9445872508951536042203),(1999,1022576860013929463193736241193),(2001,886472666585048120431806390313),(2002,9003002016997143920788),(2003,9003002016997143994516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed40efc7071b71 0x26544d6889d09ce 0x1f0453e8319134e 0x225424187bb1002) (w 0x340a9814f1c02 0x2c343d042a38022 0x16c445884bb05b7 0x384c52485f3002a)) (q (w 0x293434b82c11102 0x4440e881f1352 0x53c7008895001a 0x1ed2280c69b02a6) (w 0x8cc11e83490e0e 0x1d244d48811038a 0x543f888070ffa 0x12402d879f0d2e))) (q (q (w 0x3cc6f58c27015e 0x1f0462881e101de 0x225424187bb1002 0x440a9814f1c02) (w 0x121c44e41c5801a 0x1f0428082a3038a 0x225424187bb1002 0x340a9814f1c02)) (q (w 0x7164428c510022 0x221470084871129 0x54c0a781370547 0x195e1e98cbc8a03) (w 0x1a2c2808d391139 0x78445a81c50f66 0x225424187bb0ada 0x53c09b88851c02)))) (q (q (q (w 0x1406006801102a6 0x221417f868119f9 0x4de09b850110bf 0x29f40c18deb1101) (w 0x22d432989630ae6 0x29544e28d230dba 0xafc34b87fb1a86 0x18140068011025e)) (q (w 0x22d2277c13709de 0x13bc0e2c85f038a 0x54c15144ef98a2 0x121444c4153829e) (w 0x1ecc611815300e6 0x1ce006801109de 0x15cc1f686530db9 0x54e30281831296))) (q (q (w 0x1e840ff8e6d0539 0x37ac2d888b10172 0x54c4408a490be6 0x1fec3b98a55138a) (w 0x97415f85c1100e 0x314409b81c5025e 0x1502097c00d0022 0x142c6dc853f0cae)) (q (w 0x225424187bb0d16 0x4bc3d986ff1b0e 0x4dc1f2856d03c2 0x340088073113a) (w 0x4be37f8de680e7 0x17d40aa814f163d 0x20043dd41378ac6 0x1cc3e1415392c6))))) (q (q (q (q (w 0x53c0ed8136838b 0x440e2413782aa 0xc4466941ff801a 0x13be15f89b88547) (w 0x316c41f84db0855 0xafc489862105d6 0x1e7c3d083ff0f82 0x2eac64281850fca)) (q (w 0x10ec5d78f0b1ec2 0x1cc3dd87a3114a 0x76c3128485090e 0x7840a7800d0022) (w 0x38ca280c8b503ce 0xd8c5d58c8518b6 0x1cc3dd87a3114a 0x340088485090e))) (q (q (w 0x189428085c183c2 0x2eac1ff8c848a03 0x3e244528e470782 0x17043dd80730f46) (w 0x18942808963090e 0x15c2280c00d0022 0x10aa018c5730062 0x1e8c60d835d094a)) (q (w 0x167c225815f105e 0x1cc4528f0b0f3e 0x4400681e703b6 0x2e2a0f3c7c90b96) (w 0x53c2d18f6116e6 0x17d677089128b83 0x1d8a302c27510bd 0x195e12e875d19ba)))) (q (q (q (w 0x34aa43fc4d108b1 0x222e29f85430a16 0x17ec34d89d10c59 0x3022480c5cb0b1a) (w 0x188209bc58b026e 0x2eac6ee888b0dfe 0x222e03988a503c2 0xebc20c812f0c41)) (q (w 0x2eac60a888b09ca 0x7843128073114a 0x30f43028501113a 0x222e260853e8c0b) (w 0x18143dd49b98a06 0x1816006801117be 0x2294440868f06e1 0x5540a885930b3e))) (q (q (w 0x18140a78d0293a3 0x19747668b848c0b 0x162c2c98137114a 0x7840aa81510c4a) (w 0x17243418e7e826f 0x26a45be86bb1142 0x5540a786970ffa 0x1e8c45a88b90d36)) (q (w 0x444b181370906 0x2d445241e1801a 0x398c15f80730f82 0x228205ac00d0022) (w 0x53c45281e71ec2 0x1a5c3fe84830f46 0x2d40f082eb107e 0x1894280889d026e)))))) (q (q (q (q (q (w 0x258c45a86050fca 0x279a450c011001a 0x139c6168c7d1bb2 0x22842fd8eaf078e) (w 0x27143f7883f09a2 0x200c17482eb05c6 0x2d434b81e10ff6 0x1a6c09b84830f46)) (q (w 0x22ac44786251172 0x18143f28501113a 0x340088963116a 0x4de6c3889c816b) (w 0xf0205ac0b50a02 0x3da20f0c4cd0982 0x223e0aa815107e6 0x1e8205ac0b516e5))) (q (q (w 0xdc42e0879f0896 0x18143f2815502a2 0x4405a87bb0d16 0x6f40e288b5001a) (w 0x140444e80b50f76 0x112e44a8011001a 0x229429f888f03c1 0x112c37f8073025e)) (q (w 0x140444e868b0a16 0x3400880b50f76 0x223e18c8e148897 0x1ccc05c88770f81) (w 0x10ec4fc8869161e 0x2286605886890ef 0x10ec43b89f909ce 0x139c28688a090ef)))) (q (q (q (w 0x17040f387a09143 0x21dc44a8b03107e 0x1f0415f86970ffa 0x229445a868f1002) (w 0x140444e8073037a 0x1eec4e886050fca 0x4422588b9016a 0xc9c15d40b5801a)) (q (w 0x294a0f3c69301c6 0x1a3c3e1444b81a6 0x29f418c87c08a03 0x1e7a2e0c46301b2) (w 0x20fe16086059bd6 0x1a5c3fd8f9f0c09 0x1f043e18593107e 0xd5c23e86930d1e))) (q (q (w 0x139c2e080b506b2 0x2d41ab85c108f2 0x15fc11586208c0b 0x16547cf483f8b0a) (w 0xd0c35883488b2b 0x22ae2738ada90ef 0x139c3e1868f15b5 0x20344e28993135a)) (q (w 0x1a6c30280b50d7a 0x2926343845693a3 0x274425284bb0f46 0xbfc17e87a7002a) (w 0x2d41ac835505be 0x3ac47098e6293a3 0x1e84273859914a7 0x18141ab86850bca))))) (q (q (q (q (w 0x29243d184bb1d02 0xec41aa8359094a 0x299e05a83b7077a 0x162c2cc897d0fc5) (w 0x2b6436a4b198c4a 0x299c58c8a5309ce 0x29243d184bb1d02 0xd5c1aa835b094a)) (q (w 0xec41de83b706b2 0x1b563d38605016a 0x26a4742816f05b5 0x26b4615881d1cc6) (w 0x1a3c58c87c30bf6 0xef41ad84770bca 0xec41db835706aa 0x274430280b506b2))) (q (q (w 0xb6e36a87a70d36 0x5bc58c8e631d61 0x17243f186850ad2 0x20744d486b9161a) (w 0x1b5416d84e71326 0xedc1aa83bd06b6 0x1a6c30280b50762 0x2ebc3d142db8f4e)) (q (w 0x1f8e39d86d5890e 0xd541db83b105b6 0x1f8c0de80b5077a 0xef41aa83b70762) (w 0x20fc3e142db816a 0xd6c312858b0b26 0x140405a83b706ae 0x11e2280c6d70b26)))) (q (q (q (w 0x1b7c32a829d0172 0x201c3b986930f82 0x27146c484e706ae 0x14042fd86970ff6) (w 0x181434787c3016a 0x78e12e81e28fc7 0x17c3d388ab1d61 0xd641ab81e30f82)) (q (w 0x1dcc3f18605016a 0x1a5c16d87e5100e 0xedc6d741e38a02 0x78c05a83bd0762) (w 0x149c6c687a683c7 0x11f427380d31d62 0xd5c1aa83bd15b6 0x1e8c36b8359076e))) (q (q (w 0x181405a87e303c6 0xc7c3e041e38a02 0xb6c3f282bf063f 0x2d41ac835703c6) (w 0xafc73a87c083c7 0x140636a87e485b7 0x1a2c1ac835705b5 0x140405a81e30f66)) (q (w 0x1ecc285873b06aa 0xec41de83b703c6 0xd641ab8477016a 0x78c3d9868b016a) (w 0x102c50b87f085b7 0x2d41ab8355080a 0x1ecc2858dae8a03 0xef41d883b703c6))))))) (q (q (q (q (q (q (w 0x12dc3d34605816a 0x115c215867f002a 0x37140db46d5894a 0x4fc0a08e810fe2) (w 0x139c40287bf0a6a 0x1b54280851f10d2 0x142c39d86050f46 0xec41db81e30f66)) (q (w 0x2d41aa8359077a 0xe8402d84288283 0x50434b858b0736 0xb6c1ab83550c4a) (w 0xedc0f187b30a16 0xd5c23b80b50762 0x1ecc34580b506b2 0x19cc15a414183c6))) (q (q (w 0xbac5828b24836f 0x390c04c8dc5002a 0x2645c041e38f46 0x172c0af8f5d1836) (w 0x1c844d481e30f42 0x120c40387fd0f46 0xd641aa859f03aa 0xec41db814119b6)) (q (w 0x1e9c16180b5077a 0xedc0a08cdb12c6 0x78e05a83bd0762 0x64216dc68308ad) (w 0x13ec6d341918dfe 0x21a40c887b30d36 0x1f04242873b1ce6 0x16ac17587c316ba)))) (q (q (q (w 0xe741d08015080a 0x16642e5805d0856 0x116433f80990f4e 0x189416d87a108ae) (w 0x336c1ac835706aa 0xec41db83bd0282 0x6460f1879f016a 0x78c3cf84551629)) (q (w 0x258c74942db8322 0xedc1de814119b6 0x11560c880b50762 0x1fbc31583291bfd) (w 0x35043e088150f66 0x1e842e58b5d0d82 0x14dc29c858b0b62 0x1741ce83a1080a))) (q (q (w 0x13443d3801505d6 0x117404c84551be6 0x1e7c1ac835706aa 0xb6c0c884a503c6) (w 0x16ac7474191816a 0xd5c1aa81910f86 0x6460f1879f016a 0xef40a0848319b5)) (q (w 0x1e8c05a83b1076e 0xd5455841918322 0x1e8c0c887e506b2 0xedc0a08cdb0906) (w 0x50605a83bd0762 0xb941768ed9143d 0x1ba0c8c4bd095a 0x142471641e38a22))))) (q (q (q (q (w 0xb962818e2c85b7 0x1c2422ac2ed0d75 0x3341ad44bd8eaa 0x19d4334847b1c5a) (w 0x33cc0c88b7c8a03 0x26a42e5869b1582 0x1fbc3fd89c50ffa 0x29c3dd41919006)) (q (w 0x18164e28d888a6f 0x1b5606580d50f75 0x1eea3f1c0b31b35 0x1543dd405180a2) (w 0x22ae0a08d048fe3 0x274620c8be30026 0x285e483825d0d49 0x29044d48b011d35))) (q (q (w 0x29044d48df494a7 0x2b6632986bc94cf 0x2bea2e6c3810b99 0xd9c4fd4afb8306) (w 0x91e12389969603 0x2462580cb011c85 0x1ec0774b058a2e 0x2c66774807b81e6)) (q (w 0x7640ee8201173d 0x2c9632a8b7c963f 0x7aa5b9c0430741 0x1a5a223c44704da) (w 0xdf41d08b7d8b16 0xd9c67787b300ae 0xda45528c569703 0x1a0c21d85090a06)))) (q (q (q (w 0x2e065c08940954b 0x216c26c82eb130d 0x1ecc04480ab122e 0x27cc483869319be) (w 0x26421d88b9050a 0x221e6c98886922f 0x27cc52087fd1701 0x1ecc4438907057e)) (q (w 0x2640548ae51436 0x3ba443c1571282 0x3432443c88715ca 0xe0459f4b81988e) (w 0x2c4c5764b3f8d1e 0x241c4fb82c112ea 0x286c5d78c0d06ba 0x10ec0ab817704ea))) (q (q (w 0x221c57288d512d6 0x2b947044b139282 0x11f41c28740973f 0x1a923a0c43b0d1e) (w 0x15d40bd8a1b14ba 0x10ec349847d06da 0x25045898b9f0132 0x151c2ac87c714aa)) (q (w 0x25ac1ae815712ea 0x286c5cf4a5d910e 0x151c50b4bab9626 0x25ac0ab897514ba) (w 0x2c4c5cf809906ba 0x1d047a18bab110e 0x25044438b13173e 0x2a46c987b28e83)))))) (q (q (q (q (q (w 0x2eac15f89071502 0x1d044a08b13173e 0x285e2a386a48e83 0x26144c38dfd0ab9) (w 0x1d06572874094bb 0xdc424a8089185d 0xd40df8c570f66 0xe6c1d084110836)) (q (w 0x1a3c65f837b190a 0x6fe2c58c051e86 0x742540c6871a25 0x1ecc540817903f2) (w 0x1fec52a857502f6 0xdf44ba85470d2e 0x1741d0836d06f6 0x6fc4b5843b0b66))) (q (q (w 0x25044438b130e82 0x19fc6a689869503 0x11725cfc45d094a 0x20fc3d986611686) (w 0x32ec1d083f500b2 0x1a3c1bd8c850b56 0x2e7c22c46618876 0x32446db4b43930a)) (q (w 0x26144c385cb0d2e 0x1c8448b8a1a973f 0x19fc22b8697100e 0x19844ba8b43173e) (w 0x25ac21d81571502 0x221c5898741037e 0x133442e41bf9282 0x19844dc8c568cc3)))) (q (q (q (w 0x2ebc477488796ea 0x36403d4917857e 0x1d040df8917120e 0x246a0dfc9411626) (w 0x24c3d947418a96 0x22404881228127 0x43624d810c922f 0x26e617685d30d81)) (q (w 0x55c04c82851435 0x236c02b87b29503 0x2a1c03d48db99de 0xafc6dd88ee80f7) (w 0x38fa589c94100f6 0x71c4f64b4396fa 0x7e458f41c79686 0x29043fe81c693db))) (q (q (w 0x286c05989f302f2 0x1545cc80f30086 0x2c5404c80a90f66 0x2c6403d829913da) (w 0x1ee589894102ae 0x257c0df848512a1 0x1ecc6778174838f 0x286c6ca8d290402)) (q (w 0x27b64a0807b11de 0x3ba454382990669 0x2612589c0ef067e 0x2c4a46dc1d511b6) (w 0x7640ee81f90402 0x236a589c27502e6 0x216c1758a811456 0x9d458980b102ee))))) (q (q (q (q (w 0x23540e38e6313da 0x2544011898700f6 0x241a03dc941037e 0x201c3908ba51b86) (w 0x398c46d88d482ef 0x114c6248c56837f 0x15c2118a0f0982 0x7544c287070cc2)) (q (w 0x1ecc42d82eb02ee 0x26450d80a90162 0x8c4c38e6311aa 0x3e3414f41779282) (w 0x2e4543825d0306 0x293c2d3897501de 0x36e42608c5707fe 0x1c1c3308423141e))) (q (q (w 0x7540df898512d6 0x6fe0118e6311aa 0x97474d882b12d5 0x23544a0807b1afa) (w 0x29720e3c9871cc6 0x3c441ae896b02be 0x134451b84591caa 0x20ae0118e6311aa)) (q (w 0x1ff439089a9038d 0x216c17581bf100e 0x250401189871056 0x34a404941bf82ee) (w 0x6fc4778e0101de 0x24e4a0807b02ee 0x2b620bbc707110d 0x295422d8575094a)))) (q (q (q (w 0x1ff43fd80991352 0xdb40ea8b5d0306 0x347423c890712ea 0x25ac3418aa50e66) (w 0x398c46a88b91226 0x3ba0dfcae50876 0x3a5442d41c79436 0x3c440e381bf05d6)) (q (w 0x6f44c38177130a 0x2504049895115ca 0x5de0af8a168127 0xa0a0dfc5031231) (w 0x1f343908815164a 0x71e2e58db70f9e 0x1eca141c37b03c9 0x337c0c2880904de))) (q (q (w 0xcf43d947338876 0x10ec66f873300ba 0x1f3602e8a468e67 0x106c62b48158b66) (w 0x115c1ce84950822 0xd9c0bb896a9057 0x11f432e882b06ba 0x286c1be825d08f2)) (q (w 0xcf407887b30132 0x27dc4ba8733120e 0x20ae4a0843b15ca 0x25ac0af8bdb0371) (w 0x1ecc44f8cef11de 0x60c415804900ae 0x2b944fb89751e76 0x241c40a88d50582)))))))) (q (q (q (q (q (q (q (w 0x12144a8843b0e66 0x1cce243894100f6 0x116a40ac0b110b5 0x194c3b8482b8992) (w 0x21fe058887e8ee3 0x3262443c4d10a79 0x17a477748b98df6 0x2a402b87e491b7)) (q (w 0x285e066847c93db 0x286e1d783b909c5 0xdc43f2827115b9 0x152c680868f1d66) (w 0x300c78b8f4b0cfa 0xf4c6a542718b16 0x38f21b8c49507ea 0x26b2480c9011772))) (q (q (w 0xb7c18686bb138e 0x24041198349068e 0x352a480c69b0b96 0xcd2515c421082e) (w 0x2c5c4ca4a5d85a6 0x21746a54a818d36 0x2a1e284850310bb 0x1f92552cb3b0dd5)) (q (w 0x4646a44ad99b86 0x1a6c4ca8115103a 0x35c06687e495bb 0x2c4e77d8c2495cb) (w 0x217258bc22f03d5 0x217648e8b751dca 0x107e20a841f1a95 0x2c6607280df0fc9)))) (q (q (q (w 0x22ca543ca870a7d 0x8f441648b38b96 0x1014260862f1456 0x3abc27385410a7e) (w 0x120c46e88eb17fe 0x200c3f787fb138a 0x23b447285970d2e 0x348a58fc463178e)) (q (w 0x118c5e388ed167a 0x1fec4e286470bf2 0x22ec2cb8e630d2e 0x172452f8ac0964b) (w 0x26a458f8423164a 0x398c2cb86970ffa 0x2f1c47688e51176 0x81c58b4a5f88c6))) (q (q (w 0x108c16986510c9e 0x221412a83470692 0x2dcc7734b1794be 0x238c02e80f306ce) (w 0x2f1c47688e51202 0x23ac24188dd08c6 0x5e2480ca5f162e 0x7440e783670496)) (q (w 0x1f9402180410742 0x10602e80f31c82 0xd3a52fc48311ba 0x15c42b98799059a) (w 0x17242e985610a8a 0xb3419c8bc4859b 0x238c341869b06ce 0x11a43a887a51166))))) (q (q (q (q (w 0x1fbc6108eaf09f2 0x200c1e38a55138a 0x75461587fd0ff6 0x237452f88bb1cc6) (w 0x23ac5ff8f4b0906 0x23b434d89010e0e 0x239c46c8463178e 0x2c3a166c52d11ca)) (q (w 0x112a19cc69301c6 0x165c46f894b06da 0x398c0ea87fb14aa 0x79a1a7c8631176) (w 0xdb42bb817b199a 0x235c22580e30d26 0x165c46f8863069e 0x3abc2738a5517fe))) (q (q (w 0x398c0ea87fb138a 0x79e47588e51176 0x1c2450f8cb31789 0xc6c18984f709fa) (w 0x27143f78eaf03ce 0x1fec40183c71352 0x1a6c0ea8c2b0ffa 0x398c16688e711b2)) (q (w 0x2ffc47288bb0b2e 0x6f447641e791d6 0x79e16688df03ce 0xd3e32382490c45) (w 0x1ae42e484231b62 0x26a45438b75094a 0x1b5c34d86970ffa 0x1c1c45d85971cc6)))) (q (q (q (w 0x239416688df03ce 0xbdc441865088d3 0x19f40888ee5082a 0x1c1c23488ed13aa) (w 0x22142a781e70c4a 0x33c41898eec8223 0x2f941f689e1021e 0x30ac69189d9041a)) (q (w 0x107c2fc86230916 0x175c3288649082a 0x1af435d85c90baa 0x1b5c47388d905be) (w 0x1ff44d4869b0a5a 0x1a5c3fd89c514aa 0x36e20f3c8e511da 0xd141868eb109ce))) (q (q (w 0x238c0f385970e0e 0x237c0de88ed0e0e 0x165c0888e63059a 0x1d120f3c8e51176) (w 0x22143498ea104da 0x181c015879088d3 0x33a44088c130a92 0x11a446b81830b06)) (q (w 0x9241288b4d058a 0x1d2452a81e70466 0x221434b88070ff6 0x398c16688df11ce) (w 0x238c47288bb0b2e 0x17c46b402b8222 0x22cc52a88ed112e 0xac47586970ff6)))))) (q (q (q (q (q (w 0x398c2cb811111c6 0x1e42015c8e51176 0x20b416284090b9e 0x94c504862f0c5a) (w 0x44647388850466 0x326a0f3cdeb1175 0x39642a042c58b1a 0x11a63ef83408813)) (q (w 0x93a1a7c34f0ca1 0x2382123ca6d048e 0x2384211824f825e 0x120c46f88ef090e) (w 0x15de20d8d5e8a8b 0x160e1248af71105 0x21fc26880b1133d 0x121447045cf932e))) (q (q (w 0x1a0c5558d4a8ea3 0x173634785cc8f23 0xe6a07bc5e101ed 0x1e96642837b06e2) (w 0xdc402c8eb708f1 0xef202cc39b0742 0x221420d8d4b19de 0x219c02c837d1cd2)) (q (w 0x22ec3c78367055e 0x1e944728f4b0b2e 0x1662c5836710ce 0x3d143d2cae513ed) (w 0x218a02cc43b00b2 0xe5c22c4883932a 0x24067418862912f 0xdc44cbcae508f1)))) (q (q (q (w 0x2f1a4cfc3f3178e 0x121c46e49d5837a 0x3b944708f7314bf 0x1a4c6b7499f933e) (w 0x2aae24388e094db 0x1bf46eb4b1791ba 0x390405b8b14963f 0x352c78b84c500ba)) (q (w 0x2c5c1e9840f0846 0x13042078d4a962f 0x1d4458b8b2587a6 0x2c5e58b805911be) (w 0xd9c341854b12f9 0x2cf62c58c031677 0xdc44428b9d132d 0x2a41de4b4387a6))) (q (q (w 0x2b94587865d08ba 0xdc4442837d0712 0x23744cb8b430876 0xdc4242848711be) (w 0x2d0c59288e09687 0x2dce5728bb4964b 0x1ebc34b819111c5 0x2d6448c8c2711de)) (q (w 0x2dcc1c4838f15ca 0x352c26284971086 0x237c6dc840f11d6 0x14e459288dd0906) (w 0x239c46c8b4311c2 0x267c47683d306e2 0x26bc4d04371962e 0x125e1fb83f3071f))))) (q (q (q (q (w 0x14e627384f31201 0x2ffc3d7c5ab0745 0x1fbc45d862b00ba 0x14d457587bd047a) (w 0x50e312840b0286 0xe74572845301e1 0xdc402c81431512 0x102c54a41438a72)) (q (w 0x8cc0e888ba8f7b 0x32945318b2102f6 0x239420288eb17fe 0x1f1c40c88ec9203) (w 0x81432485590e06 0x74c311815702f2 0x238c47285470326 0x60c424419391de))) (q (q (w 0x9540c947c797e6 0xc6448087c71176 0x1f946a5851710c6 0xd8c1cb839500b2) (w 0x23bc46b80a906ba 0x1a2c349845b08ae 0x239427383f50cba 0x238c4fb847908fa)) (q (w 0x10ec1b8886715ca 0x55c08881c88327 0x1f543f785591136 0x5ec0c381890f92) (w 0x329440e881f1042 0x16cc4758bff1b12 0x64c1ce83a306ba 0x151c02c846300ba)))) (q (q (q (w 0x11cc088c8e311ca 0xbc69643958632 0xe846638a46805f 0x2f1c1bd805d0ff2) (w 0x9c42c58f150b0e 0x1c0c1954473978e 0x1c0c57b814a8657 0x11ce2398f448ab3)) (q (w 0x1aac1b88f991a95 0x160c2ac85770ca2 0x177c2c588850e06 0x9c65e3827108e6) (w 0x11ce28b851d1a95 0x2aaa2acc7030b05 0x219c46e8d4b081e 0x2ffa2c1cbc706e2))) (q (q (w 0x2c4a2c3c5f9191a 0x34c07946ab8d16 0x1be43458efc9033 0x24060de88e09093) (w 0xe724cfc9d51555 0x2374157836713da 0x160c5e38375133e 0x1aaa2c1c3af0772)) (q (w 0x391c52f46ab8df2 0x2f1c7b98866948f 0x2754470858314be 0x19e415384808b07) (w 0x298e1b68570854f 0x152c2d1822b0b09 0x1874310868f06f6 0x187602b839c8b0b))))))) (q (q (q (q (q (q (w 0x2f1c310c43b14bd 0x11e2480cbc71202 0x50a52fc0d308e6 0x3a5c34c8a35094a) (w 0x311461486e10c06 0x160c47188d90dce 0x210c4ea88e10c4a 0x50e18c8bc71c92)) (q (w 0x22ec02e87af0221 0x207c52686970582 0x297c43183190286 0x121c46e8a190326) (w 0x23842c182710a72 0xf944428b9d13aa 0x2f1c6a58c4f11de 0x1a4c3cb41439202))) (q (q (w 0x352c0a188d70dcf 0x3e120a1c901178e 0x121c35488dd1432 0x23842c186250286) (w 0x291c5e3414393aa 0x50e0a189d511c2 0xc641ca8b211175 0x11e423e869311ae)) (q (w 0x1e9457288e517fe 0x18942c188e3178e 0x1be447784f31202 0x238424388dd0286) (w 0x2a43f2414393aa 0x3dcc3cbc63f072b 0x23740a1837506fa 0x27544708bc7090e)))) (q (q (q (w 0x18fc4f680f28287 0x121c46e8f7301a6 0x27544708bc706ea 0x297a3d7c14310c6) (w 0x27544708bc7148e 0x50e3d7814310c6 0x321a1a6c3af0699 0x1e5c46e47af8d16)) (q (w 0x23723cbcbc7090e 0xdd424387971ee6 0x2382480cbc706fa 0x240648089ed93aa) (w 0x23740a1854511d5 0xf5c6c2839c9433 0x34c423b8d4b0886 0x2f1c3458901110a))) (q (q (w 0x17945ec4a4786e2 0x8bc4808885148e 0x1a9c5e387af1872 0x23bc0a188eb0dea) (w 0x2eb47238a188f5f 0x1ebe5e388ef0f5e 0x28663e381111175 0x235c45d83190f8d)) (q (w 0x3c6c4728cdf0b66 0x64c3d2879710c6 0x391c7b98a5f0a72 0x2f1c24388dd0876) (w 0x24040a188eb04e2 0x265a29cc9ed0f5e 0x2f1a3cbcbc71202 0x3442373c5390dce))))) (q (q (q (q (w 0x1f1c45d85b30222 0xebc480827111ca 0x139c0a188eb0822 0x160c37388d70632) (w 0x1474431851b11de 0x4465e385390f2e 0x1a3c2d38bb319ed 0x10445e388850222)) (q (w 0x18840a188eb0a72 0x1732088cbc713da 0xc1c37041438b42 0x3d45728a7a84e3) (w 0x237a183c05501e6 0x19dc4f24539890a 0x13ec56e45839336 0x1736252858311de))) (q (q (w 0x3c22310c4fb1501 0x1884477858306e2 0x1042d888e30b9a 0x23b45cc8a8511d6) (w 0x237c24188dd178e 0x235c76e88630086 0x14e447080f30262 0x10602a83071b1e)) (q (w 0xc1e2a083710a7d 0x21624780850871 0xada21cc68b1695 0x123e349826f01be) (w 0x11cc43183191431 0xd9c1b1858b11de 0xe7478d868b09ce 0x64c472847d08f2)))) (q (q (q (w 0x235c02b87a501ae 0x64e21d8cdf06fa 0x174239c33d0fc9 0x139c7588bf31176) (w 0x14e608888ed00b2 0x13cc1c9802b11c1 0x22ec57287c708f2 0x3214472847300ba)) (q (w 0xc6414c80590a72 0x11ce37f83068727 0x197471445398a16 0x15d41b68a1714be) (w 0x238c3fd854714aa 0x33bc05481830d2e 0x22ec3f288e517e6 0x218c0c9805d13ee))) (q (q (w 0x235c02c8ae50876 0x1fec2a38b8e8aeb 0x1a2c34b88e308fa 0x23bc5f98cef0306) (w 0xe4c45d87e511ca 0x15d40c9805d13ee 0x235c02c8ae50876 0x164137880880b3)) (q (w 0x64c02e89f70fca 0x2b940798ae50876 0x3e7c665894a80b3 0xe4e2668d4a8327) (w 0x352a2bac8ad0945 0x4922c1c5030a12 0x1ab468a41258992 0x188637e8ca68b9b)))))) (q (q (q (q (q (w 0x2a9a33bc6f51a4d 0x1a9c3768bd9045e 0xe4e26083928dcf 0x1bd63e489a9196d) (w 0x1e5e5e28af51d15 0x1b04329802f1461 0x1c844d48a550d7a 0x1ff43fd809b0ee6)) (q (w 0x164c34b8b5d100e 0x1e9617582bf04ba 0x1ebe06a80cb0f45 0x33221f1c8e907c5) (w 0x11e433c836d17d2 0xf6a456c0e308f6 0x2b5a474c69106fe 0x24060b88563040e))) (q (q (w 0x67c3c5822f0575 0xb4c51d422f8d22 0xb4c04a8bbc85a7 0x2ef204ac685011e) (w 0xb6416e8a3b0112 0x152c34880950cf6 0x7aa04ac68504ce 0x1a142a5819f1202)) (q (w 0xada0cfc0950022 0x1a440cf82670112 0x158c103829485a7 0x7aa14ac68502e2) (w 0x1604169829514ea 0x1a440088095033e 0x22c204ac2670a96 0x67e0a780b5183a)))) (q (q (q (w 0x1a440d18b511235 0x1eea169c2670a96 0x25416987a30906 0x2d455088b085a7) (w 0x15fc0d1835685b3 0xb6404a854b0b02 0x1ed216ec69105a6 0x11442b3478b8282)) (q (w 0xcc433d8171052a 0x8bc15d8b530dca 0x1e2c0d1891b0086 0x25434282670a96) (w 0xb7434882d305b2 0x158431a839a845f 0x8bc474836706ae 0x152c16982d905ba))) (q (q (w 0xf6a117c0950d0a 0x61214ac691070a 0x2543488b8506b2 0xdec2a5822f052a) (w 0x2d44584095845e 0x99c7788eea845f 0x2542d0822f0af6 0x29d454542bb8d22)) (q (w 0x28ec57782f31302 0x8bc34282670d22 0xb4e15d80950b42 0x2b8a16ec4d90da5) (w 0xcc63428ea11302 0xcc21c2c0d5177d 0x8bc1338def14ea 0x68c2c480950b42))))) (q (q (q (q (w 0xaee15d854b0d22 0x1a445de8b830661 0xf6e04a85a1045e 0xaec1ed80890f15) (w 0x25604a85a105a6 0x1dda15dc329067d 0x3642169c42f0956 0x1ac21edc4c1099a)) (q (w 0x169c1d0442f84da 0x11461ab83550f16 0x347c17f814b0e25 0x1c1478044ab8e02) (w 0x17c4478457b85fe 0x1a5c6de82a08cf7 0x32b445246e58632 0x2d4458815500e6))) (q (q (w 0x121409b8a0a8e27 0x25bc38988990906 0x16b408541378dae 0x22c40aa814f0bbe) (w 0x110c3f240b5816a 0x264c10e8d228217 0x87612e8aa882ab 0x1482389cf371e39)) (q (w 0x133c7af45218dfa 0x1ed626789b68eef 0x1b52458c5f3045d 0x143419c46d581b2) (w 0x1fce28287f28673 0x3c62474c3251489 0xaf477b419f833e 0x24063838d1e91e3)))) (q (q (q (w 0x24aa414c5b11051 0x1104172491b8d5a 0x15de2d6857685cb 0x125a495c443142d) (w 0x19fc16e44978a36 0xcc6192833085bb 0x1ca20a5c7030295 0x135c7b64729857a)) (q (w 0x265e3438c5489af 0x1772143c68d050d 0x35c2e045dd8b72 0x113606a844c8b83) (w 0x10da1c7c51b071d 0x1c0c17b443784ba 0x16ee41485ba85ef 0x2af2385c7070e15))) (q (q (w 0x5445d949b78782 0x17d60d685f493db 0x1aba0bbc59102ed 0x16447ab46af8d06) (w 0x1d9e2c88766942f 0x1f1a0c8c5990321 0x322402747c78b2e 0x286602e83a2809f)) (q (w 0x28c64b9858f12d1 0x3b3a07bc36501ed 0x283a51dc6fb0d5a 0x1c1c522c1df092a) (w 0x297e1d784e4948f 0x293a45ccb651171 0x3f44554a6b94d6 0x7bc7454a7b81fe))))))))) (q (q (q (q (q (q (q (q (w 0x12f425f8ac0950b 0x1edc1d6869b0e12 0xbb467844bd8e9a 0x26da176cac11d16) (w 0xa0c0a18c1506ca 0x230a0a1c6250ada 0xc7a25fc9370b2e 0x255218fc35706b2)) (q (w 0x1af23dbc9531576 0x24d2545c69d091a 0x2a864a28a958906 0x6d2554c69b1619) (w 0x1c1c5064aab9916 0x2b5e2738d1c957b 0x2b7606680d70f89 0xb2616482c70539))) (q (q (w 0x1a3c2a585a313e9 0x6c00b86a493eb 0x1d0c55981b90cae 0x57c2a3825d0306) (w 0x120c01189368037 0x234c01188c295c7 0x2bbe28c8f2e95d7 0x1502445c5071115)) (q (w 0x17b257ac53f07a6 0x297c2954b1382c2 0x1f5e3eb843694bf 0x268a516c9791459) (w 0x201c3fd877314aa 0x2c5e64f8b9c9347 0x2c8607f84c50945 0x2c9621e84c10ef1)))) (q (q (q (w 0x5bc5ee8a090395 0x2d2e05387a69687 0x2d46065826f0119 0x4da5a9cbe50e45) (w 0x1bf45fe85af0bc6 0xd7c32b45af84aa 0x2a94737825886bf 0xca41a3834303f6)) (q (w 0x1ab428c86ec96b3 0x2f606580bc96e7 0x2e162418dbb127d 0x24125c7c48512b9) (w 0x34a43d340bd817a 0x2e14241893f113e 0x2acc7c089f2970b 0x1bf464c4b9f857e))) (q (q (w 0x35c06687a69757 0x2eb45c2894e975b 0x3baa5c2c0b301de 0x33fa5d9c267014e) (w 0x198c14b4bb98cbe 0x29fe1338a7e852f 0x24fc2418e2f129d 0x2e1c0f44bbd970a)) (q (w 0x2d2c241894f01ea 0x7a65c2893f177a 0xe8a4d9c3191365 0x151c6e54b4b86f2) (w 0x88c12c4b858b1e 0x1c141dd83430fea 0x2ef660884ab05fe 0x30ac3fe862715fd))))) (q (q (q (q (w 0x1a6c4628e6303aa 0x1eb45404aff92a2 0x2bfc75f89450266 0x254418c84051132) (w 0x1eb62d68f088267 0x4cc4a68707141e 0x162c5de894f0976 0x10c47b83a3073a)) (q (w 0x250c0798dc314fa 0x2bc42684051132 0x1eec02b80b31262 0x2c407a4133814e) (w 0x1a5c731875095ff 0xbbc07d82d28ea3 0xf0c2eb860716aa 0x2b0435e8d230b8a))) (q (q (w 0xc1c25284e70b06 0x16434d88dd150e 0x1ff44d488d911ce 0x3ee38387fb138a) (w 0x149429d83750725 0x1514345850b11ba 0x2dc443180fb11de 0x169c472811111da)) (q (w 0x10ca07dc7070846 0x1afc2ea8b55166a 0x1a6c5608d2302aa 0x31e41f2850f11de) (w 0x12941c984e7136a 0x283c1838d9f1086 0x3ec46f8921146e 0x23b446c88e70e0e)))) (q (q (q (w 0x16cc45d858b0222 0x29342d388e50a8e 0x1fec4e287fd1352 0x237402c88de81f7) (w 0x15220aac487090a 0x3cc418342d394aa 0x2382219c6fb0cc2 0x1bec6e4447388e6)) (q (w 0x14ee0aa88e08a4b 0x23b22a2c1ad1cc6 0x267c47646bf93aa 0x275602c88dc933f) (w 0x267e4768bc7133e 0x1dc43c3c74d0f0d 0x2c3436081610d3a 0x1f242e5859b1836))) (q (q (w 0x1da417747719352 0x221a59acc6f0322 0x239c0c88843084a 0x139c47088dd11b2) (w 0x20b42a2899f03aa 0x12945604887847a 0x11cc29e88ef16ab 0x14bc3b84bbd91c2)) (q (w 0x236447384e7177a 0x26a459384050b96 0x14be2cd87c9133e 0x26a459384830ee1) (w 0x15723b8c59b0f92 0x21fc0ad8bbd86ba 0x3b2c3b4884305de 0x266c4778c6f0322)))))) (q (q (q (q (q (w 0x5544708771094a 0x18c41f584050a5e 0x26a44e287ef0d8a 0x1ff43fd88030f92) (w 0x118c241892103aa 0x15142cd88d911ce 0x39421f5c99f0b96 0xc643a483ad031e)) (q (w 0x218c4038cf302b6 0x14340ea82c705de 0x1a6c6378eb11636 0x238412788ef0a7a) (w 0x129425d84af0972 0x15142cd88d911ce 0x16446e85cb0e72 0x63e4cf83eb11be))) (q (q (w 0x2aa44778155049d 0xfac46f899f031e 0x29340ea418f880a 0x63e2a2818f1026) (w 0x23ba297c59b0e3d 0x14f425289a91552 0x1ff40aa88e1049e 0x10140c784e703aa)) (q (w 0xfac46f852f0c62 0x267c2e585450b36 0x1da45728ad6831f 0x27141658c6f1dda) (w 0x1fec67981911352 0x23bc34d81d50ffa 0x236447388850a72 0x267c47285cb0a8a)))) (q (q (q (w 0x24840c7823b046e 0xb2e29d859b0892 0x209c46b80bf053d 0x23bc34f82df0576) (w 0x21543608161035e 0x239c60d8ac1161a 0x8cc2e5859b11b2 0x26a44038773031e)) (q (w 0x16446f81d50ffa 0x15144cf82cb11ba 0x27942828a2a82c3 0x221c59a42bb9336) (w 0x55447082bb11de 0x26a44e28161094a 0xb2c0ea87fd0ff6 0x8f411b823b105a))) (q (q (w 0x151446c88e7031e 0xaec29d4161933e 0x75445988ef094a 0x63e4cf81610a8a) (w 0x8de2e58fa30d89 0x2a240d786c70741 0x1a7c7448b270c62 0x1dc0c78b0d0d3a)) (q (w 0x6b42da859b11b2 0xd74312854f0ada 0x36dc0ad89a9170a 0x200c3f782370b96) (w 0x1ff43e487fb14aa 0x267c0b0854503aa 0x14e401c822c80ef 0x1014239839b074a))))) (q (q (q (q (w 0x8f46c0863111c2 0x1fbc4778077105a 0x2e1440188b306ba 0x6b42a785b503aa) (w 0x172c2a2859b0c4a 0xe60b0856d133e 0x3cc72080430f15 0x1e3439c8c9480ef)) (q (w 0x5861e28753143e 0x63e2ff817f0ae5 0x1d120d7c03911c5 0x184c527422d94ea) (w 0x1efc6904237875e 0xdf402d89908477 0x2dfc15a42bb88f2 0x1f9468e826f09ce))) (q (q (w 0x23bc3488885089a 0x1fec4e282cb81b2 0x398c0a188eb03aa 0x238402f88ed035a) (w 0x14be0d187e487d7 0xc9c5f882b10152 0x2a456c454581a2 0x120c46e813101de)) (q (w 0x1fda1f5c3eb11be 0x1c1c1a382510262 0x23844428bc1061a 0x15ce02c88df11de) (w 0x23ac2b9854510c5 0x1fec4e288e30072 0x398c1f58f150d2e 0x238402f88ed035a)))) (q (q (q (w 0x151416589208a8b 0x3c5434b87fb138a 0x398c02f88ed07d6 0xb2e0aa81ad11c2) (w 0x22ec1f5c8851485 0xfaa165c1310596 0x22142bc43eb8262 0x23ac37e82870596)) (q (w 0x22ec16588850072 0x1bfc48d454587d6 0x15841ee897c8ae7 0x248434183670d5e) (w 0x22142d18287178e 0x238c2a583eb0596 0x15f437943eb8a8a 0x9bc29745458902))) (q (q (w 0x2c64165808d1bd2 0x1c47742cb87d6 0x14be6758a6c87d7 0x240445d457d8652) (w 0x166e16588e50b2e 0x3cc1a381c10561 0xb320e0c32701a2 0xb2c34688ef0b5a)) (q (w 0x554470869311be 0x166c07d87508bff 0xb2c34688ef059a 0x554470869311be) (w 0xb342d985ff11c6 0x1a4c34688df11de 0x17fe0aa88e10596 0xb2c2d982cd07d5))))))) (q (q (q (q (q (q (w 0x24821f5c15511c2 0x55447084630866 0x3ec2d688e28c27 0x1a5c30988ef059a) (w 0x166c16583eb1cc6 0x360a07dc15511c2 0x3bc07987e5011e 0x237c2ff80d9089a)) (q (w 0x172456f408f81f6 0x12ec35e86b905be 0xac12a8ddf1086 0x1a6c38382cb110a) (w 0x554470805f11da 0x3ec46f805911ba 0x1fec4e287fd1352 0x23842cd8697011e))) (q (q (w 0x2404731402b82aa 0x554470802b011f 0x246c20f824e8057 0x3ec46f802b11de) (w 0xae0aa88e10e0e 0x2f940fd861f179d 0x11cc1a183470a1e 0x1a3419486ff1762)) (q (w 0x238402f82cb110a 0x2d6207dc1550056 0x91e37f8d99048e 0x143c6a583931bb5) (w 0xb5a127c6ff060e 0x18b2166cd4b0726 0xc6c3848a1f150a 0x218c27b84fd0626)))) (q (q (q (w 0x26b41e3830d115a 0x2364473869b17fe 0x23ac02f88ed11ca 0x1a4c165802b1e96) (w 0x1ff44d4815511c2 0x1fbc3fd89c514aa 0x23ba16bc4e71006 0x248416b80fb81f6)) (q (w 0xac7a586970892 0x3abc07d42d78596 0x1a5c3fd89c505ae 0x23ac02f88ed11ca) (w 0x2384165802b1e96 0x1cb449040fb82aa 0x238407d8e630892 0xb5e4ea80fb82aa))) (q (q (w 0x22ec098c1311bd5 0x23ac3bc88e30072 0xfae07d88dd0056 0x3a84127879711dd) (w 0x26a43f785c90bde 0x238c3fe880307c6 0x22ec73180390d2e 0x17c47688e5110a)) (q (w 0xb2c0158f4b11d6 0xd8c20c86750cc6 0xe4c1f5843d1a96 0x3ec46e815511c2) (w 0x139c75743e38262 0x2394127853d11de 0x23ac02f88ed0596 0xee407d88dd0056))))) (q (q (q (q (w 0x55447083e3081e 0x6d400c816887d7 0x1cdc63e82150376 0x174c63c874d143e) (w 0x26b45608843078e 0x134434d8bff1842 0x93c1f588ef094a 0x1fec3a489a9138a)) (q (w 0xe434b88070ffa 0xf9409888bb1cc6 0xb5c46f83e30772 0x23ac7a580fb11ba) (w 0x238402f88ed0056 0x239446c88e702aa 0x168c70140198596 0xe637e8a728057))) (q (q (w 0x2eaa07dc6fd05e9 0x14ea098c2550b52 0x142c18341558866 0x55446e848311be) (w 0x21720aac53b0df6 0x93e29d8bc70e02 0x2394677888d0fc9 0x14ec34b85971e2a)) (q (w 0x207c5268d1f1176 0x367c46f89b516c6 0xc1c00c88d700b2 0x23bc12788ed0e0e) (w 0xd3a165c53b02aa 0xb5e758858b0506 0xf741eb88630632 0x2dd42c1850d06e2)))) (q (q (q (w 0x237424188df150e 0x139c00c88d70596 0x93c4768707060e 0x23c29d815511de) (w 0xe5458a41558a76 0x237429d8e630082 0x309a127c8df0906 0x93e127853b15ca)) (q (w 0x1bfc4f281fd1741 0x14ec20c83710a76 0x11ca165c53b1336 0x14b416583930a1e) (w 0x14ec46f848311ba 0x14ec477853911de 0xbd61dc85cc8597 0x218c0bd80b90dc9))) (q (q (w 0x235c22583ab08f2 0xb2c127853b0032 0x161c60143078bf2 0x220a1b8c2cb02aa) (w 0x1fec273850d138a 0x235c1b88697060e 0xb2c127853b0032 0xac0d74307933e)) (q (w 0x10641b18cbb1176 0x6be0aa88eb0a76 0x239c0c88a0701dd 0xb2c0aa88eb11b2) (w 0x23740d78ec6872b 0x2d8c431853b0906 0x6446b87fb138a 0xb2c4cf830711be)))))) (q (q (q (q (q (w 0x2374020802a87c7 0x39dc3f240418906 0x3b7424188dd0082 0x1fec4e28b6310c6) (w 0xb2c00c88d70d2e 0xc1c46f824f133e 0xb2405c83948083 0x10143188cb505de)) (q (w 0x2c340c884a50a7a 0x1044718c6f0b96 0x1dcc4d487ef07c6 0x1a5c40387fd1006) (w 0x6446b88d911ce 0x180c4cf869b049e 0x120c0aa88eb0596 0x10629d830711be))) (q (q (w 0x1040d7c1af1679 0xc1c46f848311ba 0x1064cf86b302aa 0x5544cf86b3035d) (w 0x20fc0858a50835f 0x120c46f868f1a02 0x300c2a581af11ba 0x55429d858b1e2e)) (q (w 0x2482085c2cb0dae 0x218c0d7c4490896 0x42c29d8c2b0632 0x1044cf82cb049e) (w 0xbb2164c01911ae 0x30b461084f90ba6 0x16646e805911be 0x26a44e28d230592)))) (q (q (q (w 0x1ff43fd8311062e 0x42c34b8c2b078e 0x235c46c88e70082 0x93c29d852d0032) (w 0x267c34d815511d6 0x239c02c40418596 0x16629d852d11b2 0xc5c188869b078e)) (q (w 0x348c3fe89a91856 0x3d2c34b87fb138a 0x5545ff88eb049e 0x42e00c88d70596) (w 0x30ac18c8863035e 0x235c0208bff1e96 0x554127853b0032 0x281a020c2cb133e))) (q (q (w 0xe2447184590322 0xe4c166853d164a 0xb2c46c88e706ee 0x120c020815511d6) (w 0x1a5c46f89210a76 0xb2c1278eb109ce 0x189c5aa853c835f 0xdec0d742c9880a)) (q (w 0x33bc47141af8082 0xdfc76e87e5072a 0x2482166c04111ba 0x218c166844906f6) (w 0x235c34b81af0632 0x104165824f0032 0x1e4421f87e4835f 0x237c24188dd164a))))) (q (q (q (q (w 0xdc4166c37706fe 0x55429d81af1806 0xdec16641af8082 0x1040aa853b1806) (w 0x23ac02c8d22859b 0x3a6202cc2cb02aa 0xc64431853b110a 0x271402c84491242)) (q (w 0xc5c3fe89a90ff6 0x1a6c1e38c2b0622 0x6446b82cd0d2e 0x55447582cb049e) (w 0x16629d86bf035e 0x2954069894b03cd 0xc643fd892110c6 0x42c61586970892))) (q (q (w 0x6446b811111da 0x2394020836d049e 0x1647a582cb17fe 0x121c4a1401982aa) (w 0x4cc15689448083 0x24041298ebf129a 0x226434b8e6300ae 0x24c425d80a70f76)) (q (w 0x1b5c057884d0166 0xe8a02cc2330a5a 0xdfc2d1805717c6 0x17ec38489470916) (w 0x42e48686010c06 0x3cc752803b0241 0x139c202813300a2 0x251408586dd0c5e)))) (q (q (q (w 0x1eec48689490322 0x14b434d86d7014e 0x1fbc3fd89c50466 0x1ff44d48ac11006) (w 0x2cc49884bb00b2 0x77a01dc0af109a 0x21b447b899509ce 0x44644c870b13be)) (q (w 0x44463c803b1299 0x1ff43fd89a9138a 0x2cc49884bb00b2 0x2b8201dc0af109a) (w 0x2b0435e810b05be 0x1ff40c889a9128a 0x24c425d890d1292 0x39c44a340598d36))) (q (q (w 0x370c5348a7d11ee 0x42e34b8e63184e 0x1ff402c89a918f1 0x29c3dd803b0216) (w 0x213405989310976 0x66c5a14059815e 0x16644628947128a 0x22642c5859f0b26)) (q (w 0x25144518e628217 0x2aa434b85c905be 0x26a45268ac10d7a 0x1a6c02c881d103e) (w 0x24c4057884d0976 0x29c3dd810b0166 0x1ac028807880b3 0x336c0328259082e)))))))) (q (q (q (q (q (q (w 0x1fd426984c30446 0xeec51c8c110686 0x7a434082ff0e0a 0x2bc44c862500b2) (w 0x2d32028c0a70f76 0x251a02cc559169e 0xec4628597111a 0x1af416f8349157a)) (q (w 0x1a6c088881d1352 0x1c1c25581e90976 0x213444c8051129a 0x24c405387bb015e) (w 0x1a0402c403b8166 0xd24028c25505fe 0x226417f870300b3 0x26043bd8dcc80cb))) (q (q (w 0x263a035c899141a 0x1ae03587071b76 0x263c0598e43131d 0x398c0ea40798cd6) (w 0x336a088c8c50217 0x27c41d083d507e6 0xd9c341878f0b62 0x1dcc3a48aaa8267)) (q (w 0x143c5b7415582fa 0x79e17b86cc835f 0xd1c599863908d9 0xbc2127c3290d1a) (w 0x2bc41cc42598ab2 0xb2e5b682ad8fe6 0x7f41ea87f319b5 0xb3626786f70a86)))) (q (q (q (w 0x388a176c8b70031 0x2afc2bb42ef813e 0x168437142f79dc6 0xc1e344860d0a96) (w 0xdc61a387df1035 0x13041c9c50513c9 0xf8e4c08018872b 0x22e2032c0650031)) (q (w 0x251a1f5c4230b4e 0x108c75c44178306 0x130c2698cda883f 0x11b617f80188867) (w 0x336a239c3cd15a5 0x191a29cc5050a1e 0x10540fe83ff155a 0xb9416d800e8a77))) (q (q (w 0x1a2435686ec85b7 0x12c6258893e8b07 0x2c222c3c0231529 0x3b142ec459b8992) (w 0x264c36f83f1143e 0x17362e5882e87e3 0x17666b180c90f15 0x17be4a78483127d)) (q (w 0x341202cc2ff00b1 0xbd22ffc18b1a7a 0xd7c0bb46138a2a 0x2aea1afc25d1956) (w 0xbac5ae461f86ba 0x18e62838b208c4f 0x3f4587866d1861 0x31a43c580dd0156))))) (q (q (q (q (w 0x61c629821e8157 0x85e18b82170c0e 0x87e01184831279 0x1ab428a84451445) (w 0x1c4c00d8966888b 0xafc70482af11a2 0x3e2a323ccbf12e2 0x1a7606986471ac2)) (q (w 0x2c427780b90c8d 0x2a6441188570ee6 0x21e418c84f3134e 0x24f4242894d0d3a) (w 0x1ff234ec983090e 0x1e2a35cc69714a6 0x1b1606686bf81ae 0x2d5c46884b70d71))) (q (q (w 0xabc704885712ce 0xdf45ce8f8b151e 0x32fc4df847d0a2a 0x1a2c4c1822f0d8a) (w 0x382446846b98876 0x1ae615f86b88d8f 0x1ae437bc4851299 0x1a744c28487127a)) (q (w 0x1adc7bd84588d3b 0xf9468246b7894a 0x13a443c82710b36 0x1ae64928977134e) (w 0x1c7e2428dcf1299 0x49c24f8c850ded 0x261438f80711a0a 0x306c35a85d50d72)))) (q (q (q (w 0x1d9c3f389710d6e 0x29544e287530eaa 0x1a5c40387fb02aa 0x25dc2a78d7102be) (w 0xb8c16f825d057e 0x2c544688a8f05d2 0x1a7417588570162 0x1bda038c7c91306)) (q (w 0x1c46fc46b5855e 0x2c5435a89671ae2 0xbac42b82bf0162 0x24f2038c9830d3a) (w 0x1e2a038c071090e 0x1a763fc837b0c3a 0x1ff43e48abb0d8d 0x259c5ab835d0d2e))) (q (q (w 0x32fc4b882af1646 0xbe45ae46b58d8a 0x114c4b38b57170a 0x19fc15f835d06ce) (w 0x341217cc09912e2 0xbe47c4839d07ea 0x15c1be84790b8e 0x1b1465f86b51f16)) (q (w 0x121c49e867f1c8e 0xbe610f894d057e 0x114e34585151231 0x3412038c2f900e1) (w 0x1a2c66284190c26 0x1d8217cc95b025e 0x24f442b82ef05d6 0x1ad625284c1098a)))))) (w 0xbbc17584bb0ec1 0x14f41c880768d73 0x6f44c185030d6a 0x723))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,231979223440663917566649083371293077455485437705601028),(2,2531914614652254937633266160316485114300921305664575389700),(3,140203907276969),(4,1805979735667294212),(7,119860593524871),(9,119860593524883),(10,85771705958428),(12,1474612),(13,2576123542325499870564838168502313),(17,16980287575),(20,419245490366227132103114929496340761387014),(21,1040457422299627688),(23,7261870192367526728186649626689543),(24,886463599641382996314285588558),(28,140203907334313),(29,8301998703005358088278),(30,927845989125062799),(31,9408663730893022838934),(32,123159664312405),(35,122060220252295),(39,520010609877152226476819235011253307211807),(40,1139543209024037026),(41,1085495066833854599),(44,1153060609002479778),(47,16980385975),(48,1080995317645107374),(50,1139543211237883956),(51,389300641935232441916208542080267184160785),(52,100616589467688),(53,1085485170088550486),(54,1491011),(55,999912927401312391),(56,1080925489730084917),(57,1335399),(58,122607224676495),(59,16107757704),(60,1112515017076031669),(61,139649050722388),(65,3099179117818564100100),(66,2150170652589545835751205056823317),(67,13208949690512576405571),(70,140200014921878),(71,16175079481),(73,1144038011685552212),(74,127008962437301),(85,8855437072709656502429),(86,1103508366972870824),(90,16980418723),(94,138548599554102),(95,14647106643980540108804),(98,93694961005834405560000519),(109,959367336615452819),(112,15385134050509878386741),(123,1099010815733571789),(125,1148550407473348765),(130,132506252443856),(131,123709487833223),(133,1693477166224646185),(134,995397782834733202),(136,13872964971004760563798),(138,2576175538829464527169595507990557),(139,402943173672859391873706630938115130556425),(141,9408911461862038347942),(142,1148557008704086178),(143,67103315804720627518144646),(144,8154397711225463095432),(146,8080633258427125235852),(151,140202833797328),(152,1148550411634475177),(153,567044850345256696019122454614),(154,11274756136),(155,17114325164),(158,1026938374059794518),(160,9798991985),(161,1085494519159070935),(162,13245334269153927553118),(163,218259904036963),(164,140204712960173),(165,1139543212245352610),(166,1031441426749825045),(169,1139511321978617990),(170,1072087508158732360147104243748),(176,4237311746851006945207732484035279731477020676),(179,419244492735331102007930362238493387800582),(180,10773389486384832880644),(185,98967590600869),(186,125355869667493),(187,255046175978743030759926603796),(188,125356406571173),(194,127008023134391),(197,9408920465212465315952),(198,17614340000011127101951973209923690502),(199,108203030288100962167283753),(200,933445177628144475216412164125),(201,562205957467291201811266284452632578154537),(202,9445881516150992003248),(206,2576145825548512402415424417226790),(207,1139537714687156393),(208,5152341178370962201361577613508743),(210,819750800968704134),(211,1657456611449176144),(212,1035923583082487942),(213,1035927981531652230),(215,1153061708514468047),(216,15099961385),(217,1008906931979468896),(219,1130538759152394390),(222,16980386007),(223,1108009218089869462),(224,140752924893343),(225,37480611392548597035008028),(226,126454777135238),(227,309519165776233357734404456468),(234,206715769782313),(235,1148541614467727558),(239,16175079646),(240,1013431426489106595),(241,1013423726283423879),(242,1085494518890414276),(243,5192923331761572853469155495108770),(244,16912916604),(245,102266259734690),(249,37480611392548597034950684),(250,93091309770781282659614765),(254,140752589652175),(255,1884323),(260,210023767433310),(265,886396201694690895436865437737),(267,8620969961438410917737639629439023),(269,120960574922900),(270,314473645684224953690861387807),(271,139104327958615),(272,77380144826425120776323206),(276,92369648279592),(278,74357756485899307592335528),(279,1966243),(280,131957436235919),(283,633902378433359641576700772559),(285,15828247720897538654240),(288,33853833920188962826453008),(291,77078097879504492896207005),(295,5192928280801130270410691673776290),(300,1139543212245655714),(306,11437373169657520111635),(312,945896811412547764048678862926),(313,13208422760010325221414),(321,1085494518890553540),(323,9408924972660920082594),(324,574474002033395896488501248134),(325,114361021636750),(326,103366241058964),(330,8560329705974398378119),(331,116010624778388),(337,1720444884026351671),(338,3837193013549355737107),(339,74357129229051205103542439),(340,105014636109975),(341,126458065109079),(342,77380661434348274198413516),(343,125908511531156),(344,104465886920854),(345,93092785694954764145934377),(348,1107989974220185750),(349,8191322731717904744593),(354,13134590746619634556996),(356,940902440125168726421189550161),(357,9445881522747592065236),(358,77380661434348274198421590),(359,881482220727887451853708238889),(360,130870721258093759498174490),(361,1860043277731414054),(363,191585146634289795744831930915938785113595341414318136),(364,15369674915),(365,9076811512392852275335),(366,9335178530960543686844),(370,1108009218089869447),(374,140203907104820),(375,11363757346091440709661),(376,1139543212245655728),(378,77380661402831324217852123),(379,6004227140827238724051403456978982),(380,77077876473534116092837984),(387,77077913371533558110601384),(388,633901773527669423098173825172),(399,968362990125498422),(400,105014904504479),(405,1139548160853319900),(408,1031429330310701218),(412,1013428127954034847),(413,11437445230550093045801),(414,118211795378312),(421,67),(422,1144037465621373086),(423,633902075796053850299794325710),(425,99515802632276),(426,108312768168070),(427,109412279795846),(428,116009349562502),(429,15234908294),(431,255046176605932330365764313108),(432,1459212463857246212),(436,1031444175731146949),(437,125358554316997),(439,9003002016997143978134),(440,633899657944387576350782062754),(441,1468220762757849094),(449,122060220784775),(450,127005875388551),(451,1035945575865442438),(453,9445881521099197178046),(455,9445881514500583710918),(456,4868335444090700943007090909569077),(457,140202833838299),(458,140202833830101),(460,981902380739707084),(463,70126110207823587592159368),(469,8781690632659889864870),(470,15053020595190753755202),(472,112710814679174),(474,9445872513900546457788),(475,113810326306950),(477,139103321890992),(478,120407396073606),(479,421971238626495623837783361260723659489286),(480,119860593524899),(483,113945870734198511432958029),(485,76775681921134051743604901),(493,8302030245798761267240),(496,567642167764620583013916529563527876517924),(497,103915527094324),(499,13577312604388730724423),(501,1148550411634614434),(503,11363757331797856657444),(504,34894767858756870265132534910787480476180216758316),(510,38388006967746293205286953),(516,9445881507354227892414),(518,14094442976435948740702),(523,8486466091509342347303),(527,77380144821931418901315753),(533,120960574849181),(534,1157564203730337832),(535,860288146155643045),(537,9335065932723589333078),(538,17114833079),(539,886454532439467932373360123908),(540,9408924967162288111778),(546,77077138554231571340345501),(547,9076622338665963864214),(549,123709488152735),(550,14429905031),(552,1040420584163442822),(553,140202431144086),(554,14020088513050137960477),(556,120960574849172),(560,1130537661654278292),(564,77380144641767090760868002),(565,139104395993301),(566,16980090932),(569,1711436586065436741),(572,122060220711062),(575,123709488226454),(583,118209782268051),(585,14905446626656480772125),(587,1153061706769506511),(592,1148544913941799047),(595,21104030009139818081447655068085469228),(597,1139543211976859810),(600,9298113844446847803421),(606,34712080154089011957989825642064308485680303390766),(607,1035944473802907732),(619,1139544861244145821),(628,122408425186410819356295234),(629,1144031963700273247),(630,7708197100478707265419444872511524),(631,1396149973036736534),(632,106389051208812818512216095),(640,15235530967),(656,140203907473567),(658,1148550411231936732),(660,1071984270166769830),(663,122060220645559),(664,761165515657240629),(667,963869836059918422),(668,9408852910117939150934),(669,7707949547534089810264838445703290),(674,42374213577181429352227435052864430230),(676,1612345298226036774),(678,15436906723),(681,940898810617582739228304310309),(684,1139543212245262498),(685,9261373532570748764310),(686,107599010140684363212816420),(687,89464347826474012186419205),(690,1062975420436390052),(693,25569329208),(697,140202833830071),(698,5071152112789361013403091452731526),(699,1153054011127603376),(700,9445881511752878186658),(701,1139534412930891935),(702,140202632470711),(705,9445881510652762874046),(706,9372026984762030350542),(707,139103522553943),(714,124826276857168573564903465),(717,8080633274370178130068),(727,9408924972111029936290),(731,89464347826477860678443013),(733,9335097462319027495081),(735,210015244607582),(736,968356942811488319),(737,1148550411634393254),(738,1720444882952609823),(739,138003139313814),(742,881451091072486303439392251945),(743,68009936450019195381588112),(748,16107430039),(749,980486596373007170792585642030),(750,37480722248663321169739820),(754,134705074331846),(755,1085495067438268552),(758,2150098843603716459575852614696964),(759,138552828133500),(761,16174620835),(762,4612194980714644938793),(763,1135037413527748780),(767,77380661375801479310966896),(770,15237582624166085640254),(772,14093884491596093415511),(773,93091014604860055328366597),(777,77380661402831324217827543),(779,1139527814586032285),(782,114362498449543),(783,13134969046239419998249),(784,1148550411634589886),(785,1144045712428351662),(787,4612154423028761206804),(795,9408979023553700995234),(796,9224385467181551575197),(797,1032478867289171909012273487901),(799,1139531666433941652),(801,15385737583440367140956),(803,39881201119020058210871170715896700981),(805,1013430326977495199),(811,93393320049403090404974596),(813,1153060606586691772),(816,1153054010859233485),(827,1148557009375371469),(829,1153060607593390253),(842,20737491000),(846,1080990918592037060),(848,11363464597822077575188),(850,2109620692288900960889202582781972),(853,9408979014206107541666),(855,70126147137343280272277672),(856,105015844151461),(858,4868335444695311093500622747918389),(859,59154966332142368547732915504185516073),(860,4612235504314862706717),(863,131955824976018),(865,76171218578922891765350484),(866,16107888791),(868,31435871618513509623963689),(872,1153060608667254972),(874,12282159190),(876,314473646274736963223181254703),(881,609138438975003871658447847592),(882,38387231947763626136559638),(883,633902378470275654318923940002),(887,1153061708313116862),(888,1612349146651205670),(890,126035128867289459990233148),(891,131955757547617),(900,309519165997544756919495245870),(901,1085491217402445983),(902,3481897),(903,1787965337157812228),(904,7261870194180952373618037546737702),(905,131956831748201),(906,1823994134176776196),(907,1108010317802823878),(908,732891939054749636707565772838),(909,1769972931565568044),(910,126035128795207673676472340),(912,3547445),(913,140750106255527),(914,1319612968828518444),(915,126035017979635242799349786),(916,11437553313092724973609),(917,3252501),(920,255046175978743031859639558152),(921,139654150996065),(922,3547423),(925,1008926177124515936),(926,77380587521268990233346088),(927,3252519),(928,8560329707622524969126),(929,89767428043307229095829545),(931,9445872513900143747260),(932,3547433),(933,126941712344346214680379418),(935,1783483730447679532),(937,1819512527466643500),(938,1842030525603495980),(939,9408979023553701060770),(940,107598382910851807147368453),(943,5071211541165059897263096784273448),(946,1108003718115508390),(947,8783169755489636329807197258555433),(950,206715165794345),(953,3547447),(954,14942340130748496445506),(955,1139534415615606868),(956,125908847075538),(957,17181302951),(958,732891937579010106412285345828),(960,7896026205551691227270),(961,1148550411634647238),(962,3187015),(963,262470492258846274375257702404),(964,3252549),(965,16107323526),(966,3318085),(967,125908377272489),(970,3318087),(972,1878068121400131634),(973,9798991979),(974,14610298737421724516418),(975,92368775725096),(976,125354124558436),(977,116558031536212),(978,2535581006038571652189612952322077),(979,138548264091772),(980,1108003719927218311),(981,27649703992),(982,8892380103751176339592),(983,116560514703444),(985,139647775719550),(986,1139532216055480416),(987,881482829618542753614930550825),(989,117657543163990),(990,106389641527148872808505361),(991,3514721),(992,100065357119542),(993,126453636186214),(994,123155101302880),(995,450664580647697995541195972649),(996,3416421),(997,3449189),(998,132506721788068),(1000,438261907473437279668800921608),(1002,3449191),(1003,1052338497703708889209842769924),(1005,127557309071495),(1006,140204713033911),(1009,117110606307506),(1014,8597223167181031047312),(1015,3481969),(1016,963863238788849750),(1018,1153060604975915181),(1020,15503909011),(1023,13909353997715502661680),(1024,14429905059),(1028,8486470663287281696936),(1029,7221300422609028972431230869250068),(1031,93997782959226897801060393),(1032,10920936392637465042952),(1034,1144031413340717084),(1036,14429708424),(1042,711654512695975969),(1044,127008962683049),(1045,9002997513400737833108),(1047,107598382910851808959569961),(1052,628947897159989211547749826710),(1054,113945427958292047303352337),(1055,628947897750361596845895565510),(1059,113945870671143168243367972),(1060,77078356178959722744570018),(1071,16979877940),(1075,125908847091925),(1076,86871217586206),(1083,140750106345637),(1087,123709353918621),(1093,1153045214363558047),(1094,132506655137927),(1095,38387231947763626941866006),(1096,419245489656327940694835022079388746301444),(1097,206715770167352),(1099,990909030036832393),(1101,13208440776058035019846),(1103,117110136438931),(1104,37389060891150720877353003612214059061),(1107,990909028157898886),(1108,307042076661112988414421516332),(1109,8855419053362740609158),(1111,1148550411634450594),(1112,1384611),(1115,140203907260578),(1120,419245489656327940694835022079390155702278),(1127,139104395993245),(1133,9445818460806594298029),(1140,100617059377302),(1144,3984960646211910934569),(1145,8412674663849934520468),(1152,16175079593),(1157,9003038028203050729620),(1159,108314177585303),(1161,37783101282014371540017193),(1162,9003038028203050582164),(1163,846763051743076492),(1164,1108007568822427798),(1165,1153061707440677047),(1166,139103322202327),(1167,89467041415934979422363686),(1169,4686035992508094652447),(1171,77380144857964065217847501),(1172,93089354384378223936118804),(1173,135254360244371),(1174,116558031536215),(1175,9445881522747256512685),(1181,1153061709118423223),(1189,108202919607636518030991401),(1196,9408852890874270728340),(1201,139098019905623),(1202,76473118411324069168709800),(1207,140200551743650),(1212,1153045213625245893),(1216,103915996954786),(1220,123159665098806),(1221,123159665344596),(1222,15034138709),(1223,15034138836),(1225,1720444885033271358),(1226,14093884498192558907423),(1227,117111143235765),(1228,819750800968704151),(1229,140202833838288),(1230,279807698323500494243930701892),(1232,1148536116574019782),(1233,933438225492831269580582469654),(1234,3383607),(1235,14093884498192760234015),(1236,3416445),(1237,9408884439714182652111),(1238,14093884498193834369086),(1239,1153061708313116883),(1240,16980295843),(1241,945879886450947027661186392086),(1243,68010121102126211715170406),(1244,14020088508101261893661),(1245,93694961032856553415680031),(1246,9445881522748330311893),(1247,1148539965200285846),(1248,140202162692255),(1249,62871374351656549964226580),(1250,3383679),(1251,3137917),(1252,38388006882168002063015965),(1253,1139534412930891924),(1254,116558366670878),(1255,135802303979668),(1256,1080987620258488526),(1257,309521886228302930912586989648),(1259,8744711522236567945300),(1260,13208364209916567396422),(1261,25703546936),(1262,1148557009576755388),(1263,1085491217536819362),(1264,2150173131189928875084353894891550),(1265,140204712886453),(1266,140202833854684),(1267,13577312605488175251504),(1268,14363033763),(1269,2287643992259098345492),(1270,8560329699926749085863),(1271,9335151512112632447172),(1272,9003074083391570215081),(1273,1387138925356941332),(1274,127008962699430),(1275,127008023134358),(1276,1108009217821393055),(1277,8560320690527531335848),(1278,1099002018432434381),(1279,968382234062241943),(1280,120960574963893),(1281,14899929223),(1282,1035953273654026336),(1283,81919253839900),(1284,102266461036706),(1285,954868135906754644),(1286,140753663131817),(1287,140753663434972),(1288,756686656652083240),(1289,14130714927699797540944),(1290,819737051435286580),(1291,8783169831047500055721520677691433),(1292,127557309087913),(1293,1135030266232430748),(1294,1080945831702069300),(1295,262470492037476332793191841836),(1296,1153054008510218409),(1297,118210855977106),(1298,9445872513898734330044),(1299,1153060609606779061),(1300,140754602557599),(1302,77380144830938617753428104),(1303,1148522370866495638),(1304,1135033565236396137),(1305,1107989974219931795),(1306,633901773896676373164203933900),(1307,132506252386461),(1309,1148550411634614491),(1310,127557107761288),(1311,9076843046387410083975),(1312,3416373),(1313,1040432130579251350),(1314,140753663434971),(1315,16175079643),(1316,990909030104334517),(1317,1153025969889755293),(1318,3449209),(1319,633901471333153050184327495884),(1320,1108009217821393103),(1321,1032479775422526773471734046761),(1322,3383655),(1323,1153045214430683343),(1324,116010759012502),(1325,7010478902823754031246),(1326,9371806280889344049310),(1327,5152356028513093005639687836254364),(1328,1153061707440586911),(1329,13208765033582005379170),(1330,9371806280889343991966),(1331,126035128795207673676472356),(1333,633901471333153050184327495877),(1334,122060220809399),(1335,66498447197157976588894352),(1336,127555496943785),(1339,2287643992258964013076),(1340,12147990664),(1341,72543150154257864512987270),(1342,10134143006),(1343,968374537346662550),(1344,314474553079768622890031177759),(1345,13577744952702006001712),(1349,1711436584253612092),(1350,14020097521897922011165),(1351,117111746961556),(1352,10067542161),(1353,1212425),(1355,1228945),(1356,38388006895683748747452445),(1357,139103322226908),(1358,10067443733),(1359,9126993941),(1360,125358688600164),(1361,309521885637763895933809229853),(1362,633902378359595187675495465104),(1363,9445881522749001547998),(1364,14020097521898996146268),(1367,14093884496544566468639),(1368,117112082825397),(1369,11363464596172743024676),(1370,15385134050510213890067),(1371,140752589611215),(1372,11437260579666835972134),(1373,13134545706772720951337),(1376,1711437685778645084),(1377,11363937525260974727218),(1378,1085491217536663709),(1379,140750240481341),(1380,8855464076159572877366),(1381,93091900048575593386975273),(1382,1153054008375959714),(1383,139103254085719),(1384,959380530956247174),(1386,117111747141780),(1389,9076798001590748463238),(1390,123159731953760),(1393,139103656788055),(1395,7708197100478707265419444872773700),(1396,1080976623732588649),(1397,756672912958324776),(1398,255046175978743031858834210824),(1399,9408825870374541697174),(1401,139103322202271),(1402,140752589668557),(1403,139100905914530),(1404,9445881522749001547966),(1405,93695551301644764466978838),(1406,38388006873161902185701407),(1407,14295474312),(1408,8560320691625969123476),(1409,15385147554160190070813),(1410,1108005919286091926),(1411,139102516822173),(1413,1153025970359517329),(1414,14020088513050473963612),(1415,1108007568553975958),(1416,14020088513050473570349),(1417,17614319630945720774082899665072988178),(1418,1384596),(1419,68010268689594547740885149),(1422,1013430876867526815),(1423,1148555360108077278),(1425,1098996520874180756),(1426,125909182669013),(1428,9445818464106941358256),(1429,127557309071505),(1430,1153061704957182097),(1431,11437553330685045284895),(1432,14093884496544566927454),(1435,69521647356557570065367176),(1436,126459138875433),(1437,76171182117839141103902924),(1439,1040455223410835663),(1440,1108009218089869510),(1442,118210789040275),(1443,9408852892523538170004),(1444,1148555359034204343),(1445,1044949476651892871),(1448,17114259603),(1449,9445867971813179711644),(1451,131956832239721),(1452,77380661402831321063293072),(1453,118210252169382),(1454,468407350286786580),(1455,954862087519248519),(1456,66498779337645340180627590),(1457,14093884498192089145375),(1458,1148550411634221218),(1459,1148538315932745878),(1460,139104395649186),(1461,140752589594829),(1462,140754468741325),(1463,1153054010859307215),(1464,1153045214095081631),(1465,9445881518898898518175),(1466,1153054010859249871),(1467,1153045213625295005),(1468,1153054010859167901),(1469,1153045214363574429),(1470,25234841656),(1472,609136625549358428175966994583),(1473,1107986125795221654),(1475,14429888659),(1476,127005875339411),(1477,127558852304982),(1478,8855473099851636269140),(1479,138553498501207),(1480,1026937825176993960),(1481,114362497957957),(1482,140200014921894),(1483,13208364209916567396390),(1484,1368199),(1485,671093523109830709),(1486,981902929958592674),(1487,6247244621162348395399592877989894),(1489,131956697014313),(1490,1387141674270367764),(1491,140753663074477),(1492,117661972742198),(1493,9408924972660920287408),(1494,138552894742652),(1495,118211795779765),(1497,9076694401208408096917),(1498,1013430327111630998),(1499,1153054011597389999),(1500,138000857333908),(1501,7896021713497137275014),(1502,107601666525879120920616996),(1503,1040432131183132807),(1505,1044962121102721159),(1506,13577375657532561612848),(1508,9408852905719624155286),(1509,13577312602188096593959),(1510,140200014946454),(1512,1032474637598514405937420509204),(1513,8855391997672062066729),(1514,125909182636167),(1515,12752224305),(1517,19932184632),(1520,1108003718585311410),(1521,123709689569415),(1522,1135011022027219100),(1523,77078245444448234050519202),(1525,1013431426018992285),(1526,7748489604918071411913246125047870),(1528,12282224788),(1530,68916889132202542184505492),(1531,959359089606967336),(1532,132506252263593),(1533,38388006927208945736409119),(1534,77380661380311127124476073),(1536,1044935729736769672),(1538,1144046262049292393),(1539,1080989269122424916),(1541,38388006927208945669283871),(1542,1026937825311236264),(1543,42540427933790804778730348264128422098),(1544,139103321890985),(1546,127008694296791),(1548,125906229543069),(1549,126035128867289459990429732),(1550,1139543212379906212),(1551,1080994217999442085),(1555,15100723257),(1556,1720444883154198590),(1557,4686036005155766779960),(1558,2576128491667288936085707345477676),(1562,37480832969660160073408558),(1563,118209782390943),(1565,13577880060690558484528),(1566,14295670947),(1567,140204712845471),(1568,125356205211813),(1569,108202698242201285109932073),(1570,14093884489946423025695),(1572,936862535100989575),(1573,10067542151),(1574,77380661434362020106969276),(1575,140202162667727),(1579,1144034165945630846),(1580,1148557009710989502),(1582,981901280825409620),(1583,1135026966690889852),(1584,1035947774888738918),(1585,1657386792460812368),(1586,9371954918371362455710),(1587,968383331761438748),(1588,122060220391559),(1589,107599010140684363347304516),(1590,208924121587772),(1591,14020097521898996146236),(1592,940910600596194861120471334972),(1593,208915598762076),(1594,1108003719927292039),(1595,968387732626989206),(1596,1711436584052023325),(1597,9408965508355497582782),(1598,1720444884831576111),(1599,1148557009576886460),(1600,70125593703468927250366550),(1601,89466598545432033404174344),(1602,127008492937429),(1606,130857387729111),(1607,1071983720276615337),(1609,139100503318676),(1611,11437841544018766741542),(1614,8412679160296561352741),(1615,123709957972125),(1616,1157525168114761782),(1617,959380530956255366),(1620,134702322122836),(1621,93091014604860055328464916),(1622,1148550411634622679),(1623,13135104156977221902372),(1624,9003056068993060733037),(1628,9335137999114659496101),(1631,127008023158934),(1632,968378385771700374),(1633,9408924972110560551080),(1634,141304357847136),(1639,118203875909655),(1640,14093884496543492988990),(1641,1720444884026376251),(1642,623995532539951397781544075412),(1643,1148522921024987298),(1645,981902380337037398),(1647,118211594346631),(1648,959381083598143624),(1649,122060220301447),(1650,1153061704487477410),(1651,117110270763165),(1652,13208332683068297371689),(1653,118211661512887),(1654,1044962121573073032),(1655,15369674899),(1656,2150173130585465956269840052797468),(1657,113945944521174806136946767),(1658,2941239),(1660,8228216247351033626654),(1661,1153061704151875741),(1666,1080983771162443888),(1667,9076897063191639670932),(1668,127008492937366),(1669,1044960472104222856),(1670,609136625549358428175966994566),(1671,1044957722989609096),(1674,633902378359595187678180262094),(1675,936857587298787463),(1676,115154353777909426801123369),(1677,122060220588167),(1678,1040453574143000726),(1679,140753663434921),(1681,1720444885033402462),(1682,77380661420849022000152751),(1684,1212551),(1687,13208337187768711651407),(1688,140202431144134),(1689,9408947495606859612358),(1690,3088737),(1691,206715099062328),(1693,959375034069352613),(1695,140752589545631),(1698,68010157743384189075587206),(1699,968387732627292295),(1703,132506654990502),(1704,117659019157544),(1705,14429708436),(1706,116559507546152),(1707,117661972627496),(1708,1035945575865442440),(1709,14429905044),(1710,1153061704957239458),(1713,1302663),(1714,92368036757534),(1715,117659019255848),(1716,1107986125593673863),(1717,9297915703655429546024),(1718,968366288995926056),(1720,131956697530473),(1721,12282224661),(1722,123156577296424),(1723,113945944395045975534002214),(1724,73753367372096930460311716),(1725,1148557009711120574),(1727,116559507628072),(1728,111225344855152483302244369),(1729,9076847541189870796937),(1730,116009349562505),(1732,14093884491596093440062),(1733,9933226007),(1735,14429520007),(1736,981897982156013608),(1738,14295728309),(1739,118207433212039),(1742,756691059061342248),(1743,132506252386509),(1744,1108003720128938134),(1746,10671521939),(1747,314473646385435442613838397520),(1748,1098999269787607236),(1749,126036604683378749644513372),(1751,1008926177124515925),(1752,9445818463007429894320),(1754,12282224776),(1755,13134590746619634556964),(1756,140753663434974),(1757,14295670953),(1759,9002898420463094104198),(1760,9445881516150320775343),(1761,1499271),(1762,86321663098964),(1763,140204712468642),(1764,1153054010859307228),(1766,16174620838),(1767,140202162692303),(1768,1108018014988288207),(1769,1148545463832297679),(1770,1144046262788145329),(1772,123709958094929),(1774,123709823836367),(1775,1153022121263513757),(1776,127008023134343),(1777,9445881514501254799550),(1778,9445881516150522241214),(1780,140200014823574),(1781,1384598),(1782,13134568225872583925796),(1784,93090424327065744601137181),(1788,27918139448),(1789,1108001519562055830),(1791,1153061707239112815),(1795,1212439),(1796,11342626964),(1798,9445818463006959730857),(1800,120960709206197),(1803,9445881514501254660255),(1805,3837202021298500706326),(1807,1139543212715376797),(1808,100616589443112),(1809,11363757329598631878676),(1810,1108003719927685270),(1811,1008892638194090080),(1812,1098995421161300116),(1813,1148544913002610895),(1814,1108007568553951367),(1815,1761415),(1816,1080994217999245484),(1818,1108003719927357575),(1824,1204360),(1825,125908377288852),(1827,139102651064525),(1831,1026943871617933408),(1832,3837174995301750308872),(1833,1044962120297414791),(1834,125908847075476),(1835,125908847075509),(1836,1153061706366836926),(1837,118209647952019),(1838,16175079644),(1840,127557309071529),(1841,15100870713),(1842,123709823770783),(1843,1044961021927227590),(1844,1085493418707820751),(1845,1062977070777794597),(1849,12282306719),(1851,14295416979),(1852,10537320595),(1853,1085476375002161288),(1854,118208171507848),(1856,981897982155915292),(1859,9445818464106471358633),(1861,1711437685778645052),(1862,127005875314835),(1866,14295474326),(1868,1040455223410442399),(1869,93091014622876103306788905),(1871,15385435768593221828628),(1872,105015642783906),(1874,123709958094993),(1876,1711436585126060123),(1877,1711436585125765173),(1878,2150158270771006118243477641109550),(1879,14093884498193834369118),(1880,4686036001856560807992),(1882,1062975419496824969),(1887,1031423831812882568),(1897,1040456872476614791),(1898,10671546422),(1901,108203030288100962167349295),(1903,1013431426018943123),(1904,11274756149),(1905,132506520756388),(1910,2535563671855448907461402672087084),(1913,8043730788922128744582),(1914,37480611401557445557133340),(1916,314467903544966805623409025044),(1917,1148557008569884834),(1919,9408947495606993428642),(1921,633899657538379061644565561512),(1922,1076464776828543126),(1923,419245489656327940694835022077740082954246),(1924,1026942225035608200),(1926,103915929796773),(1927,633902378470275652120437309614),(1929,1080989269927731296),(1937,140749770711199),(1939,9445872513899338244253),(1940,1153054010859184287),(1945,126459139391593),(1946,1035951070872674400),(1947,131952670482535),(1948,1080987067146379360),(1950,1153060607929049247),(1951,604187585659801015770146046120),(1956,124809201172684),(1959,633901773675297423283573186764),(1962,9335047913926496157736),(1964,9408979022453518598306),(1970,1139534415614607388),(1971,9003078582042522960077),(1973,9335151503315935133858),(1976,75566055071188231870718099),(1978,1008923424519667808),(1979,1076480171736342663),(1981,107601666449312979251273769),(1984,262463237855265752723526688774),(1985,93091014622876103441031209),(1988,139102919499972),(1989,1080981018557595760),(1990,93997782959210404992327709),(1991,1387212599078608949),(1993,1144019320927789214),(1994,92362802389045),(1995,9445872513900345131069),(2002,9003002016997143920788),(2003,9003002016997143994516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24f47c586c50c8d 0x191e34d82eb0d72 0x17443c87131815 0x327c03b84e70a1a) (w 0xe445ce864710ae 0x260c17c89850d36 0x6f41bd837506fa 0x341203bc95b045e)) (q (w 0x2a3c73283890c96 0xbe605884d110fe 0x3e2c5ae837f16ad 0x192c1c484590132) (w 0x215c17586b5164a 0x3cdc2b5438985f2 0x12944b88b150d7a 0x39940f1837715a2))) (q (q (w 0x3e2a0f1c2f9045e 0xd8c22c80991386 0x78c6828419099a 0xbe442b82eb0712) (w 0x261434d892310f2 0x260c241893d057e 0x13044f241e3843e 0x33145b5818b0bfe)) (q (w 0x2534241893d03c6 0x3e2a03bc95b00ee 0x33c3c5418b9ac6 0x197c07684a30122) (w 0x8bc0c58fa7112e 0x1b145da418b887a 0x21e449181e3929a 0x2a6c29e89830316)))) (q (q (q (w 0x62e2608393130a 0x87c17cc9231305 0x141c2818879129a 0x13041c989850316) (w 0x24f424181e28317 0x2ba41cd418b8316 0x1064605858b1432 0x11fc23c8d0509ce)) (q (w 0x21e44c189850d8a 0x10642ff41e38896 0x6f40f18cc5025e 0x1dc0c58483129a) (w 0x2dac2ff41e392b6 0xbe21c4c95b198a 0x7f44a68879099e 0x1c4a17ccab71a7e))) (q (q (w 0x3a6c34b89670056 0x204c4688721149a 0x3e2c35e8b15102e 0x134442b806f05d6) (w 0x9d47328511094a 0x1b1423f406f9306 0x1bc43c8923129a 0xbe438289830d36)) (q (w 0x3e2a037c25d057e 0xd8c1ce845900ae 0x1bc6828419099a 0x78c49e8389130a) (w 0x1c44ad80770316 0x1c6266821a80df 0x1de5c38e2f0f15 0x36ec44f8d290f15))))) (q (q (q (q (w 0x2534241893d143a 0xe6a0c5c01900ee 0x1bc0c541e386f2 0x62e242895a80df) (w 0xbe605380cd1c11 0x31fc4f18c1f0519 0x17475f42ff85fe 0x337c137878a8713)) (q (w 0x36421d8cbf1012 0x1fe422188088723 0x38bc6f5878b04de 0x240c37b85ff81b2) (w 0x3ba323c95b00de 0x2ad2325cdc31f16 0xdc1ce426184c2 0x37c3c546b5808a))) (q (q (w 0x32c3c546c581ca 0x2534241893d0c96 0x1bc4818dc30bfe 0xac45a9844680df) (w 0x192e75086931982 0x3a2a234c4691e05 0x15ac56046c78ad6 0x1bbc339822c8def)) (q (w 0x1a4c194850b1692 0x1c7e17586c6845b 0x792396c25111b5 0x12542a1437786ee) (w 0x120c4a047378a82 0x283a3a2c9510e73 0x17c5628a4509ca 0x120c425474d8e0e)))) (q (q (q (w 0x27a43a64751909a 0xd5420f83708e9b 0xf04007801307d6 0x1a34194891b1bca) (w 0x704295441f8e0e 0xd5c0f2870703be 0xf04007801306aa 0x99c47941c1883e)) (q (w 0xdc01a82b083cb 0x293c3078f32806f 0xc3432187fc8ec3 0x190e34d8eb10d2e) (w 0x1d862c58e670ec1 0x22d405e8dc31945 0x139c1fc87610c86 0x24c5078541094a))) (q (q (w 0x108c383805f0532 0x107c0e089010892 0x1bc3838a450e9a 0xe6a047c06f011e) (w 0x39406f89ff06ae 0x2d140df8b9c8127 0x3a05ec69301be 0x1a4c07282e508fe)) (q (w 0xa6405e831e8383 0x23e04788010382 0x192a0e0c5a71715 0x16cc6ef872d0126) (w 0x24e211870700be 0x169c326822d0c45 0x76412888db0bd2 0x1c1c02f8ac50c96)))))) (q (q (q (q (q (w 0x200404983af0846 0x39406f83b08127 0x251a049c8010126 0x32c1d840e58556) (w 0x8b66cf89e901aa 0x3a1c396803f0c45 0x9542d98a4311d2 0x93a155c3af0e0e)) (q (w 0x283c29583d7115e 0xebc211870703be 0x6a2127c9e90766 0xac41d882511712) (w 0x1c1c6e18f23068e 0x27a412783270556 0x23c0498b6b045a 0x39da047c06f0e0e))) (q (q (w 0x15e414340938196 0x93e6738018845b 0xa1e189831b143d 0x3824155c7f90351) (w 0xdaa172c353063e 0xb9468d86b5069a 0xadc5c188010532 0x107e133869301b2)) (q (w 0x107c1be84111071 0x2e0c400829905ca 0x99c34980d9056e 0x260419887e3090e) (w 0x30dc4008b830572 0x1b5c133869301b2 0x341c03c81e485cb 0x263c03586870166)))) (q (q (q (w 0x1bc00c82e5090a 0x12dc425406b811e 0x12143dd4079895e 0xb9403580cb01aa) (w 0x1ae00c808f00de 0x7962418c0d1265 0x19ac49980b31c85 0x79419882b90906)) (q (w 0x120c49941e5913a 0x29c20f2c1e51b76 0xaac18f42b98b66 0x10441b586b48557) (w 0xdf468d8839069a 0x26043f182b90556 0x29fc5c184470662 0x250c3498c371982))) (q (q (w 0x2274133829903ca 0x79406a81b283cb 0x23c03786d700d6 0x22dc4af406b8032) (w 0x54445b41b3913a 0x1cca0f2c1b30e66 0x6cc13381e5172a 0x64047806f00d6)) (q (w 0x6ce5ce848080d7 0x54a0f2cb6900dd 0x54e0f28011001a 0x250a0f2cae3128d) (w 0x161c4a242b9959e 0x107e25984a685cb 0xc7638d877f0639 0x1ada253c5050b05))))) (q (q (q (q (w 0x1f2460d8bd10132 0xe041c744b382be 0x2efc0a0438f8c32 0x15e613380a70daa) (w 0xf860af8a4107c1 0x160e1f084a514a5 0x5022c3c3ff0a51 0x17a60778d290196)) (q (w 0x15741b0c47306c1 0x13b2239c7c91352 0x13b62e587c91352 0x28b2086c10d0245) (w 0x137c62e41238846 0xe0429446238996 0x81c2fb45298c1e 0x9740af86a4840f))) (q (q (w 0x1f244d48ae68c1f 0x176407746438b96 0x1a9630c8de28c97 0xa235ac6bf1a39) (w 0x1dcc3908155018a 0x57c12e829900da 0x1ad40668d1c8053 0x1ade0698c768d6b)) (q (w 0x2c2a3a6cf950051 0x20aa3b0cb2d19ae 0x154c2764769887a 0x154e4d485cb0dea) (w 0xd5a37aca3f1785 0x2f8c1ac47719dbe 0xdfc51f83a08eff 0x1e5e00788aa8f23)))) (q (q (q (w 0x1f7e26a8edf098a 0x11e23cbc0130f2d 0x2a9a38bc7171702 0x36023f2c6190a36) (w 0x3c77947e78b96 0x1fde30087088fe7 0x132e26584df0f2d 0x137e26384d90f2d)) (q (w 0x2026117838f1eb2 0x22e251808b06a9 0x115a40dc4b71099 0x14143cb408b8116) (w 0x10862a1853f0842 0x7d617481f50d75 0x1aee75789c718dd 0x3aac1f3816502c1))) (q (q (w 0x36dc36c8da7058a 0xa6403685cb1136 0x207c3ea87c90bf6 0x1a6c58888210fde) (w 0x1634757881d1352 0xe9421f877e80db 0x5861b38b250ef2 0x5963cb8be31695)) (q (w 0xbd2162c36d1725 0x1c4c61542f58d16 0x19fc2ba845a87cf 0x28922bac6a9098e) (w 0xbf400c46d99eaa 0x367c7948d9085fb 0x3d3a3eac8611116 0x142c68a48218766))))))) (q (q (q (q (q (q (w 0x209e331865f189e 0xa3e0b882fb051d 0x31aa415cd950031 0x131c410482d8b1a) (w 0x26841fd8aa69043 0x38c2421c68b0a36 0x115c3ab851506d2 0x1b644de86e7125e)) (q (w 0x1a2c21d88431eaa 0x1a9c011867f118a 0x187236cc8810df2 0x115c5fb83d306fa) (w 0x18761b1843b19aa 0x368449580d70f3d 0x61c69785da8dcf 0x15244ec85350e1e))) (q (q (w 0x1efc0178c790d82 0x20143b989a914aa 0x27440387fd0ff6 0x151c5ae86970136) (w 0xdb41bd88cb1e66 0x97425b8135117e 0x1a0c37388c905d6 0xd8c5d780190c3a)) (q (w 0x14544308d91027e 0x43c29684e70a3e 0x61e46a868b11a6 0x35b22a4c77309dd) (w 0x1a2c21d847b1c5a 0x313c46a86d9030e 0x35fc6b388d50876 0x3ccc43388c2830f)))) (q (q (q (w 0x176e09a8697090e 0x230c30ec0b1151d 0x35b44df46d9890e 0x35fc21d80b119c6) (w 0x145436c8d908dcf 0x61c42086e70a36 0x38820c3cd6711aa 0x33aa373c8bd0162)) (q (w 0x2fdc56a48558652 0x3646f4808d1c6a 0x21766bf843b0d1a 0x15f428a851b1b21) (w 0x61c6b388bd10ba 0x4bc463418791aa 0xf6a2bec8d5030e 0x21762a085430a1e))) (q (q (w 0x15f446284831186 0x23540c388c70dfe 0x1d863b080188afb 0x125c6c88c150c25) (w 0x15f431286ff07a6 0x231c24188c50d16 0x142c29f88d5030e 0x231c37f8483118a)) (q (w 0xe4a431c8d5030e 0x10642078d9107b6 0x230c0c388c711aa 0x14fa1c9c57d10c6) (w 0x10541ed8d910a0a 0x4bc6ab866110ba 0x234421188d50dfe 0x61e0c388c70726))))) (q (q (q (q (w 0x77c522853b0a55 0x207475889a90b16 0x4b427d8b630632 0x2bac461869b0faa) (w 0x1b5c09a88c50906 0x23c45e8707030e 0xf5c16b43938c4a 0x139c6c888d307ba)) (q (w 0x150439b85430e7a 0x218418c86d7026a 0xe4c383842316e2 0x189404788bd030e) (w 0xb5e383839316ea 0xe4e16b8d67118d 0xdd41c18d6d08f1 0x39a46bf43938726))) (q (q (w 0x15c3cf87f91e66 0x104416b88c70746 0xe4e1c983f90b16 0x359a1fccbf701dd) (w 0xe4e16b88c70726 0x6229dc2d71ae9 0x22f4367863f1f1e 0x54c33f88c5144e)) (q (w 0x234c5758699085a 0x61c31289930dc2 0x271440387211186 0x54c6b5457d8ff6) (w 0x15f418c88bd0dce 0x13cc4618625094a 0x1b3e0c382d7118e 0x155401083c50f0d)))) (q (q (q (w 0x4fc2e485350aae 0x137433f884103ce 0x234c34c8653085a 0x264c3708c290afa) (w 0x189444088cd117e 0x13cc461841107ca 0x1fec4e287fd0f92 0xe4c34b88050f7e)) (q (w 0x61c16b88c7026a 0x3643498da083cf 0x1b3c0f38319117a 0xdd473488c90d2e) (w 0x231c09a8485118a 0x230c1c9818705ae 0xdd435b41e78a76 0xf164308d670727))) (q (q (w 0x79e16b88c703ce 0x10b665f80d71ad9 0x231c25286cf0bb6 0x1d7a29ac8c305ae) (w 0x337c034840d015a 0x271418c88bd0d26 0x15342ed87fb0afa 0xb5c46384f3085a)) (q (w 0x230c433843b030e 0x14046588ac080d3 0x3ccc4d4868306ce 0x269c758881d0b16) (w 0x29b464288bd0632 0x1a47aa88d318ca 0x1b5c09a843b0a6a 0x231c279812d03ce)))))) (q (q (q (q (q (w 0x359c461818705ae 0x231c24382d7118e 0x2e1c3cf406985ae 0x1e7a056c0191ac6) (w 0x199402b80ff012e 0x3e940768d910cc6 0x10ac058822906c6 0xc0403140ff9102)) (q (w 0x4961d9859b024a 0x1aa428b8c690115 0x10ec723863f1b22 0x2bac7aa867f118a) (w 0x8a6461888111a6 0x21043fe89a91519 0x2b40c380ff0bb6 0x121446280d3197e))) (q (q (w 0x79c03488610452 0x14ec46182d7118e 0x388c22688bc8767 0x3ccc157809917ee) (w 0x204c3908a4d0d2e 0x61c09a8a8d102e 0x23140698cbf015a 0x1a44308229090a)) (q (w 0x230c16b88c703ce 0x13246c840698a76 0xecc03488410db2 0x231c0f3853b1186) (w 0x13cc605406985ae 0x1b9c00c8d7110c2 0x13245008e4301fe 0x1a40c38d91087a)))) (q (q (q (w 0x3ac207fc0b1151e 0x1b9c72a83191ae2 0x2c40348187026a 0x162c59d871283cf) (w 0xc645408eb11192 0x1a44688187026a 0xe4446243b38d66 0x12941d988bd090a)) (q (w 0x61c03484f303ce 0x3fc1e280b1151e 0x32fc3d288ca81ff 0x234445f80d3015a) (w 0x210425b8d6700d2 0x370c1fc40ad81fe 0x2b605688bd01a2 0x2a644648a11055d))) (q (q (w 0xe4445e83191502 0x2b443084f31ace 0x234407f8841096e 0x2b6224818700d2) (w 0x3fe6e18bf71c41 0x4d446585fb07cd 0x33820f3c8d1030e 0x32fc5f18d91006a)) (q (w 0xc640f38c15167e 0x61c083837d10c2 0x22f405688c700d2 0x36420f3c43b01fe) (w 0x3774093879f0202 0x1c7c25282df1082 0x35c42e586f70d8e 0x1c415780191192))))) (q (q (q (q (w 0x4d40f38bf700ee 0x231c03488d1030e 0x18e44204101815a 0x172c32f88610e3e) (w 0x23246b8845b1246 0x229c72a843d0032 0x220409a83db1b22 0x22f403488d1030e)) (q (w 0x1c408088c501fe 0x79e05688c717ee 0x29340158d710d2d 0x1af43d288131196) (w 0xbac4308e65094a 0x4d445f80191246 0x61c34d806911a2 0x3fc45e80ad118e))) (q (q (w 0x1e7a015c101118a 0x134473242af913e 0xac491884110c2 0x61c0f382af0032) (w 0x40446280ff117a 0x2182015c0ad118e 0x27142528b631cca 0x23243fe87fb0c86)) (q (w 0x162c1ae83670d2e 0x103c1bc8165073a 0x234409a83af0772 0x3fc45e818700d2) (w 0x2b44638101118a 0x35c20f3c02b00ae 0x388a0b0c58b02c2 0x2d8c6b242af8132)))) (q (q (q (w 0x58434b87fb138a 0xac02b81e707b6 0x61c0348881026a 0x3fc45e80ad118e) (w 0x3642015c101118a 0x133c3828a57123a 0x112457588c51c8e 0x18fa056c02b11a6)) (q (w 0x234c57588c517ee 0x284207fc02b0892 0x13c6c48603031a 0x22f418c8c451aee) (w 0x171407f802519be 0x22fc114886109e6 0x2b4463843b119a 0x1ff43e488d30c7e))) (q (q (w 0x232434b87fb138a 0xac57588c510ce 0x1a446881350892 0x16d468740ff830e) (w 0xdd421680570706 0xac57588c500d2 0x18fc07f8bf70892 0x2bac46288d310ce)) (q (w 0x232a07fc4490056 0x1a5c21687fb0c0a 0x22f443084f30632 0x234409a83910726) (w 0x2bac462818700d2 0x3d5405688c70892 0x2b601588d301fe 0x2e0207fc3751a8d)))))))) (q (q (q (q (q (q (q (w 0xdec347854b0d8a 0x162c6b88713197e 0xac57588c5015a 0x1c5a015c0690892) (w 0xffc347837b0b16 0x35c43898c8d0b0a 0x2b60c386d700d2 0x1b140d984430f3d)) (q (w 0x2b414a81019102 0x16141ff83af0772 0x1c4c3478c8d0a96 0x1a436b858b1ae2) (w 0xffc08040ad830e 0x15fc14a83af0772 0x61c03486d7107e 0x612080c37b0d26))) (q (q (w 0x1aba080c1010cea 0x2bc00c416186ce 0x6ce1358018815f 0x79e3018c7d0c5d) (w 0x8a64bd80231271 0x275c0a5867d1e7d 0x1acc25f859d05ca 0x230c44a84630c4a)) (q (w 0x964172426b8906 0x121415c8f650e9a 0x24e4231801904d6 0x16424188c3112a) (w 0x9ae24188950e06 0x96449a859d0d2d 0xb041358807131e 0x120c44a84631186)))) (q (q (q (w 0x1c0c23182b9141e 0x2bac608898e84d7 0x1acc15f82c10032 0x3ba14ac48308c6) (w 0xe46058837594fa 0xe4442682eb1055 0x336a1c8c94f05be 0x251c1b380f706ee)) (q (w 0x253409e85970d06 0x204c52681d50d2e 0x122c4a783911516 0x13d40d881ad09ee) (w 0x3dc2678a9a81ef 0x1bfc24b40f789ce 0x35c65f4377825e 0x5ae0b580188723))) (q (q (w 0x62149c2930031 0xbcc00c42918522 0xbee17d801885e7 0x62059c0b30031) (w 0x9d405b428d851a 0x29e0538018816f 0x621d9c6810031 0x1a1400c43c58d0e)) (q (w 0x99e133801887b7 0x62185c2750615 0x5bc00c426984d2 0x5c60b8801882df) (w 0x5e20b9c27502e5 0x29e400c417984ea 0xfe65d3801887cf 0x62206cbcd0031))))) (q (q (q (q (w 0x2ebc00c442d9562 0x13d63fa8018892f 0x62280c27517c9 0x242c00c45359776) (w 0x155665480188a9b 0x622beccc10031 0x227c00c457f9926 0x18165a380188bb7)) (q (w 0x6231bc6370031 0x395c00c464397ea 0x1a166df80188d03 0x62343ce5b0031) (w 0x245400c435386a6 0x1b3e13a89fa8d5f 0x6236cce110031 0x36ec00c46e796c2))) (q (q (w 0x1cf65c380188e2f 0x2d7a3a6cb910031 0xeec00c475f84ea 0x1f564ac80188777) (w 0x623facc190031 0x339400c48179d7e 0x218e608801890bb 0x62440c9cb0031)) (q (w 0x273c00c488393be 0x67e0cf8018910b 0x62443c27512c9 0x265c00c47e38fc6) (w 0x1c2e3858018912f 0x6244fcc3d0031 0x9d478648a39492 0xcc61988018914f)))) (q (q (q (w 0x1f1a2bdc57b0031 0x25400c47c784ea 0x22ae53f8018812b 0x620f4c1e90031) (w 0xa5c00c48ad9772 0x22ce5d98018852f 0x622bcc5790031 0xec00c407780ee)) (q (w 0x16602c80188077 0x62255c4ab0031 0x14400c45378a6e 0x22d613a8b0080a3) (w 0x6217cc2f90031 0xbfc00c43898712 0xa3e147801885ff 0x620b0c27502c1))) (q (q (w 0x16646404019981a 0x9746f842758b16 0x3cc02b8536916f 0x8f4728453781de) (w 0x172c1f848b98b3e 0x18c413185d30ba2 0x139c27b82c9053a 0x1dcc4d489c50fde)) (q (w 0x200c11e8eb11856 0x167c40387fd0ff6 0x2314088869b1066 0x2c542f7805b1cc6) (w 0xec18c888101ea 0x2e448688991292 0x14dc36a88f714fa 0x4dc14789448223)))))) (q (q (q (q (q (w 0x1bbc2e5865d0cda 0x17e42f784990dd2 0x18bc3ef843309ca 0x101420784190c62) (w 0x20cc11e89e50a82 0x1a5c40187ef0ec2 0x217473188c50b3e 0x253408887450dfe)) (q (w 0xe2c20b42639132 0x89432a8699053e 0xd0c16f83e30d7a 0x26e4033830d068e) (w 0x150c25287df0ea2 0xf0c5b684190bde 0x98c273850f0a72 0x1ff43b987351352))) (q (q (w 0x20cc2cf8697100e 0x21743b08e63118a 0x23dc08887450dfe 0x14dc36a80b914fa) (w 0x253448688991292 0x140436a844680cf 0x1a341a3834303f6 0x150c3ef8b6d0652)) (q (w 0x2312088c6ff0832 0x162c2cf83a500ba 0x27c08888f716ba 0x1f7c1eb875105d6) (w 0x2db420c85ef0a86 0x253444c850f0a72 0x44637f80671262 0x1742508e4108a1)))) (q (q (q (w 0x16644a388c5128a 0x23dc5ae85930b3e 0x17bc48d82eb013e 0x1f7c21984e50ea2) (w 0x27942a0840f0832 0x253444c86ff0222 0x1eea088c0671262 0x98e6e186d51cf2)) (q (w 0x3cc05280570f75 0x223c3a2428f81de 0x19c088859f04ba 0x2e413188f7129a) (w 0x2314731828f14fa 0xc642cb8eb08593 0x143c1108745128e 0x283c27385ef1dbe))) (q (q (w 0xb240ef88cf0e0e 0x29458a8e63118a 0x29f413188f70f76 0x1eb41d1438b851e) (w 0x105e2118707141e 0x55c3fd8b7d039d 0xc642778a77134a 0x105c08882c90e8a)) (q (w 0x10c04c80af057e 0xe2c6948b99006a 0x23dc14780b914fa 0x1d7c694426384c6) (w 0xc642cf8e1a851f 0x29f473188c511ee 0x3bc58a80b90daa 0xa3c04487ba8593))))) (q (q (q (q (w 0x4443a282c904c6 0x17b2088c94d00ce 0x17c5d48b5d05c2 0x1d2458181bb129e) (w 0x5740ac88070ffa 0x22e411e80810d2e 0x12441987bb0b3e 0x309c0798a97118a)) (q (w 0x27c14781111bd6 0x24344a4894d00ce 0x19e13187511262 0x8843a28ef9128d) (w 0x96421982ad05ca 0x1c1c507889916da 0x23c47b890105ae 0x251a040c9310c4a))) (q (q (w 0x4f43a28111860e 0x2d7434d8bb70b2e 0x139417586b907ba 0x27c14780810bde) (w 0x283c21182630ea2 0x240416b8707148a 0x19c312808f11ee 0x12ac52f40819262)) (q (w 0x291404082ed0e16 0x19c0ef8707141e 0x218a033c89904c6 0xa1a040ce63057e) (w 0x13ba110c4fd09ee 0x247c07542598632 0xc543a940eb868e 0x1c5439780c7061e)))) (q (q (q (w 0xc4c4f040098012 0x56414240c79dda 0x10145098d8884c7 0x17ec29f854309ce) (w 0x23140b78944850f 0x10220b7c59f0b32 0xa3e28783290dfe 0x3bc1588b9915a1)) (q (w 0xb2644c80670daa 0x134435e82eb1099 0x103c4a142d7894a 0x3d4058884c8717) (w 0x3a344a287f10322 0x253c4868949191e 0x251c2fc806700be 0x1da2204c08f0bf6))) (q (q (w 0x1c7c66d884d0162 0x252425e87090786 0x1ff44d48449121a 0x10ce30186010d2e) (w 0x9fc2e8811319e1 0x97c75587270d7a 0x14f41c5843305c6 0x24344a484e70db6)) (q (w 0x180440387210892 0x251c04a82d70d06 0x1a5c3fe89a90bf6 0x253c033808f0d36) (w 0x21b21c5c94300be 0x97c189827f1ae6 0xc34164843305c6 0x201c390838b1326))))))) (q (q (q (q (q (q (w 0x253c34b87fb138a 0x254033868300be 0x250c04785fb128e 0x115c36a8dfa84bf) (w 0x264c18682c906d2 0xb5c12f848b01ee 0x1a6c0338683012a 0x1fec4e287fd1352)) (q (w 0x253c34b8409118a 0x17ec4a3869100be 0x93a04ac943011e 0x172c637884d0966) (w 0x231404a89450322 0x23c48689490812 0x1a5c3fe89a900ce 0x2564a1805f129e))) (q (q (w 0x3aa41638c7d1d59 0x26a43638cf30c5a 0x30ac40187ef0ffa 0xf1c3fd89c51a46) (w 0x12f207bc69b0d2e 0x93e4f083130636 0x4ec05480330f75 0xce0688db517e2)) (q (w 0x21b427b84fd049d 0xf1c18684e70066 0x271404a8c2b1a46 0x1a5c3fe87fb1352) (w 0x23c48689490d36 0x19c224805f129e 0xfc5ac40339286 0x1e5c26684210daa)))) (q (q (q (w 0xd0c1a3891b03f6 0x1a3419486ff051e 0x398c2cf8032807f 0x3cc05487f1118a) (w 0xfc4a886d501de 0x2264033808f0c4a 0xfe29680339286 0x256435848310d9)) (q (w 0x36aa09dc40f13a1 0x7ee321828d094a 0x172c0fd82df09d9 0x42624d810883f7) (w 0x36e409d8c1505e9 0x1b42127c50b0a82 0x1bca12fc3d307aa 0x18642d583ab0552))) (q (q (w 0x19d433884791ba6 0xa3e1bd868f08ee 0x172c2e9872502d1 0x152c3448b8082d3) (w 0x19d445385688553 0x142c29242c988ae 0xc4e3838dc885af 0xda62c58e611e65)) (q (w 0x23a1c5c0a900e1 0xeae21d8cdf0282 0xeac008838b0179 0x26dc3128796817b) (w 0xc4e28183128717 0xc6463380ab10e5 0xbd2055c2bf0e3e 0x13bc05589750dfe))))) (q (q (q (q (w 0x172c34b88070ee6 0x25cc1898b5712e2 0x1b9c2ba80b9057e 0x10ec16d8b411232) (w 0x140c452886712c2 0x2ae05e8c1511fa 0x199c22d8a030115 0x140c45280ab0cba)) (q (w 0x2d5a045c43b182a 0x388c34b8853146e 0x1dac4d28a410ff6 0xc6458e88728157) (w 0xda460542f589de 0x2c3c273850d10e6 0x219c05582f50172 0x25cc20c80bd11fa))) (q (q (w 0x2641b188a31c8e 0x10ec4fe865d00e2 0xb5c37f88268157 0x27f432e80ab12ea) (w 0x22c1c540ab8876 0xafc055408b9bba 0xd8c45180bd11fa 0x1e2a055c43b0116)) (q (w 0xdec044839d006a 0x1c40558283197e 0x226045841906c6 0x22e1be8d171b41) (w 0x2ae054807306ad 0x22c05480730761 0xd8c03889fd0cba 0x22e044843b0832)))) (q (q (q (w 0xdf423f8bb5001d 0x2fe40748b36817b 0x2ac3c583551b42 0x15b4433843b05b6) (w 0x22403980a90116 0xd5406b80bc8157 0x1cc055865d08ae 0x22c044843b0152)) (q (w 0x22403983548157 0x116c32e82db08b2 0x226045843b0156 0x140c48c80910945) (w 0x197c52880890026 0x22c055845b0cba 0x1c743fe40898876 0xdcc621408b8d2e))) (q (q (w 0x1c1c12a8e0c8123 0x4c066847e8157 0x3a604484cd0982 0x11fa16bc9db1b11) (w 0x133426087970d7e 0x1f0a16dc0e90112 0x2cfc23f80e901ae 0x1cc1db42f58876)) (q (w 0x3a428482f50706 0x1af4175849685eb 0x398c34b87fd1352 0x315c2c585b30d36) (w 0xd5c1aa81d70736 0x3c0f08c5f1d02 0x3a416d842305ea 0x133c26084cd09a2)))))) (q (q (q (q (q (w 0x22621d8089094a 0x3a6211870716e1 0x1b44618e7311e9 0x17ba036c93907fa) (w 0x2c74273806d0e0a 0x24f409d85430a7a 0x1c1469f41d79cba 0x24f4036893f05b7)) (q (w 0x75c2838a9a85eb 0x1b449f82f50eee 0xb6c3bb406d927a 0x24d403684e71536) (w 0x20b402e82c483af 0x29543e588c313b2 0x20344098d19080a 0x15b45c68aa913a6))) (q (q (w 0x24f42e5869b0b1a 0x841f68786858b 0x1f2452a8db713b2 0x26743f587e9079a) (w 0x123429e84050c56 0x24fc2e582c5094a 0x163403684e703ae 0x242449c89350a8e)) (q (w 0x862b68b8d127a 0x295414d86591885 0x1b640387fb0ee6 0x75e296890104d5) (w 0x2c5426b8e41016d 0x19f4461819f00ba 0x75c49e8c070b3e 0x4820cfc937112a)))) (q (q (q (w 0x5943f6854100ea 0x88c5f1805701e6 0xd0c27a83530986 0x11b41dd88811ed6) (w 0x1c145b688950766 0x2bcc69f879680eb 0x201c3b98b2f10d6 0xab44a080750d2e)) (q (w 0x67c0eb808116da 0x1d638289371262 0x14b44c74121837a 0x594431893282cb) (w 0x1663818058833f 0x358c2ec835301dd 0x4840c1819c8447 0x118c18c84fb131e))) (q (q (w 0x263a0cec59f052a 0x230c0ce886b0af6 0x24f444a8463033e 0x67403b8930833b) (w 0x1e8c1be8d0a833b 0x17417c80770b66 0x1fec1b682d2833f 0x1abc32e869708fa)) (q (w 0x163c06681b30886 0x38bc1a987a3126a 0x67c46182c10306 0x67e312806b11ea) (w 0xb0c34b8a670ff9 0x285c0cf41b385d6 0x1f2452a82f7126a 0x201c3fe87fb0e92))))) (q (q (q (q (w 0x24dc25f81830d2e 0xb040d68895115e 0x145428d8c5d0dfa 0x250449e88950872) (w 0x1ab428a86e884d7 0xafc14f42958d16 0x3ad423b429b84ba 0xb160c186e4855b)) (q (w 0x2ea2169c5931855 0x118c567802300be 0x68c05487a685b7 0x241476a82b101de) (w 0x3441588b990352 0xb6c49f887b120a 0x253c19c89048347 0xbd649f895d10f6))) (q (q (w 0xc4e47a808911ed 0x6dc369433980be 0x1ed439d845707b2 0x1a4c57b8e25160a) (w 0x2274071867f0876 0x250c437893311f2 0x68c0dbc2f50672 0xb6c482887b1ce6)) (q (w 0x27e42f741a3836e 0x21ec482869319d6 0x6de22485ef12ba 0x112416dc1bd00cd) (w 0x6ec0248db485eb 0x167c34b88070e92 0x38c2be82c302a6 0x250c43788f9118e)))) (q (q (q (w 0xcfa0ddc48305ea 0x1a4c07184470496 0x250c43788f915ee 0x11240dd82db113a) (w 0x8540d181b70906 0x83418d83170422 0x19b414941a3861a 0x60c03641b78cba)) (q (w 0xc346ff894a80db 0x6ee3fd806d14aa 0x774180810d0255 0x604060829e821b) (w 0xee427281fc8257 0xf4c4f241dd875e 0x1582097c50b025e 0x8361b285e10b5a))) (q (q (w 0x263a108c0571b2d 0x22d409e429380ce 0x250a16dc6970b16 0x112425782f580ce) (w 0xda636a840c8673 0x390c1b9cd8501e9 0xe0e44c80b319de 0x201c0c187730535)) (q (w 0x162c2d18697128e 0x2e446288b51f2a 0x35a4078813311ee 0x19e433a843d1b0a) (w 0x33bc72187bb0cd6 0x10da099c3831132 0x9746558abb003e 0x7ec40d8c1a803f))))))))) (q (q (q (q (q (q (q (q (w 0x1a5c4a787fd0b96 0xd244a282c10df2 0x1ac40b8816f118a 0x25344a1815702d6) (w 0x22641768605051a 0xb6a0b7c323026e 0x121c3fe8931162a 0xafc25b82eb14ce)) (q (w 0x43448b80ee83f7 0x253c4a181fb109a 0x80c1a486f90dfe 0xc8c09b81570d62) (w 0x13ba086c16f065e 0x7ee40387731c0e 0x7ec15f82db0525 0x164c13a82928647))) (q (q (w 0x3ec4a681fb0d2e 0xafc18688990646 0xb8c34f874a81f7 0x43407d816e83f7) (w 0x4360a48c9c81f7 0x17b44a780f903f5 0x2e7c64e815d1df6 0x13bc095817d0176)) (q (w 0x29343b987211572 0x252446282db100e 0x7b4186890d1132 0x974197886d026e) (w 0xa4c58a80f9857e 0x3ee0b780fb109a 0x16640e9816d1289 0xbac4a68b5d0b16)))) (q (q (q (w 0x92c3f8894f0dfa 0x52644c8dc71aba 0x165c09e81111299 0xa02088c8c50b3e) (w 0xbac390894f021a 0x44434b8b5d100e 0x97415f884d0292 0xa6405980b10152)) (q (w 0x3ec04c832d026e 0x4445cd40fb8526 0x213416f829901f2 0x3ec1f183010526) (w 0x3e609b8899065a 0x2d743f8858b03a5 0x3e458a80990152 0xf8c19b82010526))) (q (q (w 0x4dc19680fb05be 0x14c41f140f99132 0x159207dc89905be 0x25141498b151586) (w 0x1fbc6c085c90b96 0x1a5c40388030e42 0x253c4a6825d057e 0x52638b8292821b)) (q (w 0x94c4a18833021a 0xd0c19f86ff0466 0x371c07c803901f6 0x52207dc9511132) (w 0x90c19f82df0a62 0x3ee4a880f901f6 0x251c4a288290525 0x253407d85930b32))))) (q (q (q (q (w 0xe64a880f90072 0x213207dc4490525 0x43604c80b11c46 0x251407d89310266) (w 0xb040ea88070e42 0x11ca07dc039118a 0x1d4c32983390f1a 0xfbc2ab87591836)) (q (w 0x57c65585cb02aa 0x1c843e48acb01f6 0x7542cf88070ffa 0xe446282c11292) (w 0x2e407540fb84ba 0x1dcc3a480eb8536 0x1a5c0c18099100e 0xb7c088894716ba))) (q (q (w 0xd1c1a1824916ca 0x3e414c88990dfa 0x3aa088c8c50582 0x2d744a380990306) (w 0x1d241a182df023a 0x253c40386f90ee6 0x25342cf80fb0d2e 0x254407c88990222)) (q (w 0x3ae01c88c50582 0x3ee45681b71549 0x60c4a385a30235 0x55c27681b5128a) (w 0x1dec119822501f6 0x1ff407c83470ec2 0xb0434b88070e92 0x2314176894d0b3e)))) (q (q (q (w 0x253c44c83e305be 0x104498411188da 0x1b042e589450706 0x44437f8943096e) (w 0xbf4236884d129e 0x2a4c728404185be 0xcfc146823302ae 0x25342cf82c101f2)) (q (w 0x104462889905da 0xb0434b87fd1352 0x2264176894d0b3e 0x2cc1494041918a) (w 0xe44a880eb0082 0x1061c182928073 0x8b2075c6d70071 0x11a207cc6fd1132))) (q (q (w 0x1c1b841119442 0x2264194868d01f2 0x23da003c94d0dfa 0x390a003c00701d6) (w 0x2b4407a40eb8162 0x33bc6c2839d06f2 0x241207cc2d906ce 0x356208dc84505d6)) (q (w 0xe941ce85a301f2 0xb646c2843b06ce 0xf4c27140f999de 0xb6422783728267) (w 0x19640c7414999de 0x2954494827f1182 0xbac40387fb0e42 0x256c427895703aa)))))) (q (q (q (q (q (w 0x5be77088c712aa 0x57432c818f1121 0x5f6142827f02b2 0x5f417584851099) (w 0x1fec52a88070e42 0x12dc38e418f8d2e 0x63c42b41b785d6 0x69c0db88531082)) (q (w 0x1a5c3fe88030fde 0x63e770840502de 0x940c78b8f129d 0x2642c585ad0b46) (w 0x39540b0842b06b2 0x10ec1a583670292 0x10f416c80f90efe 0xfcc3f9414999de))) (q (q (w 0x16c44f883a107aa 0x10f433a83670d06 0x3e467782d91b0a 0xf5416482dc82c3) (w 0x19c434187f309be 0x17ec03d418f887a 0x200c3f7862f0df2 0x25344198697047a)) (q (w 0x8c77081e5118a 0x1a0c2b4843b0892 0x20f434b41fb8cea 0x23144a688330bf6) (w 0x1ec0118ee103ca 0x11242b481fb154e 0x10ec33a866b0d06 0x1a5c11e87fe80f7)))) (q (q (q (w 0x3b84462894d1066 0x1ec2e481fb8046 0x63c1fb841307ea 0x1b3c2c585ad0b46) (w 0x101421d83670292 0x1ee0b08cef01f2 0xe0c01187f50265 0x3e43bf807b0d02)) (q (w 0xb6433c843d0876 0x17ec4a8407b99de 0x8f416f862f18fe 0x253441985c902fa) (w 0x8c0f281fb118a 0xf4c0d384291436 0x29544038721080a 0x1a5c40187ef0ff6))) (q (q (w 0x6dc4a740f99dc2 0x25720a4c943109a 0x137c0a4848502de 0x3e41ce837902c3) (w 0x3b8434b87fd004a 0x2f8c624879681f3 0x1de41b38b25099a 0x1ec677878b00ae)) (q (w 0x5842098c4882df 0xd2c07c86970ffa 0x3b8402b80250132 0x5862d18e5281f3) (w 0xe7426f84950265 0x35c1be80ff08f2 0x1c4c07c417d80ae 0x2a5c21440f982fa))))) (q (q (q (q (w 0xe8450d83d30086 0x3e42d885bb0f1e 0x15c0b08e43085a 0x33bc3c5816f02fa) (w 0x1ec07587790d06 0x15c1ab404386ce 0x373207cc3a50736 0x10c2d683a1008a)) (q (w 0x37e2022c36700ae 0x23144a381490b2e 0x22a0a4cee1090a 0x1b0c427816f85d6) (w 0x11477081491e6a 0x5841d084c706fa 0x11242a78057001e 0x1294721809901d6))) (q (q (w 0x1044211877907a6 0xb6467785ad01f2 0xd9c03d842d0086 0x138c02e8886808b) (w 0xd5c1de835b0742 0x3e41e98423008a 0x3ac3bc80430b5a 0xb64677807b085a)) (q (w 0x10440f1404386ce 0x106c3ed4045801e 0x10f43f94045808a 0x83439d407b887e) (w 0x3492075c66f0d5a 0x168c15440f98dfa 0x5860de88d28293 0x224a0bec4f30b89)))) (q (q (q (w 0x4d4757881f149a 0x230c0de8d74831f 0x234c0d3c8c50056 0xac461818f0906) (w 0x6de0158d7e831f 0x230c0c7853b11a1 0x5820c7c1870056 0x68402341618d36)) (q (w 0x4042c284031a1a 0x355c3478c8d06f6 0x230c29d85a30a96 0x11e0c386d70056) (w 0x1a3c0058b451a19 0x1e447bb86f48203 0x168c2a581010f3e 0x4061bd8c8d0d1e))) (q (q (w 0x11e0c780471195 0x1a3c273844108ed 0x406023810106f6 0x9ca0c7c4e71bb1) (w 0x29542fd81e71796 0x200c3f787fb138a 0x29ec0698d448343 0x21840838c9f1b22)) (q (w 0x139c75283e509fa 0x2abc0634107808e 0x26b42e9810713c2 0x1a446885fb01ee) (w 0x123425d88c71082 0x22fc46684af0972 0x1fec4e28463008e 0x4d401588c30d2e))))))) (q (q (q (q (q (q (w 0x31e34d81011196 0xc5c083c52f1179 0x2f5c31741e3861a 0x200c3f78b1d080a) (w 0x231c18681350d2e 0x13f41d641e790c2 0x1d5427481e709ee 0x26b416381e30ea6)) (q (w 0x22fc46685fb078e 0xb7c3fd89c509ce 0x2b0434d86bd03ee 0x4d434b87fd1352) (w 0x79e03488d083c7 0x232c02380c703c6 0x1e4c01840c78202 0x334c36f871b0ca6))) (q (q (w 0x31f4107827283c7 0xea424384fe83ef 0x7ee38d85dd0f72 0x1fec4e282a3020d) (w 0x102c58e88c6820f 0x2f14315823f080a 0x41c38d81fb0eb6 0x218440187ef09ce)) (q (w 0x27142fd81e3061a 0x230c34b87fb14aa 0x233423181350056 0x1b7c186810683c7) (w 0x15c431586530bba 0x78c1d383ed07d2 0x1fec4e28a5509ce 0x4d434b88030fde)))) (q (q (q (w 0x2c7443041078bf6 0x78e2028487118e 0x1fbc2fd81f113ce 0xac46186971006) (w 0x78c31541f1826a 0x1a5c40187ef03e2 0x17ec09a802b1186 0x12440d186de83c7)) (q (w 0x2f141e488a9090e 0x41c0d081f707d2 0x295445f85fb03c6 0x200c3f787fb138a) (w 0x4d401588c30d2e 0x6863808dc8820f 0x11c2a7810703cd 0x41e06381011196))) (q (q (w 0x17c36f83191179 0x68446885fb02c2 0x234c08384f3118e 0x1a5c3fd89c5018e) (w 0x232c02384e7026a 0x35440c380ad0202 0x13ba023c02b1186 0x3552016cab9005a)) (q (w 0x13146c840c78056 0x6dc463804709aa 0x41e6b6847e8203 0x11c26984c31b22) (w 0x23140db88c717aa 0x2c0c3fe4047818e 0x14ec05680770d2e 0xac46181351082))))) (q (q (q (q (w 0x11c46980c7118a 0x11c0838100808f 0x231c06388c517aa 0x35b40774047836e) (w 0x27b2056ce2f1b3a 0x146c33a8f490836 0x330c69885c3195a 0x35c2080c5a706f6)) (q (w 0x2b46ab4107808e 0x1c8445b402b8056 0x234c06381a6815b 0x41c09a86970322) (w 0x233445f80471192 0x210403488d1030e 0x120c033402b8056 0xb2a034c449008f))) (q (q (w 0x8c16640c78e0a 0x31e0de8705018e 0x7f4235882118ad 0x2504267867f0086) (w 0x6f44a88b6d0906 0x1e5a063c705018e 0x10c0fe846b1042 0x41e3828b6d099e)) (q (w 0x1c1403a8593050d 0x1b2c04a85c90632 0x1bc09d86a91e7a 0x31c3828a0f0a86) (w 0x208a09ac10700d2 0x1bc0ce8d890a92 0x139c18c80c303ae 0x103c69f8541012a)))) (q (q (q (w 0x24c403a81350eee 0x1a40638705020e 0x201c3b98b2e820f 0x163c0108697012a) (w 0x1d4550808103ae 0x19fc33e85551262 0x31c3598069020e 0x32e43664021837a)) (q (w 0x17ac3cb40698e8e 0x2060a2889a80eb 0x216204ac10b0055 0x1af2063c0790962) (w 0x42e252810785d6 0x138209ac6571565 0x23da0a2c3af0772 0x23da0b0c02100be))) (q (q (w 0x1b5c21a81878072 0x67669b81e48323 0x1b5c01c836911ed 0x6602080188343) (w 0x13c05d815b1625 0xc640be8d771366 0x1f244e2803909e6 0x201c3fe87fb0ee6)) (q (w 0x6447b82c10d2e 0x2524312822310da 0xac2438945121a 0x1041498717027a) (w 0x27144d383748033 0x253c16086970ff6 0x1c03288f712a2 0x4f400c894d00d6)))))) (q (q (q (q (q (w 0xa4c05987170056 0x2cc1ba40198082 0x4f60d0895080cb 0x4b429a87170e99) (w 0x19c03280ef1a52 0x4f400c89430076 0x42434340198082 0x1a141aa82fd05e6)) (q (w 0x125c36c83c5113e 0xbfa01dc0b31aa6 0x752020c3b30c6e 0xaa032c5cb108e) (w 0x18840e2410983a6 0xfe428582ed026e 0x4f639e878b0e0e 0x16743e181430f41))) (q (q (w 0x139c4348bfb0b2e 0x3a43e0802b1cc6 0x1ecc0358d1f1b72 0x1e2c0a08707027a) (w 0x4f60de873d03d2 0x50e1d9846d0521 0x6409e873d0f89 0x56e1b580fe827b)) (q (w 0x4f609e8e2f0031 0x20ec4228bfb10b5 0xbb408081fe8343 0x1cf43d941a380ee) (w 0x1a5c3fd89c5134e 0x69c39e8868834f 0x121c1a941a78582 0x15c0d181a71aa6)))) (q (q (q (w 0x68e09e802b0032 0x1fe41bd835b1a19 0x1cf43e141a78d1e 0x165c2c58057034e) (w 0x6414c81a30056 0x15c39e87c08347 0x15f419282aa834f 0x69c40080d91156)) (q (w 0x68e00c81a300ae 0x22cc2bc85b51a15 0x3c419886250166 0x1a4c06c857d00d6) (w 0x28520d3c0191002 0xc7a0dbc0f1090e 0x22240db80cd01ae 0x2f4c3f38934836f))) (q (q (w 0x121c3d141c59062 0x35c066813d0076 0x7043c5403b8032 0x34d43de41d388a2) (w 0x374441c41d783aa 0x20c40eb806f0202 0x19d42738487140e 0x1a3c1bd89f708f2)) (q (w 0x2cc01582c10a5a 0x139c11d83a28203 0x1a5c23c85ad100a 0x24dc25f837d033e) (w 0x206454b882506a6 0xf9c07880b300f2 0x67c0eb8646833f 0x139c2438a071062))))) (q (q (q (q (w 0x4040ff8a2308f2 0x3c405980a700f2 0x6dc160803b152e 0x641f38819034e) (w 0x68c015813d0a5a 0x217c02c80768077 0xee01d81e90032 0x22c440b8a231a15)) (q (w 0x16617c805d0b66 0x1da053c14f05d9 0x6401d871700b2 0xee67a8c428033) (w 0x56a02cca2308f9 0x312a03bc839069a 0x34a44964101819e 0x4f66d280191056))) (q (q (w 0x56e32f86730521 0x640cfc463131d 0xa340a787d50347 0x12144a941a78fc6) (w 0x75e160829c836f 0x117a053c0a70519 0x1ff425287c9177a 0x23e4160869700ca)) (q (w 0x6dc0c5819f090a 0x5c40b5802b1ae2 0x34ec44b406582ae 0x640d684831266) (w 0x1f5438b819e82d7 0x78e146814f0032 0x29c032848502d5 0x1f54332867904ce)))) (q (q (q (w 0xa340a781a70032 0x35ea0b5c1e30056 0x7a20f1c2ff1df6 0x199405381e302d6) (w 0x2214146814f034e 0x7ac112833e82d7 0x69c134828d029e 0x7e419f416b82d6)) (q (w 0x7a20b5c28d02d6 0x4dc0b8804100ca 0x19e413380a702d6 0x643ea81a70cca) (w 0x106146814f110a 0x31040ba8f93067d 0x1e2c14880cb07b6 0x118c69480ef0a6a))) (q (q (w 0x2c54020828d0032 0x121400c40658c96 0x96c3b981d6814f 0x1c5c3f188230056) (w 0xc64061898f0dc2 0x21bc47c869b09f6 0x118c03580a712be 0x19409e80190c4a)) (q (w 0x3734034406b8082 0xd0413483350e46 0x1c0c028857f0286 0x4f403581e90766) (w 0x104146814f02b6 0xf6c620404180ca 0xd2450682690522 0x194020870710ee)))))))) (q (q (q (q (q (w 0x7742954041851a 0x442ed82ed00a3 0x11b400c846301ce 0x1c1c52281df05fa) (w 0x1c2c44f89e880cb 0x19600c846300ca 0x1d1450586ff01f5 0x39444e2815716c6)) (q (w 0x167c4358bd30ff6 0x118c2418ba903aa 0xbec00c8e630056 0x16c024846d03d2) (w 0x176c2ec806f01ea 0x10407780650f16 0x62032cb151a52 0x227c44a40698906))) (q (q (w 0x39e03482ed00d7 0x116422d8d3b052d 0x10c4a940fb878a 0x7543fe8553027b) (w 0x167c24288f90582 0xbec4b783468287 0x53e020806900d6 0x640d181430315)) (q (w 0x19423681e905be 0xbcc50480e70056 0x104034806b029e 0x1b1c2e5813c81cf) (w 0x1c5c015859f0582 0x29c4af88f91266 0x1a423681e905be 0x50e020806501ce)))) (q (q (q (w 0xc841a382490315 0x64034806b07c6 0x50c032804105f6 0x1c5c25280fa8287) (w 0x24cc4378afd01f7 0x64242895f11f2 0x11b40f482fb05be 0x104032814301ce)) (q (w 0x50e021893281cf 0x263a073c06901cd 0x642318afd01f6 0x11b40f482fb05be) (w 0x19443788f90082 0x10c2a981b681f7 0x3ce416081d50ffa 0x23e416f87170056))) (q (q (w 0x257c66286fd0032 0x7a403280e701f6 0x640cf804108da 0x10600c848500ca) (w 0x1c5c08085db0f89 0x263c03280a70082 0x10600c846300ca 0x1c5c1e280430a99)) (q (w 0x19602082670346 0x220c06580d50f15 0x10400c848300d6 0x13ec35d404180ca) (w 0x10602080ee80cb 0x642418dc306a5 0x309c07b40a78082 0x273427c83170e12))))) (q (q (q (q (w 0x2cc430489ad0546 0x24e41a589c516c6 0x164c34d80b30906 0x46408a40cb8bf6) (w 0x31c449a89cd161a 0x1a5c02a8817184e 0x32c40687fb012a 0x118c3a880730b26)) (q (w 0x7a434d8353015e 0x120c05388f50042 0x32e02080b30032 0x1c2c0ef8a4500a1) (w 0x1b5c0658a1d0e0e 0x8403980af08c6 0x6424180a711ea 0x1d3a028c0410166))) (q (q (w 0xc5432a816908aa 0x2734150829f061e 0x13438780f30172 0x99440881b50092) (w 0x1ff43b987491352 0x20c45e98183100e 0xac73180950e26 0xbb442e8761127a)) (q (w 0x7a402887450dfe 0x9405388f50042 0x120c3a883531272 0x2cc05784630696) (w 0x64039856d0082 0x64059819e809b 0x136020804d00a3 0xaa028c0510081)))) (q (q (w 0xe24769405580aa 0x29e133838480e7 0xd4a057cf090a85 0x2cc49b806b00e6) (w 0x2a0a039c04d0082 0x24d40578bd30b96 0x250437f81490ec2 0x200c4e287ef16c6)) (q (w 0xac04a859f0ff6 0x358c079886b00e6 0x64035812103d2 0x15c31280a711ea) (w 0x2cc49b835306fe 0x1a4028804d0082 0xa3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,231979223440663917566649083371293077455485437705601028),(2,2531914614652254937633266160316485114300921305664575389700),(3,140202094755926),(4,17614015394803177156301048845757890564),(7,119860593524871),(9,119860593524883),(10,85771705958428),(12,704564),(13,2576123542325499870564838168502313),(15,59490174111854413818046196602341072937),(16,16980385847),(17,16980287575),(20,71946615464798615456273562756710735901),(21,1376296),(22,11437260579666835972103),(23,7261870192367526728186649626689543),(24,886463599641382996314285588558),(25,117660025880662),(27,104465886683271),(28,117656200593463),(29,93997819861729392307134505),(30,927845989125062799),(31,123709420920918),(32,1212468),(33,1876181),(34,1085495068176449671),(35,123709421158485),(38,843828),(39,520010609877152226476819235011253307211807),(40,925748),(41,1085495066833854599),(42,9195020328),(44,9076766473644577833106),(47,16980385975),(48,1080995317645107374),(50,314474553079777633937241112607),(51,123709421158486),(52,696372),(54,933438225492831272879184601129),(55,1966192),(56,123709353992340),(58,9335133495515099644110),(59,345767763177487919217608598580163079487623),(60,954848891298914397),(61,117112150016204),(64,38387896287281850947977286),(65,3099179117818564100100),(66,2150170652589545835751205056823317),(67,13208949690512576405571),(68,15101255893),(69,37782769200088648121753620),(70,140200014921878),(71,15100993648),(72,59489565134428437384166937531401969670),(73,14295687315),(85,132506990682281),(86,130869356190022906444947485),(87,9445759910163349291144),(89,14295408692),(90,16980418723),(91,954848892909928501),(94,1013428127349784711),(95,14647106643980540108804),(98,93694961005834405560000519),(99,1135023664799686749),(109,959367336615452819),(112,15385134050509878386741),(114,126458200227942),(116,132506252402847),(117,631425289133821359568839098464),(123,2576175538829796663166556833333304),(124,9408965512754818957487),(127,118211393126535),(130,132506252443856),(131,14020088513049064284189),(132,1044931881580167208),(133,14020520860264572559389),(134,762635749590127712468703043637),(136,633899657944387576351117729954),(139,402943173672859391873706630938115130556425),(141,9297978754047796494389),(142,1148557008704086178),(143,67103315804720627518144646),(145,9445818460807936663688),(146,8080633258427125235856),(149,93693817303195486557298695),(151,140202833797325),(152,1148550411634475177),(153,9298167940976811319452),(154,2089338271200011277764908911198212),(155,17114325164),(157,131956496613585),(158,123159597318240),(160,9798991985),(161,125909114552404),(162,1008927826794635420),(163,218259904036963),(165,1139543212245352610),(166,1031441426749825045),(169,16980041840),(170,1072087508158732360147104243748),(176,139103322161238),(178,14363033697),(179,419244492735331102007930362238493387800582),(183,37782769200086448896974868),(185,94569275629621),(187,255046175978743030759926603796),(188,125355869642805),(190,1720444883153936415),(194,127008023134391),(195,117659959017558),(198,17614340000011127101951973209923690502),(199,123709822853201),(200,140204712837206),(201,562205957467291201811266284452632578154537),(202,9445881516150992003248),(206,13873091080593506869304),(208,5152182697260149988038649223512092),(210,819750800968704134),(212,1035923583082487942),(213,1035927981531652230),(215,1153061708514468047),(216,15099961385),(217,37782769200084798824284189),(221,62645062229639214594139666909661421609),(222,16980386007),(223,1108009218089869462),(224,132506654629974),(225,37480611392548597035008028),(226,500935525572409285429454095356918424567849),(227,309519165776233357734404456468),(233,1040411787399315542),(234,206715769782313),(238,9445867996554674692252),(239,16175079646),(240,1013431426489106595),(242,139103657705574),(245,102266259734690),(249,37480611392548597034950684),(250,940927521757234823741596647469),(255,1884323),(259,1135037413527748797),(260,210023767433310),(262,1099010815599329485),(264,14429618311),(265,886396201694690895436865437737),(267,8620969961438410917737639629439023),(269,120960574922900),(270,314473645684224953690861387807),(271,139104327958615),(272,314468810017930061362114166815),(276,68176902283348),(279,1966243),(280,131957436235919),(283,633902378433359641576700772559),(288,33853833920188962826453008),(291,77078097879504492896207005),(295,140754602959063),(300,11437553313092724842518),(303,1153060606855192764),(304,15385134050510213914643),(305,93089501971846010809688084),(309,532378296307400570040306032681),(312,945896811412547764048678862926),(313,13208422760010325221414),(321,1085494518890553540),(324,574474002033395896488501248134),(325,114361021636750),(327,1148544913472413903),(329,14363033686),(330,1153061708313092311),(333,1396146124611698710),(338,3837193013549355737107),(339,74357129229051205103542439),(342,609137834401373061459521863817),(343,11363865454472730157085),(344,104465886920854),(345,93092785694954764145934377),(348,139103255052384),(349,8191322731717904744593),(354,314468205850078081185541775382),(359,881482220727887451853708238889),(360,130870721258093759498174490),(361,38388006967750141629939768),(363,38387564205356127059689528),(366,9335178530960543686844),(370,139103523487844),(375,11363757346091440709661),(376,1139543212245655728),(378,117661972037718),(379,6004227140827238724051403456978982),(387,77077913371533558110601384),(388,633901773527669423098173825172),(389,9298010295745312423989),(393,1013409977488539702),(398,32038858770779428822024222),(399,968362990125498422),(405,1139548160853319900),(413,11437445230550093045801),(414,118211795378312),(421,67),(422,1144037465621373086),(423,633902075796053850299794325710),(425,81922609545268),(426,108312768168070),(427,109412279795846),(428,116009349562502),(429,15234908294),(431,255046176605932330365764313108),(432,114859906916566564654850052),(437,125358554316997),(439,9003002016997143978134),(443,140202833797327),(451,1035945575865442438),(455,1153061707843297487),(456,127008023158919),(457,14430101663),(458,140202833830101),(460,981902380739707084),(463,70126110207823587592159368),(472,112710814679174),(474,9445872513900546457788),(475,113810326306950),(478,120407396073606),(479,421971238626495623837783361260723659489286),(480,119860593524899),(482,16443416628),(483,113945870734198511432958029),(485,76775681921134051743604901),(496,8458309562719169406249846012551209),(501,1148550411634614434),(503,11363757331797856657444),(504,34894767858756870265132534910787480476180216758316),(523,132506252263560),(527,2576175538225075449395465035399212),(533,120960574849181),(534,117112082825268),(535,860288146155643045),(538,17114833079),(540,9408924967162288111778),(546,77077138554231571340345501),(549,123709488152735),(550,14429905031),(553,140202431144086),(556,120960574849172),(560,1130537661654278292),(566,16980090932),(572,122060220711062),(575,123709488226454),(583,118209782268051),(585,14905446626656480772125),(595,9445881510652964200638),(601,69290329743051972336763571926949339177),(613,1139542661952815261),(623,1139542661952872654),(628,122408425186410819356295234),(629,1144031963700273247),(631,1396149973036736534),(632,106389051208812818512216095),(640,1135011021691519029),(656,140203907473567),(660,8892375605649576943782),(674,42374213577181429352227435052864430230),(681,1032506373524700886170258415676),(684,1139543212245262498),(685,9261373532570748764310),(686,107599010140684363212816420),(687,89464347826474012186419205),(693,25569329208),(697,140202833830071),(699,1153054011127603376),(705,8458292204962251379404155581276201),(706,9372026984762030350542),(707,8560329704324594188454),(714,124826276857168573564903465),(717,8080633274370178130068),(727,9408924972111029936290),(731,89464347826477860678443013),(735,210015244607582),(736,968356942811488319),(738,1720444882952609823),(739,138003139313814),(742,881451091072486303439392251945),(743,68009936450019195381588112),(748,16107430039),(754,134705074331846),(755,1085495067438268552),(756,12282134641),(758,2150098843603716459575852614696964),(759,138552828133500),(761,16174620835),(762,4612194980714644938793),(763,1135037413527748780),(767,16107888823),(773,93091014604860055328366597),(775,2109620692288900960890302295777300),(777,77380661402831324217827543),(779,1139527814586032285),(782,14295867549),(783,13134969046239419998249),(784,1148550411634589886),(785,9335047913376740253780),(787,4612154423028761206804),(796,9224385467181551575197),(797,1032478867289171909012273487901),(799,1139531666433941652),(813,1153060606586691772),(816,1153054010859233485),(827,1148557009375371469),(829,1153060607593390253),(842,20737491000),(846,1080990918592037060),(848,11363464597822077575188),(850,9445881510652964102334),(853,9408979014206107541666),(858,1080990919061856418),(859,118211393142943),(860,4612235504314862706717),(861,38388006967746293205286972),(866,131955825238167),(868,31435871618513509623963689),(874,12282159190),(881,609138438975003871658447847592),(888,1612349146651205670),(890,9076843046387410665607),(891,4686036004056255397944),(902,3481897),(903,1787965337157812228),(904,7261870194180952373618037546737702),(906,1823994134176776196),(908,732891939054749636707565772838),(909,1769972931565568044),(911,38388006945228841804013597),(912,3547445),(916,11437553313092724973609),(917,3252501),(918,1153054011328929965),(920,255046175978743031859639558152),(921,139654150996065),(923,140752589643984),(924,139652204838999),(925,1008926177124515936),(927,3252519),(928,8560329707622524969126),(929,89767428043307229095829545),(930,139652339761278),(932,3547433),(935,1783483730447679532),(936,117661972529180),(937,1819512527466643500),(939,9408979023553701060770),(943,954848892909838389),(946,1108003718115508390),(947,8783169755489636329807197258555433),(950,206715165794345),(952,68010231742054406217244806),(953,3547447),(954,14942340130748496445506),(958,732891937579010106412285345828),(960,7896026205551691227270),(961,1148550411634647238),(962,3187015),(964,3252549),(965,16107323526),(968,9076843046387410567303),(970,3318087),(971,131956026753228),(972,1878068121400131634),(973,9798991979),(974,14610298737421724516418),(976,125354124558436),(977,116558031536212),(978,2535581006038571652189612952322077),(979,138548264091772),(980,1108003719927218311),(981,27649703992),(983,116560514703444),(985,139647775719550),(986,1139532216055480416),(987,881482829618542753614930550825),(989,117657543163990),(990,106389641527148872808505361),(991,3514721),(992,100065357119542),(993,126453636186214),(994,123155101302880),(995,450648561495103836177270480937),(996,3416421),(998,132506721788068),(1000,438261907473437279668800921608),(1003,1052338497703708889209842769924),(1006,140204713033911),(1007,1080987620459790493),(1010,77380661434359820211380431),(1015,3481969),(1019,2576175538829833561149505236582446),(1020,15503909011),(1024,14429905059),(1028,633902378470266644921249882325),(1029,7221300422609028972431230869250068),(1031,93997782959226897801060393),(1032,10920936392637465042952),(1034,1144031413340717084),(1036,14429708424),(1047,107598382910851808959569961),(1052,628947897159989211547749826710),(1055,628947897750361596845895565510),(1057,9445881522746920943823),(1060,77078356178959722744570018),(1066,140202162675895),(1076,86871217586206),(1087,123709353918621),(1093,1153045214363558047),(1094,132506655137927),(1104,37389060891150720877353003612214059061),(1111,1148550411634450594),(1120,419245489656327940694835022079390155702278),(1144,3984960646211910934569),(1159,108314177585303),(1161,37783101282014371540017193),(1169,4686035992508094652447),(1171,77380144857964065217847501),(1172,93089354384378223936118804),(1173,135254360244371),(1174,116558031536215),(1181,1153061709118423223),(1189,108202919607636518030991401),(1201,139098019905623),(1212,1153045213625245893),(1220,123159665098806),(1221,123159665344596),(1222,15034138709),(1223,15034138836),(1225,1720444885033271358),(1226,14093884498192558907423),(1228,819750800968704151),(1229,140202833838288),(1233,933438225492831269580582469654),(1234,3383607),(1235,14093884498192760234015),(1236,3416445),(1237,9408884439714182652111),(1239,1153061708313116883),(1240,16980295843),(1241,945879886450947027661186392086),(1245,93694961032856553415680031),(1246,9445881522748330311893),(1248,140202162692255),(1250,3383679),(1252,38388006882168002063015965),(1254,116558366670878),(1262,1148557009576755388),(1267,13577312605488175251504),(1269,2287643992259098345492),(1271,9335151512112632447172),(1273,1387138925356941332),(1274,127008962699430),(1275,127008023134358),(1282,1035953273654026336),(1287,140753663434972),(1291,8783169831047500055721520677691433),(1294,1080945831702069300),(1295,262470492037476332793191841836),(1297,118210855977106),(1300,140754602557599),(1303,1148522370866495638),(1304,1135033565236396137),(1305,1107989974219931795),(1306,633901773896676373164203933900),(1307,132506252386461),(1309,1148550411634614491),(1310,127557107761288),(1312,3416373),(1315,16175079643),(1317,1153025969889755293),(1319,633901471333153050184327495884),(1322,3383655),(1324,116010759012502),(1325,7010478902823754031246),(1326,9371806280889344049310),(1328,1153061707440586911),(1329,13208765033582005379170),(1330,9371806280889343991966),(1333,633901471333153050184327495877),(1335,66498447197157976588894352),(1350,14020097521897922011165),(1351,117111746961556),(1352,10067542161),(1355,1228945),(1358,10067443733),(1359,9126993941),(1360,125358688600164),(1361,309521885637763895933809229853),(1369,11363464596172743024676),(1371,140752589611215),(1372,11437260579666835972134),(1373,13134545706772720951337),(1379,140750240481341),(1380,8855464076159572877366),(1381,93091900048575593386975273),(1382,1153054008375959714),(1386,117111747141780),(1389,9076798001590748463238),(1390,123159731953760),(1398,255046175978743031858834210824),(1399,9408825870374541697174),(1402,140752589668557),(1403,139100905914530),(1404,9445881522749001547966),(1405,93695551301644764466978838),(1407,14295474312),(1409,15385147554160190070813),(1410,1108005919286091926),(1411,139102516822173),(1415,1108007568553975958),(1416,14020088513050473570349),(1419,68010268689594547740885149),(1423,1148555360108077278),(1425,1098996520874180756),(1428,9445818464106941358256),(1429,127557309071505),(1431,11437553330685045284895),(1432,14093884496544566927454),(1436,126459138875433),(1442,118210789040275),(1448,17114259603),(1451,131956832239721),(1453,118210252169382),(1454,468407350286786580),(1458,1148550411634221218),(1459,1148538315932745878),(1460,139104395649186),(1461,140752589594829),(1463,1153054010859307215),(1465,9445881518898898518175),(1466,1153054010859249871),(1467,1153045213625295005),(1468,1153054010859167901),(1469,1153045214363574429),(1482,140200014921894),(1483,13208364209916567396390),(1486,981902929958592674),(1487,6247244621162348395399592877989894),(1489,131956697014313),(1490,1387141674270367764),(1492,117661972742198),(1493,9408924972660920287408),(1494,138552894742652),(1508,9408852905719624155286),(1513,8855391997672062066729),(1514,125909182636167),(1517,19932184632),(1520,1108003718585311410),(1523,77078245444448234050519202),(1525,1013431426018992285),(1526,7748489604918071411913246125047870),(1533,38388006927208945736409119),(1534,77380661380311127124476073),(1536,1044935729736769672),(1538,1144046262049292393),(1541,38388006927208945669283871),(1543,42540427933790804778730348264128422098),(1546,127008694296791),(1550,1139543212379906212),(1556,1720444883154198590),(1557,4686036005155766779960),(1558,2576128491667288936085707345477676),(1562,37480832969660160073408558),(1565,13577880060690558484528),(1567,140204712845471),(1569,108202698242201285109932073),(1570,14093884489946423025695),(1574,77380661434362020106969276),(1575,140202162667727),(1580,1148557009710989502),(1583,1135026966690889852),(1584,1035947774888738918),(1585,1657386792460812368),(1586,9371954918371362455710),(1588,122060220391559),(1590,208924121587772),(1593,208915598762076),(1594,1108003719927292039),(1597,9408965508355497582782),(1598,1720444884831576111),(1601,89466598545432033404174344),(1602,127008492937429),(1606,130857387729111),(1611,11437841544018766741542),(1615,123709957972125),(1616,1157525168114761782),(1621,93091014604860055328464916),(1622,1148550411634622679),(1623,13135104156977221902372),(1631,127008023158934),(1634,141304357847136),(1639,118203875909655),(1640,14093884496543492988990),(1642,623995532539951397781544075412),(1645,981902380337037398),(1647,118211594346631),(1652,13208332683068297371689),(1653,118211661512887),(1654,1044962121573073032),(1658,2941239),(1660,8228216247351033626654),(1661,1153061704151875741),(1668,127008492937366),(1669,1044960472104222856),(1674,633902378359595187678180262094),(1678,1040453574143000726),(1681,1720444885033402462),(1684,1212551),(1688,140202431144134),(1689,9408947495606859612358),(1695,140752589545631),(1703,132506654990502),(1705,14429708436),(1709,14429905044),(1713,1302663),(1723,113945944395045975534002214),(1724,73753367372096930460311716),(1725,1148557009711120574),(1729,9076847541189870796937),(1730,116009349562505),(1733,9933226007),(1735,14429520007),(1743,132506252386509),(1744,1108003720128938134),(1748,1098999269787607236),(1751,1008926177124515925),(1752,9445818463007429894320),(1754,12282224776),(1760,9445881516150320775343),(1761,1499271),(1762,86321663098964),(1766,16174620838),(1767,140202162692303),(1768,1108018014988288207),(1769,1148545463832297679),(1770,1144046262788145329),(1776,127008023134343),(1780,140200014823574),(1782,13134568225872583925796),(1803,9445881514501254660255),(1807,1139543212715376797),(1809,11363757329598631878676),(1810,1108003719927685270),(1811,1008892638194090080),(1812,1098995421161300116),(1813,1148544913002610895),(1814,1108007568553951367),(1815,1761415),(1824,1204360),(1827,139102651064525),(1831,1026943871617933408),(1832,3837174995301750308872),(1836,1153061706366836926),(1841,15100870713),(1842,123709823770783),(1845,1062977070777794597),(1853,1085476375002161288),(1854,118208171507848),(1861,1711437685778645052),(1866,14295474326),(1868,1040455223410442399),(1869,93091014622876103306788905),(1871,15385435768593221828628),(1879,14093884498193834369118),(1880,4686036001856560807992),(1898,10671546422),(1901,108203030288100962167349295),(1904,11274756149),(1905,132506520756388),(1914,37480611401557445557133340),(1916,314467903544966805623409025044),(1917,1148557008569884834),(1919,9408947495606993428642),(1922,1076464776828543126),(1923,419245489656327940694835022077740082954246),(1927,633902378470275652120437309614),(1929,1080989269927731296),(1939,9445872513899338244253),(1946,1035951070872674400),(1964,9408979022453518598306),(1971,9003078582042522960077),(1976,75566055071188231870718099),(1978,1008923424519667808),(1981,107601666449312979251273769),(1984,262463237855265752723526688774),(1985,93091014622876103441031209),(1988,139102919499972),(1990,93997782959210404992327709),(1995,9445872513900345131069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14450e888d131d 0x118c0348353126e 0x13402080b30032 0x10660786ca8033) (w 0x25aa026c04311f5 0x200418f40518086 0xcf46c780698f82 0x1ce0e7802a80d7)) (q (w 0x26f204ac62712b9 0x1be439d87b51ece 0x1c62053c4530a36 0xc5438680cb986a) (w 0x1acc1e78763061e 0x138c0bb8cab13d6 0x2c8c22b80990162 0x57c2c782bf04ba))) (q (q (w 0x52073c18311e2 0x2e467d829b1f1a 0x19742f28da10a4e 0x1914015818301ce) (w 0xe841ce85b30c82 0xedc1ab83b1077a 0x74c0ff87c306aa 0x1e840a0878b10d2)) (q (w 0x10c044833d1b1e 0x39e40c84630032 0x3ee23187f903a5 0x1e2c1aa83571cf5) (w 0x26ac3378b1e8203 0xf5439d81158a36 0x2d945fe81310b52 0x183437e8295113a)))) (q (q (q (w 0x12044cc85888233 0x26bc19683290cde 0x146c1c08621163e 0x48637e86890c1a) (w 0xa5409088af0e75 0x227437e860d0232 0x1b8c0af8cae8233 0x1f243e6802b1c9e)) (q (w 0x81400c84ef0ed6 0x153c2d386490b92 0x2d9437e86890c1a 0xcb409b830d113a) (w 0x250c197886f0186 0x48619488f90232 0x4844a985af060d 0x48644e832d0652))) (q (q (w 0x197c2d08dd301d5 0x1a2409086eb0cde 0xd02075c6fd0c1a 0xebc1fa864d040e) (w 0x188415c889d16ca 0x46437e860d0242 0x28a429140eb81d6 0x188444e8b6501d6)) (q (w 0x1a2409086eb0d5a 0x3ae08c86fd0c1a 0x254c3ec80ad0285 0x3734015801b1296) (w 0xb7c47c82bf12be 0x17e4182884f08da 0x2bdc30889550456 0x3cd200dc36d113a))))) (q (q (q (q (w 0x1844115801b1b9a 0x255200dc89d15ee 0x256c2c98f1313ea 0x46651e873a815b) (w 0x19d424e8d851ba2 0x242090c5a7113a 0x1db2048c54719d2 0x145c39d41318ffa)) (q (w 0x45c72841438a3a 0x7600e8082822f 0x2ea2041c6a71899 0x1e5a0a4c8f70046) (w 0x188a0a7c5150a36 0x174080415b89ba 0x5a62d382888203 0x11f42e382df0769))) (q (q (w 0x172405080b9026a 0x203c478835f0536 0xa640b48c610306 0x1eec1ad878b063e) (w 0xedc1ac835712c6 0x1e840af83b1077a 0x32aa050cee10056 0x117412e80990d2a)) (q (w 0x2843d1867f063e 0xd644b187bb1dc2 0xac3d0859d06aa 0x4d633e89ee8143) (w 0x5a63c581c103fd 0x5c6231816b86aa 0x5d602f80210f81 0x4120bbc5a103fd)))) (q (q (q (w 0x4163c583d107ae 0x1e2a0c5c4230f15 0x7820bbc35502ee 0x150c2a089790b0e) (w 0xd540a8817703fe 0x5de0c5878b0e0e 0x1f0440380290031 0x398c2ce808f0d2e)) (q (w 0x28dc05580150056 0x5d40bb87a10bee 0x76c3cd81410f16 0x4140b887bb06aa) (w 0x2ae0b887bb125a 0x2ac082c4850f89 0x17cc01540ab82d6 0x1e2c2d381fe8283))) (q (q (w 0x14a47c483c082d7 0x2ac3c581ff1362 0x36a44d8417182a2 0x19fc0b5817109b2) (w 0x5ae3d380ab112a 0x5a60b5848302d1 0x1c0c0b481010141 0x4d400c87a70f16)) (q (w 0x1e9c055835b0f16 0x4062d9802a8143 0x4ea0b5c4830451 0x440b4413b8846) (w 0x50e286814282d3 0x170205ac0b50295 0x19b4153414b819a 0x5d6345861282e3)))))) (q (q (q (q (q (w 0x1dc20bbc6890fc9 0xaf47c1418b97d6 0x68e28d828e833f 0x212207cc32d01f1) (w 0xaf41af41a78d4e 0x6de11786b4836b 0x183a042c3510109 0x180c3fb41c1857a)) (q (w 0x74e15e8766839f 0x20220ebc6890a89 0xaf400f41db8cfe 0x10633f8040803f) (w 0x282004c34b0011 0x12cc2c141e19142 0x79e125802a83c7 0xaa0f4c24d0055))) (q (q (w 0x95401541f18486 0x7ee2d2802a83ef 0xaa0fec5b10055 0x16ac01542078b52) (w 0x88e122802a841f 0xaa02ec05d0055 0x664015419b8336 0x5b60b6802a8333)) (q (w 0xaa0cbc1970055 0x72401541cb8396 0x7460e8802a8393 0x692015c1cd0055) (w 0x6b40d441a5835a 0x5ce0d681728353 0xfc20d6c1ad0b69 0xaf400241cd8b72)))) (q (q (q (w 0x8962d6878a800b 0x8946d7813b0735 0xedc1de80ab06ae 0x89602187a30762) (w 0x159c2b0820502e5 0x8b60fb81d08453 0xe8211dc2c30031 0x2ac11ec10100ba)) (q (w 0x34ca11fc3570f16 0x1bf408842438d12 0xb7c3e0868d0652 0x1f242c18a55003e) (w 0x1ff43fd87490e42 0x163c1618697100e 0x10c3d0842d047a 0x90c3e184870f46))) (q (q (w 0x2841ad80ab0f16 0x8f2088c35706b2 0x2ac3c5814106ae 0x37440698c64847b) (w 0x321465689f70d1e 0x285c04c87c308b2 0x1c843e48a551956 0x1a5c40387fd0ff6)) (q (w 0x1e2c02180890f42 0x8f4161835b0156 0x1eec034825d0876 0x167402187a080d3) (w 0x1a611e80690487 0x5450784a50365 0x1e2c050887f0e0e 0x1e840af82430156))))) (q (q (q (q (w 0x1a4082823d0086 0x27d40ff40158032 0x120c3dd822502a2 0x1a600a87a30f42) (w 0x2ac3c5828303fd 0x28600a892d0f76 0x2ae0f0850b0f65 0x2e43d982c50f85)) (q (w 0x2b6c23c868b0d1e 0xc7c22588690156 0x6416180a106ae 0x1a449687bb0b3a) (w 0x9c0044069802a 0x1a424387c4804f 0x8fa00ac0150f46 0x563c580150282))) (q (q (w 0xaa034c1f7068d 0x742015c1e902da 0x1a4c3b240a180ba 0x23433981d6820b) (w 0x7aa0a0cceb1bd2 0x13c20a8c1e90446 0x4041d141b3880e 0x6645ca41d780ba)) (q (w 0x7a602a80f283c3 0x520ffc01501aa 0x88e72080f301aa 0xde11180370029) (w 0xb4a0ffc09303fd 0x29400a42258bf6 0x78a11ecd5b089a 0x298c23c423f8b96)))) (q (q (q (w 0x1b7c05c84e70ca6 0x1dcc18c84ef05ae 0x1fec4e28a55100e 0x363a121c5fb0d2e) (w 0xcc47b424580aa 0x2a400a424b857e 0x25540cd80fa849b 0x167c2c980ad00ba)) (q (w 0x1bd400a40ad8c4a 0x168c2a5858507ee 0x1f12129c68f191a 0x1a3c56e81b700ee) (w 0x1de3fc825306f6 0x2e406c825911f1 0x269415f87aa84ab 0x95606c825511f2))) (q (q (w 0x2b412a8cbf00ed 0x1de09686d712b6 0x2b744fb81211a39 0x1a3c1bd87f900ee) (w 0xb7c0944077913a 0x10c40fa806302ce 0x38439089a90056 0x208c40e817b0312)) (q (w 0x264c10e856f109e 0x257434d8bfb0d72 0x139c632849f0656 0x1cec56e84790b8e) (w 0x75c51e8411084e 0x244409686d700ba 0x16b42a7807712aa 0xafc12e80431266))))))) (q (q (q (q (q (q (w 0x165c364402b8632 0x255415f83190056 0x36142f3402b80ee 0x3645a2847d1072) (w 0x16b401588f90d26 0xae44e812d0dae 0x18e69884c90889 0x22740318dcf0e75)) (q (w 0x38616f812680c7 0x33e06780c90029 0x486058805d01e9 0x1a5c4ad823f0ff9) (w 0x49e2ce82c301d6 0xb0c11f87fd03a9 0x2b3447c41678b3a 0x160c52a801f05be))) (q (q (w 0x1fec3a487210f92 0x227434b88070ffa 0x59c4ad859d0586 0x49c4aa8167198a) (w 0x257402189530242 0x2c454780630572 0xccc0d4401f8032 0x1fe4137848f145e)) (q (w 0x3c402e8057002a 0x2b744c7406381b2 0x4620c4c0ef003e 0x38bc71341d79a62) (w 0x7e00f898f0312 0xb040c189a30d2d 0x3644aa88f90b2e 0x114c1b6837b0172)))) (q (q (q (w 0x1b434b41899a62 0x1cec28d847880db 0x7d6229889d173a 0x295414f84671885) (w 0x29a10ec183134a 0x1a0c44e81a715ba 0x210c3da40a78876 0x257433f86f913ba)) (q (w 0x95621d82df05d6 0x114a0edc6f903b5 0x254c3418cd515ba 0x256c0ed895d0bea) (w 0x3dd4427825501d6 0x25720edc43b1bc2 0x254c0ed82b9024e 0xe1c1cd42598086))) (q (q (w 0x1cec1b1841b008a 0x23e44878de884cb 0x185402481a915da 0xe6c53583a306ba) (w 0x1bf44aa8953113a 0x96c600808c84cf 0x1c840148e9b11f2 0xd741cb87b70f9e)) (q (w 0x25542c88957113a 0x13ba12dc04312a6 0x2e418688f91f1a 0x1f1404b86ed1276) (w 0x1974332849b092a 0x99c12d845d08b2 0xbac0af8f75070e 0x1ab421e86fd0586))))) (q (q (q (q (w 0x250c0b3895b04ca 0x10c4a9895d12aa 0x67c10e875c812f 0x8762c8854704ba) (w 0xf842fc87d30de1 0x37a424a86eb02f6 0x25c02b8c011276 0x164444e82650d5a)) (q (w 0x256c37e82c305d6 0x2554194868d02ce 0x25e021895312ba 0xca404b8e59046d) (w 0x256c37e821d11f2 0x10c4a982c302ce 0xbac12c89551286 0xae400f884f12ba))) (q (q (w 0x23e43e88650812f 0x2b5422c808d07ba 0x3dd41b6804908ea 0x11413383a50872) (w 0x256c37e841b0e5a 0x391c1b1895d02ce 0x25c6e781890e76 0x57c12c89550586)) (q (w 0x7c44e804312a6 0x1d7452a8090808b 0x9740cf8f8d0256 0x3646c1806a8123) (w 0x1ec43c2809111f2 0xb0c2c584490912 0x4f44aa843b08c6 0x213c12a868b008a)))) (q (q (q (w 0x76c4e0886f003e 0x3bfc1a34091803e 0x87447c868d0652 0x49c4ad8955198a) (w 0x10c17589530bea 0x2444a182b912ba 0x7c427889d0586 0x254a022c019008a)) (q (w 0x167c2ce895b0f06 0x1ff458180188123 0x61204bc2c10d2e 0x24404b88f910aa) (w 0x97c34e409186f6 0x1be4075811d0cb6 0x68c39d809112ba 0x213c44e898f0312))) (q (q (w 0x2460228933003e 0x19f40988e9f0105 0x97416085970df2 0x49c04b895c824f) (w 0x27c0da89530b2e 0x290417740978032 0x1aac14d895d0ed6 0x22740fa873b0172)) (q (w 0x27c0da8953012e 0x25540c181890032 0x257425d816e812f 0x1d7c0d4822b0fba) (w 0x37a404f82c300c6 0x25c47c80d90032 0x7c427898f0b2e 0x2444aa80451266)))))) (q (q (q (q (q (w 0x196464b8c7a808b 0x29544a58c430bf2 0x722048c183134a 0x65c6f440978466) (w 0x154c3fe40d581aa 0xafc5ae86970132 0x4c67ba80f4824f 0x3c4c09388f901aa)) (q (w 0x2574175805d12b6 0x254c00c884f0572 0x33d455c413d8086 0x17e447c8b97057e) (w 0xd04324830d0652 0x5e40bd8201040a 0x255450281d10212 0x3ac37e81f70202))) (q (q (w 0x10c02e8953027a 0x11400c801f131e 0x1cb406b81f4827b 0xca409b832d0356) (w 0x6aa0b7c6fd01d6 0x1cec5f08a3d06fa 0x10e4185851505aa 0xd043ab82010a02)) (q (w 0x6540e8810902de 0x6444e805d0202 0x1bf40fb80eb0d16 0x3ae09e8045003e) (w 0x75a0b7c04500b9 0x114715820f06f6 0x4620c4c16f027a 0x1104107837b0346)))) (q (q (q (w 0x5bc09e80450312 0x28f456e81f48233 0x62423880f28313 0x257425d87a48313) (w 0x345437c8094836b 0x6406c846f11f2 0x256c4aa85930d16 0x24cc04f80f30ce2)) (q (w 0x28d20ebc019109e 0x36447c81b50df2 0x75c1d7814503ea 0x19c4331818903fa) (w 0x256c00c884f1222 0x2da0a2c93312aa 0x364031808d04de 0x25741758b5d11f2))) (q (q (w 0x213c499809f0b26 0x7f40bc41898032 0x7c411581c903a2 0x1a2c09b8f0f1af6) (w 0x25540c486f90032 0x3ac4ad816f0232 0x6d600f8045027a 0x23e44f982bf0d29)) (q (w 0xf7c105832902ae 0x19ec18185f11e1e 0x1cec0da81d903ce 0x313c0c486f902ea) (w 0x213c499809f028a 0x1a2c00c8045003e 0x25542c9816f027a 0x516075895b0232))))) (q (q (q (q (w 0x210c05387b50081 0x29e21d86a70df2 0x49c5ae814d12a5 0x29c4ae806b0f4a) (w 0x164c0a282550876 0x256c0b7811912aa 0x11400c813d01d6 0x7e00f884f1222)) (q (w 0x11613c8277038d 0x20440e84650f31 0x1ae2a3869b1d5e 0x139c0a18bfb10dd) (w 0x3b4159820e8103 0x27dc33a8d85107e 0x94c35b80d312a6 0x1fe41bd868f10de))) (q (q (w 0x1c8412e889d00ee 0x2b415f8697100e 0x7c4af895b0032 0x29e02e80f280ef) (w 0x90c43780d30326 0x295403b89550bf6 0x6415f86970ff6 0x7c4ad80ad12be)) (q (w 0x1dc2ff88f880ef 0x2b625d808a80ef 0x17449982c30b2e 0x356c07980991eea) (w 0x3641bd837d12aa 0x18940a9895d05d6 0x6411e884f00ee 0x24cc18689c881d7)))) (q (q (q (w 0x11f46d084e719d6 0x54c4ae80eb08f2 0x189400f895f0032 0x213c06c869300ee) (w 0x1fe400a40eb847a 0x21ba09ece2f0233 0x7dc08441459cfa 0x1740738d0a829b)) (q (w 0x257c18c802b0f8e 0x3ac47c8077003e 0x110c09e89550032 0x1f1456e847909ce) (w 0xd74398402b9c5e 0x8341cd804912a6 0x29c0a1841b147a 0x1974334802b10de))) (q (q (w 0x2b743e284791256 0x3ac47c82bf00ee 0x4f44aa8e2f0032 0x3dd477c89328057) (w 0x157c3eb40e78132 0xc6419d89eb0ede 0x6e402480e7028a 0x60c4a9815f0e86)) (q (w 0x257c2c581010b5a 0x23e415f8077003e 0x2554717801901d6 0xec19d4143827a) (w 0x27ac56e8a9c8077 0x744084817b02ae 0x1b20b7c01903ee 0x1dc0b7806d8b2e)))))))) (q (q (q (q (q (q (q (w 0x6407588f9057e 0xac1b6813d12aa 0x1b402e416f8286 0x3ac47c82bf02de) (w 0xdb409e89550032 0x3b8a036c1430056 0x11ec0408bdb1906 0x8a409a865d12ba)) (q (w 0x165c00c82bf00ee 0x21bc06980a70306 0x7c4af806d0632 0x3ac47c813d12aa) (w 0x50c015838d0092 0x20671787c50886 0x4d677183cb02e5 0x2043348b05173a))) (q (q (w 0x4f403b8019113a 0x34c05381430056 0x257c036831910de 0x20607588f9003e) (w 0x177c2ac801b0c91 0x213c04a8703016a 0x2040a280991c4e 0x38bc03b8019113a)) (q (w 0x29c2cb81430056 0x1b418c886f01a6 0x3ac47c801f12be 0x51200dc13d12aa) (w 0x1d0c07381b90092 0x60c00d895302be 0x21bc06980a70b2e 0x4f44aa806d0632)))) (q (q (q (w 0x3ac47c82bf1c5e 0x6e00c801f12be 0x25540928d4f0e75 0x23e418c81d310de) (w 0x30b454780931326 0xbac2ea817b109e 0x29544e281b907de 0x1d24390858303c6)) (q (w 0x1ff43fd8239046a 0x256c34b8e51100e 0x57c41a8f750f8a 0x15c16181670b3a) (w 0x2444024805d00b6 0x25744af801912ae 0x10c4a9801f0572 0xae00d8943131e))) (q (q (w 0x248c4378d630261 0x257400c801f12be 0x6c4a1898f0572 0x664116406d8056) (w 0x162c2ce8f13140a 0x79c0bc407792a6 0x664040c1d100e6 0x11407b4095841e)) (q (w 0x172c35d85fb04f6 0x3dd4078404580d6 0x4041168c01032e 0x2544aa804512b6) (w 0x644ab889d1222 0x13ec4a982b912ba 0x7c4af8db510de 0xac03688f900ee))))) (q (q (q (q (w 0x6c4a1898f0086 0xbac57f884e808b 0xb0c34b87fd0b06 0x1b447c8077008a) (w 0x10c4ae89530056 0x6400d898f0572 0x6140cc8a588037 0x9b40a8402b81b2)) (q (w 0x94a022c10503a2 0x89c0d4406b8ff2 0x9bc06f848f056a 0x3cc02a8e2680db) (w 0x10bc0e8407781de 0x1c6206fc2b1056e 0x1bf403440e78b3a 0x9bc00a40698652))) (q (q (w 0x1a82075c1e101aa 0x7ec3a040f785c6 0x37c03941058332 0x6e4025824080e7) (w 0x2e7c04d85ed0e32 0x32ac0aa82e705c2 0x182c3a4819f02be 0x5a2025c25d0e42)) (q (w 0x29540e940df801a 0xe7a098c8070ff6 0x2d9c21c80350bc6 0x2c511800f0a2a) (w 0x5e201ac6350c66 0x35c02c413d8402 0x2e21d800b01be 0x32a02cc04312d1)))) (q (q (q (w 0x1f6418783150e92 0xdb41e18c430076 0x1a2c229847d18be 0x2eb447881830a8e) (w 0x270443d8dcf0876 0x1bac30681a88077 0x364046867301f2 0x32e345832916b6)) (q (w 0xd2206fc0431461 0x56400440f98606 0x145403a89bc8287 0x1d635581a709be) (w 0x201c3b981830e21 0x520a2c7fb14aa 0x23d2007c00f0026 0x1e5a009c02100be))) (q (q (w 0x4be1bb8175025e 0x5461948b51006d 0x5a635284a70f2d 0x17e405c89af1791) (w 0x6ec0a282a106da 0x1dcc0d8850b0306 0xe540074145900e 0x1054007416f8cc2)) (q (w 0x81c0fb8bab1652 0x520c2c60d1476 0xcea006c011001a 0x241443d80118632) (w 0x3a0c4c98712e6 0x198429f84150982 0x144400741938a82 0x2de400741979116)))))) (q (q (q (q (q (w 0xd1a0d4cb7516f6 0xd240ff81cb14ca 0x19840cb820703ee 0x130409d41b58326) (w 0x5ba0e3c5410a7e 0x141400741c98a1e 0x74e5b581c70a1e 0x1cdc2a183dd001d)) (q (w 0x6ac0e541d7956e 0x10e43968205006a 0x36c400683eb0a16 0x7dc3278615032a) (w 0x14aa01ac1010846 0x1cdc527819707fe 0x520d5cd9f0a82 0x72e137805580aa))) (q (q (w 0x242442580c70f49 0x19c423b40c7927e 0x7c409b8a4a83b7 0x4de37f8cfb03ce) (w 0x4467208e2f0221 0x88a0f0c487003d 0x33400a41e780ba 0x44456e807683e3)) (q (w 0x4bc033407780ba 0x4460f086ff0906 0x19f40ba8083001d 0x7d611786f90d56) (w 0xd942f58e6b1565 0x7d40ba879705be 0x5d611786f90d56 0x8bc0ba8077018d)))) (q (q (q (w 0x201c390893303fa 0x164c47a82bf0d2e 0x263c0378111126e 0x17fc242893082eb) (w 0x520fac1111266 0x5d40fecb5101aa 0x3d4157884a82eb 0x24fc117805d026e)) (q (w 0x1a5c40387210026 0x44449b8593057e 0x5d60ba820180de 0x4440ba81fd11e9) (w 0x8bc03b898e82eb 0xb84152870e80ef 0x25a0feca1f0f3a 0x17f45cb89e702f6))) (q (q (w 0x12d4254853303fa 0x55c30588030fde 0x3b6c3908b9f02c6 0x151c3fd8a55005e) (w 0x1a5c403877304ba 0x35ea04bc2bf0b26 0x2ec2fc829d061a 0xbc3ca87150062)) (q (w 0x2646c584ee8063 0x124c3a98b5d061e 0x4fc04b81b30062 0x118c3458c3f10d6) (w 0x182c40287bf00ba 0x24243908b9f02c6 0x295401789391db6 0x1dcc12e85470ff6))))) (q (q (q (q (w 0x1bc2c98697100e 0x5d449a82bf126e 0x212c063898f0222 0x24cc49b806f00ee) (w 0x7d447a40318222 0x804018c1110062 0x2bc0ee838680ef 0x1bfc02e812f01aa)) (q (w 0x4ec117868d048e 0x4c03b88f50ae6 0x6408881750062 0x178c15681088063) (w 0x1454220843902da 0x7dc0ca8577001e 0x1de34586fd0202 0x5ec4f98a9f053d))) (q (q (w 0x17408481d102ae 0xd204bc25d057e 0x18940f08047011e 0x25a01ac0310dfa) (w 0x1a5c40387730e42 0x40403b89350b1e 0x24dc006803103ee 0xd447a82bf006a)) (q (w 0x48c20b4035931e 0xd403bc10100ba 0xc403480310dfa 0x17407d40318032) (w 0x1e5a01ac9f50336 0x17469881a3147a 0x1382034c37b041e 0x3d6404185150996)))) (q (q (q (w 0x3408e867d034e 0x15204bc6f902ee 0x3a057c0f50192 0x183437e8295022a) (w 0x1bfc0c28068818f 0x32601881e1008e 0x31a06ac295001d 0x1bf430682071652)) (q (w 0x1a401840c783ee 0x262c01880c7131e 0x2dc07a40698192 0x3402e81371c82) (w 0x1bec0c2406980d2 0x1a60348018816f 0x7641998f0517cd 0x31ec0308170818f))) (q (q (w 0x18606382b1145e 0x2e41b6855b0dd9 0xcec57d81bb061a 0x31e34588070ee6) (w 0x11e4338836d0121 0x2bec05c868b08f6 0x36419481408123 0x40637f824e8193)) (q (w 0x11c0f0411183c2 0x32403040478222 0x36404686730652 0xbac04c808a80c3) (w 0x212c03c82c300c6 0x10d449f823d0032 0x1a449e859f1266 0x182031c04711ea))))))) (q (q (q (q (q (q (w 0x11c47a850b001a 0x2e4684406180c6 0x31c186893709de 0x1dcc37c868b18b2) (w 0x24f42cf8697100e 0x11c00c80690582 0xacc49a406380c2 0xc140ad8f270612)) (q (w 0x5c0a140798032 0x20445ae8ab30176 0x24dc16f833b15f6 0x24e433e80970106) (w 0x1c843a486f908c6 0x1a5c40387730256 0x21ac160893d0b3e 0x6412e8069187e))) (q (q (w 0x18c0a78061008e 0x9740aa8b9e802f 0xb0434b88070e42 0x8c41e9828a8107) (w 0x2be4365823317a6 0x25c77d85eb002e 0x20c0af89350cfa 0x146c0a780791096)) (q (w 0x1dcc390812b00c6 0x6412e8697100e 0x167c4848939001a 0x184160868b127a) (w 0x21ac37c86a700d2 0x24da00bc047187e 0x27ca031c091036e 0x2ec004815d0abe)))) (q (q (q (w 0x1d2419d8afb0306 0x974160812b0e42 0x186c0d240098ee6 0x27d42d1854b0f22) (w 0x1e63458365191a 0x1074417835d0d39 0x1e449a81c50b96 0x18c0a78009126e)) (q (w 0x24cc14c84631272 0x1ff43e487730ff6 0x97456588030fde 0x201c390893f0032) (w 0x24f42cf80170d2e 0x18403482c1008e 0x5c67c8062802f 0x1dcc3fd86d70032))) (q (q (w 0x24f42cf8697100e 0x18403482c1008e 0x4c49f40178202 0x263a030c0470027) (w 0x1860308063802e 0x600085b71181 0x1e6023815111e9 0x20c000809b0005)) (q (w 0x212c1758e230052 0x1a9409d899b0fbe 0xc3c57d8937094e 0x242449c80c3062a) (w 0x1bfc18687490b3e 0x9745658773018a 0x754403872100f2 0x18c0d8893d1262))))) (q (q (q (q (w 0x5c00c806900c2 0x101461d4001808e 0x44358a611c2e 0x1fbc2cf830d0dfe) (w 0x18c0d881d51006 0x60238069127a 0x144c1978af502d1 0xcec4dd893710d6)) (q (w 0x1dcc00086ff0032 0x18c0d881d5100e 0x5c4988069127a 0xe62000c079008e) (w 0x150439b840107be 0x1bfc03e807f1336 0x8cc5e9805b084a 0x11c00b80630002))) (q (q (w 0x7e40b9400180d2 0x16e1948904802f 0x1bb2030c25d1595 0x6ec186836d03b6) (w 0x1a2c2858697028a 0x18e00086fb00d2 0x640048cf9018d 0x165c11d86fd1272)) (q (w 0x9ac0f68463100e 0x189402380690dae 0x35e40f540798002 0x19a4041810302ae) (w 0x212c6e081390cba 0x3c577851916e6 0xbdc2d6886b0a42 0xc3449a80b90186)))) (q (q (q (w 0x6419d813115f6 0x1bf44848939001a 0x165c023823b0002 0x60c40387490ee6) (w 0x33ac66f407d80d2 0x1fe37e83290196 0x8ec2cb80790d2d 0x44c7807f11ea)) (q (w 0x35203cc04700d2 0x24dc306838f115e 0x1bf4006898f00f2 0x31203cc001008e) (w 0x24c400c807d04ba 0x1a5c403877300c6 0x11c11d80790b2e 0x23c47a406380d2))) (q (q (w 0x4312893700c6 0x1e41f58079008e 0xb72000c00d0002 0x2641ec8ba505be) (w 0x19fc26c8e2908ae 0x18e263800e808f 0x10ec71681f108f5 0x102034c68b0002)) (q (w 0x19dc26c86f900ea 0x106006843b0d4e 0x1d63628a330029 0xf1421d80b31c51) (w 0x5406b87a880f3 0x421d868b0152 0x3c10d800080fb 0x22e034851b0a2a)))))) (q (q (q (q (q (w 0x91402e833d0029 0x378408c408d8002 0x16c03a40918876 0x2c34b8131120a) (w 0xb0c345809112e6 0x10c4b4897b011a 0x146c28a800f0082 0x2412005c00100d2)) (q (w 0x22bc03f89730076 0x10c4b4800b0c4a 0x3c020808d0586 0x4034851b0a2a) (w 0x1ef441b400b801a 0x201409987bf1656 0x12dc03e86970116 0x142c27385f510a2))) (q (q (w 0x6b430e83630586 0x146c28a800f0122 0xee000804300d2 0xec175816710a1) (w 0x10403780430c3a 0x1a428d8515001e 0x184004403b8002 0x21c44b088fb00b7)) (q (w 0x201c390858318da 0xb0c34b87fd1352 0x2144109885280eb 0xba417582e30236) (w 0x1a5c3fd8a5500ea 0x10c30e88af00fe 0x147c231800b0076 0x3c020808d0586)))) (q (q (q (w 0x4034851b0a2a 0x22bc59c400b801a 0x2c2cf806f0086 0x146c28a800f0002) (w 0x1e4006808d00d2 0x146c28a800f0002 0x1a4285801f00d2 0x11424780548017)) (q (w 0x2da200fc2070332 0x3bd4140403b801a 0x3400f404184fe 0x1160588850803f) (w 0x38bc034ce410029 0x199c31c407580ba 0x98a03cc441037e 0x151c0e0407d85d2))) (q (q (w 0x1fe4ba890712d6 0x3a62045c7070351 0x1324007408d801a 0x337c00a409189b6) (w 0x3a04bc43b01b6 0x6fc00740a9960a 0x345ce40b388fe 0x31e00686168187)) (q (w 0x173a064c00d06dd 0x346c240cb801a 0x3660068b1681ab 0x288a06dc00d0575) (w 0xaf4655400d801a 0x16b409a410184ba 0x3bc05280548207 0x2ec387405581e6))))) (q (q (q (q (w 0x9c0dc40c18182 0x3ce32f8460804f 0x152c0cc81fb0b01 0x10c0e981aa8223) (w 0x5e208ac7070846 0x72c03940f981f2 0x1a441038199056e 0x47612680f480e7)) (q (w 0x48e0f4824d01dd 0x1da097c6ff03a5 0x296c01b40778e0e 0x34419380ef007a) (w 0x9f47c08280807b 0x4ce02189608263 0x3a057c0af00a9 0x1984445819716de))) (q (q (w 0x2be05880ae826b 0xcea088c6910221 0x106161825d0082 0x213209bc1e512e5) (w 0x253a09cc8590046 0x17c483413f82c2 0x8c4c340218042 0x254202fc4630e8a)) (q (w 0x2c4834141800e 0x2c4a3414391ee 0x2c4a7414592ea 0x16f4167414f930e) (w 0x175c74541558b72 0x2c43e415b85d2 0x2c4af416190da 0x52448241699286)))) (q (q (q (w 0xa74016801c8293 0xafc12e831107de 0x5b62fc8926803b 0x39c10c82151855) (w 0x2714403874918fa 0x1a6c16186970ff6 0x18e26c806281cf 0x1ff413e85510f31)) (q (w 0x250a0b8c8070e42 0x4c4994173827e 0x2c010895e82eb 0x33b2010c14f02e6) (w 0x5de60a814f8276 0x5e64b5800b1289 0x6164a6800b1309 0x41649a810511e9))) (q (q (w 0x25220a9c15311f5 0x187c22b416b82d6 0x120c0118012832b 0x25020d1c2b902e6) (w 0x696005895f0112 0x181c0bf82730db9 0x71c5b5819682ff 0x216c005884c832f)) (q (w 0x6a60008940834f 0x25440cbc6ff032d 0x6960d281a91286 0x3cc03d8639001d) (w 0x1c626880711cca 0x58203cc07901b1 0x166438f407b834a 0x88459840d98b96))))))))) (q (q (q (q (q (q (q (q (w 0x29544e28b11010e 0x1ff43fd83c71352 0x17ec2c982250d2e 0x32fa043c69b0c4a) (w 0x2ce443888fb01c6 0xfbc18e40f38b3a 0x139c0af80e71326 0x38c04b8b0f10a2)) (q (w 0x1fec4e288070e42 0x1dd204bc69301e6 0x1d4c2ea8c2919a2 0x39c0f183ef063a) (w 0x25c43880e382be 0x201c39087fd0d36 0x25e07987fb138a 0x1a6c04b80e311f5))) (q (q (w 0x271440387210ffa 0x214204bc0f30ff6 0x1d3a071c87100e2 0x30c35b40c18182) (w 0x18e31f84c700c6 0x30e07e80dd023d 0x165457d8ccf1295 0x39e03b897081bb)) (q (w 0x1dc00d40f392aa 0xdec0448d0a81fb 0x17407e894d12b6 0xbd207ec0f30b16) (w 0xd2208fc043006a 0x7dc383834714ba 0x47c07e41a5811a 0x47e0c58f7081fb)))) (q (q (q (w 0x5da079c0fd01e5 0x162c789894500ba 0x19a07ec5990c4a 0x3f400d81778086) (w 0x3cc07e803501e6 0x1745ea806881fb 0x3f44aa894712c2 0x6d2034c0f30b32)) (q (w 0x7dc3838349027a 0x2534003806701e7 0xd22003c01b128e 0x7dc38381a50a02) (w 0x7e00f800b0116 0x7a07ec1bd1209 0x83c0a7401f837a 0x139c0db413d80ba))) (q (q (w 0x21e401589031816 0x6140de8983011a 0x39c0038069003e 0x48403340078036) (w 0x6c0b980d9109a 0x61a00fc9450496 0x1c00f895102a2 0x1a660a813c803f)) (q (w 0xc6425682d10399 0x21c435e81130ba2 0x3641758e230e3e 0x271440387210696) (w 0x26a434d8b110ff6 0x23612e86970ffa 0x52073c069003d 0x214c02a80cd01ae))))) (q (q (q (q (w 0x1560de897301b2 0x15415f85ff11f9 0x1c31280e712c2 0x1a40a24007803e) (w 0x5dc00d801f000e 0x6a003c01b00ea 0x4d200fc6d701e6 0x7c03740558e0e)) (q (w 0x7c03b893c803f 0x7e003801b0906 0x7fc4328ed50245 0x9340cd808080d3) (w 0x20602e820f01ea 0x252053c5d9014d 0x29c43540cd80ba 0x5d40668ba91246))) (q (q (w 0x118c00f86250102 0x6a200fc0070906 0x1c00f848303fe 0x20409789068103) (w 0x6c241801f0352 0x2dc0794081800e 0x301205bc4830352 0x1e0407040cd825e)) (q (w 0x13440578e951a52 0x49c175885b102a 0x118c4b5898500be 0x120c0d480cd0532) (w 0x4bc00d40af8036 0x6a404080b7015e 0x1c00d8483003e 0x1ca040c043003f)))) (q (q (q (w 0x375405040738f5e 0x66408883fb00e6 0x7ec2a78ba9020a 0x1dc05340738002) (w 0x5d4050c92310d6 0x204000894100e6 0x6c2418463003e 0x4bc4ba401f800e)) (q (w 0x23f406788731246 0x39409b81ff0246 0x1c231801b003e 0x1741c880fa800f) (w 0x1ce03a8038803f 0x1ca040c485000d 0x1ce2b68007090a 0x2542040c56d0101))) (q (q (w 0x2040a180eb0056 0x358c08e402b80e6 0x55c0a6806e80e7 0x2bfc4268aa301b2) (w 0x7c02e820f128a 0x15b4003869b0086 0x97415f80810056 0x1c0c07c8108814f)) (q (w 0x180c0c640b783ee 0x5f4027802d1aee 0x21b42758319188a 0x1dcc3e489c500e6) (w 0x1a5c40387fd0ff6 0x253c05b806f0b32 0x17410789451292 0xafc0538043003e)))))) (q (q (q (q (q (w 0x1b5c2b680070696 0x23da015c0810056 0x10c00f805d012a 0x1a00fc0810056) (w 0xae00f856d02ca 0x174107837b1a15 0x7e00f802b006a 0xae06983930151)) (q (w 0x2ba01ac48711e9 0x10c00d8077025e 0x262201cc039090a 0xe40ff8907025e) (w 0x2060ff81488073 0x20ea04ac1ff11ed 0x23615f8923011a 0x1a4026811b00c9))) (q (q (w 0x1dc5ab806f011a 0x2bfc24280070036 0x8c01c801f00e6 0x21ea003c05d0086) (w 0x201c3b98b2f00e6 0x37c0a482bf0d2e 0xe400f805d000e 0x6a003c1ff0046)) (q (w 0x2140b84065890a 0x302c27e8b5d0baa 0x21b4175871f0d2e 0x2514039884d0b1e) (w 0x974021805d15fe 0x251c4a48449057e 0x1c01c869b003e 0x302034c007012a)))) (q (q (q (w 0x182c0be89b302c6 0x213443684eb173e 0xbc0b98aff00e6 0x1c8452a89c5042e) (w 0x201c3fd88030ee6 0x25142c78547033a 0xafc12e804300ba 0x252401c86d70696)) (q (w 0x1a44a7801f128e 0x1e0348081000e 0x7c00380310e71 0x2ea424180a0803f) (w 0x7c00384850036 0x120c2428174803f 0xa4c0f38007003e 0x21aa003c075000e))) (q (q (w 0x121c49b401f890e 0xc62438940805f 0xefc35182e10c75 0x4ac14e80830176) (w 0x1ff41a5825d0632 0xb0c34b88070ee6 0x1fe40364039800e 0x1763498007002a)) (q (w 0x29bc2e482030ac5 0x107c16f86f70252 0x348c07b807d1182 0x1c8400382c30696) (w 0x1a63fd89c5100e 0x1a40c483050169 0x201c3b982110132 0x16b40298209004a))))) (q (q (q (q (w 0x1fec52a89c502fe 0x2c00382c30d2e 0xdf406b847909ce 0x1a63af80f080a7) (w 0x7ca036c00b0e65 0x2d7439489f3134e 0x14c43988fd02fa 0x43c108809900da)) (q (w 0x201c390877300d2 0x27142738209069a 0x1c16186970ff6 0x19a432e8c650086) (w 0xfd4293849f1072 0x2c02b85ad0746 0x14e1be80d708f2 0x255447c801110dd))) (q (q (w 0xd2008c00702d2 0x35c23c84e70b2a 0xb0c34b87fb06fa 0x2c018806f000e) (w 0x440218053005e 0x1a5c23188070ee6 0x2302029c0070586 0x3ac403e830d158e)) (q (w 0x18f46328e1f0312 0xe7407f86410c8a 0x2640588d0b06d6 0x1c843b9834b0422) (w 0xd3402b8025100e 0x35c23c84e70412 0x1a5c3fd89c506fa 0x14c00580070586)))) (q (q (q (w 0x21c401c885080db 0xd742718abb02a6 0x1c22d8b23092a 0x1ce21d800b069a) (w 0x1c4d380390081 0x271440387210ee6 0x32847cb40418ff6 0x2a3478385c90312)) (q (w 0x23ec422815f1bda 0x2c00382c30696 0x285c020887080eb 0x1974039809900ea) (w 0x26a43e487211b42 0x201c3b980110ffa 0x8242e3802508c6 0x29544e2817f00a6))) (q (q (w 0x1c16186970ff6 0x35c23c84e70016 0x5fc036806906fa 0x1a5c3fd89c514aa) (w 0x139c02b80070586 0x18941be80d708f2 0x5e450b8142804b 0x1f244038463004a)) (q (w 0x1a5c3fd8a550ffa 0x9602980070586 0xe4394806d10a5 0x94439897511fa) (w 0x139c10488070ee6 0x27141be80d708f2 0x1c16186970ff6 0x165447d40258016))))))) (q (q (q (q (q (q (w 0x214a020c0071576 0x10443988fd0072 0x32422d809900fe 0x10ec6d08c650cba) (w 0xe8468583f506ba 0x9403781ad0746 0x11e4273820900a6 0x1f2406b805706fa)) (q (w 0x1a5c3fd89c50ffa 0x9600382c30016 0x1dcc19d8319003d 0x1c1618697100e) (w 0x7c0218034803f 0xc64438401f8086 0x1c161833b142e 0x1ff43e488070ee6))) (q (q (w 0x3892020c7fb14aa 0x24432e8eb10296 0x2c1c2158b230312 0x201c3b9843b049a) (w 0x1c161800b0d2e 0x14e43284f3006a 0x23d433f824d1645 0x211454684870312)) (q (w 0x23ec55d835d00a6 0x201c3b9801f0082 0x1a5c3fe89a90f92 0x7e00382c30016) (w 0x2954403877301b9 0x1c16186970ff6 0x1df455940418bf6 0x50c004818302b2)))) (q (q (q (w 0x118c00f897f02c2 0x1a5c40387210e92 0x2600382c30016 0x3b40f780491ca1) (w 0x5455980a50386 0xb405c80bb077e 0xc6439489b310a6 0x13cc0be89a70072)) (q (w 0x21cc4ba88fd12da 0xd2c00880250012 0x201c390877308c6 0x2c34b87fb138a) (w 0xdaa004c0070586 0xd341ff80ff191a 0x35c1c88d091072 0x23e2008c37b0d1e))) (q (q (w 0x4400a401f806a 0x2c00480118ff2 0x283c08581a08013 0x22c0ef870709ce) (w 0x2c34b87fd1352 0x9600480070586 0x2f40068667023d 0x327c23c847f0166)) (q (w 0x214c27784e70172 0x25b401c8319132a 0x1fec4e2804110e6 0x62434d802500de) (w 0xb0c34b88070ee6 0x240de80070016 0x219404388fc801b 0x94037800d11fe))))) (q (q (q (q (w 0x201c3b981890d36 0x1c00582c30d2e 0x50a006c009037a 0x25fc0b0897500b6) (w 0x1dcc2318189001a 0x2c34b88070e42 0x240de80070586 0x77c44680aa801b)) (q (w 0x19d45f640498ff2 0x2e468489f709ce 0xb0c55c84ef02f6 0x14e1bd868f000e) (w 0xc6443885cd10f5 0x1ac34e835d00a6 0x201c3b9804900de 0x1fec4e287fd0f92))) (q (q (w 0x1c161800b0d2e 0x3460a813b037a 0x2b247bd40538012 0x94035869d11f6) (w 0x1f2402980fd0d36 0xb0c00586970ffa 0x3460a813b000e 0xd742e640258012)) (q (w 0x1bc035869d02f2 0x9401081430092 0x14b40068c150276 0x1a5c3fe87c90012) (w 0x2c23180070586 0x36226805c8013 0x22012c02f12a9 0x4cc0124009801a)))) (q (q (q (w 0x1c00485970b3a 0x254c2438934801b 0x2c008800c804b 0xd3c4468118801b) (w 0x1c1c211850903ae 0x167c037800d03be 0x2c00380090b16 0x3c54881248013)) (q (w 0x162006c61d0162 0x2640078cab008e 0x31a410886670a2e 0xe4c00382c318ea) (w 0x4621d825d0012 0xb0c4b98a1712d1 0x1ff43e48807000e 0x18a023c7fb14aa))) (q (q (w 0x4412680471c8e 0x10c40387210012 0x214c50b88508023 0x10c0068011151a) (w 0xe4c06980070586 0x26a43e488070012 0x363fd8a550ffa 0x11e4114838d1031)) (q (w 0x3c32e86690a2e 0x1c08185ad0056 0x241c980d30016 0x121c65589348023) (w 0x201c39080070586 0x354c004404784ba 0x1a5c00680470132 0x11e00880070586)))))) (q (q (q (q (q (w 0x23d47c48e47001d 0x3e0048393090e 0x56c243809711e9 0xd740078905151a) (w 0x11c47d88fd1576 0x26a4004812d0696 0x1ff43e4801102aa 0x3e00382c30d2e)) (q (w 0x23e44aa8a1712a5 0x1f244038011001e 0x1a5c3fd8a550ffa 0xba007c0070586) (w 0x1a5c0208955001a 0x3603780070586 0x13426f867f0329 0x241c980070876))) (q (q (w 0x1ff43e48905006a 0xbe00382c30d2e 0x31a406d80c30029 0x2a34757884509ce) (w 0x3447e88f9005e 0x24069800f00de 0x1fec4e287fd1352 0x3600382c30d2e)) (q (w 0x285c0bc80430061 0x344af89750286 0x1ff43e4880708c6 0xb0c34b87fb14aa) (w 0x92005c00b000e 0x201c39080070202 0x168c0768099197e 0x34c4fb80d5147a)))) (q (q (q (w 0x1a3c015837b0ff2 0x2c65f801f0012 0xb0c34b800901a6 0x143403c400b800e) (w 0x24dc5818852801b 0x3e00382c312e6 0x8403d86b9034d 0x118c62180410ca6)) (q (w 0x1fec52a8009025a 0x7e00382c30d2e 0x211407e8b030625 0x1bc006800f003e) (w 0x224074836d06f6 0x2c29681bd0896 0x1c16186970ffa 0x2e00480d308c6))) (q (q (w 0x167c03780111671 0x35451e400d800e 0x1fe41bd89f70056 0x34c2c5800d0d1e) (w 0x2a5c01e400d8012 0xe4c006800b001f 0x20ea004c00901a6 0x8c43d400b8096)) (q (w 0x322006c00910da 0x4e433f84dd0172 0xc6401c894f09de 0x1a5c4038773165e) (w 0x240b580070586 0x7e0c889508023 0x240088485129e 0x604013829a8023))))) (q (q (q (q (w 0x4c4173809b005a 0x57c0cf81010c16 0x10c06382e5109a 0x2400382c30696) (w 0x97439087490ee6 0x1dcc3948485129e 0x1c1618697100e 0x44006800902d6)) (q (w 0x24242894e8023 0x84011801e8043 0x4600481490022 0x2409c80b100e1) (w 0x8401480588043 0x6c0b58b2f001a 0x1dcc00481730346 0x1c1618697100e))) (q (q (w 0x84097805e8043 0x524008801b02e6 0x10c4a240118012 0x1a011c0090043) (w 0x269c0a0802302ce 0x1a5c3fd89c50012 0x3da012c0070586 0x7600382c3003a)) (q (w 0x13a466d83e504e1 0x78c16f85d50b36 0x251450b819f02ce 0x1f241a580430c3a) (w 0x4343fd89c514aa 0x1f843a9884d0d36 0x26a4546801d0e36 0x1dcc39484490ffa)))) (q (q (q (w 0x1c8403080091292 0x1c1618697100e 0x96004802510da 0xb0c021823f1289) (w 0x504013c009000e 0x1a5c3fe8009004a 0x21c2012c0070586 0x1214012402b8086)) (q (w 0x12c51b884c804b 0x10c0138945129a 0x1a5c3fe88070696 0x9400d80070586) (w 0x2a013c0091292 0x1bc02a802b146e 0xb0c34b88070696 0x2cbc012801b000e))) (q (q (w 0xb0c34b88070ee6 0x25da005c027000e 0x6c005887500aa 0x201c3b98b2f004a) (w 0x9c00382c30d2e 0x10c02280e28017 0x26c04e80048057 0x1fec1a58e230106)) (q (w 0x97416180c50e42 0x164038773000e 0x201c3b98b2f0056 0x1c16187fd047e) (w 0x12940c7402b8036 0xac63985bf18c6 0x27143fe89a90016 0x1a5c40187ef0ff6)))))))) (q (q (q (q (q (w 0x9400d80070586 0x724028400b804e 0xae03787070326 0x924065812f10b5) (w 0xb7c1a2825704a2 0xac383819f0096 0xd2c4dd830d00de 0x1a5c40387210ee6)) (q (w 0x9400d80070586 0x9e008800b004e 0x21f4015c1af02dd 0x2612016c70700aa) (w 0xb60168879032e 0x25fc4bb86ff0055 0x9400d802d004e 0x142013c0110016))) (q (q (w 0x9c11f800b025e 0x1c16186970ffa 0x2e00880250036 0x160a012c0091312) (w 0x940268a370236 0x1c16186970ffa 0x2c48180110d66 0x9411f804c804b)) (q (w 0x1a5c3fe80110016 0x263a005c0070586 0x5ca008c00b0012 0x68c2f740258012) (w 0x2400580110a5a 0x2c0338010804f 0x5b4691402b8012 0x34fc2d684e70732)))) (q (q (q (w 0x43a28a4703be 0x24d4016c7070012 0x21ac49e87fb138a 0x1a5c4038773165e) (w 0xb0c5d4802b0906 0x9c0008745000e 0x9e00580090022 0x108c69f8b770731)) (q (w 0xbe3838009148e 0x21ac013804b0ea2 0x120c5978939127a 0xd2c00887450056) (w 0xb0c34b88070ee6 0x2c5d48001000e 0x2bec0a340278012 0xc018c0bf04c2))) (q (q (w 0x1c161834b02ba 0x2f4a001c74f04ba 0x1d242db89cd1522 0x2cbc01384830c4a) (w 0x1a5c40387730056 0x1d145d480070586 0x26400580090002 0xd401880a2806b)) (q (w 0x1ff41a5800313e6 0x743a7872b0d36 0x24e4390801300c2 0x1d14394802b0906) (w 0x2c5d480010022 0x2434b88070ee6 0xd82001c0070586 0x57c080855d006a))))) (q (q (q (w 0x743a787890006 0x1ca43fe89a90f92 0x1c8403089390ee6 0x9c24180130d36) (w 0xb0c34b88071752 0x40088745000e 0xe005802b0012 0x43a280290009)) (q (w 0xac24180131272 0x2c5d480270022 0xb0c0048697100e 0xec001c003000e) (w 0x16004894d129e 0x19fc26e86d50191 0x1cfc31481168017 0x19543a78b310dba))) (q (q (w 0xa6465589291016 0x201c39087490006 0x1fec4e287fd0f92 0x1c0af82c30d2e) (w 0x4404c85e88023 0x5f4279804f0636 0x1f244a480030696 0x1a5c3fd89c50ffa)) (w 0x24003815f0586 0x23 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,2089172),(1,12214665269),(2,558507933425123381),(3,434216),(4,1761333),(5,1139527815995301974),(6,959353590370443294),(7,113261979885718),(8,2576145825548438628963122399141917),(9,123709286219860),(10,1196166),(11,97317852454953),(12,52),(13,1835104),(15,139102583242838),(16,117662039179350),(17,117104699949109),(18,68176164077621),(22,945859036244284523664743833653),(23,8892344070003066380341),(25,117660025880662),(27,12752183442),(31,123709420920918),(33,1876181),(50,1835095),(51,123709421158486),(55,1966192),(71,15100993648),(73,14295687315),(86,309516445028871788381472006164),(131,14020088513049064284189),(138,9298244508218260373717),(155,126458199507046),(159,123709420437590),(160,117656200806486),(178,14363033697),(231,314474553079813667132507963450),(271,139104327958615),(370,139103523487844),(376,1139543212245655728),(421,67),(693,25569329208),(738,1720444882952609823),(759,138552828133500),(874,12282159190),(911,38388006945228841804013597),(930,139652339761278),(936,117661972529180),(983,116560514703444),(1161,37783101282014371540017193),(1169,4686035992508094652447),(1222,15034138709),(1223,15034138836),(1236,3416445),(1250,3383679),(1287,140753663434972),(1350,14020097521897922011165),(1360,125358688600164),(1489,131956697014313),(1492,117661972742198),(1550,1139543212379906212),(1681,1720444885033402462),(1761,1499271),(1762,86321663098964),(1842,123709823770783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2570404 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x341938093006d 0xb94005884d0022 0x6c4a780030086 0x10c172400b8012) (w 0x14005801e801b 0x4fc0048931129e 0x244c680058012 0x24002844900ce)) (q (w 0x2c436a80ee800b 0x263c004884d0006 0x24001803f0012 0x5042b58a8c8017) (w 0x2c00280070586 0x4600480030066 0xb0c00889130041 0x2c1758009000e))) (q (q (w 0x27c0564011800a 0x2c17580111262 0x2400382c3000a 0x52005c485000b) (w 0x12008c0931b86 0x44001401580ca 0x5404780028023 0x44009898e802b)) (q (w 0x4e00480050906 0x766e287af01dd 0x13ec2e281cf1a45 0x543fd89c50696) (w 0xbac35e84ad0e3e 0x4400089410d36 0x1a5c3fe89a90906 0x4c00382c3000a)))) (q (q (q (w 0x344732800e802b 0x1af4252801510d6 0x370c00e875105d6 0xb0c34b87fd1352) (w 0x4c34d8003000e 0x2400d80011282 0x1424180110016 0x1674004800c8007)) (q (w 0x8a002c0070006 0x121400380030b3a 0x10c08a8ba28017 0x1c00180050b16) (w 0x16004800b0036 0xbc2005c00902ca 0x9410f8c1d002e 0x17bc09b800b0036))) (q (q (w 0xc2cb859f0012 0x41a006c005000e 0x20743a884a51352 0x21ac016802f141e) (w 0x1bc24189230e0e 0x2ea43a2869b00ce 0x24006800b0036 0x400380030b3e)) (q (w 0xc2ce8aa1000a 0x60048005000e 0x167c005808f0035 0x6400080070006) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h44 h58 h59 h60 h64 h66 h76 h80 h92 h96 h100
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1107 85),(R u101 Z1999 101),Z2814⟩,⟨⟨Z406,Z3982,Z406,Z406⟩,(R Z1312 u58 58),Z2222,(R u121 Z2979 121)⟩,⟨⟨Z651,Z4060,Z651,Z651⟩,(R u96 Z1540 96),Z2406,Z3304⟩,⟨⟨Z944,Z4161,Z944,Z944⟩,Z1808,Z2642,Z3610⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1156 85),Z2052,Z2856⟩,⟨⟨Z479,Z4002,Z479,Z479⟩,(R Z1366 u59 59),(R u101 Z2322 101),(R u57 Z3117 57)⟩,⟨⟨Z715,Z4093,Z715,Z715⟩,(R u96 Z1582 96),Z2428,Z3339⟩,⟨Z981,(R (R u100 Z1868 100) u108 108),Z2674,Z3668⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3943,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1206 u32 32),(R u121 Z2102 121),Z2902⟩,⟨⟨Z529,Z4021,Z529,Z529⟩,(R u60 Z1403 60),Z2356,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z786,Z4123,Z786,Z786⟩,(R u96 (R Z1654 u92 92) 96),(R (R Z2486 u80 80) u108 108),Z3506⟩,⟨Z1021,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2736 85) 101),Z3763⟩⟩,⟨⟨⟨Z262,Z3963,Z262,Z262⟩,(R u57 Z1245 57),(R Z2169 u108 108),(R u121 Z2932 121)⟩,⟨⟨Z556,Z4041,Z556,Z556⟩,Z1506,Z2377,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z899,Z4141,Z899,Z899⟩,(R Z1734 u36 36),Z2588,Z3566⟩,⟨(R u85 Z1065 85),(R u101 Z1941 101),Z2791,Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1112 85),Z2021,Z2829⟩,⟨⟨(R u65 Z434 65),Z3986,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1331,(R u44 (R (R Z2245 u12 12) u36 36) 44),(R u121 Z3036 121)⟩,⟨⟨(R Z668 u69 69),Z4081,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1545,Z2413,(R Z3311 u124 124)⟩,⟨Z956,(R u100 Z1845 100),Z2646,Z3635⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3898,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1167 85),Z2061,Z2863⟩,⟨⟨(R u76 Z489 76),Z4006,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1384,Z2333,(R u121 Z3137 121)⟩,⟨⟨(R Z721 u80 80),Z4099,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u96 Z1586 96),Z2433,Z3412⟩,⟨Z985,(R u37 Z1875 37),Z2680,Z3713⟩⟩,⟨⟨⟨Z141,Z3948,Z141,Z141⟩,(R u96 Z1217 96),Z2117,Z2907⟩,⟨⟨(R u76 Z539 76),Z4026,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u21 Z1452 21),Z2362,Z3204⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4127,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2511,Z3515⟩,⟨(R Z1036 u92 92),(R u37 Z1908 37),Z2753,Z3776⟩⟩,⟨⟨⟨Z309,Z3968,Z309,Z309⟩,(R u121 Z1268 121),Z2181,(R u121 Z2936 121)⟩,⟨⟨(R u76 Z593 76),Z4045,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1518,Z2385,Z3258⟩,⟨⟨Z908,Z4146,Z908,Z908⟩,Z1755,Z2592,Z3572⟩,⟨(R u85 Z1073 85),(R u37 Z1960 37),Z2795,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1131 21),(R u100 Z2043 100),Z2839⟩,⟨⟨(R u65 Z443 65),Z3992,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1337 u92 92),(R u37 Z2290 37),(R u121 Z3040 121)⟩,⟨⟨Z677,Z4085,Z677,Z677⟩,Z1566,Z2417,Z3322⟩,⟨Z967,(R u100 Z1851 100),Z2651,Z3642⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3907,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1171 85),(R u57 Z2074 57),(R Z2885 u64 64)⟩,⟨⟨(R u76 Z498 76),Z4010,(R u76 Z498 76),(R u76 Z498 76)⟩,(R Z1388 u92 92),Z2342,Z3155⟩,⟨⟨Z749,Z4114,Z749,Z749⟩,Z1592,(R u44 Z2440 44),Z3454⟩,⟨Z991,(R u101 Z1890 101),(R u100 Z2689 100),Z3725⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3953,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u96 Z1223 96),Z2152,Z2911⟩,⟨⟨(R u76 Z544 76),Z4030,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1470,Z2368,Z3208⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4132,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 (R u1 Z1677 1) 37),Z2548,Z3522⟩,⟨(R Z1040 u92 92),(R u101 Z1932 101),Z2767,Z3784⟩⟩,⟨⟨⟨(R Z348 u69 69),Z3973,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u121 Z1280 121),Z2211,(R u121 Z2940 121)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4051,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R Z1524 u32 32),Z2391,Z3262⟩,⟨⟨Z927,Z4150,Z927,Z927⟩,Z1785,(R Z2615 u59 59),Z3578⟩,⟨(R u21 Z1080 21),(R u37 Z1972 37),Z2799,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1142 21),(R u100 Z2048 100),Z2849⟩,⟨⟨Z459,Z3998,Z459,Z459⟩,Z1341,(R u101 Z2310 101),Z3105⟩,⟨⟨Z687,Z4089,Z687,Z687⟩,Z1572,Z2424,Z3328⟩,⟨Z971,(R u100 Z1860 100),(R u60 Z2658 60),Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3913,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1194,Z2086,Z2892⟩,⟨⟨Z512,Z4016,Z512,Z512⟩,(R Z1392 u92 92),Z2346,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z773 u80 80),Z4118,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u96 Z1636 96),Z2475,Z3491⟩,⟨Z1013,(R u101 Z1895 101),(R u37 (R u21 Z2710 21) 37),Z3752⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3959,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1231,(R Z2165 u108 108),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z548 76),Z4036,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u85 Z1482 85),Z2372,Z3225⟩,⟨⟨Z894,Z4136,Z894,Z894⟩,(R u101 (R u65 Z1703 65) 101),(R Z2565 u58 58),Z3545⟩,⟨(R u85 Z1060 85),(R u101 Z1937 101),Z2776,Z3792⟩⟩,⟨⟨⟨(R Z401 u80 80),Z3977,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1290,(R Z2218 u108 108),(R u121 Z2944 121)⟩,⟨⟨Z621,Z4056,Z621,Z621⟩,Z1533,Z2399,(R u96 Z3294 96)⟩,⟨⟨(R Z934 u66 66),Z4155,(R Z934 u66 66),(R Z934 u66 66)⟩,(R u100 Z1798 100),Z2627,Z3596⟩,⟨(R u85 Z1103 85),(R u101 Z1995 101),Z2806,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1108 85),(R u101 Z2000 101),Z2815⟩,⟨⟨(R u1 Z408 1),Z3983,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1313 u58 58),(R u60 (R u44 Z2226 44) 60),(R u121 Z2980 121)⟩,⟨⟨Z660,Z4061,Z660,Z660⟩,(R u96 Z1541 96),Z2409,(R u96 Z3305 96)⟩,⟨⟨Z945,Z4163,Z945,Z945⟩,Z1809,Z2643,Z3613⟩⟩,⟨⟨⟨Z61,Z3886,Z61,Z61⟩,(R u85 Z1157 85),(R u100 Z2054 100),Z2858⟩,⟨⟨(R Z481 u12 12),Z4003,(R Z481 u12 12),(R Z481 u12 12)⟩,(R Z1367 u59 59),Z2325,(R u57 Z3118 57)⟩,⟨⟨(R Z718 u80 80),Z4094,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u96 Z1583 96),Z2430,Z3341⟩,⟨Z982,(R (R u100 Z1869 100) u108 108),(R u100 Z2676 100),Z3670⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3944,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1213 96),(R u121 Z2106 121),Z2903⟩,⟨⟨Z531,Z4023,Z531,Z531⟩,(R u60 Z1409 60),Z2358,Z3198⟩,⟨⟨Z792,Z4124,Z792,Z792⟩,(R u96 (R (R Z1655 u80 80) u92 92) 96),(R (R Z2487 u80 80) u108 108),Z3508⟩,⟨Z1022,Z1905,(R u101 (R u85 Z2742 85) 101),Z3769⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3964,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u57 Z1248 57),Z2170,(R u121 Z2933 121)⟩,⟨⟨Z557,Z4042,Z557,Z557⟩,Z1507,Z2379,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z901,Z4142,Z901,Z901⟩,(R u100 Z1749 100),Z2589,Z3568⟩,⟨(R u85 Z1066 85),Z1957,Z2792,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1128,Z2031,Z2830⟩,⟨⟨(R u65 Z437 65),Z3989,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1333,Z2276,(R u121 Z3037 121)⟩,⟨⟨(R Z669 u69 69),Z4082,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1551,Z2414,Z3317⟩,⟨Z957,(R u100 Z1847 100),Z2647,Z3637⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3899,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1168 85),Z2064,(R Z2880 u64 64)⟩,⟨⟨Z492,Z4007,Z492,Z492⟩,Z1385,Z2335,(R u121 Z3138 121)⟩,⟨⟨(R Z723 u80 80),Z4100,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u96 Z1587 96),Z2434,Z3415⟩,⟨Z988,(R u37 Z1878 37),(R u100 Z2683 100),Z3718⟩⟩,⟨⟨⟨Z147,Z3950,Z147,Z147⟩,(R u96 Z1219 96),Z2135,Z2908⟩,⟨⟨(R u76 Z541 76),Z4027,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u21 Z1456 21),Z2365,Z3205⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4128,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1659,(R u121 Z2516 121),Z3517⟩,⟨(R Z1037 u92 92),(R u37 Z1909 37),Z2764,Z3778⟩⟩,⟨⟨⟨Z333,Z3970,Z333,Z333⟩,(R u121 Z1271 121),Z2183,(R u121 Z2937 121)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4046,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1519,Z2388,Z3259⟩,⟨⟨Z920,Z4147,Z920,Z920⟩,(R Z1763 u66 66),Z2593,Z3574⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),Z2796,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1133 21),(R u100 Z2044 100),Z2840⟩,⟨⟨(R u65 Z446 65),Z3995,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1338 u92 92),Z2299,(R u121 Z3041 121)⟩,⟨⟨Z678,Z4086,Z678,Z678⟩,Z1569,Z2418,Z3323⟩,⟨Z968,(R u100 Z1854 100),(R u60 Z2652 60),Z3644⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3908,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1182,(R u57 Z2076 57),Z2886⟩,⟨⟨(R u76 Z501 76),Z4013,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1389 u92 92),Z2343,Z3158⟩,⟨⟨Z768,Z4115,Z768,Z768⟩,Z1597,(R u44 Z2446 44),Z3465⟩,⟨Z995,(R u101 Z1891 101),(R u100 Z2692 100),Z3735⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3954,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u96 Z1225 96),Z2161,(R u57 Z2923 57)⟩,⟨⟨(R u76 Z545 76),Z4032,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u85 Z1475 85),Z2369,Z3209⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4133,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u37 (R u1 Z1678 1) 37),Z2560,Z3524⟩,⟨(R Z1041 u92 92),(R u101 Z1933 101),Z2768,Z3786⟩⟩,⟨⟨⟨(R Z349 u69 69),Z3974,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1282,Z2213,(R u121 Z2941 121)⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z4052,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,(R u96 Z1527 96),Z2392,Z3263⟩,⟨⟨(R Z930 u66 66),Z4152,(R Z930 u66 66),(R Z930 u66 66)⟩,(R Z1787 u36 36),(R Z2616 u59 59),Z3579⟩,⟨(R u21 Z1081 21),(R u101 Z1985 101),Z2802,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1143 21),(R u100 Z2049 100),Z2850⟩,⟨⟨Z465,Z3999,Z465,Z465⟩,(R Z1363 u59 59),(R u101 Z2311 101),(R u57 Z3106 57)⟩,⟨⟨Z694,Z4090,Z694,Z694⟩,Z1573,Z2425,Z3330⟩,⟨Z972,(R (R u100 Z1865 100) u108 108),Z2660,Z3663⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3940,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1195,(R u121 Z2093 121),Z2893⟩,⟨⟨Z524,Z4017,Z524,Z524⟩,Z1393,Z2348,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z775 u80 80),Z4119,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u96 Z1641 96),(R Z2482 u108 108),Z3495⟩,⟨Z1014,(R u101 Z1896 101),(R u37 (R u21 Z2716 21) 37),Z3756⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3960,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1235,(R Z2166 u108 108),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z550,Z4037,Z550,Z550⟩,(R u85 Z1487 85),Z2373,Z3231⟩,⟨⟨Z896,Z4137,Z896,Z896⟩,(R u101 (R u65 Z1704 65) 101),(R Z2566 u58 58),Z3546⟩,⟨(R u85 Z1061 85),(R u101 Z1938 101),Z2777,Z3810⟩⟩,⟨⟨⟨Z402,Z3979,Z402,Z402⟩,Z1294,(R Z2219 u108 108),(R u121 Z2945 121)⟩,⟨⟨Z622,Z4057,Z622,Z622⟩,(R u96 Z1537 96),Z2401,Z3298⟩,⟨⟨Z936,Z4158,Z936,Z936⟩,(R u100 Z1799 100),Z2630,Z3598⟩,⟨(R u85 Z1104 85),(R u101 Z1996 101),Z2811,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3863,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1109 85),Z2011,Z2823⟩,⟨⟨(R u1 Z415 1),Z3984,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1314 u58 58),(R u60 (R u44 Z2229 44) 60),(R u121 Z2981 121)⟩,⟨⟨(R Z665 u69 69),Z4063,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u96 Z1542 96),Z2411,(R u96 Z3306 96)⟩,⟨⟨Z946,Z4164,Z946,Z946⟩,Z1811,Z2644,Z3620⟩⟩,⟨⟨⟨Z88,Z3896,Z88,Z88⟩,(R u85 Z1159 85),(R u100 Z2055 100),Z2859⟩,⟨⟨(R u76 Z486 76),Z4004,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1379,Z2329,(R u57 Z3124 57)⟩,⟨⟨(R Z719 u80 80),Z4095,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u96 Z1584 96),Z2431,Z3351⟩,⟨Z983,(R (R u100 Z1870 100) u108 108),Z2677,Z3690⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3945,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1215,(R u121 Z2109 121),Z2904⟩,⟨⟨Z532,Z4024,Z532,Z532⟩,Z1447,Z2359,Z3200⟩,⟨⟨Z830,Z4125,Z830,Z830⟩,(R u96 (R Z1656 u80 80) 96),Z2488,Z3509⟩,⟨Z1027,(R u37 Z1906 37),(R u101 (R u85 Z2745 85) 101),Z3773⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3965,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u57 Z1251 57),(R u44 Z2172 44),(R u121 Z2934 121)⟩,⟨⟨Z558,Z4043,Z558,Z558⟩,Z1510,Z2380,Z3252⟩,⟨⟨Z903,Z4143,Z903,Z903⟩,(R u100 Z1750 100),Z2590,Z3569⟩,⟨(R u85 Z1068 85),Z1958,Z2793,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R Z2033 u36 36),Z2837⟩,⟨⟨(R u65 Z440 65),Z3990,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1335 u92 92),(R u37 Z2278 37),(R u121 Z3038 121)⟩,⟨⟨(R Z670 u69 69),Z4083,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1553,Z2415,Z3318⟩,⟨Z959,(R u100 Z1848 100),Z2648,Z3639⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3901,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1169 85),(R u57 Z2067 57),(R Z2881 u64 64)⟩,⟨⟨Z495,Z4008,Z495,Z495⟩,Z1386,Z2339,(R u121 Z3143 121)⟩,⟨⟨Z724,Z4101,Z724,Z724⟩,(R u96 Z1588 96),Z2435,Z3417⟩,⟨Z989,(R u37 (R Z1888 u5 5) 37),(R u100 Z2685 100),Z3721⟩⟩,⟨⟨⟨Z153,Z3951,Z153,Z153⟩,Z1221,(R Z2142 u58 58),Z2909⟩,⟨⟨(R u76 Z542 76),Z4028,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u21 Z1458 21),Z2366,Z3206⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4129,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),Z2537,Z3519⟩,⟨Z1038,(R u37 Z1910 37),Z2765,Z3780⟩⟩,⟨⟨⟨Z343,Z3971,Z343,Z343⟩,(R u121 Z1274 121),(R Z2196 u59 59),(R u121 Z2938 121)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4048,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,Z1520,Z2389,Z3260⟩,⟨⟨Z922,Z4148,Z922,Z922⟩,Z1765,Z2594,Z3575⟩,⟨Z1076,(R u37 Z1969 37),Z2797,Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3877,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u21 Z1140 21),Z2045,Z2841⟩,⟨⟨(R u65 Z447 65),Z3996,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1339,(R u101 Z2304 101),(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z681,Z4087,Z681,Z681⟩,Z1570,Z2420,Z3325⟩,⟨Z969,(R u100 Z1856 100),Z2654,Z3645⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3909,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1188,(R u57 Z2080 57),Z2888⟩,⟨⟨Z504,Z4014,Z504,Z504⟩,(R Z1390 u92 92),Z2344,Z3167⟩,⟨⟨(R Z771 u80 80),Z4116,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1605,(R Z2459 u64 64),Z3467⟩,⟨Z1011,(R u101 Z1892 101),(R Z2695 u124 124),Z3737⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3956,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u96 Z1226 96),Z2162,(R u57 Z2925 57)⟩,⟨⟨(R u76 Z546 76),Z4033,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u85 Z1478 85),Z2370,Z3210⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4134,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2562 u58 58),Z3525⟩,⟨(R u21 Z1049 21),(R u101 Z1934 101),Z2770,Z3787⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3975,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1288,Z2214,(R u121 Z2942 121)⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z4054,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,(R u96 Z1529 96),Z2394,Z3292⟩,⟨⟨(R Z932 u66 66),Z4153,(R Z932 u66 66),(R Z932 u66 66)⟩,(R u100 Z1796 100),(R Z2618 u59 59),Z3591⟩,⟨(R u21 Z1083 21),(R u101 Z1986 101),Z2803,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1144 21),(R u100 Z2050 100),Z2853⟩,⟨⟨Z476,Z4000,Z476,Z476⟩,(R Z1364 u59 59),(R u101 Z2313 101),(R u57 Z3111 57)⟩,⟨⟨Z697,Z4091,Z697,Z697⟩,(R Z1574 u32 32),Z2426,Z3331⟩,⟨Z979,(R (R u100 Z1866 100) u108 108),(R u60 Z2662 60),Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3941,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1201,(R u121 Z2096 121),Z2897⟩,⟨⟨Z525,Z4018,Z525,Z525⟩,Z1396,Z2349,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z779,Z4120,Z779,Z779⟩,(R u96 Z1647 96),(R (R Z2483 u80 80) u108 108),Z3500⟩,⟨Z1015,(R u101 Z1898 101),(R u37 (R u21 Z2719 21) 37),Z3761⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3961,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u57 Z1239 57),(R Z2167 u108 108),(R u121 Z2930 121)⟩,⟨⟨Z551,Z4039,Z551,Z551⟩,(R u85 Z1488 85),Z2374,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z897,Z4139,Z897,Z897⟩,Z1712,(R Z2567 u58 58),Z3563⟩,⟨(R u85 Z1062 85),(R u101 Z1939 101),Z2778,Z3816⟩⟩,⟨⟨⟨(R Z404 u80 80),Z3980,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1310 u58 58),(R Z2220 u108 108),(R u121 Z2977 121)⟩,⟨⟨Z645,Z4058,Z645,Z645⟩,(R u96 Z1538 96),Z2402,(R u96 Z3299 96)⟩,⟨⟨Z941,Z4159,Z941,Z941⟩,(R u100 Z1800 100),Z2639,Z3602⟩,⟨(R u85 Z1105 85),(R u101 Z1997 101),Z2812,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1111 85),Z2019,Z2824⟩,⟨⟨Z429,Z3985,Z429,Z429⟩,Z1320,(R u60 (R u44 Z2235 44) 60),(R u121 Z2982 121)⟩,⟨⟨(R Z666 u69 69),Z4064,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1544,Z2412,(R u96 Z3310 96)⟩,⟨⟨Z954,Z4167,Z954,Z954⟩,Z1817,Z2645,Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3897,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1166 85),(R u100 Z2056 100),Z2862⟩,⟨⟨(R u76 Z488 76),Z4005,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1381,Z2332,(R u121 Z3132 121)⟩,⟨⟨(R Z720 u80 80),Z4096,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u96 Z1585 96),Z2432,Z3408⟩,⟨Z984,(R u37 Z1873 37),(R u100 Z2679 100),Z3703⟩⟩,⟨⟨⟨Z139,Z3947,Z139,Z139⟩,(R u96 Z1216 96),Z2112,Z2906⟩,⟨⟨(R Z534 u12 12),Z4025,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u21 Z1449 21),Z2361,Z3203⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4126,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u57 Z2490 57),Z3512⟩,⟨Z1028,(R u37 Z1907 37),(R u101 (R u85 Z2746 85) 101),Z3775⟩⟩,⟨⟨⟨Z308,Z3967,Z308,Z308⟩,(R u121 Z1265 121),(R u44 Z2179 44),(R u121 Z2935 121)⟩,⟨⟨Z564,Z4044,Z564,Z564⟩,Z1517,Z2382,Z3256⟩,⟨⟨Z906,Z4144,Z906,Z906⟩,(R u100 Z1752 100),Z2591,Z3570⟩,⟨(R u85 Z1069 85),(R u37 Z1959 37),Z2794,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1130 21),(R u100 Z2042 100),Z2838⟩,⟨⟨(R u65 Z441 65),Z3991,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1336 u92 92),(R u37 Z2287 37),(R u121 Z3039 121)⟩,⟨⟨Z671,Z4084,Z671,Z671⟩,Z1565,Z2416,Z3321⟩,⟨Z962,(R u100 Z1850 100),(R u60 Z2649 60),Z3641⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3905,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1170 85),(R u57 Z2070 57),(R Z2884 u64 64)⟩,⟨⟨(R u76 Z497 76),Z4009,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1387,Z2341,(R u121 Z3144 121)⟩,⟨⟨Z747,Z4102,Z747,Z747⟩,(R u96 Z1589 96),Z2437,Z3427⟩,⟨Z990,(R u101 Z1889 101),Z2686,Z3724⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3952,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u96 Z1222 96),Z2150,Z2910⟩,⟨⟨(R u76 Z543 76),Z4029,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u21 Z1462 21),Z2367,Z3207⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4131,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 (R u1 Z1672 1) 37),Z2541,Z3521⟩,⟨(R Z1039 u92 92),(R u37 Z1911 37),Z2766,Z3783⟩⟩,⟨⟨⟨Z344,Z3972,Z344,Z344⟩,(R u121 Z1277 121),Z2209,(R u121 Z2939 121)⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z4049,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,(R Z1521 u32 32),Z2390,Z3261⟩,⟨⟨Z924,Z4149,Z924,Z924⟩,Z1782,Z2598,Z3577⟩,⟨(R u21 Z1078 21),(R u37 Z1970 37),Z2798,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1141 21),Z2046,Z2842⟩,⟨⟨Z455,Z3997,Z455,Z455⟩,(R Z1340 u92 92),(R u101 Z2307 101),(R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z683,Z4088,Z683,Z683⟩,Z1571,Z2421,Z3327⟩,⟨Z970,(R u100 Z1857 100),(R u60 Z2656 60),Z3649⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3910,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1189,(R u57 Z2083 57),Z2889⟩,⟨⟨(R Z510 u66 66),Z4015,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1391 u92 92),Z2345,Z3178⟩,⟨⟨(R Z772 u80 80),Z4117,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u96 Z1634 96),Z2463,Z3488⟩,⟨Z1012,(R u101 Z1894 101),Z2700,Z3742⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3957,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u96 Z1228 96),(R Z2164 u108 108),(R u57 Z2926 57)⟩,⟨⟨(R u76 Z547 76),Z4034,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u85 Z1481 85),Z2371,Z3211⟩,⟨⟨Z883,Z4135,Z883,Z883⟩,(R u101 (R u65 Z1698 65) 101),(R Z2563 u58 58),Z3540⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),Z2771,Z3789⟩⟩,⟨⟨⟨Z353,Z3976,Z353,Z353⟩,Z1289,(R Z2217 u108 108),(R u121 Z2943 121)⟩,⟨⟨Z619,Z4055,Z619,Z619⟩,(R u96 Z1530 96),Z2398,Z3293⟩,⟨⟨(R Z933 u66 66),Z4154,(R Z933 u66 66),(R Z933 u66 66)⟩,(R u100 Z1797 100),(R Z2619 u59 59),Z3593⟩,⟨(R u21 Z1085 21),(R u101 Z1987 101),Z2804,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1154,Z2051,Z2855⟩,⟨⟨Z478,Z4001,Z478,Z478⟩,(R Z1365 u59 59),(R u101 Z2317 101),(R u57 Z3112 57)⟩,⟨⟨Z704,Z4092,Z704,Z704⟩,(R u96 Z1580 96),Z2427,Z3335⟩,⟨Z980,(R u100 Z1867 100),(R u60 Z2665 60),Z3666⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3942,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1203 u32 32),(R u121 Z2100 121),Z2901⟩,⟨⟨Z528,Z4020,Z528,Z528⟩,(R u60 Z1398 60),Z2351,(R Z3183 u58 58)⟩,⟨⟨Z781,Z4122,Z781,Z781⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R (R Z2484 u80 80) u108 108),Z3501⟩,⟨Z1018,(R u101 Z1901 101),(R u37 (R u21 Z2720 21) 37),Z3762⟩⟩,⟨⟨⟨Z261,Z3962,Z261,Z261⟩,(R u57 Z1242 57),Z2168,(R u121 Z2931 121)⟩,⟨⟨Z554,Z4040,Z554,Z554⟩,Z1500,Z2375,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z898,Z4140,Z898,Z898⟩,Z1732,Z2586,Z3564⟩,⟨(R u85 Z1064 85),(R u101 Z1940 101),Z2790,Z3817⟩⟩,⟨⟨⟨(R Z405 u80 80),Z3981,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1311 u58 58),(R Z2221 u108 108),(R u121 Z2978 121)⟩,⟨⟨Z648,Z4059,Z648,Z648⟩,(R u96 Z1539 96),Z2404,(R u96 Z3300 96)⟩,⟨⟨Z943,Z4160,Z943,Z943⟩,(R u100 Z1801 100),Z2641,Z3608⟩,⟨(R u85 Z1106 85),(R u101 Z1998 101),Z2813,Z3860⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
