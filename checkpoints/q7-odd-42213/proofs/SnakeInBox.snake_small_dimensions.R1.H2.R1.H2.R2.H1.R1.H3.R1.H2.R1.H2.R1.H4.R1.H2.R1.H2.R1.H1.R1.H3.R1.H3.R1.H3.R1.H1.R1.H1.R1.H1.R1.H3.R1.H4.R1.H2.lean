import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16107462768) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552453) (lf 7315529805) (lf 141303419363565)) (node (node (lf 7379382255801213173892) (lf 16913031292) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040583343) (lf 186922681532436) (lf 3326217)) (node (lf 7822230218758660702340) (lf 68723570810925) (lf 9298167940976811344076) (lf 3514795)) (node (lf 8117414155484147122316) (lf 46734143692805) (lf 7047258185) (lf 10201423896))) (node (node (node (lf 9463472261) (lf 1925288) (lf 9463472261) (lf 9463472261)) (lf 15503515783) (lf 7449747535) (lf 1876181)) (node (node (lf 96217938911367) (lf 15436775508) (lf 96217938911367) (lf 96217938911367)) (lf 106114751766697) (lf 123709622509781) (lf 3195179)) (node (lf 10671546515) (lf 9298010295745849426076) (lf 140202699612375) (lf 3252619)) (node (lf 35736342749213) (lf 1630279) (lf 893035) (lf 125354795368476))) (node (node (node (lf 10134560903) (lf 12885450816) (lf 10134560903) (lf 10134560903)) (lf 1925293) (lf 62128917192783) (lf 140754603065534)) (node (node (lf 84672462880915) (lf 15772418144) (lf 84672462880915) (lf 84672462880915)) (lf 1387141674337476644) (lf 14967087323) (lf 3506497)) (node (lf 88520954929301) (lf 140200551866527) (lf 123710025212065) (lf 85771570872336)) (node (lf 53330676293649) (lf 57729796874309) (lf 132507057823917) (lf 15436333086))) (node (node (node (lf 84122371432583) (lf 14228676692) (lf 84122371432583) (lf 84122371432583)) (lf 15906218149) (lf 132505178579145) (lf 1157563658807279808)) (node (node (lf 117108257235091) (lf 16108052592) (lf 117108257235091) (lf 117108257235091)) (lf 4228358203) (lf 105181121517887267174711324) (lf 3342667)) (node (lf 120409073901723) (lf 106115557105825) (lf 1603340847951945764) (lf 17046831120)) (node (lf 123705863905425) (lf 7969930299079227113608) (lf 140203907735759) (lf 13422362659)))) (node (node (node (node (lf 1597573) (lf 2080931) (lf 1597573) (lf 1597573)) (lf 99517413499013) (lf 14027432133) (lf 132507057660081)) (node (node (lf 1155085) (lf 14362935368) (lf 1155085) (lf 1155085)) (lf 62126769446959) (lf 14832804037) (lf 3408153)) (node (lf 17044108140563) (lf 139101174472891) (lf 53332690034719) (lf 3457381)) (node (lf 86441664369572614550798358) (lf 97926681079912863791333380) (lf 128108608659625) (lf 17046896664))) (node (node (node (lf 10000375941) (lf 105565196386356) (lf 10000375941) (lf 10000375941)) (lf 128104984289447) (lf 14027448519) (lf 2072701)) (node (node (lf 82209907429036952849055752) (lf 138552693194836) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132504104607917) (lf 123709622509721) (lf 3326251)) (node (lf 118208171532423) (lf 1432179320012783646) (lf 122609976598687) (lf 3473785)) (node (lf 53328528793625) (lf 127008023060679) (lf 1941613) (lf 138548935098396))) (node (node (node (lf 13355835527) (lf 14362869824) (lf 13355835527) (lf 13355835527)) (lf 1532067) (lf 62128917192781) (lf 141304359002353)) (node (node (lf 46730922074131) (lf 15436906596) (lf 46730922074131) (lf 46730922074131)) (lf 11363464596172608667668) (lf 1810525) (lf 3227973)) (node (lf 7969714099905612644488) (lf 140200551768223) (lf 141302345441489) (lf 98965710602256)) (node (lf 123705863954589) (lf 12101532530700077023300) (lf 139104127590605) (lf 138549069316126))) (node (node (node (lf 110511187370119) (lf 15033983072) (lf 110511187370119) (lf 110511187370119)) (lf 8707709976289488437388) (lf 132505178579089) (lf 3227907)) (node (node (lf 86321931657349) (lf 2081003) (lf 86321931657349) (lf 86321931657349)) (lf 104466222637210) (lf 139103053766869) (lf 3473749)) (node (lf 981886983952629915) (lf 1153027620231151776) (lf 131407277777095) (lf 10939990040)) (node (lf 8264866511433774596240) (lf 8560262142083443753096) (lf 131407143362735) (lf 1753123)))) (node (node (node (node (lf 1335443) (lf 1597608) (lf 1335443) (lf 1335443)) (lf 8412490009117514285188) (lf 15906480325) (lf 9445818464107210014896)) (node (node (lf 95118293082253) (lf 13422649416) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446929) (lf 122610110881943) (lf 3522841)) (node (lf 10268893331) (lf 106115557138589) (lf 123710025195735) (lf 3309933)) (node (lf 122606352326811) (lf 117111478853765) (lf 132506789388489) (lf 11275567132))) (node (node (node (lf 13221666949) (lf 116560312827956) (lf 13221666949) (lf 13221666949)) (lf 1044928033423917192) (lf 14966972615) (lf 208915598639164)) (node (node (lf 7674638247921714299016) (lf 1884374) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030800529) (lf 119311307448473) (lf 3424565)) (node (lf 1253401) (lf 12953575599) (lf 9371954918371161129118) (lf 3219847)) (node (lf 35736342732825) (lf 127007486173319) (lf 68727060930637) (lf 105563719991326))) (node (node (node (lf 7305658333200028598407) (lf 12885778496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 62128917192721) (lf 141304358904001)) (node (node (lf 29138736029701) (lf 138553766936676) (lf 29138736029701) (lf 29138736029701)) (lf 1556630) (lf 53332555767885) (lf 3424585)) (node (lf 972865490711117960) (lf 35737953509409) (lf 9445746397716005126304) (lf 116557896908816)) (node (lf 123708011454623) (lf 114912455614661) (lf 8855504637150434525356) (lf 12080021539))) (node (node (node (lf 110510650499205) (lf 1884355) (lf 110510650499205) (lf 110510650499205)) (lf 11879702695) (lf 132506252353681) (lf 3326211)) (node (lf 117108257235077) (lf 33539064504349) (lf 139103322218709) (lf 3277149)) (node (lf 88521223397525) (lf 1597507) (lf 130857454854342) (lf 10201096216)) (node (lf 1351843) (lf 1794253) (lf 9372022478413690945710) (lf 15301640227)))) (node (node (node (node (lf 1409359877) (lf 15033761888) (lf 1409359877) (lf 1409359877)) (lf 15503532199) (lf 8707854109071898083468) (lf 9445818463007429755056)) (node (node (lf 918828892453732493) (lf 17047289928) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030849705) (lf 122060287959190) (lf 3227941)) (node (lf 118208171548823) (lf 103915996946589) (lf 123710025162911) (lf 3441009)) (node (lf 8191210140077751713934) (lf 8412670172896167502018) (lf 1080992019110461640) (lf 109961632350236))) (node (node (node (lf 1543577607) (lf 12080472116) (lf 1543577607) (lf 1543577607)) (lf 10994736881380318609442) (lf 16040714383) (lf 141304358887615)) (node (node (lf 1204243) (lf 16913186940) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 1008925627905540248) (lf 3277119)) (node (lf 10330428900450345598996) (lf 140200686117039) (lf 1585320401457348688) (lf 3473789)) (node (lf 53330676293661) (lf 8486430125394151096454) (lf 110016382146554406048989228) (lf 116558836432926))) (node (node (node (lf 40133852209157) (lf 17047224384) (lf 40133852209157) (lf 40133852209157)) (lf 12685025453) (lf 114912858284177) (lf 141304224555201)) (node (node (lf 46732801187861) (lf 16108011632) (lf 46732801187861) (lf 46732801187861)) (lf 35737953542169) (lf 68725987057693) (lf 3195211)) (node (lf 120407194837147) (lf 11806208974138999439392) (lf 59930430971973) (lf 15436218384)) (node (lf 106113677893777) (lf 128106595147913) (lf 1648378493627121710) (lf 548899))) (node (node (node (lf 92919001391241) (lf 1925315) (lf 92919001391241) (lf 92919001391241)) (lf 12819226791) (lf 1744981) (lf 3547567)) (node (lf 117110136283269) (lf 68723839311925) (lf 139103322218653) (lf 3342687)) (node (lf 6936696433977169445004) (lf 1630403) (lf 130857387475110) (lf 14362542104)) (node (lf 55528894275589) (lf 1794243) (lf 13577312605488510992464) (lf 1925155))))) (node (node (node (node (node (lf 1106053) (lf 16912449571) (lf 1106053) (lf 1106053)) (lf 125905692598437) (lf 6241755205) (lf 132507192107217)) (node (node (lf 7379454313395251101828) (lf 2080835) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452239) (lf 1531274456545656852) (lf 3522833)) (node (lf 7822230220957683957892) (lf 68723570810909) (lf 9298167940976811278492) (lf 3539297)) (node (lf 8117414157133615890572) (lf 55531042086981) (lf 7584161865) (lf 15771828248))) (node (node (node (lf 10000343173) (lf 16107503728) (lf 10000343173) (lf 10000343173)) (lf 8486285992611741450374) (lf 6375989319) (lf 1876149)) (node (node (lf 113810124955783) (lf 14227955796) (lf 113810124955783) (lf 113810124955783)) (lf 97318390276241) (lf 119311441764553) (lf 3244331)) (node (lf 118208171532435) (lf 1564735) (lf 122610245099679) (lf 3408249)) (node (lf 53328528793629) (lf 1468216364241534982) (lf 909419) (lf 15436316700))) (node (node (node (lf 11208302727) (lf 13087801408) (lf 11208302727) (lf 11208302727)) (lf 1433763) (lf 53331750412305) (lf 140754602934462)) (node (node (lf 1220629) (lf 131956428636256) (lf 1220629) (lf 1220629)) (lf 1387141674337476628) (lf 14832853147) (lf 3522881)) (node (lf 88520954912905) (lf 12819226783) (lf 123710025179297) (lf 86871082516496)) (node (lf 88521357631641) (lf 44535120437257) (lf 139104396091597) (lf 10604077086))) (node (node (node (lf 92918464454791) (lf 1753155) (lf 92918464454791) (lf 92918464454791)) (lf 12684992653) (lf 114912724066449) (lf 3162371)) (node (node (lf 99516339626131) (lf 16912449643) (lf 99516339626131) (lf 99516339626131)) (lf 12819341499) (lf 123709890978005) (lf 3178833)) (node (lf 120409073868947) (lf 141300197728433) (lf 1603338648727093284) (lf 85772107743256)) (node (lf 123708011454617) (lf 8560226109437932765320) (lf 140203907735727) (lf 13423108168)))) (node (node (node (node (lf 1204359) (lf 12080971828) (lf 1204359) (lf 1204359)) (lf 125905692565637) (lf 14832771277) (lf 141303419314353)) (node (node (lf 86321394720901) (lf 123158724870216) (lf 86321394720901) (lf 86321394720901)) (lf 62125695688721) (lf 14295802005) (lf 3424537)) (node (lf 17044108140551) (lf 103916399665309) (lf 53332689936415) (lf 3506533)) (node (lf 86441664369572614550798350) (lf 117111747322053) (lf 132506789404873) (lf 86871887822876))) (node (node (node (lf 11074117765) (lf 12080144436) (lf 11074117765) (lf 11074117765)) (lf 792726454291169416) (lf 14966989007) (lf 68726792364093)) (node (node (lf 114910844559497) (lf 17047388244) (lf 114910844559497) (lf 114910844559497)) (lf 132503030833297) (lf 119311441666201) (lf 3178801)) (node (lf 14429708439) (lf 12953575611) (lf 140202699579551) (lf 3506553)) (node (lf 35736342749201) (lf 118210990497927) (lf 68727060930661) (lf 17046929436))) (node (node (node (lf 11208417415) (lf 123158187999296) (lf 11208417415) (lf 11208417415)) (lf 1053944579064430754) (lf 62128917192777) (lf 141304359002337)) (node (node (lf 46732801122323) (lf 15301697636) (lf 46732801122323) (lf 46732801122323)) (lf 103366241058964) (lf 53332555817045) (lf 3162439)) (node (lf 972865490711134356) (lf 9371810785588751483038) (lf 9445746397716005191888) (lf 9664225296)) (node (lf 88521357598865) (lf 12101532526851584983048) (lf 139104127590573) (lf 17046945822))) (node (node (node (lf 110512261111943) (lf 15301640259) (lf 110512261111943) (lf 110512261111943)) (lf 4228259887) (lf 132506252353737) (lf 3252619)) (node (node (lf 99516339658901) (lf 138554572243056) (lf 99516339658901) (lf 99516339658901)) (lf 1548349) (lf 121510733455517) (lf 3490133)) (node (lf 981886983818403986) (lf 9445602264933595480224) (lf 131407277777063) (lf 11275534360)) (node (lf 8265006124671624773776) (lf 12175328519692063703106) (lf 140203773255855) (lf 1753251)))) (node (node (node (node (lf 1597587) (lf 13423149128) (lf 1597587) (lf 1597587)) (lf 8412526040113556504708) (lf 13758931085) (lf 8892402629997261095088)) (node (node (lf 112710479126669) (lf 15772221512) (lf 112710479126669) (lf 112710479126669)) (lf 11216124826914795126800) (lf 119311441649815) (lf 3522847)) (node (lf 118207768879251) (lf 106115557073053) (lf 140202833862875) (lf 3285391)) (node (lf 8191075032088930599054) (lf 125907571875973) (lf 132506789388457) (lf 98966515908636))) (node (node (node (lf 13221798021) (lf 14362771508) (lf 13221798021) (lf 13221798021)) (lf 1044931881915957384) (lf 16040714439) (lf 1711436585126035516)) (node (node (lf 7674638256168252850316) (lf 1753195) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607889) (lf 123709622395033) (lf 3506485)) (node (lf 18143619768341) (lf 12953575583) (lf 1843297) (lf 3391869)) (node (lf 53328528777241) (lf 127008023044231) (lf 68727060930605) (lf 10603749406))) (node (node (node (lf 1122313) (lf 15772155968) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 101553901283135817486237712) (lf 141304358772929)) (node (node (lf 46730922074117) (lf 17047519332) (lf 46730922074117) (lf 46730922074117)) (lf 1360022) (lf 68725987057749) (lf 3457353)) (node (lf 1269787) (lf 11806208975238779568176) (lf 9445746397715736690848) (lf 14362476560)) (node (lf 88521223381137) (lf 110514274869385) (lf 9298240007368015970476) (lf 12080930868))) (node (node (node (lf 92919001325701) (lf 876611) (lf 92919001325701) (lf 92919001325701)) (lf 12819243183) (lf 8855446076609906966728) (lf 3350935)) (node (lf 117110136316053) (lf 68723570860085) (lf 123709890928797) (lf 3211615)) (node (lf 88521223397517) (lf 565315) (lf 130857454854310) (lf 13087473688)) (node (lf 1368227) (lf 1695939) (lf 1974385) (lf 15302156388)))) (node (node (node (node (lf 4630585349) (lf 15302197348) (lf 4630585349) (lf 4630585349)) (lf 127004935774343) (lf 1695823) (lf 2072805)) (node (node (lf 25840603766799) (lf 14363033684) (lf 25840603766799) (lf 25840603766799)) (lf 106114751783057) (lf 118761685827734) (lf 3309861)) (node (lf 10268893319) (lf 139100905906333) (lf 140202833862863) (lf 3457393)) (node (lf 1318945) (lf 7822338331541218279556) (lf 1080992019110461608) (lf 116558702215196))) (node (node (node (lf 4764803079) (lf 15772057652) (lf 4764803079) (lf 4764803079)) (lf 1433773) (lf 1712209) (lf 141304358756543)) (node (node (lf 10134659219) (lf 2080982) (lf 10134659219) (lf 10134659219)) (lf 33538930286629) (lf 1008925627771322520) (lf 3350935)) (node (lf 10330428896601853558792) (lf 140200686117023) (lf 1585320401457348640) (lf 3506557)) (node (lf 35736342700049) (lf 8486466154191170060422) (lf 110016824881924623630434348) (lf 14362591262))) (node (node (node (lf 40133852274697) (lf 13422362691) (lf 40133852274697) (lf 40133852274697)) (lf 15906250925) (lf 132506252353743) (lf 141303419248833)) (node (node (lf 46732801122309) (lf 16913318012) (lf 46732801122309) (lf 46732801122309)) (lf 4362543157) (lf 68725718556749) (lf 3244363)) (node (lf 102814874558611) (lf 106115691421873) (lf 59930430971941) (lf 15771762704)) (node (lf 123705863938193) (lf 114912455598217) (lf 140203907735783) (lf 1597475))) (node (node (node (lf 110511187435657) (lf 16107044931) (lf 110511187435657) (lf 110511187435657)) (lf 11745419407) (lf 51132995510293) (lf 3178761)) (node (lf 6641530511650192507012) (lf 68723839311917) (lf 139103053717709) (lf 3408225)) (node (lf 8117288054694580748428) (lf 1613893) (lf 1908841) (lf 123155503644696)) (node (lf 10773132750418740527108) (lf 1053962173398220994) (lf 13577312605488510992432) (lf 1335403))))) (node (node (node (node (node (lf 1204357) (lf 16912769148) (lf 1204357) (lf 1204357)) (lf 99517145063557) (lf 7315497029) (lf 132507191877809)) (node (node (lf 7379454317793767399558) (lf 2080963) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1450033) (lf 1531274456545656852) (lf 3211543)) (node (lf 7822230220957885309060) (lf 106115557187765) (lf 9298154428528259072156) (lf 3391845)) (node (lf 1302559) (lf 55531042021381) (lf 132506789404901) (lf 131951596797976))) (node (node (node (lf 11074084997) (lf 16912810108) (lf 11074084997) (lf 11074084997)) (lf 92919941079177) (lf 7449731143) (lf 1745077)) (node (node (lf 927837190414786694) (lf 15772319828) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030833321) (lf 119311441764505) (lf 3260715)) (node (lf 14429642899) (lf 35738356244511) (lf 140202699612319) (lf 3424633)) (node (lf 18144022437905) (lf 118211393167559) (lf 1941739) (lf 15771861020))) (node (node (node (lf 13355786375) (lf 109964048269376) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 53331750395977) (lf 1153061708313116862)) (node (node (lf 15944596496403) (lf 138553498501216) (lf 15944596496403) (lf 15944596496403)) (lf 1387139475112755220) (lf 14967070875) (lf 3547567)) (node (lf 119307280490633) (lf 17114325167) (lf 123709890961569) (lf 10939924496)) (node (lf 88521357631633) (lf 57729259970569) (lf 139104396091565) (lf 15771877406))) (node (node (node (lf 110510650499207) (lf 1753283) (lf 110510650499207) (lf 110510650499207)) (lf 15906349229) (lf 132506252353741) (lf 3187075)) (node (node (lf 117108525670547) (lf 16913358972) (lf 117108525670547) (lf 117108525670547)) (lf 12685107355) (lf 139103322218715) (lf 3391829)) (node (lf 837756402579759250) (lf 869299194305052832) (lf 13134568226422339960868) (lf 86871619387416)) (node (lf 123708011454609) (lf 8560262138234951729288) (lf 140203773452495) (lf 14227767331)))) (node (node (node (node (lf 1335431) (lf 12886278208) (lf 1335431) (lf 1335431)) (lf 6641602578041397330052) (lf 15906513101) (lf 141303419117745)) (node (node (lf 95117487743109) (lf 125357748158536) (lf 95117487743109) (lf 95117487743109)) (lf 35737416605713) (lf 990910679573102740) (lf 3473689)) (node (lf 1252017190627065862) (lf 139100906021021) (lf 1576312652513886286) (lf 3178861)) (node (lf 88521357615255) (lf 125907840344261) (lf 132506789404841) (lf 10469269532))) (node (node (node (lf 13221601413) (lf 13087703092) (lf 13221601413) (lf 13221601413)) (lf 1044931881915957412) (lf 16040730831) (lf 208915598770268)) (node (node (lf 6493974569610265067656) (lf 15034138720) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751733905) (lf 123709622493385) (lf 3326257)) (node (lf 14429642887) (lf 106115691405471) (lf 140202699514015) (lf 3539321)) (node (lf 53328528793617) (lf 127007083520135) (lf 62129722662989) (lf 10940039198))) (node (node (node (lf 13355901063) (lf 125357211287616) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 53331750363153) (lf 141304359002305)) (node (node (lf 29139004497941) (lf 15772450916) (lf 29139004497941) (lf 29139004497941)) (lf 12819161239) (lf 68725987057755) (lf 3211591)) (node (lf 972861642219094152) (lf 1581121) (lf 8302034753247350751392) (lf 13087408144)) (node (lf 123705863954585) (lf 12101532530700077023240) (lf 139104127393965) (lf 1376291))) (node (node (node (lf 84122371432581) (lf 15302418532) (lf 84122371432581) (lf 84122371432581)) (lf 7449485359) (lf 123709085524113) (lf 3260675)) (node (node (lf 117108525703317) (lf 17047617648) (lf 117108525703317) (lf 117108525703317)) (lf 35738222026805) (lf 139103053766813) (lf 3539285)) (node (lf 981886983952621714) (lf 1153027620231053472) (lf 128108608413863) (lf 98966247473176)) (node (lf 1335331) (lf 1695949) (lf 8855513644349823500462) (lf 15033172003)))) (node (node (node (node (lf 873787397950718084) (lf 14228455508) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745435815) (lf 15906611405) (lf 9445818464107209818288)) (node (node (lf 112710479093893) (lf 131954818023496) (lf 112710479093893) (lf 112710479093893)) (lf 106114751783081) (lf 122609976533143) (lf 3178789)) (node (lf 87421443301511) (lf 139101174472877) (lf 123710025162959) (lf 3342703)) (node (lf 8191210140627843104918) (lf 117111747289221) (lf 128108474212521) (lf 105563585773596))) (node (node (node (lf 7231862348606289805445) (lf 125356405981236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044931881915941000) (lf 13893165199) (lf 1153060608667254972)) (node (node (lf 7674638256168252850312) (lf 1925334) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855301943827497320616) (lf 1008925627905638600) (lf 3522869)) (node (lf 31338296188937) (lf 17114341567) (lf 53332690051153) (lf 3416479)) (node (lf 35736342732817) (lf 8486466157489772093634) (lf 68726792429645) (lf 13087522846))) (node (node (node (lf 40133852209159) (lf 131954281152576) (lf 40133852209159) (lf 40133852209159)) (lf 7315234853) (lf 123709085573321) (lf 141304224686305)) (node (node (lf 46732801155093) (lf 1884267) (lf 46732801155093) (lf 46732801155093)) (lf 12752044182) (lf 53332555767837) (lf 3490121)) (node (lf 87421711769747) (lf 11806208975238779568160) (lf 9445746396616225063072) (lf 123154966773776)) (node (lf 106113677893785) (lf 119311039013063) (lf 9298226494919463764140) (lf 12885426211))) (node (node (node (lf 110511187370117) (lf 1925187) (lf 110511187370117) (lf 110511187370117)) (lf 11879702671) (lf 8855378520966094717072) (lf 3416479)) (node (lf 99516339626117) (lf 35738221977645) (lf 139103322218701) (lf 3293535)) (node (lf 103914654638235) (lf 581699) (lf 127558852591782) (lf 109961363914776)) (node (lf 1351717) (lf 1794255) (lf 62129722695761) (lf 1884195)))) (node (node (node (node (lf 2483200005) (lf 1884328) (lf 2483200005) (lf 2483200005)) (lf 11745419399) (lf 5436465223) (lf 2072789)) (node (node (lf 87420906365063) (lf 123159530176596) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607919) (lf 999917878962077846) (lf 3326245)) (node (lf 118207768879239) (lf 9298023808194401697964) (lf 123710025097375) (lf 3482023)) (node (lf 18144022470681) (lf 8412634141899923931268) (lf 1080992018976014504) (lf 14362574876))) (node (node (node (lf 1543626759) (lf 131953475846196) (lf 1543626759) (lf 1543626759)) (lf 1417379) (lf 53331750412361) (lf 140203773386943)) (node (node (lf 10403094675) (lf 125359358771296) (lf 10403094675) (lf 10403094675)) (lf 33538930286613) (lf 1794139) (lf 3408193)) (node (lf 10330428900450345598984) (lf 12819325087) (lf 1585320401457250336) (lf 3539325)) (node (lf 53328528744465) (lf 8486466157489704943750) (lf 110016824868412175078228012) (lf 123155906297886))) (node (node (node (lf 9739988966106397196292) (lf 13423370312) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12684992677) (lf 123709085573265) (lf 1157564759124345056)) (node (node (lf 86321931657363) (lf 2080998) (lf 86321931657363) (lf 86321931657363)) (lf 3825639449) (lf 68725718556701) (lf 3260747)) (node (lf 120407060603027) (lf 106115691421857) (lf 59930162274341) (lf 131951059927056)) (node (lf 123708011454621) (lf 119310502109321) (lf 132507192058063) (lf 1335363))) (node (node (node (lf 110512261177481) (lf 16107724912) (lf 110512261177481) (lf 110512261177481)) (lf 16040452263) (lf 186923151433796) (lf 3211529)) (node (lf 7822122132367603810436) (lf 68723839311901) (lf 121510330736797) (lf 3440993)) (node (lf 8117414157133615939732) (lf 55530505183301) (lf 7584161893) (lf 125354526933016)) (node (lf 10773348923200854310916) (lf 1679437) (lf 13577312605488242360368) (lf 1925283))))) (node (node (node (node (node (lf 1335429) (lf 2080803) (lf 1335429) (lf 1335429)) (lf 125905424130181) (lf 7315628109) (lf 132507057856721)) (node (node (lf 7379454317793767399556) (lf 116561655005256) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 35737416622097) (lf 14564368581) (lf 3277079)) (node (lf 1237015) (lf 106115557187741) (lf 1826911) (lf 3424613)) (node (lf 86440483642843358226989070) (lf 97926090784102505085681668) (lf 128108608659657) (lf 138548666662936))) (node (node (node (lf 13221568645) (lf 2080936) (lf 13221568645) (lf 13221568645)) (lf 97318121824393) (lf 7449862223) (lf 25233784888)) (node (node (lf 927837191354310790) (lf 131955623329876) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751766673) (lf 123709622509769) (lf 3309867)) (node (lf 10671546503) (lf 35738356146207) (lf 140202699579599) (lf 3449251)) (node (lf 35736342749209) (lf 127007486189767) (lf 1958123) (lf 131951865233436))) (node (node (node (lf 11208351879) (lf 116561118134336) (lf 11208351879) (lf 11208351879)) (lf 1925295) (lf 62127843418185) (lf 140203706269886)) (node (node (lf 29138736029715) (lf 17047486560) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136010772) (lf 122060556427418) (lf 3178821)) (node (lf 720660063086346376) (lf 17114325151) (lf 141302345474257) (lf 11275468816)) (node (lf 106113677910173) (lf 57729796874249) (lf 132507057627309) (lf 131951999451166))) (node (node (node (lf 92919001325703) (lf 15033172035) (lf 92919001325703) (lf 92919001325703)) (lf 15906218125) (lf 123709085556881) (lf 3195139)) (node (node (lf 117110136283283) (lf 2080875) (lf 117110136283283) (lf 117110136283283)) (lf 12819325083) (lf 123709890977949) (lf 3424597)) (node (lf 981871590655615122) (lf 1153027620231151792) (lf 1062977070777794724) (lf 10200834072)) (node (lf 7084274890716363292816) (lf 8560262142083443769480) (lf 140203773452463) (lf 14228414548)))) (node (node (node (node (lf 1597575) (lf 1376323) (lf 1597575) (lf 1597575)) (lf 8412526040113757855906) (lf 14832738501) (lf 9445818464107210014928)) (node (node (lf 112709673787525) (lf 15436677192) (lf 112709673787525) (lf 112709673787525)) (lf 62126769446957) (lf 122610110881991) (lf 3490073)) (node (lf 87421443301523) (lf 106115557138605) (lf 1576312102422429726) (lf 3244397)) (node (lf 105014166282395) (lf 112713432342661) (lf 128108608430249) (lf 10940022812))) (node (node (node (lf 11074183301) (lf 109963242962996) (lf 11074183301) (lf 11074183301)) (lf 8560081976655523119240) (lf 14027448463) (lf 208915598770236)) (node (node (lf 7674566190327676371080) (lf 15302574180) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607913) (lf 123709622493337) (lf 3391797)) (node (lf 7895918115861830975622) (lf 140200686117051) (lf 8265145767599913156766) (lf 3187075)) (node (lf 53330676293663) (lf 127008023109831) (lf 62129722662957) (lf 11275583518))) (node (node (node (lf 13356032135) (lf 15436611648) (lf 13356032135) (lf 13356032135)) (lf 3288703013) (lf 62127843385361) (lf 141304358904033)) (node (node (lf 46731190542357) (lf 131956697071716) (lf 46731190542357) (lf 46731190542357)) (lf 1556646) (lf 68725718605909) (lf 3408201)) (node (lf 972865490711134344) (lf 35738221944865) (lf 9445746397716005191840) (lf 109960827043856)) (node (lf 106113677910161) (lf 12101532530700077006856) (lf 9298240007368016167084) (lf 1376419))) (node (node (node (lf 92918464454789) (lf 1884227) (lf 92918464454789) (lf 92918464454789)) (lf 7449600047) (lf 132505178546321) (lf 3293443)) (node (node (lf 99516071190661) (lf 17047715964) (lf 99516071190661) (lf 99516071190661)) (lf 68723839311931) (lf 123709890928845) (lf 3244381)) (node (lf 1286173) (lf 1153027620096835744) (lf 131407143297191) (lf 105563317338136)) (node (lf 303139) (lf 1679555) (lf 9372026984762365821102) (lf 15033720928)))) (node (node (node (node (lf 1089541) (lf 1753256) (lf 1089541) (lf 1089541)) (lf 11342766215) (lf 15906480269) (lf 9445818464106941382832)) (node (node (lf 918828891648401540) (lf 138551887888456) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318524493969) (lf 122060287959238) (lf 3195173)) (node (lf 10671562903) (lf 139101174472861) (lf 140202833862871) (lf 3408241)) (node (lf 8191210140627843072142) (lf 125908377182341) (lf 132506789159081) (lf 13087506460))) (node (node (node (lf 1006706695) (lf 15436513332) (lf 1006706695) (lf 1006706695)) (lf 876591) (lf 16040845519) (lf 141304358887647)) (node (node (lf 7674638256168252833928) (lf 16107880560) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855234388183685070992) (lf 977398781112287384) (lf 3211583)) (node (lf 10330320810210796666888) (lf 106115691307167) (lf 53332690051105) (lf 3441021)) (node (lf 53328528777233) (lf 7896134315035445444742) (lf 68726792429613) (lf 109961766567966))) (node (node (node (lf 13745036271621) (lf 138551351017536) (lf 13745036271621) (lf 13745036271621)) (lf 11879686309) (lf 132505178595529) (lf 141304224686273)) (node (node (lf 29139004465157) (lf 1925350) (lf 29139004465157) (lf 29139004465157)) (lf 12752044182) (lf 68725987057741) (lf 3162443)) (node (lf 102815008792731) (lf 11806208975238511067168) (lf 1876069) (lf 125353990062096)) (node (lf 123705863938201) (lf 114912455614601) (lf 1957999) (lf 12886237248))) (node (node (node (lf 110512261111941) (lf 1597547) (lf 110512261111941) (lf 110512261111941)) (lf 16040468655) (lf 8855446076609906966672) (lf 3449251)) (node (lf 117108525670533) (lf 35738221977629) (lf 123709890863261) (lf 3318163)) (node (lf 103914386186389) (lf 1614019) (lf 1071984270166769830) (lf 116558433779736)) (node (lf 55528894341157) (lf 1925327) (lf 62129722695729) (lf 1884323)))) (node (node (node (node (lf 4630683653) (lf 1376363) (lf 4630683653) (lf 4630683653)) (lf 15503581351) (lf 6376005711) (lf 2072757)) (node (node (lf 96217938927759) (lf 125358553464916) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849681) (lf 122060220711062) (lf 3162411)) (node (lf 14429659287) (lf 9298023808194401632412) (lf 140202833862815) (lf 3539313)) (node (lf 18144022470673) (lf 8412670172895966150788) (lf 1925227) (lf 123155772080156))) (node (node (node (lf 9597689991) (lf 17047126068) (lf 9597689991) (lf 9597689991)) (lf 1532077) (lf 62127843434569) (lf 140754603065566)) (node (node (lf 10403111059) (lf 15436873824) (lf 10403111059) (lf 10403111059)) (lf 33538661720085) (lf 6376104027) (lf 3440961)) (node (lf 10330428900450345582600) (lf 17114325179) (lf 1585320401323032608) (lf 83572547584016)) (node (lf 53330676293657) (lf 1646665) (lf 132507057823949) (lf 125354929586206))) (node (node (node (lf 9740205138888510980100) (lf 14227767363) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11611185293) (lf 123709085556937) (lf 1157564759124345024)) (node (node (lf 99516071190675) (lf 16107044971) (lf 99516071190675) (lf 99516071190675)) (lf 4362543129) (lf 105181121531399715726917660) (lf 3293515)) (node (lf 120409073885339) (lf 106115691323553) (lf 1603340847951945796) (lf 138548129792016)) (node (lf 106113677861009) (lf 8560262142083443769540) (lf 132507192058031) (lf 1597603))) (node (node (node (lf 110512261243017) (lf 16912449603) (lf 110512261243017) (lf 110512261243017)) (lf 12819226767) (lf 186923151433748) (lf 3293449)) (node (lf 7822230220957885309074) (lf 33538661785629) (lf 139103053652125) (lf 3490145)) (node (lf 8117414157133615939724) (lf 55531042054213) (lf 62129454227529) (lf 15436283928)) (node (lf 99517413531813) (lf 6241787981) (lf 13577312604388730732592) (lf 16107044899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a2e34587270df9 0x3d410483190595 0x3d410282ca8413 0x97412f817891e3) (w 0x19dc39b862c91e7 0xcbc19c824a91eb 0x1c1639a870491ef 0x125a47cc0d50585)) (q (w 0x1cd439948fb8a4e 0x18b447fc6fb11fb 0x190413e82d69203 0xc3418d824b068a) (w 0x89c1b249038c6a 0x5c405e8164844f 0x60c172816c817b 0x46424c490582f6))) (q (q (w 0x43c08a8014920f 0x14541d2849c9213 0x243606682c29217 0xcdc125490f85ee) (w 0x1cd435e432d865a 0x244639886d8866f 0x74428f86530a9d 0x1ac639386b09227)) (q (w 0x22b248ac52b0931 0x222248bc88b0956 0x245e48b84a90966 0x190a48cc3ab00a1) (w 0x2476295891b8676 0xb5248fc5db0c81 0xd1c1684921868e 0x249639a86e49247)))) (q (q (q (w 0x8642ba49278df6 0x213c495c3a91253 0x24b6424880d108a 0x1daa497c3a90ae9) (w 0x1dfc3bc87751256 0x1bfe38086fe9263 0x2114496858f109d 0x163c498492d901a)) (q (w 0x24c63bf87750ed6 0x1b9a499c3a90935 0x146424c49358e4e 0x24e6150824a926f) (w 0x64a49dc38b0919 0xc8c1ab493d8386 0x2506295849c927f 0x250e30f861d1061))) (q (q (w 0xfac35386f70dbd 0x178c12549458472 0x85c16949478b4e 0x252e15783669293) (w 0xb2a4a6c3ab0029 0x19cc354494f83fe 0x1cd439146a98472 0xcd416849518d5e)) (q (w 0x14610b805092a7 0x1eba483c52b120d 0x10241f349558386 0x95c125495787ca) (w 0x256e39a86ae92b3 0x257627f85c30c69 0x257e37587010d65 0x12324b0c481058a))))) (q (q (q (q (w 0x258e1c584fd01ca 0x25963c2857d0ef9 0x92a4b3c21505a9 0x1b942404969867e) (w 0x1c04375496b8cea 0x25361bc894c8dd7 0x25b645681e31091 0x25be0f881f30461)) (q (w 0x1afc4b8c7270e49 0x1a9e353823892e7 0x25d62c7821b0465 0xb4a4bbc4330be1) (w 0x103c1fd49798432 0x154c2aa84310982 0x5760ae84c692f7 0x25f60ea80eb02a1))) (q (q (w 0x1ed63d687b50029 0x25fe08c811d0226 0x1fac43289090f75 0x7cc169490992fe) (w 0xebc1d3888892ff 0x1ac635887369303 0x261631889838586 0x261e06684d90606)) (q (w 0x18ca358c6b10c61 0x136431849898b56 0x263627e893a9317 0xd5419bc3370e65) (w 0x26460748150931f 0x1b424c9c1af0ec9 0x14f41e686fd0e4e 0x19d439986308da3)))) (q (q (q (w 0x265647f86308e67 0x249c23e49978a7e 0x56427684c69333 0xc3418d824a9337) (w 0x19c63398670861b 0x19ce33a86e508f9 0x267626a80d908fd 0x11f247fc8ff0a7d)) (q (w 0x1cdc4cfc6770dce 0xcac1b449a18c62 0x21341bf88449347 0x249e493853a934b) (w 0x14fa4c7c98f0c61 0x265429d49a78896 0x183a4d4c2f9132b 0x17544d5c61704b6))) (q (q (w 0xcdc31749ad8c1e 0x26c617c8359135f 0x1b524d9c28506b1 0x19e434846d58e02) (w 0xdb4189832c8d23 0x14f24dac1c706de 0x29c05a49b788a2 0x26ee1bf847c9373)) (q (w 0x18c23c9c0cf0f25 0x11fa33bc6770e6e 0x18c439dc73b0dd6 0x35426982f9137b) (w 0x19ac3348000937f 0x9e413883668cd3 0x27060ab81948cd7 0x270e44685ab1129)))))) (q (q (q (q (q (w 0x2716417837f1069 0x4e24e3c2f91309 0x101431649c9820e 0x35416c89c69397) (w 0x5fa4e7c80b139b 0x19e435a415782ae 0x19e6225882282ff 0x11fa35ac9cf1019)) (q (w 0x1b9637d86750dca 0x8e24e7c44b0791 0xc8c32346a38d46 0x23d647a86e693a3) (w 0x134c39dc73b0c59 0x1b6c1f549d38b56 0xc16182824a8db7 0x275618c830b0495))) (q (q (w 0x1c6a19bc3370c65 0x15fc1e4471b8e3a 0x56426349d786fe 0xdfc24049d98a4a) (w 0x1abc39a868893b7 0x277638286ce8e6b 0x1b4a4efc0d50589 0x278634686d38e3a)) (q (w 0x4fa3c9c0d50f25 0x11443a749e193c2 0x16c3a3474f8896 0x6fc0d9879493c7) (w 0x279e492868893cb 0x198e33286630001 0x14ea332c4d508fd 0xcd432049e989aa)))) (q (q (q (w 0x11fc4f3813893d7 0x27b60f789de93cf 0x203233bc6770dcd 0x30c09c46e78432) (w 0x19d435782c293df 0x1abe1a386468ceb 0x18ba4f8c0d1027d 0x24405949f385f2)) (q (w 0x27de063813893eb 0x3021cbc3970919 0x27ee07289f982aa 0xd2a4fec6b30585) (w 0x26120adc15502b6 0x11fa4ffc30301b2 0x126440b4a018186 0x1ac635882c69407))) (q (q (w 0x281618181a31329 0x18ba503c5ab0c59 0x1bca180c5b30602 0x1bce28783eb1222) (w 0xc72488c27b0159 0xcfc3234a0985ca 0x29613d80a49417 0x1262506c07f02a1)) (q (w 0xc3c1824a0f823e 0x260e4c1862e860b 0xd62508c37b0919 0x13744ff4a1385f2) (w 0x23d647a847c93ff 0x18ba50ac5ab06fe 0x1c1c2af4a178b56 0x1c1e31787370e4e))))) (q (q (q (q (w 0x36450cc4dd1379 0x10343084a1b8606 0x9ec0534a1d8c2e 0x287e28a849684f7) (w 0x126a510c511092d 0x15ac30c4a23824a 0x145c3214a258c2a 0x126a514c335144f)) (q (w 0x92a2a1c49f0a86 0x190a515c3070626 0x26942404a2d8a3e 0x28c60678a18945f) (w 0x28ce026804f05a5 0x17ba51ac1f50595 0x27741e54a378866 0x1c66393871893bb))) (q (q (w 0xb4451982790445 0x1c9e08f849b05a6 0xdb41b783311455 0x92c51589a29473) (w 0x28ee51c82a9053a 0x28f627a845f0aa9 0x1c9c51fc11f12fd 0x116c28a85528e4f)) (q (w 0x1444273854e9483 0x9c408d82229487 0x291616782d103e6 0xb3a523c0751321) (w 0x15b41694a498ad6 0x1c74384456d8936 0x53c011814a8e13 0x292e138836c8e3b)))) (q (q (q (w 0xcac19882a90495 0xb3a526c36906de 0xcac1254a4f843e 0x294e19a82ce94a3) (w 0xb2a52ac4a10931 0x28d252bc023004a 0x194c5144a358186 0x2966254814e9453)) (q (w 0x15d24acc27312b1 0x2840cb4a5b808a 0x297622783ce8143 0x252fc2770c81) (w 0x292c16746718ce2 0x10c1694a4b8662 0x298e11082d294c3 0x2d2532c09f032d))) (q (q (w 0x176c1114a67813a 0x29a632082cf0bc6 0xb3a4b4c34512d1 0x9e41694a6b84fa) (w 0xeb41f3427985a2 0x1c6638c872494db 0x1b0a392c5170931 0x9c416a46c38d8a)) (q (w 0x29c622785fe94df 0x92a539c96905a1 0xc8253ac3150612 0x29d2190c23b048a) (w 0x29bc1b64a5f94be 0x1b143494a6f8662 0x29de4b983568d27 0x29e646d82fd0f45))))))) (q (q (q (q (q (q (w 0x190a53dc1171245 0x234253ec24b0682 0x84253fc89706fe 0x9ea540c02b04be) (w 0x11c052427b808e 0x2960f88a80808f 0xef22f8c5a70be1 0x169c2f643bd86f2)) (q (w 0xed61bc83b48bdb 0xeda1dcc3790771 0xddc1cc43b786f2 0xe7e1bb839e8733) (w 0xe721cdc3770735 0x129c485439d86ee 0x88e0f982229217 0x17ba1ddc3790775))) (q (q (w 0x16942e845ef8b4e 0x174e2d285d28ba3 0x17522e7c5a50b9d 0x7c410845a58b4a) (w 0x8360f8820c8423 0x83a109c1f10425 0x169c4bb420f83e2 0x25660f889588bab)) (q (w 0x16f24bbc5a7146d 0x16842dd45bd8b42 0x16e62d085b88b77 0xe8a1c4c3730711) (w 0x7bc0fd43a386ea 0xe1e1b9838683f7 0x7f22ecc5a30bb1 0x1ac4ba41fd83de)))) (q (q (q (w 0x25ee1bb897a92eb 0x297a502c4d91409 0x19bc000436386c6 0x199e33380008cdf) (w 0x8e2000c66d0001 0x1a8411c466d8d3e 0x8e635282388d3f 0xfaa350c6d707d5)) (q (w 0x1b741f546a58db2 0x1b6636f83ea8daf 0x1a3a1f5c6e107d5 0x1b14341468f8e02) (w 0x1b1639786ca8d07 0x1a82336c72f0cd9 0x1cc434b46a18e5e 0x199e39886668d2f))) (q (q (w 0x1a9234fc7310d3d 0x1c8434c46a58e62 0x1b2639086c88d33 0x8e2000c7130001) (w 0x1c4c36b42398e26 0x19fe37b867e8d97 0x19ba36bc6f70de9 0x1bdc36c466f8dee)) (q (w 0x1a7635d869c8db3 0x1ab2340c6bb0d01 0x21e400a46ad8d76 0xfce1f980148d77) (w 0x521bbc3770029 0x21dc00a46dd8fb6 0xdc61b880148dbf 0x521bcc3790029))))) (q (q (q (q (w 0xfe400a43ef87de 0x1b86408801487f3 0x5237ac86d0029 0x218400a46f790ba) (w 0x1c4e42180148e03 0x52390c8810029 0x21f400a472f910a 0x1f6e43280148e63)) (q (w 0x52408c8710029 0x21a400a47738ee6 0x20b641680149087 0x523a6c74d0029) (w 0x4c1fd40158f2e 0x1e5e3ef83fa8027 0xfea004c00907f5 0x1ff43cb400f801e))) (q (q (w 0x1aee3fe86ba87f7 0x1b7a36ec1ed0db9 0x1f741b846df8ff6 0x1b863e786e086e3) (w 0x1bda37ac7f30de9 0x1f9c38046f78fc6 0x1c4e3eb87128e03 0x1cba390c8050e41)) (q (w 0x2004398472f9012 0x1e5e3f587da8e63 0x1dca3edc7f71021 0x1fbc42147738ed2) (w 0x1ff63e9882c8fbf 0x523a2c7450e99 0xd6c1b140158f1e 0x11ac1c983e886c7)))) (q (q (q (w 0x1194307474d8b22 0x95c10948118b7e 0x86c2c789750462 0x210e4b98354905b) (w 0x217614885ab14e1 0x2186235859707cd 0x168412984051289 0x1842202c5610ac6)) (q (w 0x2262308c58d0bb6 0x23b2432c8d306fe 0x234a434c8d30afa 0x1eda436c8990b02) (w 0x2232438c7bf0b02 0x221a43bc57d0b06 0x23aa43cc89f0b02 0x229a43ec8d10afa))) (q (q (w 0x2362440c89f0afa 0x160444b48858afa 0xcfc4ac497591a2 0x16341198231059e) (w 0x23f450b49598432 0x46c08886e0946f 0x29c610c857294bf 0x2a0e2c98a818bb6)) (q (w 0x29d41b1833906d9 0xa6c1538a5086c7 0xdb2528c36f06d2 0x29d414d8a858662) (w 0xd8c1b44a8794a2 0x2a260df89a686c7 0x60a1c3c6c7070d 0x1582363c2cb014a)))))) (q (q (q (q (q (w 0x112c1e74a8b8e0a 0x27864f083ce951b 0x92a547c507093d 0xfaa153c2a70536) (w 0x14ea548c4410892 0x148c4cd4a938a12 0x55409180c09337 0x4343412381c6)) (q (w 0x1c442de4001821a 0xccc16845bd8db2 0x132c23e46878256 0x2a5629586428e23) (w 0x2a5e19983350f95 0x4e254cc4cb1525 0x14ea54dc0c90212 0x193448e4a9d8dca))) (q (q (w 0x2a861d288fa953f 0x2400780130e25 0x24007872e9547 0x1c405b4aa591d2) (w 0x193432140718116 0x1960328a66954f 0x1fc2533c4490a7d 0x17e2554c1ef0ac2)) (q (w 0x4ac3d84aab884e 0x1e641d487a2955b 0x2ac6096872e955f 0x21fc559c5ab0abd) (w 0x14fa55ac37310d6 0xcd432e4ab789a6 0x2a2a55cc36f06ca 0xcd43234a8b8b56)))) (q (q (q (w 0x104c016839c9577 0x2af61b9847c805b 0x192455fc3470c85 0x1a8438685ba9583) (w 0x19b435545bb8b42 0x114c35086e29587 0x1b8e1d4849688a7 0x18fa562c4a30931)) (q (w 0xcd43214ac78c92 0xfaa565c6511593 0x168431646ad8d5a 0x2b3e1288632959b) (w 0x2162568c2ef0c61 0x1cb2569c7b10a56 0xd1c54a4ad58d22 0x23bc29587c8952b))) (q (q (w 0x23742c5892e95af 0x185a56cc8ed1132 0xcd41b34adb8bb6 0x32406284e095bb) (w 0x1b6c36586690de2 0x2b7e203855e818b 0x15c2570cad50c4d 0x176c2c58ae38752)) (q (w 0x16dc128862e95cb 0x16de019837684a3 0x2b9e177832506a9 0xb5a574c44d079d) (w 0x3c37a4aeb843e 0x2b3a576c0090026 0x176c3304acf84a6 0x24ca577c6430c8e))))) (q (q (q (q (w 0x1b543954af18946 0x2bd62ed857695e7 0x189a2dbc1f10b6d 0x2bde1ac897392e6) (w 0x2be616b804f093d 0xd5a551c8531545 0x4c1bc4afb864e 0x246e328891a95fb)) (q (w 0x162c57fc5db0ae5 0x2c0e10f85729603 0x3c3cb45df8bbe 0x2c1645a80130012) (w 0xca2583c0a70161 0x176c2b846b98d72 0x2c2e096849a9613 0x25a43214b0d8756))) (q (q (w 0x194447b8642961f 0x94c12785609623 0xaa447b86409627 0x128c3714b158ca2) (w 0x11f42ac862c962f 0x16da2acc92511fa 0x176c31f4b19801e 0x2c761a486429637)) (q (w 0x263e26c82fd131d 0x15da4d7c9af06a9 0x143a4c0c5dd1302 0x4c552450f897e) (w 0x14ac3db4aa591d2 0x14ac3d94b1f9132 0x4ac49147b39106 0x2c8e2d585fe9643)))) (q (q (q (w 0x14ea592c4d30a75 0xa741254b2789b2 0xe8424f4b298552 0xecc24d4b2b820e) (w 0x2cbe2698672965b 0x2bf61d283ab15f9 0x2384009800f0e61 0x2cce548853e9663)) (q (w 0xea458b86370aed 0x39e07383788c6f 0xd6259ac38f07d1 0xcde17d85b3066e) (w 0x16ce4ab839f07c9 0x2cde1f3802707bd 0x17b21cfc39f07bd 0x2ce6321863f0502))) (q (q (w 0x127259dc04107c1 0x26b259ec3ab025a 0xd2432049ad8bc2 0x1ab41494b3f8bc6) (w 0x2ba602d8ae88d5b 0x10f41e484230a79 0x2bee1438afa9683 0x2ca561cac30525)) (q (w 0xd625a1c0b50042 0x16d447a4b45851a 0x23d6285853c8b6b 0x2bd25a3c215059d) (w 0x2d262cb83a90432 0x7ea5a5c521092d 0x81411a425584aa 0x2a062c68a80969b)))))))) (q (q (q (q (q (q (q (w 0x1bf44b885590c4d 0x12541db4b4f8df6 0x1caa5a8c04d0862 0x113429e4b538dfe) (w 0x11542a94b55837a 0x2d662f6864096af 0xb6c5adc61f1015 0x1c9c1d48a2296bb)) (q (w 0x2d8608f881696bf 0x12cc40b89330e4d 0x2c041472796c2 0xada041c14f0206) (w 0xcd41b142b784b6 0xdbc15b863486c7 0x29d45948a84856f 0x209a5b1ca4d0612))) (q (q (w 0x20340f1865906c6 0x208430f880b05b6 0xdfc4d04b658f9e 0x2d9e311881a9343) (w 0x202c5b4c4dd1342 0xbf4393881305b6 0x75c3c881e3101a 0x202a5b5cb65104a)) (q (w 0x203416d8b6d8c4a 0x2dae5b5881503c6 0x202c5b7c6251029 0x3ac5b0814a96e3) (w 0x2dce4098b690f22 0x52c0a88a5714bd 0xbac17e879101d6 0x297e4058b7116e6)))) (q (q (q (w 0x297c5b8c4a9102d 0x2dce311880a94bf 0x297a5bac0430445 0x2d94412872705b6) (w 0xbf450c4a5f96d6 0x120e375848296cb 0x2dc45b58b61029d 0x2dde2e088f696e3)) (q (w 0x291258ac5db1629 0x203458a8b29065e 0xcbe41087cf14be 0xf2a522c33506d9) (w 0x1141dc4b7986fe 0x2dee24c849b0a2a 0x24de2548119126d 0x159a5bec11f05a1))) (q (q (w 0x10c52d4b7f8b52 0x16fe2df861894b7 0x11d45c0c429092d 0x102c522832f0156) (w 0x12a428b85530a9e 0x1c9c4138653102e 0x2dc452f880d16d6 0xcbe530814e8157)) (q (w 0x1c9e16980430299 0x205a52fc2f9142d 0x26525b5c507141e 0x14f25b8c4d90606) (w 0x15f44114b8396a6 0x66c5b84b859036 0x2df65be8816970f 0x88a1b1c64d06c5))))) (q (q (q (q (w 0x9f6027827d0ade 0x2d8a2b7c64d0c81 0x29ec3d74b638cae 0x2e2e19a88269713) (w 0x186c4124b7d96fa 0x2e3e08f849a971b 0x2e465be82db1019 0x8425c9c4510bfd)) (q (w 0x1b8405f88f30c46 0x52c0208a570596 0x3ac0ea897d0622 0x19bc1c2847c91e7) (w 0x2b4401e809b0d4e 0x249447e818b0312 0x1c0c37d81530d26 0x14ec05c80c1049a))) (q (q (w 0xb2c5b586e10422 0x27543d7874714ae 0x70c0e983230086 0xb4c13c814d0336) (w 0x134c5b0814b05a2 0x1f34410861f104a 0x20643e7881f101e 0x23cc40680eb0156)) (q (w 0xf640d8b911016 0x1b8204dc5071405 0x20520c4c04114ae 0x2e444058623007a) (w 0x62e21883b8807b 0x1b82108c49b0932 0xbf44ca48f380da 0x26c30f882512fb)))) (q (q (q (w 0x1e4426a8b610372 0x20545c8880b1032 0x2a4201ec03d0156 0x7ec29f8a990d3a) (w 0x254c406409b870a 0xf64138b61007a 0x7ee0a5804102a1 0x2e4440586250079)) (q (w 0xe1647f8632807b 0x205a34ec3170f21 0x205a01ec03d0956 0x160c41148ff894a) (w 0x2dae1bf86729407 0x2d765be8b5d1019 0x2e4606e80e90dc1 0xbac4ea8b690f21))) (q (q (w 0x158a5b4c7cf1042 0x26ec0fa86e90e12 0xbf43c880eb0596 0x206c2c0837f1342) (w 0x2dbc2698b690c46 0x202c412880d04f2 0xf440982db16c2 0x20645be880d16ba)) (q (w 0xa04535403d8156 0x29ae07186e08157 0x2d7601e82df0ed5 0x2db25b0c1d90e8d) (w 0x205401e876b05ba 0x12c1114b6989a6 0x2df624882d096db 0x208c534c65114d1)))))) (q (q (q (q (q (w 0x6a429d89010b56 0x1f3c40b8b210f5e 0x294c025833516d2 0x203401e876b12a6) (w 0x16ac4804b5d96ba 0x206c16e8b72972b 0x2d7601e876b16ba 0x2d7441282dd16b5)) (q (w 0x2d6e413803d0ed6 0x20325aec6990db5 0xf43b58b9785be 0x2e6e34387ae9733) (w 0xf8c01885b70595 0x15ac25d853f0876 0x88c24b89010312 0x9f42d58b69060a))) (q (q (w 0x191c40d88250156 0x208431186250c3e 0x208c5298b8b0a66 0x1b8428387cf1596) (w 0x2d6c4138953024a 0x2e6434387af0352 0xf43b582dd1016 0x254c529804b102e)) (q (w 0x209a0c4cb99104e 0x62440c88171452 0x9f602d8a5c8313 0x1862111c2710445) (w 0x794543456b88d6 0x1dac0c48b968b6f 0x3d4535403d807a 0xbec56783588313)))) (q (q (q (w 0x129c23585529203 0x29ae25f847e94bb 0x2af24c8c0731321 0x33409c4a8789a6) (w 0x120e24189fc957b 0x152a4dbc1ad136d 0x12324fec46b094e 0x273a567c0f70722)) (q (w 0x273e1b983750b06 0x19545adc4710aa1 0x2e2e252890696d3 0x2e5e2f0851b0c89) (w 0xb0a5ccc6730e45 0xc5c31a4b9d81b2 0x2e8603f814c973f 0x189a5d1c5e50af1))) (q (q (w 0x2cdc1cf4ba595e6 0x2e9e22e8552873f 0x2ea624c84310935 0x2eae0e58079028d) (w 0x12625d6c1af0a75 0x127a5d7c497009a 0x35424041298252 0x16c09e4bb186e6)) (q (w 0x2ed617b82c29767 0x273e4e785831749 0x3025dbcbb110bd 0x1d325dcc11301be) (w 0x99c2e9474d80ea 0x2eee28884c68ba7 0x17f25dec3a90aed 0xb025dfc291089e))))) (q (q (q (q (w 0x24c05b4bc185f2 0x115c30b446988d2 0x21cc3ec8ac29787 0x21ce0fa85668fb3) (w 0x8c2561c3b9092d 0x47c3924bc58436 0xdd45d283ca978f 0x11ac1f4437586e6)) (q (w 0x2f2610c8230974b 0x46c034c069029d 0x1c9e08d87269797 0xb4c407821910dd) (w 0x25e25e6c863023e 0x1145c74bcf823e 0x2f4e391862697a3 0x51a5eac07f029d))) (q (q (w 0x145c31f4bd783ae 0x83612f820c97b3 0xb3a5edc651123d 0xcd44078bdd8432) (w 0x2eda5efc86f1106 0x219c39184a1124a 0x218c2c189cf0c4e 0x1dc45ef884105be)) (q (w 0x163c2ba4bb7979a 0x2edc42d8be18752 0x2ede437821910c6 0x2f8e2c780770461) (w 0x16c11582a30e95 0x216c2c1837500a6 0x4940ff837117c6 0xb3c1698969025a)))) (q (q (q (w 0x1f7410c8bb71056 0x21bc441886310ea 0x1dc45ef884105be 0xb4a1bac80f179a) (w 0x8642c685770926 0x21ec2ed8863101e 0xdd6437888306ea 0x26b23a5c2f906a9)) (q (w 0x20ae32783ed08b6 0xc1418f82e3059d 0xc7e165825913aa 0x26b606e80e90e01) (w 0x24e22f7c2770bdd 0x68c4934939852a 0xfaa493c4d5133a 0x20a25dbc407097e))) (q (q (w 0x1d0a5efc0d50c3e 0x264a5f2c1c1035e 0x194c48e4993837e 0x2f9e16d8626923b) (w 0x4c3b94be98b06 0x2fae3c18009001e 0x5aa5ddc4e51775 0x160c46c416b85ce)) (q (w 0x2fbe4b4864097db 0x2cc25f8c2e30495 0x2af2598c8e10012 0x841154abd833a) (w 0x5ac0c940218056 0x11340d6853c82d7 0x47c254849c8327 0x2fce2c48928893b))))))) (q (q (q (q (q (q (w 0x2fd614184390bd9 0x1fa25e0c1ef1781 0x13644be4bf7823e 0x2fe61988b4692fb) (w 0x25225fdc37b0acd 0x18943f24949825a 0x1f342c787f497fb 0x8645fb82d297ff)) (q (w 0x16343fa4c018b32 0x30065ff86231802 0x7bc601c37f0ac5 0x301431187f0980b) (w 0xb7c31387230e0a 0x1f842bd8c010ece 0x2ff63e68bfd17fe 0x1f345ffc2190fe9))) (q (q (w 0x201c5fe87d514a6 0x85c08d82d297fb 0x301e5ff82d29803 0x302610280230461) (w 0x8c40ff8969100d 0xb3460486dd0082 0x2ec5fe87f903da 0x30245ff82ce9813)) (q (w 0x14c11a4c09980e 0x85c05f812e9817 0x1b74102822c981b 0x9e4167812504e6) (w 0x303e4a48bfd042a 0x81430f831f0459 0x7b416981250dba 0x25246048bfd0ff2)))) (q (q (q (w 0xc7e3f48bff181e 0x1f325fec1a106a9 0x78405a431f863e 0x2f440a740b588e2) (w 0x3c00986dc97a3 0x7fc1164c098012 0x3046269847e981f 0x2aa2609c44d0a7d)) (q (w 0x14e260ac7f10b56 0xc0c3c64c1789b2 0x7bc06180ed058e 0x1f32163c31f0fa2) (w 0x175c2fc4c1992f2 0x2aa42d587fe9837 0x13ac6044aa98fe2 0x3052604c7f909fa))) (q (q (w 0x2aa260ec7f10afa 0x15ca554c58d0b12 0x305660a87ff0bba 0x247e48f8b770c21) (w 0x2f025bbcc091421 0x2f0618f87d105b6 0x247a5e1c5e11785 0x1fc43ea8b150ca2)) (q (w 0x2f043fa87cd0ffe 0x1fe40f685830b02 0x30261008234923f 0x307e3ff857d0fe1) (w 0x15f4610c6210fe1 0x13743584c238ffe 0x1f440f7830301b2 0x268c49c46b1863e))))) (q (q (q (q (w 0x105c13385d09347 0x18d40c1861b184b 0x28362598a0c984f 0x29d2614c4d114cd) (w 0x10ac2aa4c2b8bc6 0x3c407086dc8857 0x141c21d853c8dbb 0x30be19a856e985b)) (q (w 0xcd416782190f99 0x261626989849863 0x3012619c92b0fe9 0x47c6034c058b02) (w 0x24ca603c7e90f9a 0x160c3134c358226 0x301430d87f0986f 0x27b430e87e4980b))) (q (q (w 0x30e618f87d105ba 0x1f3430d8a81183d 0x30e44ad87230c4e 0x1d9c16e88070fea) (w 0x301e18f87d1180e 0x1ffc3f08b490f99 0x307e3f4857d0b02 0x1fc261cc5c50c69)) (q (w 0x47c1694c3b9506 0x30fe2558932987b 0x1f32603cc071005 0x1fd460f87f11506) (w 0xc7c3e882db0c4e 0x256c39188070fe3 0xb260fcc071782 0xb60c1848d0c42)))) (q (q (q (w 0x189a620c5db0fe9 0x31043204c4392a2 0x1f544038335100e 0x1b740a64c1f983e) (w 0x47c3e6807f161a 0xb743b387e9094a 0x305a36ec31f0fa2 0x3b4359878d0dfe)) (q (w 0x1b42163cc07058e 0x52c0a6819b00a6 0x1b743f0844b058e 0x126c24c83a10a0e) (w 0x307c3ff8c23094a 0x1f4416e8767023e 0x268a163c7e9063e 0x7545378a391456))) (q (q (w 0xb1c3f286b10f1a 0x1f343ea8767023e 0x1fe40f682db05ba 0x301c3f4831f0fa2) (w 0xb1e49587cc83db 0x189c61b857b0fc2 0x1ffc3f4895b0e46 0x7b63fa81ed183e)) (q (w 0x7b45e08c310fa9 0x7b660388070fea 0x1fb43f48bc7100d 0x28a440346b183da) (w 0x1b460f687ed0fd2 0x1f8236ec2eb0059 0x2fa43e6857b1866 0x2f044ad87230c4e)))))) (q (q (q (q (q (w 0x1d9c16e86d10faa 0xc7c3e887e90d62 0x1ac66038c1f0ffe 0xb744f685831885) (w 0x129c3b387e50fc2 0x1fb435884a90942 0x1fa460f87ff03da 0x1ffa0f6c31f0fa2)) (q (w 0x160440387f51876 0x200a358c6270b06 0x1ffc0f6891f0c92 0x2f0440146d18b06) (w 0x201c32886490faa 0x1f34358872d02fe 0x188460e47f983da 0x1f9439187051006))) (q (q (w 0x1ac4396817f13da 0x1ffc18f87d10f9a 0x5fc4f687e50c3a 0x1f443e686b10e5a) (w 0x30123fcc7f9063e 0x1ffc61b87230e0a 0x247c3248806923f 0x1d9c25287e503da)) (q (w 0x2dd248fc7e90ff2 0x51c16a8271044e 0xbac19a8ab91832 0x1f4416280c30582) (w 0x1f5432881ef063e 0x7b4401817f1782 0x1d9c5fb86270e5a 0x1ac2113c8070336)))) (q (q (q (w 0x1b443e6895b0e46 0x1fc2113c807044e 0x19443ea8bc112a2 0x14fc22587ff100e) (w 0x200c3f684d3044e 0x1ac43e6422783da 0x247c11386fd12e2 0x1d9c25284a90fca)) (q (w 0xb1a113c7e90ff2 0x1c8c3fa86270af6 0x1d9c3f289ed12b6 0x89c3f084ab0946) (w 0x89e18f87d10fd2 0x1fa4138c11f12a5 0xb743b382db0faa 0x201c18f87d1044e))) (q (q (w 0x30545bb8562844f 0x89c0f785570b02 0x1f82163c2191842 0x189c358857b1256) (w 0x27b44ad87f50e46 0xc7c3e882dd0fd2 0x1f5631b87e08dfb 0x7b431386b10af6)) (q (w 0x1f52358c7e9100e 0x1fa40f6857b0da2 0x18dc16387e08da3 0x1b4430e88031552) (w 0xb1406180cd0f1a 0x1cb4391817f0e0a 0x7b40f782190d62 0x1f4416e87e9100e))))) (q (q (q (q (w 0x1fd437e87e5063e 0x18ec5ff82d483df 0x7bc3b3811f0932 0x201c11381ed0fd2) (w 0x2f343b841ed8f9a 0x89e20b85d283df 0x30d2163cbb103dd 0x12cc3a6431f8956)) (q (w 0x18de2d08bb68ba7 0x2172358c5891255 0x6ac57d46d18afe 0x1d361fb882a8dfb) (w 0x16f23b3c0031059 0x6e44c745bd8b42 0x16de32c85b68ee3 0x21a19bc28f066d))) (q (q (w 0x412042c0850006 0x1d9a002c0ff000a 0xc42d9408780d6 0x2ec24d403187ca) (w 0x4160098b1881ff 0x18d42d9cc250305 0x1e360fc82c48ecf 0x2d6a3e6c64b0c7d)) (q (w 0x16ac1c247d18c9e 0x233457647d58896 0x11ac256854a8fc3 0x19c10b82308fcb) (w 0x39e07c80e68fd3 0x11f207cc4cf08f9 0x23f449284db1396 0x44c06f814a89b7)))) (q (q (q (w 0x12bc0f181508fdb 0x233c2c088948fe3 0x6dc3c547f590ee 0x6b43a047f98e86) (w 0x22523fcc7f90346 0x153a3ffc451089a 0x145c24f442b8856 0x201e19d8a2c9007)) (q (w 0x16f2415c21914a5 0x16f62fc85fd04a6 0x2fc2416c1bb1689 0x5ec0be827f04c6) (w 0x28820bec195127a 0x117400442638752 0x192c55f427f88ce 0x14f41ff853a90bb))) (q (q (w 0x10160f68404923f 0x199a331c1ed0cc5 0x7b4338466783da 0x19a60f686688ce3) (w 0x1a9a337c1ed0cdd 0x7b435446a783da 0x1a8e0f686a28d53 0x1a7a336c1ed0cd9)) (q (w 0x7b411c469f83da 0x60f680008473 0x312495c1ed1289 0x130429740c583da) (w 0x14be21e892a83db 0x1bc249ec0e50dc1 0x188445749458d96 0x263e2c38ae292a3))))))))) (q (q (q (q (q (q (q (q (w 0xa36229828d1255 0x15ca4d1cbcf0079 0x184a4e5c2190b12 0x95c30949ed8be2) (w 0x198c33d461384c2 0x112c2fe466380be 0x2400787de94df 0x2faa554c8c10026)) (q (w 0x2c9a55cc4ff09da 0x7641b54aed8372 0x2c66092849895f7 0x6060c081910305) (w 0x1e6a0c8cc2b0add 0x157a593c0d5019a 0x96c1b549dd93ba 0x82c2b34b4584ca))) (q (q (w 0x86c1d985748417 0x2d6e4b486468437 0x2eb25bac2f71739 0x12c42464b7789a6) (w 0xf825cec39101e2 0x2eb61c8848d0046 0x29c25d8c33511d1 0x16142b94a718b4e)) (q (w 0x8a61148820976f 0x542094c3b30251 0xb425e0c14f0176 0x1fc25b6c2cf16da) (w 0x187c47247f181e2 0x2fc60788150979b 0x2ec45fbcbdd1041 0x3a40a34bb191ae)))) (q (q (q (w 0x15e4114857097ff 0x163c15a42298b4e 0x2ec412382410b16 0x44c070814c8483) (w 0x301e2bd8626980b 0x305616d8a7717cd 0x191c603832314ed 0x1e0c47481a705be)) (q (w 0x169c095811f0f8a 0x29c45d88853050a 0x22d441089791042 0x2ec61d988b494ef) (w 0xedc247856d14e1 0x20841fb8b511762 0x904538448f94ee 0x235c4108229091e))) (q (q (w 0x90628b865e8453 0x191a247c52b0c8d 0x23322b6c5a70a2e 0x169c5ec4a778c46) (w 0x2ec630f883a96a3 0x2f6617682f50d51 0x24aa603cbaf1585 0x41c16b4c1785f6)) (q (w 0xd5a60ec3231833 0x133c3164c1f837e 0x308e28f86469843 0xb52612c3471459) (w 0x1aa438a4c2b823e 0x30c602783b88e2b 0x30ce16c80d50ce9 0x24aa61ac0ed0295))))) (q (q (q (q (w 0xee22d7c5af0b5a 0x3544ed40498092 0x27ae2d389ea9877 0x157a620c2eb0585) (w 0x29c212ac56304aa 0x238446b88210b1a 0x31161bf80f891c3 0x27ea623c66d0e19)) (q (w 0x2b7c29f49fb8242 0x15321bec44506fa 0xd1c6114adf88da 0x312625f862c9847) (w 0x6a43e2848f1169 0x18ba247c5a7164a 0x29c446b4c4b85e6 0x15b44744a718af6))) (q (q (w 0x29c44104c4d8646 0x23a43258b50989f 0x314647288c1116a 0x2302611c5a71845) (w 0xee2626c8b5189a 0x129c4018c5392f2 0x252435d8b19024a 0xbf441d87a511e2)) (q (w 0x1b0c1aa82eb05f2 0xb7c0d386270e5a 0x28a461188530f8a 0x1e0c1fb88e90a2e) (w 0x22d462888c11042 0xd4a35dcc4d189e 0x235a626c2fb051e 0x2b8e2d3857b15c6)))) (q (q (q (w 0x31562fe82530bf1 0x2fde1918bf711ad 0x2ec24f5c64d13d5 0x132c220892b05da) (w 0x247c1aa828f0512 0x6fc60f853b0a7a 0x1aec47088750b3e 0x1b0c5fb88e50f06)) (q (w 0x2ec639586ff0e5a 0x2ec45fbc61d1149 0x27ac4744bb191ca 0x2ec442988e513d7) (w 0x27ac4294bb18c4e 0x313c5d882df13d7 0x26e25d8c78311ca 0x128c03e81d9161a))) (q (q (w 0x11443d288930eb6 0x14f45b8843b0896 0x1f1441d875b8352 0x198445a852b0c4a) (w 0x123c3238641114a 0x91c2d3832311d2 0x20842f9822907ee 0x1bfc5d886290a66)) (q (w 0x1aec3c186270e56 0xcd442947a591c2 0x123e592848f037e 0x1f123a5c1bf0e95) (w 0xcd4323852b0eb6 0x189441d874b10a6 0x23a445a848f114a 0xfdc12385a70f4a)))))) (q (q (q (q (q (w 0x1b0c5d888210452 0x189c39586ff0e5a 0x8a647086bb0f06 0x160c4498ae31169) (w 0x2c945ca8a76848f 0x1f1445281a909a6 0x20ec45a86870c4a 0x8a416f82dd10a6)) (q (w 0x1e0c35d8bb1189e 0x134429f422991c2 0x123e144892a87ef 0xd5c28582f505da) (w 0x29ac19187c506aa 0x23a406a8647068e 0x167c2d3861f1076 0x1b0c114850710ea))) (q (q (w 0x30a439189250e5a 0x189c39586ff037e 0x31444f588e10f06 0x1aee4728bf711ca) (w 0x1e0c16e8bcd1075 0x1d6c12386ba8eb7 0x11b425b424791c2 0x29da35dc5510a9e)) (q (w 0x91c1148c490b56 0x308c474475b91c2 0x23043c181a70f8a 0x21d651488e88f4b) (w 0x214a449c4230791 0x230445a87a510ea 0x21d620f88928f4b 0x107c21385ab0bf1)))) (q (q (q (w 0x1be4311850d119a 0x2b9c3ad82890d52 0x23f438d8357189a 0x1cb439187290d86) (w 0x167c61187c50c4e 0x1e9447082470452 0x194c429856d0646 0x230447488b516a2)) (q (w 0x69c61187c48a1b 0x214c17c897306aa 0x2d442b686530646 0x22d4286883b11d2) (w 0x143612387831182 0x18fc32383350cc1 0x141c2f985a711d2 0x143429986290452))) (q (q (w 0xdb2123c8e1048e 0x169c55d450d8666 0x208453882468adb 0x214c2b688e8848f) (w 0x141c3c1824705be 0x11c0cb42298452 0x196427c8b9e848f 0xe5e07b83968adb)) (q (w 0xf4e1ec83d30acd 0x2f1a1ecc97911ad 0x210c313459f8952 0x1be6078814c8b4f) (w 0x2e823adc0270735 0x110c49547838956 0x12ac5ea47a58dfa 0x20ee0ea8c348f8b))))) (q (q (q (q (w 0x127a1ecc3d91041 0x47c1ec482198a6 0x19a2114c8b50452 0x107c2fe43d981b6) (w 0x147c42e4843884e 0x2176325864290a7 0x137e36586f109bd 0x2162340c68100bd)) (q (w 0x1b2e42587b110a6 0xb22378c5f911bd 0x22620fbc2f503ee 0x1ef2449c7b710a6) (w 0x11ac1ef48a594f6 0x187c3c348b58b16 0x8842ba48c18eda 0xcc40f9824a919b))) (q (q (w 0x8a416882d30656 0x23862c28b0891af 0x8a419a87d712d1 0x23a617982c091cb) (w 0x25ce19283270d45 0x26e60cb84390c8d 0x8320adc15b0181 0xcd4553402b8056)) (q (w 0x27ae0f982ce841b 0x29ae326864b1095 0x1dea538c5db176d 0x179c3e648a5914a) (w 0x23de11488f694ef 0x240a125c2290495 0x8a44bd49038452 0xcb6114832c92f7)))) (q (q (q (w 0xc324dac2291369 0x8a44ea430d8452 0xc16114830493ab 0x28e2515c2291455) (w 0x8a44b44a398452 0x29361148a4c92d3 0x29f253ac22914e9 0x8a45394a7d8452)) (q (w 0x2566114895894e7 0x2942004c2290011 0x8a41534a518452 0x3e114800e854f) (w 0x2c42009c2290025 0x8a45944aa78452 0x2c461148b1495c7 0xd8a58ac22916c5))) (q (q (w 0x8a451d43638452 0x2bf61148afc9477 0x16da587c229161d 0x8a45f745b78452) (w 0x24e611489389653 0x5f213fc22904fd 0x8a4082417d8452 0x2d461148b5a820b)) (q (w 0x1fda0c8c2290321 0x1fcc404880114e2 0x2294463422983e6 0x2d6e09382d4914b) (w 0x24009800f0fb5 0x2bd62c68af496c7 0x2e7e03f85971749 0xda41b782a111ed))))))) (q (q (q (q (q (q (w 0x80c2e085669743 0x7cc5294bb18b26 0x2f361848938976f 0x2f5600480130dc1) (w 0x2fbe47b893906d9 0xdbc1b4832b1271 0x29d449c8a8486df 0x29f2184c36f0612)) (q (w 0xd241254a85967e 0x1f343018766967f 0x2fde2a886350c36 0x454051816b032d) (w 0xb3c0c68c0c8147 0x456539824b05d2 0x1a9a0b5c2f90c65 0x1e42606c2ed05ea))) (q (q (w 0x1fc4304c2385fa 0x12cc5cf48618966 0x1e1406a883c973f 0x1d8c06c876c986b) (w 0x72c3a04c498f26 0x74c3a14c4d8386 0x18d2626cc4d0f16 0x165c2b54c4f861a)) (q (w 0x25564aa879098a3 0x28612583490141 0x15921a4c2ef0b4d 0x27544a74c538b56) (w 0x2fba4a7c34512d2 0x194c5d083070626 0x2fbe04f80ac860f 0x315e325830d17ed)))) (q (q (q (w 0x92a62cc3810901 0xd8a62dc299054a 0x27ac1834363976e 0x75c3ca4307866a) (w 0xcf41254c5d83c6 0x2f34286433d8686 0xa5415081148a1b 0x18fa08ac33506ce)) (q (w 0x17144814bcd8866 0x180c2f18c4e9207 0x240e3248902989f 0x24009800f0029) (w 0x5f60aa817c98bf 0x1d8c07180f50ee5 0x11ac2cb861698c3 0x318e2eb8bbe8c2f))) (q (q (w 0x315e27c8a7718ad 0x92a5eac00f17a9 0x13543d54c658656 0xe061c083ca98cf) (w 0xf2e3ed858f1251 0xdba634c61f1009 0x143632c81d10a1a 0x3192087c10f02f9)) (q (w 0x12cc5e5417d8662 0x48409387de9797 0x324069867098cb 0xf2e1e586f698d7) (w 0x28ea087c011021d 0x27041254a3b8cb6 0x29d415b4c6d867a 0xffe1ff83c8856f))))) (q (q (q (q (w 0xdbc51c82951455 0x45c0e6814a86df 0x25de4bb857298df 0x89e2b382270069) (w 0xb3c115825912d1 0x2fe65fc830498e3 0x2ec001811b01f9 0xf8e1de83e281fb)) (q (w 0x2f12609c1c11825 0x7641b24bc58b1e 0x31d6033872e98e7 0x31de03980670e41) (w 0x31e607589d50595 0x4a5e2c06b1789 0x17ea63dc4e709ee 0x1202210c5ff0842))) (q (q (w 0xa041864c7d8036 0x29f658e8a7c8503 0x1f321b7c1dd06dd 0xdec5bf4b1d8bca) (w 0x17941db4b7f93e6 0x65c5fa864698ff 0x28ce51983789903 0xb3a641c95f16e9)) (q (w 0x16245e44c8592d2 0x10ec14285fc9793 0x311e62385b8990f 0x32260de84510a7d) (w 0x11ac430897b173d 0x25ee1a089c090c3 0xb5a4e0c66912e5 0x11942aa4b9f8686)))) (q (q (q (w 0x323623086189917 0x2e82647c95b16e9 0xdb25d0c1d51456 0xce65d08339052a) (w 0x2e860f881f30459 0xce2648c5ab0e75 0x11442fe433983aa 0x70414883569927)) (q (w 0xb1417a81fc992b 0xa5c1254c978586 0xa445c94c998546 0x326e19e82d69727) (w 0xabc2e2817d06cd 0x45608a8308993b 0x190a26fc44709bd 0x2db221bc641086e))) (q (q (w 0xdaa335c2cf0cd6 0x24e41194c9f94ea 0x9dc2f6496f92de 0x25de4bb85749943) (w 0xb3a1d3c3a70aed 0x3c37b4ca382fa 0xb22652c0130012 0x13d455147358e6a)) (q (w 0x178c5944ca789ca 0x1e7a654c30d0636 0xd0459f4cab8362 0x2ca42f3830c8683) (w 0x9d415a431b8636 0x53a2f3c0b7015e 0x14945ea4b29822e 0x2d6621b8b58967f)))))) (q (q (q (q (q (w 0xc3412585cd0c69 0x87e10f8b9e861b 0x32025cfc2891819 0x5b2656c347022e) (w 0x3b44d64caf898a 0x98e2538262935b 0x283a658c521093d 0x194c4034cb3894a)) (q (w 0x30162528c04900f 0x28ea183c1dd060d 0x12cc4304a3b83ba 0x32a63248ca890c3) (w 0x28a3a5c2d90e95 0x192462740a38016 0x240e11e8902989f 0x32722d7c5a10b5d))) (q (q (w 0x13e45fb46578cae 0x456326811497ef 0x43a051c3f50145 0x192c5fb410f81ba) (w 0x24fe361893e97ef 0x32760dd805b027d 0x299619e8a6518d9 0x31b622f84550011)) (q (w 0x1e422ecc7150bb1 0x6fc3b14715819e 0x1c543b54cb58372 0x32de2e680088e2b) (w 0x32e614782890d51 0x32ee40985811035 0x1db2501ca031025 0x2b5409c4cbd85be)))) (q (q (q (w 0x23242c0888e997f 0x330e00987b49983 0x33160f98aff1011 0x3212442c8851191) (w 0xb6c65e4c858432 0x331e30e8814997b 0x4e221bc335086d 0xbc246468b8d16)) (q (w 0x2b86570813e805f 0x2e7e1aa8b9f06ad 0x332604580f70305 0x92a11cc2390d71) (w 0xde4494427384e6 0xbc417f86a68d73 0xbfe00d856285e3 0xd62494c46d07d1))) (q (q (w 0x93e17a82c9049e 0x169a164c1db16d1 0x112c5c14b69837e 0x6ec5d94b83986e) (w 0x3336654895c9997 0x2a2661b8b531511 0x25e2667c2910e8d 0x2740574cd18222)) (q (w 0x1024216800e99a7 0x35e06b878c99ab 0x64266bc1171241 0x4fa0c8c31511ee) (w 0x144c58d47358e6a 0xb7416f882891ef 0x2fb65f6888e99b3 0x3ea66dc4550a95))))) (q (q (q (q (w 0x78c58a40fb8176 0x2c7628d8b1c962b 0x2cfa430c1e310c1 0x2afc3d54b3f8a5a) (w 0xa7e14f824a957f 0xf825a2cb450ba1 0x77c1b6407b80f6 0x1c403286e083bf)) (q (w 0x25142704065838a 0x118c22c8bd480e3 0xbc617882c288b3 0x1d043c581171755) (w 0x16842d186f0928b 0x1bc65a986268b47 0x169a044c0890305 0x7e417f4b5385ee))) (q (q (w 0x27439741f993e2 0x27c619189ea85ff 0x337647685831131 0x25be4b7832b059d) (w 0x1161f4804507bd 0x31d25fec2f717f9 0x1c740a78c7581c2 0x115c230800899bf)) (q (w 0xb7c0d88b5288af 0x2b7e0ed8ade96a7 0x33860dc81c10e81 0x8aa671c37f165d) (w 0x81463c82971222 0x1e40e980070116 0x22445a488b2852f 0x207c47388d511be)))) (q (q (q (w 0x47c61f49118afa 0x145c25384969693 0x3396415881e987f 0x2f6a673c2df10a2) (w 0x1ac44654bdb866a 0x207c2c1857d1122 0x33944734ce991be 0x2a0c40f4ce591aa)) (q (w 0x16044884ce999d2 0x2c6a465cce91196 0x268c3c049118c9e 0x187445149a399ce) (w 0x4e44f980d511c6 0x1cb4391869111fa 0x238e0d385a117ce 0x8641028c710595))) (q (q (w 0x30c029881f19cf 0x1cb43488139027a 0x69c47188390c4e 0x1e0436f8ce510a2) (w 0x47c092812d0f86 0x232c3fd81070256 0x22cc47388d51346 0x1f0e4bc881e8f03)) (q (w 0x168a465c21905a9 0x1f0a2d1c8df0896 0x189a3c0c8d50f02 0x145c58b47198e32) (w 0x235661882d48f87 0x125a46fc0750df1 0x86401e48e38942 0x27cc42849a385aa)))))))) (q (q (q (q (q (q (q (w 0x17742b848399072 0x339606a81388bbb 0x1f52674c1c10a79 0x192c59c47d589b2) (w 0xb940ba816499d7 0xd2676c18d017e 0x8fc1338261017a 0x17441e883d706f2)) (q (w 0x18d430d8497175e 0x2f605f818d19da 0x28b445d43d18932 0x6340c7849907af) (w 0x636272854f098e 0x1fac45d831b1161 0x17fa0c7c1751776 0x22dc148857d0e32))) (q (q (w 0x131c11e83d1115e 0x18d430d85a90ba2 0x79c30f8cbd031e 0x63421d854f07e2) (w 0x13942a5846d08d6 0x9240b2418f869a 0x126405f80bd0e33 0x6341f88bbb017b)) (q (w 0x153c0eb854b08d6 0x25e44584cef89ca 0x8fc2e84cf1902e 0x2fc67681650c6a) (w 0x13941f8861b19e2 0x22ea678c46b03ae 0x33c42634cf38c86 0x6342a7818f19de)))) (q (q (q (w 0x25b20c7c4e50a96 0x13942a7853319de 0x33c61ae8cf292db 0x15c145866f05e1) (w 0x2af409f85ff0072 0x1ca4348817f0e36 0x2e416e86270e5a 0x22bc2be823f02ca)) (q (w 0x186c2d485d1098e 0x218c3dd83f10c6a 0x20cc3ce88b71166 0x7743c98cf10c3e) (w 0x66c42487790c3e 0x13942a5843b0a9e 0x2f42a74057831a 0xf4205ec54b08d6))) (q (q (w 0x2eec05e81dd0fae 0xfc40c7896d00ae 0x152c235818d0a9e 0x11b43ac405789ca) (w 0x15c3a982630a96 0x15e272854b08da 0x22c205ecbaf0771 0x11d450788bb1636)) (q (w 0x152c1f883f503c2 0x63e02b84e50a9e 0x15cc2ef81f30495 0x180c24b8baf0772) (w 0x5d431a85c50c0e 0x153c1fa8bbb02be 0x18fa145c4e50a96 0xa2c3f588bb189e))))) (q (q (q (q (w 0x15c0c6854f03ce 0x13942a58471031e 0x18d432b876a85e3 0x1de45dd849919da) (w 0x13942a782f10ed2 0x18241b343d1831e 0x33b40b286350656 0x152c5dd8499017e)) (q (w 0x13942a781dd031a 0x16041bf89e08bbf 0x20cc16e888900b6 0xf442ef8753115e) (w 0xbc430f81dd1892 0x153c0cd861b08e2 0x63c272854b0876 0x93c4b942f180ae))) (q (q (w 0x20ca1e8c2df16a6 0x15433483d10c3e 0x5fc09f8a9b00b2 0x33c39686c30d22) (w 0x1e7416f8583186e 0x218c45988b71112 0xf4642487bb0ef2 0x18d411f861b0ba1)) (q (w 0x126405f8ced02ca 0x7940ed83d11776 0x15c0c782f108ea 0x66c2a583f107ea) (w 0x15e0c684e50a9e 0x174423885df03cd 0x59431a823f0c36 0xfc424c80bf19da)))) (q (q (q (w 0x634272854b0a9e 0xa2c23a418f9776 0xfc41fa818f03b6 0x63e272854b0a9e) (w 0x187423a8b1b1155 0xfd40c781e1180e 0x13942a7854b07e2 0x187444d418f80ae)) (q (w 0x63e0c780570517 0x33b4178c4991135 0x139430e84c70a9e 0x33bc44d43d180ae) (w 0x177e02b818f0c3a 0xbc60b280bf05e1 0x1c7c301c93f0c85 0x211c14885ff1156))) (q (q (w 0x1ddc16e82f103ba 0x16a42e8823f0bbe 0x131c44083d10c6a 0x1d44453861b1286) (w 0x63c235846d0c3a 0x66c21d818d00ae 0x13941f8854f0a96 0x11d4253889a80af)) (q (w 0x63602b83f107ea 0x1b5409e8b2b0799 0x63e396872b0d22 0x6344558b1b1141) (w 0x22ac1a28642831b 0x1cb2178c7e70496 0xa4431388ab0c06 0x18d417885c5114e)))))) (q (q (q (q (q (w 0x15440ee8175108e 0x187c41882dd031a 0x1ddc3a881a509ca 0x63627284c702be) (w 0x5dc4558c571671 0x29c05641778fce 0x404001802305e3 0x1d9c11d825b04ce)) (q (w 0x5dc31a861b0ba2 0x76c35d82c91776 0xfc41fa87b9031a 0x5de272861f02ba) (w 0x5de0bb899b1135 0x129c0c6c61b10f1 0x187402b81771136 0x87e10f8c3082ef))) (q (q (w 0x169c19186431155 0x250a0c6c2df031a 0x22aa0c6c18d05ee 0x63442383d19452) (w 0x211c40388aa831b 0x6340ce81b10f72 0x129c25087770f36 0x5de02b81770516)) (q (w 0x5dc25784a91135 0x12a445d417780ae 0x22ea0c6c85300ae 0xccc5a2428b90a6) (w 0x14cc2e286cb03a2 0xc5436545df830a 0x61429985df0c6a 0x2dd44af89da8bbf)))) (q (q (q (w 0x20fc4498abf11a6 0x177c65e8853030a 0x15c25384e507e2 0x6344cd81771892) (w 0x58430f824b0c36 0x214c404828b1776 0x127c10f82d6831b 0xf5c1a184a70256)) (q (w 0x6341a1805707ea 0x6ec0d38742831b 0x29d46768966843f 0x2fc410428b86ba) (w 0x25242e8823f02ca 0xa2c31a86570c36 0xd0e00887188517 0x2be21ebc04f05ad))) (q (q (w 0x83c01a83f9025a 0xb9c04c861b0732 0xd0c1f88165047e 0x5f4575824a8133) (w 0x1b4c22789d6841f 0x1a3447688d30ec2 0x1dac40989e3027e 0xe842e281771892)) (q (w 0x83c18a86350c36 0x2fc0b1849f0772 0xa2c04280990016 0x7940ee80050686) (w 0xfc41fa819b03a2 0x28a45dd84e50c3e 0x15c25384a10952 0x18d20bbc6590a22))))) (q (q (q (q (w 0xee410785c5062a 0x2c05f8163093e 0xfd423a80850132 0x16dc30f800507e2) (w 0x129c25084a91776 0x1444272855100ae 0x327a042c6590612 0xb5a04cc09f054e)) (q (w 0x4ac0cb8099008e 0x11e1fa81610666 0x2b8c2e2817d06d5 0xcc400182f08133) (w 0x24415381010046 0x11d42d98b450ba2 0x15b40af861b0132 0x11c042815d062e))) (q (q (w 0x2eec30f83f107ea 0x15c25384a10952 0x144427286590aa2 0x60c1648096808f) (w 0x186c1a183170ece 0x440038101031a 0x187c1f88047047a 0x12842548bbb09ca)) (q (w 0x11e32c851100ae 0xd0c145803d02ee 0x129c02381d103ba 0x19645dd851100ae) (w 0x11e27283f107ea 0x2161ae8b4714e9 0x22ea04bc5131591 0x11e32c8097008e)))) (q (q (q (w 0x336a04cc3a5092d 0x49446b409f8a2a 0x18741e8889a82c3 0x304195816882c7) (w 0x18d20bbc12505a2 0x126c2a08379196e 0x636253890b0932 0x1a2449288650901)) (q (w 0x20ba107c13f03a3 0xb744e2883513ba 0x302a107c20f110a 0x195c2cc820f04c2) (w 0x151431a85a90b96 0xe8461885150932 0x28a4023818d0a86 0xdbc3c983090336))) (q (q (w 0xb4c1ae835f0cb2 0x25244bc82d111ae 0xdbc28681770612 0x24e20c6c0470cb2) (w 0x9a2107c36705d2 0x125c1bc82010042 0x1dc0e881368043 0x8ac0298aa507e6)) (q (w 0x28a402385cd04c2 0xdbc3c983090336 0x8209bc61b0cb2 0x4dc31a85410a8a) (w 0x83c0be835f059a 0xdbc0bb81670612 0x41c023850d0cb2 0x157a010c18d025a))))))) (q (q (q (q (q (q (w 0x214010413786fe 0xdbc184861f000a 0x20240b184790cb2 0x28a43c440059452) (w 0x1c1409b4005800a 0x1fac08a88ba8043 0x1fac1848085000a 0x205c002c659000a)) (q (w 0x14542538098810b 0x28a400288268133 0x278c4094005810a 0x129c28a8b56810b) (w 0xddc57e88b4822b 0x4c0048b3116c6 0x1faa0b1c4a7001e 0x4c0814177947e))) (q (q (w 0x47c08a814b0e3a 0x13e440b84b303c6 0x13c402384b3147a 0x140f186590c3e) (w 0x2f040038102822b 0x1fc50683090c3e 0x196427884f9022a 0x40e00284b303c6)) (q (w 0x241bc8b8f1609 0x40c21583fb0026 0x19642598bcb147a 0x11e00281e3008e) (w 0xc242db8a4b056d 0x140f18659162a 0x205a081c00502ee 0x78c32c81770612)))) (q (q (q (w 0x1c740414115800a 0x454254811f0296 0x5dc18485b70c3e 0x11c08184f109f2) (w 0x1632c800503c6 0x15a023c515174d 0x6c24240838a22 0x1c0c34880d3027e)) (q (w 0x276200dc6fb124a 0xebc2b8410389d6 0x4941bb41158bca 0x6409c418d825a) (w 0x145c42e4019827a 0x23840278a7083a3 0x83e0db8b70809f 0xa1e143828908a5))) (q (q (w 0x1c02145c379092d 0x2e1215bc4d30c4a 0x4ba173ca03071a 0xbe4161412f8176) (w 0xfb420489ec85e3 0x1fa403986b88613 0xc5666882190462 0x1fac1d481f30ae9)) (q (w 0xd7627383fa8687 0xd4a1afc2af1741 0x13dc1ae435385f2 0xe6620183fe86bb) (w 0x1f321e8c1af0b4d 0xbf42d343ff8a2e 0x10ae2c786e08807 0x126a229c5970dc1))))) (q (q (q (q (w 0x129408f8cb30316 0xf6606583d88317 0x125a23ac1770ed1 0xee447144858a0e) (w 0x14361dc849e89e3 0x2da22a0c61f0fa5 0x186c402454385be 0x2aac49545458c56)) (q (w 0x1f741a484d70c56 0x12fc0df85a70ff6 0xa2414787290e36 0x189c39686c3183e) (w 0x15021a4c47505be 0x1fec3ee86d9181a 0x1bd44eb87e68adb 0x108c2fc85450c3a))) (q (q (w 0x340038011084e 0x187438045458896 0x15142b684d10b6f 0x307c1448349100a) (w 0x12fc36186d50e36 0x2a24396872b0e52 0xb7c2d386271706 0x3400380110b06)) (q (w 0x27c423a81bf0896 0x8f447288088693 0xd261a4854593d6 0x15022b6c5b10c59) (w 0x10ac1a1454181aa 0x1f8c215c7f70687 0x3400880070692 0x172e266862c8693)))) (q (q (q (w 0x189a2e6c5a90c5d 0x2edc40445d1997e 0x180e279848c8bbf 0x153a303c51714a9) (w 0x13c2304c51109c6 0x1c1a278c3f50a22 0x4ac49046578b56 0x1bd2346c1f30cb3)) (q (w 0x1c8c47e8623142e 0x4400382df0c4e 0x30742d346b9801a 0x1aee16f81a70ba2) (w 0x1b2e14881bb06b1 0x1ed235cc6b90a89 0x41c0958139034e 0x1c4c16580c312fe))) (q (q (w 0x1cb434882eb03e2 0x3400880070c4e 0xb7c2a241f18bbe 0x7c663486b903e2) (w 0x1fdc3f18be10f9d 0x7c42a2c1f30b06 0xfea0f8c7eb08ea 0x1eb235cc4ef09c6)) (q (w 0x1a360f986bb0d1a 0x76c1ab82910e89 0x7445fb83230336 0xbe417b88050f1e) (w 0x1cb4361868d05d6 0x4c406a86270202 0x2edc389847519b2 0x15140f887fd0fce)))))) (q (q (q (q (q (w 0x4400387970a2e 0x1aee1a487ef001a 0x76c2a6846d0059 0x30c066878f09e6) (w 0x1b0c365868d0e8a 0x145c2a286270e5a 0x33641a487ef0942 0x92411e831d08ea)) (q (w 0x1874402871305f2 0x7c43fe87970d76 0x9260088007001a 0x17b418ec3350c89) (w 0x145c1218b170132 0x10cc18e42438ca6 0xc7632985170772 0x1ed40ee8abd0029))) (q (q (w 0xebc35c89130a9e 0x30dc3968691063a 0x17cc16e82430dee 0x238c25081f10ffa) (w 0x1aec28b8a55020e 0x3400880070f2e 0xd243f782490ca6 0x29920f8c80908ea)) (q (w 0x12a45c742438256 0x4ac401424997d6 0x1ed439781f106f2 0x125c2548773034e) (w 0x9221a4c1f106f2 0xd2428c87b5034e 0xfbc1f9837907f2 0x14ac397424983e2)))) (q (q (q (w 0x24240f88379093e 0x6fc0d78beb0f6a 0xfcc1fc82491552 0x18c2124c1f107de) (w 0x16ac09b4349899e 0x74439086230dea 0x1c1406a87fd0646 0xb7c2e88c370e46)) (q (w 0x1bdc2c18803020e 0x12a43b98249187e 0x145c47187010516 0x1c8209bc1f106f2) (w 0xbac3518bf705de 0xd5c1aa828f0512 0x1d1433481db026e 0x1a4409e805b00aa))) (q (q (w 0x34c3968c5f0d86 0x30dc06180cf0192 0x160c3b982df0ba2 0x41c37b87010952) (w 0x200c61f88e30516 0xfe41b886df0a2e 0x7c41f783f306f2 0x12ec24241378492)) (q (w 0x4c4177c3bf1706 0x2aa423c824906f2 0xfe41f783f3026e 0x47c24f448583e2) (w 0x7c41bc8b830a0e 0x133c2428772899f 0xfcc09b8aa90492 0x12160f883f907de))))) (q (q (q (q (w 0x133e24b8c2d07c1 0x33942a2c61f0ff9 0x1916313872d0d22 0x132c49582ed0a89) (w 0x141c29e853b0882 0x1dcc3228107093e 0x1bfc61484cf0956 0x329403e86270e56)) (q (w 0xddc1b886df090a 0x32543a2835506f2 0xd5c3708289051e 0xfcc09b8aa90492) (w 0x16dc0f883f907de 0xde42c183ca890b 0x1216370848503e2 0x30dc1e5c3cb0dc1))) (q (q (w 0x19160f883790b6f 0x121624286bf12e2 0x128c346cb830ded 0xde424f849b0a0e) (w 0x8941f246bb83e2 0x18843f0422597c2 0xfcc1fc86270afa 0x1512369c1f107de)) (q (w 0x1f6a242c48505b6 0xf45f5811f12f2 0xfe41f783f305be 0x12ac346454583e2) (w 0x47c24f849b0a0e 0x1f82346c1f106f2 0x2e543fe87198c46 0x1c0459284d3137e)))) (q (q (q (w 0xde424f86bb0a0e 0x2aa439085450492 0xfe41f783f3026e 0x2e5438c471f83e2) (w 0xfcc12482b70a76 0x1c660f883f907de 0x1c0435f89710da5 0x1c842a289bf0e96)) (q (w 0xfcc09b8aa9090a 0x1e3e0f883f907de 0x189c29f85f50c59 0x1b0447e89710dfe) (w 0x1bd2316c6bd0d7e 0x24ac3118c29172a 0x18b41ab8ae70512 0x329414584a30e02))) (q (q (w 0xcdc28385090a16 0x1ff415b87191512 0x1c7c09587b50f1e 0xdc436f868d0ee6) (w 0xfcc09b8aa90492 0x15140f883f907de 0x2cca145c4850e42 0x15b41c444859532)) (q (w 0x2e544cc801b11fa 0x1aa436484850df6 0x1ed4192832712e6 0xadc19b871f0256) (w 0xa2c1b886df0c52 0x2aa434682ef0ee6 0x4dc1fc83ef07e6 0x1c040f883790492)))))))))) (q (q (q (q (q (w 0xade30f87210c4a 0xb4408f82df0ee5 0xade1458323056e 0x30c37a857d0ba1) (w 0x26a4264848d0c42 0x1c0416c81f106ee 0x41c08f8773137e 0xde424b849b0a0e)) (q (w 0xfcc09b8aa90492 0x1ff40f883f907de 0x124432142ef856e 0xb6c34687730e3e) (w 0x2aa412482ef0cc2 0xfbc1f9834d026e 0xc8c2f981f107f2 0x18a415b87fd0516))) (q (q (w 0xbbe06a85d08517 0x187437a87010afa 0x1c8412481070c36 0xadc3fe82d90516) (w 0x9245c183ca8517 0xfbc1f981371552 0xadc3fe82d907f2 0xde4145849f0a0e)) (q (w 0xb6c346428b83e2 0xfcc09b8aa90492 0x1ff40f883f907de 0xa2c3b94137856e) (w 0x19ba09bc72f026e 0x1ff2064c0c901a6 0x1c0406a82498c46 0x47c4d1428b8c42)))) (q (q (q (w 0xade39787db066a 0x2a8a1b8c4d30a71 0xfbc1f98137056e 0x92215bc1f107f2) (w 0xe2615b877305ba 0x1bec54681350a7d 0x112c2698ce30d9e 0x1ff209ac37f0afe)) (q (w 0x4d4390861f05ba 0xe2437a82b70ee6 0xb7431287fc826b 0xf2e1bc83ca8713) (w 0xe24380813503e2 0x28a455482b70ee6 0xfe41f981371546 0x4d639781f107de))) (q (q (w 0x32943a284ab00f5 0xfe421d844b08a2 0xfbc1f9837906ee 0xce4370407b83e2) (w 0x13543908c5f0c9a 0x1cac37f853909a6 0x1ec28381371546 0xfcc39785171552)) (q (w 0x16dc0f883f907de 0xade0f8813506f2 0x68c24689ad18bd 0x1bfc29c853d0992) (w 0x4d41bb86d30e56 0x1ec29587b50a0e 0xfcc39785171552 0x12940f883f907de))))) (q (q (q (w 0x133a03dc2b70e02 0x1a4437f813d00a6 0x128c396872b020e 0xde41bb86d30d76) (w 0x1ed40d48b83194a 0x1dcc28381350a56 0x1cbc28b8aa900f6 0x7c41f783f307f2)) (q (w 0x1f6c5f987e0856f 0xde4313857d0dc2 0xfe41f783f3026a 0x764613433983e2) (w 0x187c3a283170202 0x11442648c5f0c9a 0x14f429d89e90e42 0xce439586ff164a))) (q (w 0x1dcc0d482b70e02 0x14ac55487b500f6 0x2a8c2f985070a2e 0xfbc1fc83f3026e) (w 0x3dc72f03e2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2435105338364073656324),(2,16980385985),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,10330428900450345598981),(13,106691098164737344025075717),(16,15385071003414905397321),(21,98967322140813),(22,544758907139040309621623595156),(23,8117540287062857785477),(24,574473094970082794893888102536),(30,1376313),(34,8560262142083443753095),(35,77379554463065167384281233),(36,1035941177416278159),(39,1148550411634647175),(40,7305671843998910709895),(43,9445872500154973249752),(50,515043811359164435578936770705),(52,7969898751338826875015),(56,2515281262251981731506388558430236),(61,8228216211067687174257),(65,9445872500154771898583),(66,900812294114713609),(67,8523422693281852891271),(68,8117414157133615890445),(75,1153061707440677057),(76,123709488226505),(77,263407994123715282749315435502526718220154641978753055),(79,77379554481080116186833097),(80,5172564150530015688661328234463367),(81,67103020661321796974485639),(82,125355601207437),(85,1958063),(90,72846082459332233862955144),(94,69521425955105635424600263),(98,168797668150216573936684183442075429158916),(100,14942245541958624911366),(107,11363649243757330800645),(115,7859209291242790887558),(124,1531292598890307652),(125,6641530511650326749316),(126,954848893044170887),(127,972895730300788883),(129,1148538315798208669),(130,981897982156251301),(135,67103500276667713489936531),(138,1148545463832207567),(145,968373436358566035),(148,1040453574142976135),(151,7895918115861831000198),(154,7932757550916841644089),(155,7932757550916841644097),(171,66497856896837421320347788),(173,628931575443754630663082508435),(174,999920078253432979),(176,118210453405843),(177,557138912068617926376649146480),(181,14020088505352482988085),(187,1335449),(190,106115691282594),(191,3547445),(192,67405731857672160349945996),(196,815243902068105350),(197,8486470664937689784454),(198,968382232652865668),(199,62644372528641823097257367925462081544),(200,9408979020801700765858),(201,12986944728737324982289),(232,1148557008301646014),(239,9445602264932789985425),(246,8265145769249180598430),(247,548888),(248,1335409),(251,93091014645394101443600404),(252,7221231096757792288393131177746437),(253,972865490711117959),(254,1315106069726666756),(260,99517413433477),(261,8707908163811694452869),(262,140204712902849),(263,4612122919271846354961),(264,8486475169636828758150),(265,1026919682631049348),(269,1044962121572753543),(271,711647910324084761),(273,1035925232349929606),(274,4706091021635264648516826142417061),(275,5111761501465224958596606862622853),(276,10939662436),(284,3910993502291873857566),(288,77682782150240694682968256),(289,549710363551922760840673206417),(291,549707644132933932576710770832),(292,1031404588010340404),(293,102266259734690),(295,792374714829082662683344633876),(296,1711436584655921197),(298,107605171312670934074556420),(305,1040455223679312073),(312,140202162528409),(313,860289795288826018),(316,1433750),(317,113260906135695),(318,99136086640974748669124625),(319,1013429776952729733),(320,9335128966624020021405),(323,17614096561584327188257083269163917359),(325,8449266384980708368405),(326,1248986025796747394734326425294449235749904430),(331,6678482549341814923397),(335,8892168410377017901201),(339,869296994543485073),(355,186922681524277),(356,76473450434700800018325649),(371,1080976623732588649),(375,31435207508703607504707606),(376,11363757335096391540756),(383,9371662142059284914308),(384,1711436585461260333),(386,869298644079460514),(387,1148541612990996637),(388,5152328797761643523429053203087534),(390,633901772789696058665725083805),(394,8560329674634894262425),(397,77380661434351571055165597),(398,631418941572174998429800865926),(399,1040449724912705683),(400,1135011022027219100),(406,869299742987010207),(407,972865490711134343),(411,37783101241484723672686624),(414,105014904504479),(416,1148522919883980959),(417,8523301075198910972036),(420,1711436583985127484),(425,96718677547956825762471984),(430,1013431426018992285),(431,1085495066498506915),(433,140204712665248),(439,9445746381769663594653),(440,12987070831177568526416),(442,1777731),(443,887298196832829572),(444,896305396087570564),(446,881519697280694527320983674912),(448,99135754514013029111234565),(450,37782916796576829731733536),(451,14315051745353585434628),(459,8449599696438547423365),(460,12101532537847171063878),(461,954875284611965060),(462,1026932878649892996),(463,574473094970082798742581878982),(465,179225630400518),(467,8781695141206782714022),(474,1035945575865450695),(475,963883583378350214),(476,1035941177416278150),(477,1035945575462789254),(478,1035945575865442438),(485,729663412976517192),(488,31435650271098722861907999),(489,8707894637619850805385),(491,109414158876807),(492,14647097636781151133702),(497,4706088545150464936051577227116678),(501,15053020595190753755202),(503,923326993851793540),(505,932334193106534532),(507,12986944723789992796192),(508,986377388634980484),(509,119860593524899),(511,1148557009174143191),(513,37782769078492557694205981),(514,59152755433118627762520994345885483044),(528,13577312604388730724400),(533,905313145098125444),(539,140754602811585),(553,8892380092751898787972),(555,1085487370991116421),(556,981899631222128785),(564,72845344589573134576918664),(570,1335320),(577,27808430103906765410574356),(583,18777495598732707710884520403124232236),(590,1013431976379072665),(621,229256563695693),(623,168798831488399070400004514319924462108700),(632,69521536649080877033783430),(646,69521425950597087591841926),(647,1576312102623756318),(663,17614238560735380151456110419145769004),(672,1139500321626857493),(673,3837359652233730818073),(684,15385147565158326566997),(693,77380144848956865694474416),(695,1148557009173881022),(719,140202833797273),(721,13577884560991651110985),(722,1135037413527748780),(723,3837215535396253270048),(727,279807395833728110513388732462),(729,594282856124500891624589729940),(730,4612140932572992086084),(732,13429734148748914294828),(733,307042983687519092713074475052),(734,500916249433740747871160036878566971506754),(735,77380144830940816776732848),(741,1711436585126076507),(742,208923115102268),(743,1135039063399366828),(744,3837174986504583430164),(745,8892362091551219982469),(746,1144045712428294318),(748,4095654608808867905580),(750,1085495069048955078),(751,1581219),(755,4868293345967529398097962876371080),(758,1080995317645164718),(759,1144046262788145329),(760,1144045712428351662),(769,8302007727799953236116),(771,1148541614467752086),(772,77379554476576516559511712),(776,77380661380311127124476073),(777,8892402627796626940069),(779,77380144857960215047700649),(795,15053034108739421585474),(802,13872609142651317264440),(811,4612194982366663966780),(812,140202162307231),(817,21763099804354644795244548),(818,1531277205324406804),(819,1769950938648330244),(820,1787965337157812228),(821,9445768899769209946280),(822,1751958533056086060),(823,1823994134176776196),(824,1842008532686258180),(825,229254349103172),(826,1878034033720860692),(827,187475121897532),(828,1080956276055875657),(831,3318025),(832,15089760920264280948740),(833,3547409),(835,14429986975),(837,13023653535211940134932),(839,3514649),(840,3547417),(841,3547423),(843,3219749),(844,3252517),(846,1139516821281767452),(847,1769972931565568044),(848,14352044320389790793794),(849,1783483730447679532),(850,14499618272979467206722),(851,1819512527466643500),(852,1842030525603495980),(854,18611342099259593226771535723690819600),(855,140203706269855),(856,1040457422434017449),(858,58035080926042198874169369),(860,1013431426489106595),(865,3547457),(866,3187015),(867,564567155771003225575670390932),(869,96718234826097957221376017),(872,111225787599526599590420497),(874,3514697),(875,3318111),(876,14942340130748496445506),(877,14610298737421724516418),(878,544758907139040294228259405885),(880,92368775725188),(881,1040453574210543817),(882,194069977014292),(883,127006479278144),(885,3514709),(888,23690281016),(889,32040039506528530462162974),(890,1026900988382969956),(891,900800198816596040),(892,7969952790685863182469),(894,11806208971939372064785),(895,3514721),(896,954843394345042004),(898,3416421),(899,4612172464368527114300),(900,3481957),(904,1531277205727518788),(905,864771401797632064),(906,756690509506453525),(909,3481969),(910,972865490711134341),(912,1134987379439861884),(914,1148541614534877334),(915,118757524668551),(919,139647775719556),(920,1080944183911415920),(921,229256563753020),(922,148569731631237256790002532360),(925,563009333223923732),(930,657604719426961424),(933,96718677692073663508422681),(934,77078319244940828349309135),(935,900799097895395409),(941,954875284611965065),(947,5192923328738667914020240177209492),(952,4612122903329531953181),(953,684627416702812184),(960,107),(961,7933005268139210096788),(966,11363649243757330726917),(971,117657543164036),(978,29231214818158094310440266906184670021275999264785),(985,122609975451678),(986,711649014467035166),(993,9408879932815282184393),(994,7933005268139679883414),(998,1148557009174143198),(1000,77077913344508114605703313),(1002,309519165702428374188352077853),(1004,33852395074151213481426960),(1005,126453636186244),(1007,1008886589873487968),(1008,1026940575633997924),(1010,77380144799411771899814089),(1014,7969961813278951940243),(1016,8301994206003068993669),(1018,131956697792617),(1020,711654512695975969),(1022,810728206269186100),(1023,1080973868241920017),(1027,140202833617055),(1032,77380144857964065217847501),(1045,140203236270249),(1046,96716463916146683206115345),(1052,14020390286112150356075),(1053,7969952812676565639318),(1057,13577312602189103489072),(1065,140204712927391),(1072,77380144799400225215422617),(1074,1144039663100141637),(1076,139654084722793),(1078,139653279187049),(1080,1026930676807311390),(1081,1062977070777794597),(1082,12101532538946816909380),(1083,125357748265065),(1086,1135039062794535017),(1088,1080989269122424916),(1090,131956832239721),(1097,1139534414205222942),(1106,123151745007640),(1114,72846304040972138493558980),(1120,83571205636120),(1125,127006345076886),(1126,127558852591751),(1130,8486430125394151063702),(1131,12953419926),(1135,7969952817074343690373),(1136,1148550411634647238),(1137,1013431976379195590),(1140,11363757331797856657444),(1144,846776247090651269),(1145,6198795139783477764230),(1146,12986944721041146249247),(1147,9445881516150925041883),(1148,11363577188362517651481),(1149,1148536666665377990),(1150,3416445),(1151,119311307178137),(1152,940931148534558564588303261728),(1153,77078356138422375007101078),(1154,544759509646406076895413289100),(1155,1148536666664984729),(1157,1013428127551529110),(1158,11363464596172608610329),(1159,11363487114170745462809),(1160,1148550411634614494),(1162,1148536666664984726),(1163,119307280056392),(1164,64987179143083960426365063),(1165,1148550411030372511),(1166,1148541614467588255),(1167,1585320401457225760),(1168,140198873915542),(1169,17114062998),(1170,3416405),(1171,3579091735397427044381),(1172,70125999545369695016329352),(1173,262470492037476332793191841836),(1174,12885491776),(1175,1044962121573015718),(1176,10201137176),(1177,1040450275608436886),(1178,3449173),(1179,123709487833241),(1180,869296994543542434),(1181,8117540287063462060180),(1182,7859069666459330330756),(1184,9408812373322172194966),(1186,51082871952001188873076752),(1187,9408924976506190790818),(1188,14429790343),(1189,9445818439365111021737),(1190,7933005284632488460420),(1191,77076068471913219095765140),(1192,14363041892),(1193,17114341526),(1194,756693258352181276),(1195,8560262140434176327816),(1196,1148550411634155656),(1197,3416373),(1198,9445872508949925167261),(1200,3136252768095167610900),(1201,7969952819276588228755),(1202,1080989265095893016),(1204,140200551743650),(1205,229253879201812),(1207,1044941227764793480),(1208,3449209),(1209,14610298723676822274079),(1210,1135032463845720169),(1211,9372026980913873535142),(1212,15503532182),(1213,77077212197062438848536726),(1214,4612122919272651685917),(1215,1335446),(1216,8892375605649039736904),(1217,4612172440176251281428),(1218,37782510914146418796437524),(1219,4612122898381125427225),(1220,14020088508101866258492),(1221,1711436584387575837),(1222,7969952819276588228756),(1223,1071983720276877513),(1224,7969754636151019479173),(1225,711652310518341665),(1226,4612122919274463854624),(1227,4612122918174146920480),(1229,1139531116677685405),(1230,1531277205324603421),(1231,231453372358724),(1232,4612140932572992053308),(1234,8412616123095850721344),(1235,12987016787981905764384),(1236,37782510954696408232796192),(1237,9445818464106941382829),(1239,37782916652445147639250976),(1240,37782916652441848634540064),(1241,11806713380046312505376),(1242,9445602257235269116061),(1243,12987016787982039638033),(1244,77077212287150924137488534),(1245,1531279404817883209),(1246,563000536660934676),(1247,4612122914324849532953),(1248,2150098845719631791801134055735300),(1249,8855464086055177527368),(1251,4612100385330992422932),(1252,10330856755609555116052),(1253,130857387729065),(1254,4612100396326712680473),(1255,508960089106309176),(1256,140203706269759),(1257,4612194980717128228884),(1258,851279847053607069),(1259,99136086627470547662479430),(1261,1531279404348022804),(1263,11363577186163292930073),(1266,864776896871931929),(1267,27808430049848174638710804),(1268,12986944728738130296861),(1269,1556643),(1271,10330847748410300375062),(1273,1711436585125814325),(1274,62870636653085369849487502),(1275,84626873647068671813795859),(1276,716158662482231443),(1277,117108659953811),(1278,77380144799411771899830473),(1279,562996686424023069),(1280,186926976696405),(1281,131954818482281),(1282,4612122919271846371357),(1283,1711436585461653596),(1284,9298023808193998979227),(1285,140203706269883),(1287,122060287959193),(1288,990910679572709445),(1289,96718677547953527026221088),(1290,4612194980716792684617),(1291,1711436585461653564),(1292,562996686692261908),(1293,68725181423645),(1294,9445818464106941358256),(1295,1013428677844263110),(1296,1013430327178879174),(1297,118761685827731),(1298,77380144848956314797605031),(1299,1153061707440644286),(1300,140202833797313),(1301,869298643609600157),(1302,1153061707440439455),(1303,102767107283366575700705300),(1304,562996686692261913),(1305,109412279795844),(1306,103366240018453),(1307,1878069771674361916),(1308,9445602257235269124253),(1309,1085491218207752349),(1311,14429741209),(1312,77380144799408473029337248),(1313,77379554476576516559077533),(1314,1153061705292841120),(1315,7969898751339095335045),(1316,131407277777086),(1318,9445818439364976591008),(1319,15503704239),(1320,9445602263832338890897),(1321,17114341542),(1322,1013431976379195542),(1323,103366240837765),(1324,8302003195060381991048),(1325,127558852092039),(1326,77380144799411771564171424),(1327,14020088508101866037301),(1328,10067452039),(1329,15503376519),(1330,549697367230418014353709252753),(1331,12987016787981905797152),(1332,77077913200375330854158470),(1333,1157565308946088000),(1334,70126220906302428157116551),(1335,111225344864159682557190192),(1336,1148550411634647206),(1337,140199276593302),(1338,1139516821281816738),(1339,9408979015306290380975),(1340,1135033560404074557),(1341,17114063001),(1342,9445881505701604638879),(1343,9298185943824139460677),(1344,140203907670185),(1345,1148550411634647209),(1346,77380661380303426583543967),(1347,1531292599292960835),(1348,34155733486834876093497369),(1349,15385147569556574478372),(1350,99136086640987943144554504),(1351,118210788769887),(1352,123314603042287727034376258),(1353,12986944727639021322271),(1354,140754602877087),(1355,12953575454),(1356,12986944727088862855199),(1357,84627943571735746252578835),(1358,3579091739247865233428),(1359,1148557007630377119),(1360,1148536666665377993),(1361,981897982156210240),(1362,139652608147660),(1363,9408924967160811716770),(1364,1008926177124515936),(1366,968379483134885918),(1367,968383331761192988),(1368,1144032512986726532),(1369,13134644792564009181252),(1370,13135216812939207835715),(1371,12987070831176964505632),(1372,9335047910074916995096),(1373,140203706269889),(1374,84626873647068122326442006),(1376,1148557009375445151),(1377,69521425955105635424600198),(1378,999917329072070806),(1379,1148557009375576286),(1381,140203907596481),(1382,208915598762076),(1383,8117540287063193264261),(1384,1711436584052072507),(1385,1004420927289032734),(1386,3088665),(1387,1135029716073283614),(1388,1144032513993080904),(1389,77380661380308928101482672),(1390,1153061705292939440),(1391,68010268698602296885616785),(1392,3837174986504583413768),(1394,1148550411634532553),(1395,96718677547955176494858271),(1396,99135754568056224505602065),(1398,12987070831177568362525),(1399,77078319199900433626169534),(1400,1040449725718405270),(1401,3088713),(1402,9408924972108949561510),(1403,3837215534296473141280),(1405,77378373754336014173970577),(1406,65894390187793823386845316),(1407,1148550411701772454),(1408,1148550411634417830),(1409,130857454854319),(1410,119861130412236),(1411,4219251282054889266484086431613062),(1412,1148550411701772486),(1413,118761685827719),(1414,118761685852295),(1415,1153061707238965410),(1416,9408924972108614082722),(1417,1603338648726937645),(1419,1040453574143418569),(1420,122060287959187),(1421,1153061708514517214),(1422,1148557008704381135),(1423,1004420927825969182),(1424,17114521759),(1425,111225787599528250737033264),(1426,12987070831177568526368),(1427,954848886466486293),(1428,972865491113812104),(1430,1040450275608019079),(1431,1878069770600489028),(1434,70125667467949770584162437),(1435,8560262142083443769477),(1436,9445881515601102094542),(1437,65289669010057028514799751),(1438,999917878962102407),(1439,1148540514217558175),(1440,871608923411475773052359835680),(1441,7674638256168252850309),(1444,127008023060633),(1445,1148538315999994054),(1446,8560104498502151766149),(1447,13023964321523876667448),(1448,1148548761762758818),(1449,3837215535395783286809),(1450,12986944728737324933137),(1452,9445881515601101832366),(1453,104464746012807),(1454,10810269458237556883522),(1455,7969961824274605088915),(1456,869287097865052176),(1457,126458468614348),(1458,562996687027806228),(1459,12148080740),(1461,1878056576125411401),(1462,126456589303976),(1463,12148080724),(1464,4612122919271846379549),(1465,15369306164),(1466,11363577191111296720925),(1467,106390084249006641368277023),(1468,99135754586077220420763656),(1469,69521536635570077278847113),(1470,122610110881982),(1471,940904556003774102237438550069),(1472,999917878962168015),(1473,4169401061504159514656),(1474,131956697530473),(1475,5940414595020519546909),(1476,140199008083998),(1477,1148536116774953113),(1478,15369306236),(1479,118761685827737),(1480,756691059329900678),(1481,111225344855152483302383633),(1483,9445881516150522241214),(1484,207264116547652),(1485,118210453372958),(1486,990909029500002437),(1487,8194885795656482901275589967519776),(1489,1148544912465641638),(1490,72846340934460285912645768),(1492,118761685901462),(1493,6235715653377287422097),(1494,66498890031625530464845957),(1495,122060287959175),(1496,1085493417432424617),(1497,84627500849877976820662289),(1498,11363487114170745462804),(1500,968373436022988947),(1502,8781695141207319584934),(1503,111225344864159680946511889),(1504,972865490711109768),(1505,77380661380308926490812592),(1506,1040442026183917703),(1507,1148541614534877337),(1508,1040457419346706568),(1509,1013420427815624839),(1510,1153061707239252167),(1511,127008022798489),(1512,7969961801733610061959),(1513,27918139448),(1514,119860593524904),(1515,8301741982433502462088),(1516,15089914069593136472110),(1517,140203907670209),(1518,15503704233),(1519,9334917239159027605525),(1520,1040449724912836774),(1521,8523301078498788278405),(1522,711647912471830561),(1523,206715165876277),(1524,1693415587197755445),(1525,981897982155882520),(1526,131956832010345),(1527,53199193144132843315757192),(1528,7969952794534355206277),(1529,127008962560169),(1530,131957436235919),(1532,869298644079419554),(1533,1062977070777532485),(1534,96716463925153882997776413),(1535,5903665252851260653701),(1536,11342651527),(1537,13134550210373489336356),(1538,968391028141875336),(1539,8486502191785355886792),(1540,8560081978854747472005),(1543,8560104498502420471974),(1544,1531292599292960788),(1545,12986944727637813633041),(1546,3837215535395783442464),(1547,20771337592410081520240230993746149422),(1548,12752044055),(1549,13577880060690827116624),(1551,96717644530288698027540505),(1552,1711436585126027349),(1553,756690507694350397),(1554,140754602959007),(1556,12987016787981436035104),(1557,118210252030105),(1559,140204713033921),(1560,1035941177416278183),(1561,15384967399180247408665),(1562,8855247886883912065045),(1563,206715769921592),(1564,9445872508950931800237),(1565,12544240880419003080729),(1566,14429765785),(1567,1148541614467653830),(1568,1387212592837468180),(1569,20737491000),(1570,12544348975607361216585),(1571,277331515939669825596911108140),(1572,810733705034899477),(1573,1711436585125765173),(1574,725163654659670032),(1576,77380144848953015792959657),(1577,107599010140684363212816420),(1578,13577312605488242360365),(1580,1531270607449260037),(1581,1085469776657326242),(1582,1013398437112578076),(1583,981897982155915292),(1584,6678405983748827086872),(1585,111229993457177054635630609),(1586,1008893737839919200),(1587,1144000073769394261),(1589,15089819494548301324294),(1590,1013429776953188485),(1591,1013428674085724308),(1592,77075994630892079595929736),(1593,7121298999746992775313),(1594,76774648619696812528312452),(1595,9297920205609078169724),(1596,6678505071188846551193),(1597,1013431426018943123),(1598,1531270603892400133),(1599,77077839584549018143350918),(1600,631421964071222995437049077910),(1601,12581062299976127127581),(1602,1148544910116593826),(1603,13577744987886713684072),(1604,12987016787981905371153),(1605,77380144799410672119685280),(1606,77380144848956864352297136),(1607,15384967399179978973213),(1608,4612194980716792684564),(1609,111225344864159682556985361),(1610,96718234970215894479208465),(1611,762659319474267696775185989636),(1612,837766848812695697),(1613,774710406245769366),(1614,84627500890423567606513681),(1616,1080995317645164721),(1617,106114416165026),(1618,981897982156275784),(1619,9335065932723052347456),(1620,9408979020801432109213),(1621,8264843959344669401113),(1622,77077876473537961296912537),(1623,1004404982089474194),(1624,1148538315932745878),(1625,122060220833945),(1626,702645111263600673),(1628,15089945617330784911409),(1629,125357748715625),(1630,98966247579705),(1632,126459139653737),(1633,65894058146376852752597022),(1634,132506722295971),(1635,16979918932),(1636,66498779238544706290983045),(1637,84627500890423567606530065),(1638,77380661434357069687046301),(1639,756683909819277361),(1640,127004935659667),(1641,62870046294216368882516103),(1642,1076480171736342663),(1643,140198873915545),(1644,105565196328985),(1646,139654084493417),(1647,628938829810306541332682948757),(1648,702640713217089569),(1649,15385147562959034818633),(1650,84627943571747291191779350),(1651,631419242180109237123651010693),(1652,12986944728737795022865),(1653,77078356133924276428062926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18843808ce50491 0x1ec24f8107026a 0x1cb434881f106f2 0x6a409587b48493) (w 0xde403d849f0492 0x47c5f5424983e2 0xfbc1fc83f30492 0x7c41bc807b093e)) (q (w 0x317c18386e08493 0x41c14585d1033a 0x24743da428b8ee6 0x30fc37b85830516) (w 0x125c1248aa90952 0xfbc09b8aa3026a 0x1ec24f83f907e6 0x92639781f106f2))) (q (q (w 0x842d580050e41 0x30fc25086f70e02 0xfe41f981371546 0xde403d849707de) (w 0x862be872f03e2 0x112c2fc85d71575 0x2aa42be87290e36 0x1c842d587230042)) (q (w 0x2a8c397807b041a 0xfbc1fc83f3026e 0xa2e12486f503e2 0x30c17582cb0ff9) (w 0x1cec31981f5057e 0x128c38084d31516 0x1c842d5828b194a 0x2a8c0108aa9041a)))) (q (q (q (w 0xfbc1fc83f3026e 0x7c41bc807b092e 0x15f439188fd0e5e 0x4d432282490dea) (w 0x159415f862e8043 0x249438288fd13b6 0x8642ce407b86fe 0x180a09ac5790ae2)) (q (w 0x845824249895e 0x7c41fc83f307de 0x14740e680a28043 0x73628a8bae8147) (w 0x15a145c511175d 0x12c52940578c96 0x1cc67342b792a6 0x334408d879701de))) (q (q (w 0x22c43bc82bf92f2 0xb7c01e88331176 0x160c3f5862717d2 0x22ec15f88b0860f) (w 0x3bc3cb42bf8fd6 0x46c3cb433981be 0x3ac5eb43898222 0x1de415f8832890b)) (q (w 0xafe16f803d05b6 0x124603380730f2d 0x23ba194c26b0651 0x135c29f44cf89a6) (w 0xebc2ee451d888a 0xbe019802e8a8b 0x10be05b842f0159 0xa6c515456d83b2))))) (q (q (q (q (w 0x2b407082fe8af3 0x52a17fc1cb0292 0x23722cec14f18ea 0x188445545b7965a) (w 0x180e0928ab08bbb 0x13f4275856d0011 0x13f427580088c5b 0x19161d78a1e8c5f)) (q (w 0xbc27784e30011 0x1a362888498805f 0x60c0ee834b1195 0x1cbc1dc80c102d2) (w 0x97c082838b0b6e 0x146411d823f04ba 0x126c24c82130862 0x1a3401986250912))) (q (q (w 0x97e49988dc820b 0x1d843c4807905fd 0x1eac5b8820f0366 0x14c412b825d0302) (w 0x20fc10988ef0a0e 0xfb41f884130932 0xe74312861d0912 0xcc08288c704be)) (q (w 0x121c0198809031a 0x22ac2ee88270916 0x128c1d48224820b 0x6062bd886d11ba) (w 0x322a107c3a911b9 0x1874477422589de 0x5fc16082f904bf 0xbfe42c8be70e5a)))) (q (q (q (w 0xbfa1a5c97911b9 0x814100883f1946 0x237410c834b0c06 0x4140c081f51012) (w 0x41645585dd104e 0x16720c0c625107d 0x52a17fc02f03c6 0xbfc4638b8719be)) (q (w 0xb6c42c883b0f56 0x20fc2838ba911de 0x1894659811f0c3a 0xb740c042ff894a) (w 0x209c08282ff0f12 0x2fc0bc41059156 0x130c0b641818176 0x41608288ba85ff))) (q (q (w 0x60a087c1c3021d 0xd621a5c17b1412 0x137a1f8c2fd036a 0xabc1164413887e) (w 0x12261d488b4890f 0x27fa124c0ed0491 0x171c646448b85ba 0x137e089849a8987)) (q (w 0x22298c2df0c4d 0x5221d2cafd074a 0xa0c053414981d2 0x16760958a548507) (w 0x300a2dbc4d31429 0xc845b645c783ea 0x1afe1d98b0a8d77 0x19063208ca106cd)))))) (q (q (q (q (q (w 0x2942364c4410de5 0x16fa2bcca390af2 0x2f45a545bf88c2 0x1b3e095849e817b) (w 0x61a141c4390505 0x1543344187864a 0xe72369c0590873 0x123420483db0c42)) (q (w 0xf6e378853e873b 0x65609581c70329 0xeda204c4ab141d 0x33aa027c8e1009e) (w 0xacc57d46df8a2e 0x17842938ac68de3 0x15162c285448bc3 0xe8a37ac06119a5))) (q (q (w 0x1bde1e483cf0076 0x86a121c1c50485 0x494169421b8b12 0x1c66284892a8e03) (w 0x2eca21cc4390db5 0x28ac0ab471f837a 0x305a0abc29b054e 0x2b9c60f8359064e)) (q (w 0x76c2a6429b837e 0x1e3e21e88f4854f 0x1b6a3c9c94716a1 0x63457847dd8da6) (w 0x24944ed47e98722 0xb8c12c82728ff7 0x216042813a84e7 0xb8e3bc80cd0f39)))) (q (q (q (w 0x1062401c1b912f9 0x2702047c395011e 0x19a2410c1090216 0x19b2418c1090216) (w 0x233241ac327064a 0x84398485d875a 0x21e61d988cc8e63 0x100a45ac1f11001)) (q (w 0xa3c11c44038362 0x69c3c548cb8512 0x38c07a8730919b 0x1d540d587bc91cb) (w 0x244e62182c29213 0x88611083b11745 0xec61bf8b990c4d 0x247627184ef17a9))) (q (q (w 0x24fe40a8af1102d 0xf9246fc4b111bd 0xde41bb87310b16 0xe2c23083e89287) (w 0x11e44bc893e928f 0x1004495493f822e 0xd641aa863304d6 0x2152200c90115a2)) (q (w 0x1f3a319c84b1222 0x24063fb8cc50b1a 0x1f8c30d89db0fe5 0x33143fb45418a82) (w 0x249439185310af6 0x200430e87e70a82 0x1604114453183e2 0x2404400422983e2))))) (q (q (q (q (w 0x76c3e841f183e2 0x14f4266852e8a83 0x276a297c91f0a76 0x32602a869b0192) (w 0x10da34dccc51169 0xd7c45a44378c9a 0xe2608f838886bf 0x15a2cec5190b39)) (q (w 0x13e416440578a26 0x1f4632d88608593 0x16fa04fc4a7013d 0x129c24445918b22) (w 0x16fe2938b808913 0x2de2186c4ff0619 0x14b44dc47e78b02 0x200608d8bd08fe7))) (q (q (w 0x29920cac3330329 0xfec0b14861838a 0xc26208830882c7 0xa1a0abc1d902ad) (w 0xeea11bc28d046e 0xb644874287863a 0xc7606a896a851b 0x24ea1ddcacd0801)) (q (w 0x9d4053440181ca 0xfa2057c0b7015e 0x24e46074275871a 0x8645ee832b02fa) (w 0x11ec399432b86be 0x9740c1441185f2 0x2f72015c02b0696 0x168441c425d82fa)))) (q (q (q (w 0x241bc88e088f7 0x20e65528013001e 0x20b247bc64f11ed 0xa942b542fb85f6) (w 0x7c44b4482d8b82 0x20e42c087e09203 0x26ac22d8465194a 0x193c2bd85db11ee)) (q (w 0x9c11a423d847a 0x80c30c84650736 0x330415285c11762 0x193c2bd823d103a) (w 0x8a611487e2847b 0xe6e44b858311d5 0x55422dc0090e61 0xe340b1415982b2))) (q (q (w 0x17cc244854504c6 0x1f861bc8b8e8913 0x125a41cc4bf0c61 0x11141fb490f8a2e) (w 0x9142f68b5087ef 0xc0c4864445847e 0x24e62c3892e921b 0x2eba4afc0ef0595)) (q (w 0x13bc65249678a2e 0x119c5b1496b89c6 0x1b7c46e496d88ba 0x266645883ed12fb) (w 0xb244d1c51711b9 0x213a4ccc8b11332 0x192c46e49ab800a 0x2d8c28a8551135b))))))) (q (q (q (q (q (q (w 0x76c27c896d1332 0xb244be45519162 0x22c42a883f50a22 0x117428a854c8593) (w 0x25b64d188b08aa3 0x25b42a5846512f9 0x25b645884f907da 0x14542a585bf11b9)) (q (w 0x13e4041896d16c6 0x1a222dfc9ad1162 0x232464e837f063a 0x187c41b861b01aa) (w 0x12a43bf888f05be 0x22c425384a11142 0x26ac16487590b7e 0x16fe30d8cc08593))) (q (q (w 0x5224b6c2db13fd 0x103c1cf407580ea 0x13cc567414987be 0x25f608f88b8881f) (w 0x1c824ccc0771811 0x268e60080ef01be 0x190a4d5c2070469 0x194456d45258a4a)) (q (w 0x26e60d485d0935b 0x270608e81130e41 0x271607780df1465 0xec401e897911b5) (w 0x47c31188d112ea 0xefc31288a91172 0x3ac4a7882493b3 0xb4440284d50f52)))) (q (q (q (w 0x189445488b9023e 0x47c4d18782900b 0x276444b88251172 0x23143c1c8ef100a) (w 0x31dc4be814c900b 0x5d4262816892fb 0x3043f6849905ca 0x22e4483897d0226)) (q (w 0x2012060c8ef0596 0x30645c80c10952 0x2314254872511dd 0x30410289c10f06) (w 0x1a2060c9a31172 0x1c92034c11d0956 0x20920bac4a90226 0x8644b740c18182))) (q (q (w 0x99c20b85a485cb 0x105e32787e484cf 0xe1a1f8c29107e1 0x6fc55b43878d42) (w 0x1c961ca848c898b 0xa7a3c1c0ab16d9 0x10342b3429f8556 0x1f9603b8b348557)) (q (w 0x14061f683f50a01 0x1f560dc82fd0fa9 0x12723f6c20117c5 0x153224ec3af0a2a) (w 0x80c18a447188e2 0x9c10543158b12 0xa8c12d83d30102 0x80c18a822d1792))))) (q (q (q (q (w 0x2fcc2c4804d190a 0x2b5466540278432 0x336441e8081986e 0x82e15082a51052) (w 0x20fa040ccbd0101 0x20f404088291056 0x1d24105822d0b1a 0x864039806f0eda)) (q (w 0xc564178979020e 0x82c3b6811f1065 0x86411582a30e92 0x20ca105c979020e) (w 0xc543a4c7fd024a 0x25e4417820b0082 0xc5602087488417 0x20cc380812d026d))) (q (q (w 0x1db441588288edb 0x80418a8959107a 0x20fc4bc82190416 0x82e41f87d3190a) (w 0x21c64287ed0e91 0x1f4c4bc80270416 0x1a82043c219107e 0x82e61085f9087e)) (q (w 0x31aa043c0871015 0x1b4c09f813d0216 0x1e3c54d83eb0db6 0x20da18aca9907ee) (w 0x14ac5624087810e 0xeec29f47498256 0x1db603b89aa8777 0x26b218ac1a90629)))) (q (q (q (w 0xa9a3e9c2af0b1a 0xfd459c47ed89e6 0x12621a80488ffb 0x21a21ac57d115d) (w 0x146c58248058c46 0x73400745138a26 0x7c1c341cd8516 0xe1e2508608803f)) (q (w 0x22228dc4d51151 0x30c36580a905d6 0x1cb457086c30d06 0xb7c61b81bb00b6) (w 0x55c5f740898522 0x25e45c240a99456 0x1fa41f24157910a 0x1a0e59687308c13))) (q (q (w 0x1ff23f4c4ef0e49 0x394398480b8a42 0x3544c2482981ee 0x14840ae894c905f) (w 0x20de29084989067 0xba241ec4ef1275 0x3042174c24b066a 0x20fe391892501aa)) (q (w 0x1f1438e8b5f0e61 0x1f1608f84ab00d2 0x15ec5c2832b1109 0x236441588228657) (w 0x166c1f4490791da 0x1fa45d680230752 0xe44253845f09de 0x4b409287309277)))))) (q (q (q (q (q (w 0xb962c782e492b3 0x1db43f289990b49 0x1415785970ad6 0x2c3a3f2c46b0cb6) (w 0x162c46e496f8a2e 0x129c2358495166e 0x196c00388d712de 0x261620a85a492fb)) (q (w 0x15ac30a858b0f05 0xd86235865b06c2 0x15ae2c583a9166d 0x145404f88e30a09) (w 0x17c42ea83ed07ea 0x19ac19a88dc813f 0x1f94235856b0cb6 0x27c30a4515894e))) (q (q (w 0x5f4198835b04ca 0x27e235865b000a 0xdb214ec29d16d9 0x27f2198c65b06c2) (w 0x196c132898512fa 0xa74198435b800a 0x1aea14eca3b013e 0x19ac14e835b0c46)) (q (w 0x28a40038a3b000a 0x129c3f2846b0ad6 0x27c28a429d8cb6 0x1c51d8a29053a) (w 0x27e23584a70ad6 0xf8a14ec2a90985 0xc2cb807705ca 0x11ac40b838f07da)))) (q (q (q (w 0x1db42d24331813e 0xabc2cb8c511332 0xcc440b865b000a 0x2c1204fc907013e) (w 0x22ec19a8097172e 0x10416a43318cb6 0x86424340438086 0x169411d82610be2)) (q (w 0xabc2cb861718a2 0x241a1adc65b000a 0xc842f843318662 0x20b40be896f06ce) (w 0xe92190c6230d62 0x196c1cf835b012e 0xd7c04c84a708d6 0xdbc30b80990642))) (q (q (w 0x196c00282af06be 0x6341bc83de812f 0xf7a190c12d024a 0xe94007801306ee) (w 0x129c04c83210d1a 0x11ac04b87cf06b7 0x288c34683a4812f 0x3a1b0c4a7024a)) (q (w 0x129c096828b1216 0xd6c1b084528517 0x27f2145c28b08d6 0x2641fd86b90a22) (w 0x25c2cb87ce86b7 0x196c198828b06b6 0xd7a04bc09f120e 0x235a145c7cf0b2e))))) (q (q (q (q (w 0x196c2cb829d0642 0x2072190c4a708d6 0xc8614583210b16 0xc8414e896f11b9) (w 0x129c499828b0cb6 0x4b409283ee8643 0x20f2145c28b0642 0x97440b4321895a)) (q (w 0x196c458858b053a 0x27c04b828b0fd6 0x27e4448097920e 0x3292145c36f1025) (w 0x12845208225070e 0x8fc12e8812844b 0x144458c84c702ca 0x1f8c4b58ca509e2))) (q (q (w 0x73625081cd0b3a 0x12840e68645111d 0x73632d822503ba 0x13bc2a585171131) (w 0x27c25081cd08ca 0x27e04b89070cb6 0x1f8c483865b0515 0x2b7444c41cd812e)) (q (w 0x21a112c7e317f2 0x204c15782250916 0x196c3ba81cd0f32 0x221c0028897120e) (w 0x2dea04fc097013e 0x9943808465144a 0x235c3f08ca50552 0x293438e814f0d1a)))) (q (q (q (w 0x47c25488011482 0x1f8c444809f03c6 0x25e483865b012e 0x21a04fc94b0cd5) (w 0x2f6c44741cd8c4a 0xb744c342259132 0x896112890684bb 0x1e6a132c0c10f0d)) (q (w 0x2d32145c4d309b2 0x88a14ec2af0b2e 0x88e1b3894b1622 0x854187817d14d1) (w 0x209c0f98305043a 0x7ce0f98305042a 0x7cc52988091945 0x2b6445d41f3861e))) (q (q (w 0x23744bc8826843b 0xa7441342a9859a 0xaa4168860314ae 0x8940f9821d1176) (w 0x27ac111421d920e 0x1944111c2b714a6 0x241c0f9821d066a 0xbb447c41f3810e)) (q (w 0x23ac4df88a6843b 0x119c2aa42258f0a 0xaa61a28a4e853b 0x82182c9590d05) (w 0x5440fd811100da 0xccc5ad430f8296 0xd6e17f81788663 0xd7e27b84e70011)))))))) (q (q (q (q (q (q (q (w 0x24321b7c1250dc1 0x18bc392438782fe 0x33541f3439f8012 0x1cfa1f1c3e50aee) (w 0x16ac03d43fb8da2 0x474398407b8afe 0x227c5ba87a088a7 0x4c09b8b0488cb)) (q (w 0x4de27a8009001e 0x1262229c4530931 0x1bd2229c4530226 0x296c53641cb8396) (w 0x204c1bf8814890f 0x14f425f80708917 0xd7c63d837889e3 0x15566368b368a2b))) (q (q (w 0xf922b5c2fd1461 0x20921d6c3ad14b6 0x12c1f145779846 0xbf43ce40418082) (w 0x3c22d43e39092 0x13dc63d84e708b7 0x116e009845a8b4b 0x116a14ec1db0539)) (q (w 0x76c14e8a43008e 0xa9e23382a6808f 0x28d21c1c3830b69 0x28dc3fd8c5305d6) (w 0x16d62bf837f0e0a 0x22ba2eac7ff0eb9 0x1e7442488b70faa 0x13fc22d46179172)))) (q (q (q (w 0x13ec22d465b89da 0x26fc44d44e989d2 0x19ae22f845a89f7 0x301a341c68b156d) (w 0x2232345c497179a 0x75c28246b1946e 0xfd41f6854b0aa6 0xaee15d8a1687db)) (q (w 0x1aee3d781a71019 0x69c40c80051019 0x14845ea46d18352 0x36418184828deb) (w 0x2a8428b8b388907 0x135434e86348e3b 0x9dc5a1469d8992 0x11445b0836a84ef))) (q (q (w 0xdae2fd85f9050a 0x1002392c0ed1319 0x306a200c4fd0946 0x188440d86470b56) (w 0x1d1a3b6c4d3102a 0xa0c05647839912 0x1ca438d876c815b 0x246c4118a03186e)) (q (w 0x20944098335007a 0x20c44fb476d841a 0xfac36d86710fab 0x2f6c40e47e38a16) (w 0x1a443f147e59406 0x63c396805900aa 0x1dac3b687af0c4e 0x1894043881704e2))))) (q (q (q (q (w 0x209426984d7102a 0x14d429b84bf041a 0x207c01e880f0a0e 0xc3a29ac7e51026) (w 0x208c40a80ed11fe 0x15e4412865109a6 0x68c3b5879106c6 0xc3e3e7819b0352)) (q (w 0x28ac2f185cd0c29 0x13643c886f105d6 0xd8e15986510f9e 0xd8c29bc61d1049) (w 0x77c3b58315102a 0x208c21d86510566 0x1d1c1878b830a7a 0xcd440f880f0326))) (q (q (w 0x23f439686910a6a 0x189c39586ff0e46 0x64e409803d0fca 0x1db20efca9f102d) (w 0x205c295891b0cf2 0x64e40981930f5e 0x18d42e186f5102d 0xace32687cf0322)) (q (w 0x189c394871b06d5 0x16a42e48317170a 0x205426a869d0f22 0xf42908bd50c3a) (w 0xacc40b88230c9a 0x10dc106856f0bae 0x2562159c4c9066a 0xc3e56284a3159e)))) (q (q (q (w 0x288c20088370749 0x2c3456786e1024a 0x205440b83638946 0x209426c84d30f22) (w 0x1f3c26481930566 0xace3e783628327 0x2e14173887313bd 0x20743768bdb02fe)) (q (w 0xf4313857b1822 0x4b41b742e781aa 0x3544f3436392a6 0x2a2c5e9436b8352) (w 0x188c0fa881b0656 0xc440c482cb0be6 0x62601e808703e6 0x1bec1f58c291045))) (q (q (w 0x2494285850917b6 0x19c46088a9d103a 0xdac0d4810b0212 0x207c01e880f01aa) (w 0x12ac074814a8623 0x1dac0ea832b823e 0x118c37f878286d7 0xe3c04a84190e56)) (q (w 0x1fcc411815905ce 0x14ac09581951236 0x1cec3d785a9038e 0x6241b580d50622) (w 0x20541b18003002e 0xefc0c983350566 0x5660958952812b 0x17d440e8bdb1045)))))) (q (q (q (q (q (w 0x6c39d86270a7e 0xf418880d5107e 0xadc0c4401b8352 0x656138876a8313) (w 0x2f5200dc01b0311 0x128c27e84eb1542 0x1ebc0ca801b102a 0x64c1df809502b2)) (q (w 0x1d1c18986f08037 0x11342838651161e 0x269c1ed853b1046 0x1bfc19a87cf0352) (w 0x65401e86270e56 0x6c40987e50326 0x1b4429d401b9736 0x189c39586ff032a))) (q (q (w 0x2f544ae861b170a 0xc5c28385210f5e 0x193421b820d03be 0x64c01e801b104a) (w 0x21c4938cc68037 0x77c28387af0c3e 0x9740e64095841a 0x2d9a0acc2710ed6)) (q (w 0x27fc4f48087169e 0xf42838159102a 0x1a0a0acc095104a 0x1c5439d85d10bea) (w 0x208c5b7876b007a 0x21c1688acb020e 0x564138876b04ba 0x1e4404a8825066a)))) (q (q (q (w 0x2540d98194812b 0x205c0c9801b0f22 0x34409d401b904e 0x194c513409580b2) (w 0x205c413801b1032 0x199200dc827066a 0x2ef209dc7910e2a 0x3dc49e41598b16)) (q (w 0x2a4422886808313 0x65628b88268327 0x5440fd811311e5 0x13d464541df8296) (w 0x95215bca4117aa 0x14ac53e42e796ba 0x3ae07580868623 0x5c60cc8171032d))) (q (q (w 0xd8e22485b10709 0x2f61fa85210179 0x2bc21b5c4cd1329 0x27942e8436f823a) (w 0xc6618c8086870b 0x21a0ffc1ff010d 0x3cc04342098412 0xb2e165808681e7)) (q (w 0x4021fac8f1010d 0x3d404341018572 0x38e071808681eb 0x21a06fc0df010d) (w 0x187c04340ef81de 0x81610280868803 0x84a185c30b010d 0xae435a42138572))))) (q (q (q (q (w 0x14d64ea80868833 0x21a2b7ca57010d 0x1b1c04341238246 0x162e5dc80868af3) (w 0x21a073c0e7010d 0xae462445b197f2 0x173663080868b93 0x21a2f1c2b91869)) (q (w 0x31e404345f5929e 0x187e15c8cd88c2b 0x3ea14bc297010d 0x121404340fb8572) (w 0xd2e15c834a890b 0x11ea015c2b90055 0x2394043447b8572 0x20615c80808c47))) (q (q (w 0x21a060c0c1010d 0x271404342b992be 0x99613280868c4b 0x21a19cc339010d) (w 0x16a44c140878b6a 0x194e25480bc8b6b 0x22ea332c7d10035 0x19c640b88b11056)) (q (w 0x19e609381210f2d 0x116a340c0c31431 0x1ff2341c4eb09fa 0x330a0b6c16d195e) (w 0x195a34ec00f0012 0x195e3be878512ca 0x1ad625383a9121d 0x1b1e32584a70e39)))) (q (q (q (w 0x176222ac4550cd5 0x17d45ee45d984de 0x2fc02587308cd7 0x17d416882cf07ea) (w 0xa444d8404b916a 0x98c3fe40bf8376 0x145c2a98a5d08aa 0xd8e26b83628377)) (q (w 0x105a368c4a31541 0x3941f746f18a2e 0x8ec58346f5959e 0xea451488dc8e3b) (w 0x3fe19084a701fe 0x8c41382e511b9 0x841c8848d1452 0x129c58683bf012e))) (q (q (w 0x4407f83608043 0x145c10740218042 0x3fe2538b191446 0x23c64c871d0b9d) (w 0x79c22280230052 0x153445a87311276 0x1f0c378830f0812 0x2c342ce86210a2e)) (q (w 0x3fc0108099094e 0x23e190861d08be 0x23c397820f1759 0x129c58680ff08be) (w 0x182c222865e811f 0x15341f481e70162 0x197c2a7420f8a96 0x11ac236844503ce))))))) (q (q (q (q (q (q (w 0x59412280a7041e 0x144426380230052 0xe4430e8009091a 0x1674003840f173a) (w 0x8404c84a7161a 0x1dca010c08f01fe 0x1cba014c4750fc2 0x2c3401087310de2)) (q (w 0x116a010c0ff094e 0x8413181630be6 0x126a010c099011e 0x264009408f9676) (w 0x3fe01084ef09c6 0x13bc271809908b5 0x165c48e41638042 0x241bc837707be))) (q (q (w 0x11ac04c800f0d72 0x138c27780ff02c6 0x18fa010c4a70042 0xf7424b40ff8a42) (w 0x247c36d416387a6 0x4ce06881330cd2 0x28ba0b2c11f0edd 0x2aca107cbdf0c36)) (q (w 0x82a122c84d134a 0xb0c23f86950c56 0x35418085d703fa 0x155c40289cb13be) (w 0x83c42b84db048a 0x1cb40bf88511082 0x1c8c47e8705124a 0x160c31387290e36)))) (q (q (q (w 0x82e42285330c66 0x157c26480f71421 0x2af42d58a070f2a 0x18840e68857109a) (w 0x82c42384a10c3a 0x1c8c348870511fa 0x256400b86270e5a 0x18cc2c18911155a)) (q (w 0x2f8442285330a2e 0x19aa00bc8590dce 0x30dc50b80c3057a 0x1c8c39c8795145e) (w 0x1c1438484dd0dd6 0x21341228a150e16 0x91642285830fae 0x9c3b784a90931))) (q (q (w 0x216428b87d705ba 0x31744c84027900a 0x24443b784a908a6 0xaf63ca88590a2e) (w 0xaf406a8c590415 0x27fc3138723124a 0x215c1228805004e 0x14cc28b86330b06)) (q (w 0x21643738be1108a 0x28bc06c82bc804f 0x10043738be1041e 0x25e2105c0270c36) (w 0x36416182dd02ca 0x18d4175831b0f2a 0x5fc384855f0b52 0x269410586ed0dd2))))) (q (q (q (q (w 0x329c200861b109a 0x1f5c0138a6b163a 0x1b9c5f088450b06 0x216429985170c66) (w 0x5c30f81cc804f 0x295465981070ede 0x216428b8027108e 0x1604310884c802f)) (q (w 0x5e00b880c804f 0x16e206cc35b0305 0xbe431889f3080e 0x82e338884882cb) (w 0x134c4e38411165d 0x9162058502841f 0x191a15ec04d07ad 0x2cfc1a08a850c02))) (q (q (w 0xd62172c8270f5e 0xbe40df874b0652 0xc864ac82d0861f 0x181a194c6211975) (w 0xca21a0c827023e 0x66c238435b8042 0x209a042c139010a 0x1fa40c6437791ee)) (q (w 0x1f3c04280c3091a 0x41c2508021007a 0x24741bb8bd5032a 0x1cb434884a10c8a) (w 0x1dac01e835b0c4e 0x209a042c81d0682 0x2092042c0850c0e 0x62430e8791121a)))) (q (q (q (w 0x1f3c4718baf01ce 0x39e28c84a1007a 0x6c30386bb1391 0x1a4406180e7104e) (w 0xd6c313872d02fe 0x39e1a0876b007a 0xc0c0f2802d0f21 0x28dc3a3880d05d6)) (q (w 0xdec40d827d14be 0x123441281cd0c42 0x128448e80e70c3a 0x1cac36a872311fa) (w 0x1dac01e835b0c4e 0x208c01088130682 0x191440e402d810a 0x2e5a016c02d0942))) (q (q (w 0xb440b40858c9e 0x39e2268ce8805b 0xbe4016898b1031 0x204a0c4c01b101a) (w 0x133449582b30f1e 0x18c412984c909ae 0xd641aa826b13e6 0xf440f81af15ce)) (q (w 0x205c0168819101e 0x6c40682f9104e 0x1bec35e81890f22 0x189c3a48328831b) (w 0xf4391818d0f5e 0x206a0c6c827102e 0xb044f9855b0c42 0x203417c803d0c4e)))))) (q (q (q (q (q (w 0x6360c6895b0036 0x204c40d82510a5d 0x14845ea898d0c42 0x9ac50785070a4e) (w 0x6bc573835906aa 0x12945c580ed0f5e 0x2064407803d103e 0x27ca0cac817005a)) (q (w 0x79617c835904a6 0x18c4187878f0c6d 0x1adc0df82f913e6 0x207c29786a90d3e) (w 0xbe41ac826b101e 0x20640df81e50e96 0x94601e801b101a 0xf45738b210f5d))) (q (q (w 0x2c5c40e4253901a 0x110c1494303902e 0x14f448f8a91046e 0x204c181850706d6) (w 0x19b435482510d56 0xd6413581e504a6 0x6543b581bf0e96 0x1cb439586c30dfe)) (q (w 0xbe40c48791031a 0x207c413801b101a 0xb440c880f007a 0x2ba20c4c1cd102e) (w 0x2bba0c6c62715e6 0x200c40e83230a0e 0x209c00d880d0ee2 0x18a40168819007a)))) (q (q (q (w 0x18bc51186e0805b 0x128c1598b0d0752 0x189c2bd81150652 0xb43c88827103a) (w 0xf40c4873712e2 0x20c2016c537102e 0x6c40640d781ae 0x65622a854a8313)) (q (w 0x72e0e588f3016d 0x22c04880a10dc1 0x43c4bd829f0396 0x2863e7852b0232) (w 0x3272044c44f0111 0xbe4619410f81aa 0x5fc17c88f88233 0x94661b81cb8e5a))) (q (q (w 0x2034016803d102a 0x186c41288050036 0x94e409876b1046 0x60e04580f50305) (w 0x205426989cd1009 0xace0c4829f805a 0x23dc327881117a9 0x205c2a285850bb6)) (q (w 0x2064187c8270607 0x94c30d88250566 0x2dca159c81d0ed6 0xf407386fb041e) (w 0xca601688151026 0x1ebc40b843b0141 0x1e445bb853903a6 0x201410789ff0df6))))) (q (q (q (q (w 0x206426983290e8e 0x186c181880d104a 0x207401e88270036 0x286159802d102a) (w 0xa9a181c44b06e1 0x1e445ea829d0482 0x201408f89ff0d1a 0x18a40168815007a)) (q (w 0x20640f084a90aa2 0x30dc39586ff0606 0x20544098823007a 0xb405088170566) (w 0x91c16a4241869a 0xc8c0d587af0a32 0x47c17c835306b2 0x1e440eb8805093a))) (q (q (w 0x9043a38ccf07e2 0x1cb436188170566 0x1cac37f83031032 0x284411803d186e) (w 0xb440a8813103a 0xd82050cb8d0312 0x121c1ef86e1071a 0x129c24484550aaa)) (q (w 0xea42c387cf04c6 0x9415584768483 0xf9422c842d08ae 0x121a123c393166e) (w 0x91c37083ad19aa 0xea44c785871446 0xa7c5c642478482 0x203412384ab0ed6)))) (q (q (q (w 0x6c40b82411032 0x2bba14ec81d0142 0x148465882cd0c36 0xea4120829d104e) (w 0x28400d88171272 0x26fc5c640a1903a 0x1dac402801b125a 0xb440a84970956)) (q (w 0x20641d483bf0a0e 0x1064402429d8482 0xa7614e80a0853f 0x189c50185db104d) (w 0xf4402820f0e46 0xa9e412802d102a 0x24d42e08bfb08f9 0x282c01587370496))) (q (q (w 0x280c41381d30c62 0x30c60986270e8e 0x1dac37d87230f22 0x83c4ff82f9138e) (w 0x1f3c4028b03137e 0x204c0508507007a 0xb440a882509a6 0x6c14e880d054e)) (q (w 0x12a4507402b8c36 0xa9c1878252854f 0xac40c80a10a0e 0x9fc2a6402b853a) (w 0x12a40f084531442 0xa74050850704a6 0x3252155c02b0b0a 0x2e440ef42b393a2))))))))) (q (q (q (q (q (q (q (q (w 0xaac25481e10766 0xac2c2829d04a6 0xf445c4876a83bf 0x1cac37f82f9098a) (w 0xb440a803d0c4e 0x208c40c844b101a 0x191a129c805171a 0x77c12983231492)) (q (w 0xa7440980a10a0e 0x209c01585850af6 0xf45ba41df8036 0x1e42129c02d102a) (w 0x2034402825303be 0x189c396817f0036 0x77e01e802b0af6 0x175c15982a71031))) (q (q (w 0x1d1c0878bbf0ed6 0x6c406880503be 0x208c0508507104e 0x1cb434886c30b0a) (w 0x15ec31387290e36 0xa74409803d0056 0x2052015c02d102a 0xa6a050c02d0276)) (q (w 0xac40e410f846e 0xbf44de402b902e 0x132401688150f22 0x209a09dc1890056) (w 0x4ec38a84a9178e 0x2e340168815102e 0x205c24e881c8277 0x4ec27b84e717aa)))) (q (q (q (w 0xa7c3b541df8056 0xd3426484f9104a 0x8de015802d102a 0x8da129c125093d) (w 0x4ee0c4813b03be 0x6bc20a85c105c9 0xf041bd89970ace 0x11f40fa857b1406)) (q (w 0x25c449a82c10c4e 0x18c439e873702fe 0x205440982f90f9e 0x132409d8819005a) (w 0x6c406803d0056 0x207209dcb8d100a 0x12ac08f8837048e 0x2820efc8170276))) (q (q (w 0x20543c8803d1906 0x209c0ef8805005a 0x20944d488048143 0x2f543d784ff035e) (w 0x141c26085270a56 0x284413802b0992 0x209420c876a83bf 0x454371865b0956)) (q (w 0x201440e858715ca 0xac264802d102a 0x209c1a681df0276 0xae0c488170142) (w 0x206440b82411039 0x2072015c13b0056 0x47c03a86e1063e 0x75c03481d70956))))) (q (q (q (q (w 0xcdc0b5809a80eb 0x16ac2698b2f1516 0x1b8204dc1af11fa 0x207418f832b00d2) (w 0x134c17c873280d3 0xc9428585ae8143 0x325437e89b71726 0x132c36186ff0e36)) (q (w 0xf6c396872b0e52 0x208c5c284510c4e 0xac40d880f007a 0x207209dc02d102a) (w 0x209c09d816b95ca 0x74c4aa880d0e8e 0x5bc034819b03aa 0x209a034c0751032))) (q (q (w 0xe9447d407582d6 0x1b8c2cd814882d7 0x1f3c27b84e7074a 0x129c03a802b005a) (w 0x17642fd416f8a2e 0x2b9c1ab82fb0842 0x1cb439486c30e36 0x1ebc2d58b850c4e)) (q (w 0x333c0cd81c9104a 0x2b7c2a6864b0e8e 0xf440f816f0a96 0x1a43b5802b1036) (w 0x6c40680751046 0x20720b7c517094e 0x1d40b7845504c6 0x9bc17085ae82df)))) (q (q (q (w 0x2bdc2ff85fd1086 0x1c6c39686c3183e 0x1cac37f853d0e52 0x10020efc1bf0c4e) (w 0x116441b810719ca 0x209434881df199e 0x189c26984cb0e5a 0x203c01e8b8507b6)) (q (w 0x1d4411802b1036 0x206400d880d037e 0x1dac016881502de 0x61a11bc43b00d2) (w 0x4f449580c5006e 0x41c28580190ba2 0x266c65881530f5e 0xa3c29e8459098e))) (q (q (w 0x1a4c37f8289199e 0x1cac41281df0d22 0x134c26584d10e5a 0xf6c31383d50992) (w 0xf440f8b85046e 0x208c015881b101e 0x6c40681bf00ea 0xb440a816f1032)) (q (w 0x6621d80690ed6 0x1ebc22c813b0e8d 0x1d400c852b0a42 0x206400d880d037e) (w 0x66034876b02de 0x1ebc03280b90cc5 0x1f8c1428ccf0522 0x132c0c9853d03be)))))) (q (q (q (q (q (w 0x7e4570847f0072 0x203c40f80d519ca 0x1a441df802b1036 0x1c8c38289250e5a) (w 0x189c39586ff1852 0x6fc0168815007a 0x640158b850802 0x6c406816f1032)) (q (w 0x1a43b580751046 0x26c2e586c88033 0x23f42d584c5164a 0x1cac37f8c290e46) (w 0x209201bc1bf0c4e 0x20645c280370032 0x207c00d880d02de 0xac40d880f007a))) (q (q (w 0x1a43b5802d102a 0x6641380751046 0x104a01bc02b1709 0x39c02e40658896) (w 0x199c36d867d10ea 0x1fec06a80cb07b2 0x16b4492857f0e22 0x744140863480d3)) (q (w 0x26e27c864b07fe 0x112c1e4803b00d1 0x36c3c640698afe 0x20645468069018b) (w 0x16ac41284010136 0x203c3e7881f0b52 0x1c8c396817f0916 0x189c39586ff0daa)))) (q (q (q (w 0x15fc01e802d102a 0xac40d80191026 0x157c00d880d104e 0xf431387230e0a) (w 0x204c2bf802d0916 0x1a6015881b0032 0x1a441187cf1951 0x190c2e289008197)) (q (w 0x2f5427685210c6a 0x19242f080cb12ba 0x2092065c0691046 0x189c39180cb165e) (w 0x206c245803d1976 0xb440a80190056 0x20c15b40cb904e 0x20e3b581d70952))) (q (q (w 0x204c40a840716d5 0xac40d802d0032 0x157c01e86270e46 0xf431387230e0a) (w 0x206c01680190916 0xac65d40db8056 0x36e00c80db01cf 0x4ee1e7841d0fcd)) (q (w 0x1dac0eb84a902a1 0x1c1440782550192 0x32c40c801d0916 0xac40d89db0186) (w 0xf43138723124a 0x204c016881501ce 0xb9a064c0530032 0x209407c80c90276))))) (q (q (q (q (w 0x203c40f801d0802 0x1b5438280db0916 0xac40d89db0e56 0xf43138723124a) (w 0x204c016881501ce 0xb424585630032 0x1c8c382802b1036 0x64073803d0c4e)) (q (w 0x145c327854e8193 0x13240eb84a9104e 0xbe461986730ed6 0x206c016848b102a) (w 0x206403488230056 0xf431387230196 0x36e064801901ce 0x209432a831d0105))) (q (q (w 0x189c39180c901b6 0xb42458815007a 0x1a4411802b1036 0x6407380cb1032) (w 0x205a00cc8170312 0x1374339406980ea 0x20346478401104a 0x122c00c87910036)) (q (w 0x189c391802b1036 0x39c01e802d102a 0x33c4ed401b80d2 0x20942bb898880d3) (w 0x208c00c802b1036 0x15c0ca402b8036 0x15e25385170c96 0x205441284dd0055)))) (q (q (q (w 0x100400c8791005a 0x189c3918c8f11fa 0x643c8801b006e 0x6601e802d102a) (w 0x62200dc4e5026d 0xae14a80198032 0x284a016c2050595 0x1e1446188eb037e)) (q (w 0x25e43bf403790aa 0x2d943c34075807a 0x1d8c20080c30107 0x8141fa87770596) (w 0x25240928773039a 0x1dbc16d803d057e 0x26ec49840c980ea 0x2372065c2eb0cee))) (q (q (w 0xb3c11683450b1a 0x1d8c29a82150532 0x8143b480cb09ba 0x25243b980c905b6) (w 0x1dbc15f8125007a 0x1dbc16d88c100ea 0xb6c0e640758efa 0x201403a87770ede)) (q (w 0x20a03ac76f05b6 0x1dbc16d85cd0802 0xfea041c0c30eee 0x28dc115871700de) (w 0x1e1c3ba82eb04e6 0x8142008be30596 0x2f744bc821912b2 0x20143be87850ed2))))))) (q (q (q (q (q (q (w 0xafc4a480830efe 0x1dbc16d8075007a 0xf63b782db039a 0x1e2203acbdd0031) (w 0x80c00c4083866a 0x32e2c980188193 0x1dd2067c9790031 0x26ba06dc77d0b02)) (q (w 0x28da073c2fd0342 0x4b431140f985f2 0x3e400c85f512f2 0x1d8c2f987690e46) (w 0x1d943be85ab01ce 0x1dbc01e8789068e 0x189c3bc83230106 0x1d8a073c083007a))) (q (q (w 0xf3421d89ff13ea 0x8bc14183a100a6 0x272c5f982030436 0x6449882190b12) (w 0x1b5439f8353050a 0x1cac0cd81ab0d86 0x1de431385a70e5a 0x4de40282f90eca)) (q (w 0x39c09b86210eed 0x20c3b7803d0646 0x1da43c48969068e 0x4de2538ade81cf) (w 0x24c2073c0e70efd 0x62073c0e70b06 0xea43bc413b9506 0x160410c8af50eea)))) (q (q (q (w 0x1dfc09d877d0ed6 0x4ee07387850f12 0x54e297878f0e31 0x8b20b7c2190031) (w 0x642c68c5b03fe 0x1e244b4833f02de 0x1dfc07387850ed2 0x62628b8910830f)) (q (w 0xbe43bc83d10ef6 0x1e1409d877f030e 0x1e241a3876501ce 0x20c3b78323007a) (w 0xa2c28d87a88107 0x15cc63f85748277 0x46608c8722830f 0x1bac39e8b7f0901))) (q (q (w 0x35416186b302fe 0x620c9c2f905b6 0x272c00c419580f2 0x7e62c6801883bf) (w 0x189a101c5970031 0xeea10cc8890b02 0x1c8c47e872d0d86 0x6210dc72b0dfe)) (q (w 0x8d400c4237840a 0xb60168018846b 0x62120c1ff0031 0x59c174406780ce) (w 0x91e1a1894282cf 0x19c212ac74f0ba9 0x2f3c46e426384e2 0x98e338801904c6))))) (q (q (q (q (w 0x62137c11f04f1 0x1004060422b8456 0xb6077802c84e3 0xa061fb86f30a75) (w 0x1ef43cf819f0ea9 0x16c400c419f8ff2 0xa5651f87e08517 0x3408e8a330935)) (q (w 0x6208ecc05052a 0x12ac08e42318462 0x12ac18f8246852b 0x103408a8aa8848f) (w 0x2c4430887d30b1a 0x176c32880ff0fde 0x6214ec8ad0032 0x255c554429f9502))) (q (q (w 0xace08f8a728557 0x6fc3dd8c251159 0x85429a42b7834e 0x1f02170c9eb059e) (w 0x6bc172c77f14f6 0x2440c080d885cf 0x296206cc23f0632 0x1e7c3ce82e9823e)) (q (w 0x1ef417487ba85f7 0x7fc30a82fb0342 0xba603c819b0476 0x1e72172c1a105c9) (w 0x9ec05a4297852e 0x1cc43ef83f30562 0x444172829700f2 0x25a41598a73059e)))) (q (q (q (w 0x29ec173847505d2 0x1e7205ac77f1802 0x31c408f82cd05c2 0x81403982b9028e) (w 0x1ed2102c19b01de 0x1e7214bc7450356 0x67a15cc2d10bea 0x52c2fa82b90952)) (q (w 0xa5c08882d101be 0x300453d819b040a 0x6d40d08742840b 0x29ec23a80b5040a) (w 0x1e2a05ac0190efe 0x2d40d881a71246 0x82407187b4840b 0xb4c53985f5042e))) (q (q (w 0x64168892312fe 0x81605a81a7040a 0xd1c40c82e107e9 0xa5e3cf87bd18ca) (w 0xfd4398864f1459 0x48400c834705c2 0x6c41028297024e 0xae605a81bf034e)) (q (w 0x191c2a4828304ed 0x14d4185816d017a 0x4dc2a0817b120a 0x22c07a85170306) (w 0x145c2f58b50826f 0xad45a1416d8f5a 0x5e4323804b0506 0x9fc042816d0a6a)))))) (q (q (q (q (q (w 0x25a409b84e706be 0x1ed407a808b01b2 0x1eec28b8125025a 0xa5c15c821f0f5a) (w 0x6fc0d381b1040a 0x12e1a6819b016a 0x12c3c5812b0f39 0x2d40d381b1040a)) (q (w 0x1d61a380748097 0x16942a740858096 0x12dc110863d0c72 0x7fc5198bc5026a) (w 0x73407a862301d6 0x2a0445a85f512d2 0x20140cd801917ba 0x29416540b58096))) (q (q (w 0x201415485350302 0x2d400880bb0cd6 0x1d9205ac04b0336 0x1d8a05dc1b10342) (w 0x1e7209ac0bb119a 0x2143dd80b50342 0x15bc2a385e6816b 0x2c3c29a864f0af2)) (q (w 0x22c33588050552 0x173439f813781b2 0x69c0d584750ee6 0x145c025819b069a) (w 0x4d405d812d024a 0x2ee04280b5023e 0x1ed410f80f5026d 0x4d405d87650f5a)))) (q (q (q (w 0x47c28b8125025a 0x66c1a68085016a 0x69c3bd40858096 0x4ac05ac9930f7a) (w 0x1d405a40bb823e 0xbfa03ac04b010a 0x7b40bc8aef067e 0x18542bc8501014a)) (q (w 0xaa43358535039a 0x5dc088840101d6 0x66c1a6807514f6 0x21405d804b100a) (w 0x1f7c0dc801480eb 0x6e40d7878a814b 0x22940d0879e826f 0x2140988a7b026e))) (q (q (w 0x32ac3bd416d80ea 0x21403a816d196a 0x1ed2025c04b019e 0x3bc06f80150342) (w 0x1e740d087ba80eb 0x1b43a140858952 0x5b63c587b5036a 0x6ac00a806d0e81)) (q (w 0x544088816d0342 0x560cd814b03f6 0x3cc03a80fd065d 0x560cd8085002a) (w 0x1d600a811714c1 0x1d4c04e80510031 0xed403a879d036a 0x28c5318bcb126e))))) (q (q (q (q (w 0x14600a81170336 0x51c0a784a90671 0xa419c4075822e 0x4c407780df028a) (w 0x2765d58018810b 0x12a43ce81b50ea6 0x14403a808518de 0x560cd8015022e)) (q (w 0x12a424284910031 0x45c07589f918de 0x6ac3dd4051802a 0x14403c80758ea6) (w 0x54075814b0952 0x1d203cc0190336 0x1e408f838900da 0x12c45d405180a2))) (q (q (w 0x51c03cc11f00eb 0x54075819b00a2 0x1465f28908802b 0x33843aa81b50f3d) (w 0x1b401282790c2a 0x11d40cd80ef028e 0x1b603c80150262 0x51c53089f90fbd)) (q (w 0x2743aa408581d6 0x1b4042879f036a 0x27600a819b00f2 0x22b4051c9490031) (w 0x21404e80df014a 0x1e400a819b0f7a 0x298c3d1408580da 0x3ac06f80a501d6)))) (q (q (q (w 0x6e40368079002a 0x6e44a28018813b 0x296042809d0382 0x9e4168815b0e5d) (w 0x1d12030c14700c2 0x1840288a6113f2 0x70404e8147014a 0xd34025819b010a)) (q (w 0x1860368079002a 0x3ac036c195028d 0x6840d780510f3e 0x5403c8061030a) (w 0x12c3c440158336 0x1f2a030c1a7002a 0x1b3a030c0610096 0xb4419e82091466))) (q (q (w 0x4ac28c812312fe 0x992030c06100ea 0x231a03ac0830802 0x4ac1688075037e) (w 0x5403080b50096 0x1e240df88ac80eb 0x54025806100ea 0x1d610b801880c3)) (q (w 0x6c43d5407985a6 0x12c3c480610096 0x2a4447a4015802a 0x6bc17a8bd91256) (w 0x1bfc54c892a8097 0x1cac2208449064a 0x6bc31383db0b4e 0x62030c28f0512)))))))) (q (q (q (q (q (q (q (w 0x20e41b54085845e 0x2960298ae0813b 0x1c843eb842b0a61 0x14f206fc5df08ea) (w 0x2b943ed40eb8786 0xfbc1fc8b050e62 0x329439780df07e6 0x37c1fc83ef07e6)) (q (w 0x3ce1bf831c81df 0x37a07ec46b08a9 0x145c28940118022 0x48e095867881bf) (w 0x14520a2c0f7073d 0x149c371415b86ba 0x5e625381ba82db 0x2ed20bdc64f12dd))) (q (q (w 0x1684623418185b6 0x6862c083b08307 0x7a0d5c2df0805 0x22c316401f86e6) (w 0x20609880808363 0x2220dac2f90ce9 0x73c05440898b06 0x34e0698c7c8153)) (q (w 0x6205fc2d9017d 0xa8c00c41bb8542 0x7b61528018839f 0x620fdc2010031) (w 0xabc00c41ff855a 0x8162c480188403 0x6210bc5950031 0xac400c421f8b1e)))) (q (q (q (w 0x8be14c80188443 0x6203ec07d0031 0x1cc00c407f80fe 0x1be037801880e7) (w 0x62031c0630031 0x85400c406b80d6 0x81e1038018842b 0x6203bc0770031)) (q (w 0x8cc00c422d845a 0x8ce2668a928033 0x15d213bc2010031 0x1fc1f2427982de) (w 0x2d3c55b427f8956 0x1d4389428389a6 0x50e0a18234852f 0x27a14cc3bf0795))) (q (q (w 0x2c243ed409f866a 0x7e439783790e62 0xa860bb87310fb6 0x1cc4397829f0fb5) (w 0x1a6c1bc85708547 0xa9639787310bb6 0xccc154c16f05a9 0xabe10a8a2a855b)) (q (w 0xccc4bf82d506ca 0x7e415242b18256 0xa1c47142a58e62 0x86a143c0210a2e) (w 0x107c39188fd1072 0xad639586ff0a7e 0xae616f81bf15ed 0xb660b781f90109))))) (q (q (q (q (w 0x25d446d8a7111dd 0xb9638082a285c3 0x1cc1724025804a 0xb86170839a85cb) (w 0xb8445c893911b5 0x45c11081ea85d3 0x645d281510c5e 0xe442588b9d11be)) (q (w 0x1fc11841eb84ee 0x5642ed88ee85eb 0xba443e88db1172 0x24bc45c415985c2) (w 0x24040fd823085c3 0x7ec0be42e980ee 0x325a17dc231059e 0x34c1c042ff8d2e))) (q (q (w 0x1cac36a8723124a 0x73c03780b68607 0x1d4151430b811a 0x189c0b78158861f) (w 0x60446d895b0e46 0x24820acc0cd05ba 0x8bc125418182de 0xd3c161424b83da)) (q (w 0x2d042128a6f06a2 0x17433d86c50746 0xee22583cf0076 0x1761038393044d) (w 0x89e03f820307cd 0x294a18cc6491999 0xaf41db431f82de 0x2ca0bec27902fa)))) (q (q (q (w 0x52a01fc0b7007e 0x1cc3f8414b81c2 0x53c08d82a2857b 0x4440a543299782) (w 0xca403382a28297 0xca402182a28657 0xcae15e832a8087 0x8b2197c01d03f9)) (q (w 0x3941514333840e 0x138c2778bea81cb 0x476033811c866f 0x4b603a812d05a9) (w 0xce624d8ba911a9 0x213a19ec2db0415 0x3942464341802e 0xb12072c4a3161a))) (q (q (w 0x18bc56742c5818e 0x2d2c27588328687 0x5321a2c6d10686 0xaaa1a7c11f00fe) (w 0x22fc1d4816d1696 0x3fa155c57b00fe 0x30f21a8c60d0c0a 0x22b445f835b82de)) (q (w 0x47c19c435d8ef6 0xd8614280848673 0x8d21b8c0730df1 0xea430443738442) (w 0x1fbc45f8377843e 0xcd419043799116 0x91612283e08703 0x84a08ec0030239)))))) (q (q (q (q (q (w 0x6411881bb05f6 0x2e3a109c21f02de 0x2fc419442fb929a 0xb960b782e4873f) (w 0xe8e0b781f90031 0x254a1d6c2f30585 0x8142ba43b18222 0x9cc11643b382de)) (q (w 0x1bc1b943b5859e 0xa7614e88be86e7 0x42111c3350445 0x32c2003c007001a) (w 0x1484204811f0772 0x460fa822a801b 0x9da096c3350259 0xeee035820300ea))) (q (q (w 0x32321e1c215059d 0x4c15143c98406 0x1394004c009001e 0x8bc2f8400f89ea) (w 0x170c10183c90c1e 0x8be00288468027 0x2b6001806f0159 0x4060ae81010ecd)) (q (w 0x18620aecc39161d 0x32e06585c103da 0xf2628b89671585 0x2e941c7800d0a09) (w 0x89c03f83ab129a 0x5d423584a70406 0xe9461f400d83ae 0x145c4fe84f709ce)))) (q (q (q (w 0xec40214227800e 0xcd425781e3057a 0x78c0a5832a8087 0x14ac656414b895e) (w 0x141c4e88b9e83c7 0x2a643c78b830db2 0xaf616d81af07ee 0x19e03380730545)) (q (w 0x96e12d82610469 0x1012130cc630579 0xc9c19286f70aba 0x1b342fc85fd0b7a) (w 0x1b6435285d7173e 0x12fc268850b057a 0x1c1436a86ff0e36 0x1ca41ed8b830d86))) (q (q (w 0x6bc39687230e56 0x22845f382db0896 0x213c46c888f0f82 0x18a45f681e3117e) (w 0x1e0409881ef0cc2 0xb4c0fd830e83c7 0x1d6413087c0857b 0x13543d181d30386)) (q (w 0xf6c36186ff0e36 0x112c396872b0e52 0x223c4508be705b6 0x66c45f884f11b2) (w 0x7bc5f6878103c6 0x198420088b10262 0x14ac1a38c8083c7 0x1dfc61d88c884c3))))) (q (q (q (q (w 0x2494187c88f1142 0x186c5f68be70e46 0x2e7a195c84f0cc2 0x1f021c7c8210cde) (w 0x223c450877f062a 0x1a4437f83ab90de 0xbba1e7c72d0e56 0x1dbc3d881a905ba)) (q (w 0xe841cc42ef908e 0xf3e1e786268733 0xcaa1e9c2dd0079 0xc5444d41e383c6) (w 0x2242195c8631112 0x78c20043d58b46 0xc8c5cf41e38cc2 0x2a6428386d90c86))) (q (q (w 0x6bc3c78b8307ee 0x106c28743d785b6 0xc341ed86d708b6 0x1e2c2258b83173e) (w 0x1b0c16d88b50f8e 0x12a1eccbe70e5a 0x1edc61482891532 0x23621eec2ed112a)) (q (w 0xd5c1ee83d907ae 0x202c09881ef0b4e 0x8ec5ac8323047e 0x2dd439586ff0d86) (w 0x2fb45f3872d02fe 0x10bc22d43d785b6 0xc340ca81cf0122 0x22d40cd813700a2)))) (q (q (q (w 0x10ba028c23f0476 0x116c0ca81d30122 0x1e6c64a830d0ea2 0xf5c17b8285114e) (w 0x1b0c02885a706ae 0x213c5f382db0e5a 0x8fc5ac8323068e 0x22d408f8a730476)) (q (w 0x1e040f1880b17da 0x2e7a028c8b1117e 0x1f24191878f0db2 0x141c26984bf0c86) (w 0xb6c2258b8307b6 0x1bfc1fb872d0d86 0x86a1ebcbe70e56 0xbe41a484d30f1e))) (q (q (w 0xb6c1eb88eb0f8e 0x1cac37f872311fa 0x1841ac434997ce 0x22543db82f909a6) (w 0x1b0c16d8349112e 0x1f02030cbe70e5a 0x7bc5f68061035e 0x147424740618262)) (q (w 0x1e3c1ac809d15ce 0x229c3dc82f9035e 0x7bc03088871152 0x47c539824d0262) (w 0x1cb436182db116a 0x1cac37f872311fa 0x29ec4278bed17ce 0x22fc3c0805103c6))))))) (q (q (w 0x96411a40519162 0x162c1518073005a 0x201430a859902d2 0x9bc051823f0482) (w 0x18645a8a7b0566 0x22c402881e31016 0xf616f803c80a3 0xa6c0b4ccb907d5)) (q (w 0x2fb401e83ce83c7 0x1e0445f884f1642 0x2322028c8b100a2 0x18544028a791342) (w 0x5dc159826f0482 0xafc20080c109a6 0x11fc88f05b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2435105338364073656324),(2,16980385985),(3,1335420),(4,14631420108),(6,23295492566926701698139950938532355431766766657689),(7,139103322218702),(8,96768164429861),(9,5192925808548235058921245718978761),(10,4362502177),(11,1040455223410688064),(12,127555161342088),(13,9335065932723051700289),(15,262470492258846274375459053589),(16,123709488275657),(18,968365190423847046),(19,959372280793210944),(20,7969961794035753451544),(21,12953460911),(22,103364361756724),(23,8302007727800624390277),(24,574473094970082794893888102536),(27,53174231592895680924214401328138854448),(29,18481945508166801473699942267156593063187456164067301883248644),(30,105563317346361),(31,7674638256168252833927),(32,574474001738252496559116836999),(33,1148541614333370521),(34,8560262142083443753095),(35,633897843965317322347839201425),(36,126457260597391),(37,32154296157679423470220414865566514355998795612191),(39,77077913371533560258347208),(40,77077876473539064298537152),(43,77078356133921527313391817),(46,623994323909329221326392590469),(48,631421964071204994785119248436),(49,9731907719),(50,2515298597341651348065471051612188),(51,10268852361),(52,12544240880419002884121),(53,13490004103),(54,720660063086346385),(55,9731907717),(56,2515281262251981731506388558430236),(57,10268778629),(58,1368199),(59,13490004101),(60,1228935),(61,126035128889805807785943093),(62,13490069641),(63,13490135177),(64,34154847921511150295105553),(65,105013562023960),(66,1044931881714614408),(67,126035128889805807785943092),(68,544741980111138492161831673873),(71,65289927296000907242143879),(74,84627500849889521692753925),(75,123708011053128),(76,123709488226505),(77,77078356115907128467931293),(78,14020088499305101885472),(79,9445881516150857670844),(80,15385147560759206092853),(81,1761415),(82,5054876281346136940564),(84,4462608014786254088084278891085960),(85,1958063),(86,72239811696550850480668805),(87,515045321926098099812703469702),(90,1008893188150665249),(93,1008924524164948001),(94,9408875425917187055816),(95,37783101313542317509124113),(96,138548733771828),(98,11363649259700450926597),(100,15369347237),(101,1153054011127627949),(103,1892502),(105,1531270604227944453),(107,65969186523068212185286502110910947351),(108,428375616455404435738861903924),(109,1026930676404658200),(111,140202833862860),(113,86321663205428),(114,66498853138133534419165316),(115,860271100101009432),(117,106389051217816168805171209),(119,657599221734539336),(121,15385039467770274029593),(122,86321663090740),(124,15385147569556372856885),(125,5756068781163868618805),(126,123709689569481),(127,1153061708313092311),(128,191585055279276200430033702449206817243855900206202933),(129,1148538315798208669),(130,17047003220),(135,16070146774178369121008071511072837310449384081628081833631769),(138,1148545463832207567),(140,13909408028264029921305),(142,972895731307454599),(145,10671546500),(148,1040453574142976135),(150,140202162528391),(151,7895918115861831000198),(153,32154218092820564943392167222132992806042644660230),(154,711654513232584737),(155,711654509541597217),(157,1135023664799686749),(161,8560081973906408415381),(162,8043753310768690602117),(164,574473095154568256077478568134),(165,123709353894041),(169,3925101313739088668212658934113614508121653279),(171,131956697383017),(172,9297717495241092866073),(173,8302030241950000717958),(174,633902378470253124226024702114),(176,118210453405843),(177,584376917737195180433704517769),(178,940944446718664416743829970988),(179,42373564408839470610881590087367491730),(180,2292174755704676234238833057022001),(181,631415314462674765064131125410),(182,9408879927867479810249),(183,1892519),(184,67102393467518591308046478),(186,1148541614467260563),(187,1335449),(188,9445881507353758081184),(189,9408924968811555553442),(190,574474001590633507423075532962),(191,3547445),(192,140203235991702),(193,33853944789819433645621292),(195,77077581330131986209357958),(196,1148550411634614487),(197,8486470664937689784454),(198,31435650307130818147065873),(199,62644372528641823097257367925462081544),(200,9408979020801700765858),(201,574473395282684437937206501401),(202,10268844169),(207,1008893188419747873),(208,454914145604149304),(213,4612154428526923325465),(216,547233879785268492816664821893),(218,15385147543165073793044),(221,12953460909),(229,113945870567538933316886553),(230,1744948),(231,11879686289),(232,1148557008301646014),(239,15973802213),(241,239463847501973181356809933583319722791502836756897817),(242,940931148534436962450360606752),(245,40047699419473361690386493254724026501),(246,16174686381),(247,548888),(248,163),(249,106110388863028),(251,93091014645394101443600404),(252,16175145191),(253,11611185285),(254,1315106069726666756),(255,12953460881),(256,16174817457),(257,16175145161),(258,15638257893),(259,15369281669),(260,95118292983860),(261,1753152),(262,140204712902849),(263,126035128817739416312676405),(264,8486475169636828758150),(265,69823878703372085241118773),(266,1433767),(267,15638241481),(268,1693471121058078776),(269,513166580471830881938432501763856839147552),(270,93090424349585392206782489),(271,15638257865),(272,16174686353),(273,1153061708514205884),(274,623994323171112632275012427829),(275,633902378027459205013391515772),(276,13423108201),(277,96768164659336),(278,127555161342116),(279,1139534415010627648),(280,127554490237064),(281,12987070831177366765599),(282,127555161325704),(283,11074052148),(284,3910993502291873857566),(286,77077913344502615705493609),(287,631418940649558514934926024761),(288,11611185204),(289,67103315863271821324558481),(290,41875225674211459761850737610986848392),(291,69823399088004176815374468),(292,1013427027301343385),(293,132503634845858),(295,792374714829082662683344633876),(296,309519165112024473040274759705),(297,122060220711059),(298,1080973871396167761),(301,130307698565256),(302,563003283292266521),(303,17047396476),(304,77077876473534113006215318),(305,1581209),(306,138546787024920),(307,138554371768461),(311,14429839513),(312,10268672052),(313,105016045478050),(314,70126147119326133587878024),(315,1085495066498482312),(316,15571148998),(317,113260906135695),(318,99136086640974748669124625),(319,8560257634635324358809),(320,479135186863247046417155202943537763319838),(321,37782658542155949507280928),(323,77077507516134644235378822),(325,106115556982836),(326,1387144422915022873),(330,7933059328926924472452),(331,864782947475030080),(332,905312595342311556),(334,1148550411164590176),(335,17114734823),(336,84122438516868),(337,9798992004),(338,127003392000132),(339,123709958054041),(340,15503704214),(341,631417127851404183705934962784),(342,127006546321558),(343,869298643139838109),(344,7932969243190951665821),(345,1148536114023514265),(346,62642404842753699973472704771570204704),(347,9445881501296376422425),(348,3837359652233596502041),(349,114852565058370486040698917),(350,95118829994130),(351,14361829433),(354,11363446580123690803219),(355,186922681524277),(356,139103657795741),(357,103365100077108),(364,1085494515601801352),(368,9298203975270247219324),(369,963856092365234197),(370,1040449721691349126),(371,9408875358836842831896),(372,9408884423219159023749),(375,4300346252707417869306330496802838),(376,11363757335096391540756),(378,1044945625609961625),(381,65289927264454266353500292),(383,973113961856060802024735932420),(384,1711436585461260333),(385,113945095804292236501524485),(386,8855477605656192761988),(387,1693471115219378241),(388,628946386297930151885222052014),(389,936843840987472005),(390,77380587431177754084917405),(391,102767181196454662939803701),(392,9445881501853313941663),(394,58491711151697928791387780509860093977),(396,9408979020802505851037),(397,77380661434351571055165597),(398,1878047778421514265),(399,17114652865),(400,131955825295492),(404,972865490711019652),(405,58491711419127738137243613260174057497),(406,869299742987010207),(407,1315106069726666773),(408,106114013454471),(409,1044961019443855493),(411,8302030245798761136152),(412,8486475169636829085849),(414,14361763893),(416,123709488103488),(417,7969952819826344042629),(418,631415616694129672019758039197),(421,5111711971772292256281481385705525),(423,972895730502148244),(424,9408924965513020973233),(425,96718677547956825762471984),(429,15503909017),(430,15033171992),(431,1013431426018943109),(432,1044926384022028337),(433,4612194978516762591264),(437,4612122919274396745760),(439,8523364153085175996551),(440,972894627769270405),(441,1085495064552153221),(442,1777731),(443,69823436044575708728803464),(444,67707815860250103310450760),(446,881519697280694527320983674912),(448,1148549860804796548),(449,563005484933226573),(450,475416127029910643382522396692),(451,15975443348575775596569),(452,10268893316),(455,1961678858630251515809424201296312384884481858495271976964),(459,8449599696438547423365),(460,12101960385860158988361),(461,1135039060915486825),(462,66498890031626076663390340),(463,972894628239057032),(465,132506654736520),(466,8043748802220925706402),(467,8781695141206782714022),(469,58491711458741819394609999477495046200),(470,11363757331797856657428),(472,140200685805715),(473,15504023750),(474,1044939028540194978),(475,963883583378350214),(476,1035941177416278150),(477,132504641609863),(478,1035945575865442438),(481,1556655),(484,77077507516135194125517000),(485,729663412976517192),(488,31435650271098722861907999),(489,105563317280821),(490,13577884612119143186529),(493,3837359667078345719840),(497,963875883843559485),(501,15053020595190753755202),(502,5192920848324896140774745310879897),(504,96718677764131257143500817),(507,12986944723789791436832),(511,1148557009174143191),(512,2072628),(516,122060220735641),(523,77077913344508114606137545),(535,7637744768020833730696),(538,125358687789161),(539,140204712779969),(540,17614096554156082378927485722017472516),(555,1085487370991116421),(557,131956026753228),(562,762639980793634386975482380341),(564,72845344589573134576918664),(570,1335320),(573,1711473419906539573),(577,37782326446710079747432477),(609,77380144830927622167199917),(610,106390084249001693230407705),(615,1144052850327527509),(621,229256563695693),(623,972895730300821651),(628,1139542661952872654),(632,3925099952609621026552091478920976908415139868),(637,64685353331873197794435097),(646,69521425950597087591841926),(654,12987070831176427577376),(658,1153061707037786271),(666,851275997957562420),(673,3837359652233730818073),(684,15385147565158326566997),(693,562996687027806233),(694,62569032400989367489888392),(695,103363288014900),(712,9445818459157327061168),(718,123709488275615),(719,140202833797273),(723,3837215535396253270048),(729,594282856124500891624589729940),(730,8744319673880856141844),(731,4612194980717128228937),(733,307042983687519092713074475052),(735,139103657590889),(739,13134824931601100218441),(740,702645110458195989),(744,3837174986504583430164),(745,8892362091551219982469),(750,17047527508),(752,1148557009375387855),(753,8855121764102300934165),(758,1080995317645164718),(759,1144046262788145329),(769,139652406370436),(771,1148541614467752086),(777,8892402627796626940069),(778,6420205617060791918644),(779,623994323761687709795039846473),(785,1080950232232017972),(786,896305396557455412),(800,633902377990588229915770339516),(802,1040455223477985487),(809,77077507516136843392909465),(811,72543961576791229438853144),(812,140202162307231),(817,21763099804354644795244548),(818,1085491218744877209),(823,1823994134176776196),(824,1753281),(831,3318025),(832,671105069659684893),(833,1080985420899664029),(835,14429986975),(837,77380661330763833635692744),(838,1013430327178879126),(839,3514649),(840,3547417),(844,3252517),(846,981897982155931678),(848,14352044320389790793794),(849,1783483730447679532),(851,1819512527466643500),(852,1842030525603495980),(854,18611342099259593226771535723690819600),(855,140203706269855),(856,126038929310911355553382460),(858,1148544913673740489),(863,127008090284167),(865,3547457),(867,77078356133924276428005577),(869,96718234826097957221376017),(871,122060220711071),(872,1148536116775346377),(873,14647043593583743614985),(874,3514697),(876,14942340130748496445506),(877,14610298737421724516418),(878,544758907139040294228259405885),(879,77078356133924276428005582),(882,194069977014292),(885,3514709),(889,32040039506528530462162974),(890,4462664967283202742408972254486662),(894,11806208971939372064785),(895,3514721),(896,14429765779),(898,3416421),(899,4612172464368527114300),(904,1531277205727518788),(909,3481969),(911,84628386370167902683971601),(914,7969952819276588228761),(915,118757524668551),(920,131951194325124),(922,148569731631237256790002532360),(932,1148536116775297183),(933,96718677692073663508422681),(934,77078319244940828349309135),(941,954875284611965065),(960,107),(967,12986944720490987782175),(969,9408924967160341954722),(978,29231214818158094310440266906184670021275999264785),(985,122609975451678),(994,1080982121559097497),(998,1148557009174143198),(1002,65968618528940484763213935737298903044),(1004,33852395074151213481426960),(1006,2150158270771006149771421596925961),(1014,68010268680586249578455185),(1018,131956697792617),(1020,711654512695975969),(1024,972895727750684807),(1026,1876020),(1027,140202833617055),(1029,9445881515601102069975),(1044,1080981019094589574),(1047,37782510914146418796437529),(1048,14647012049144898576388),(1050,14352044306644888551455),(1051,1148538315999994006),(1053,7969952812676565639318),(1065,140204712927391),(1070,127558852616327),(1072,67101729398243836627697809),(1074,1144039663100141637),(1076,139654084722793),(1078,139653279187049),(1080,1026930676807311390),(1082,12101532538946816909380),(1083,125357748265065),(1084,127558852731015),(1088,1080989269122424916),(1090,131956832239721),(1097,1139534414205222942),(1114,1966243),(1125,34156065406625514898464798),(1131,12953419926),(1135,959377231817392261),(1136,1148550411634647238),(1137,1013431976379195590),(1140,11363757331797856657444),(1146,12986944721041146249247),(1150,3416445),(1152,17114325164),(1153,77078356138422375007101078),(1154,544759509646406076895413289100),(1155,16107708528),(1157,1013428127551529110),(1158,11363757330148387692569),(1161,468407350353895444),(1162,1148536666664984726),(1163,119307280056392),(1164,64987179143083960426365063),(1167,1585320401457225760),(1168,140198873915542),(1170,3416405),(1171,3579091735397427044381),(1172,70125999545369695016329352),(1173,262470492037476332793191841836),(1180,1040457422434017446),(1183,1040448625401127065),(1184,9408812373322172194966),(1187,72846340893926240267346056),(1190,7933005284632488460420),(1192,14363041892),(1193,17114341526),(1195,8560262140434176327816),(1196,131955824976004),(1197,3416373),(1200,3136252768095167610900),(1201,7969952819276588228755),(1204,140200551743650),(1206,562996687028002845),(1209,14610298723676822274079),(1211,9372026980913873535142),(1216,8892375605649039736904),(1222,7969952819276588228756),(1226,4612122919274463854624),(1227,4612122918174146920480),(1229,1139531116677685405),(1230,1531277205324603421),(1231,231453372358724),(1235,12987016787981905764384),(1241,11806713380046312505376),(1242,9445602257235269116061),(1244,31435650230549281436254228),(1247,4612122914324849532953),(1249,8855464086055177527368),(1251,4612100385330992422932),(1254,4612100396326712680473),(1255,508960089106309176),(1257,4612194980717128228884),(1259,99136086627470547662479430),(1261,1531279404348022804),(1271,10330847748410300375062),(1273,1711436585125814325),(1277,117108659953811),(1278,77380144799411771899830473),(1279,562996686424023069),(1280,186926976696405),(1282,4612122919271846371357),(1291,1711436585461653564),(1293,68725181423645),(1294,9445818464106941358256),(1300,140202833797313),(1301,869298643609600157),(1305,109412279795844),(1307,1878069771674361916),(1308,9445602257235269124253),(1314,1153061705292841120),(1315,7969898751339095335045),(1321,17114341542),(1331,12987016787981905797152),(1335,111225344864159682557190192),(1337,140199276593302),(1338,1139516821281816738),(1339,9408979015306290380975),(1340,1135033560404074557),(1343,9298185943824139460677),(1347,1531292599292960835),(1348,34155733486834876093497369),(1351,118210788769887),(1352,123314603042287727034376258),(1354,140754602877087),(1355,12953575454),(1356,12986944727088862855199),(1357,84627943571735746252578835),(1358,3579091739247865233428),(1363,9408924967160811716770),(1367,968383331761192988),(1370,13135216812939207835715),(1371,12987070831176964505632),(1372,9335047910074916995096),(1374,84626873647068122326442006),(1376,1148557009375445151),(1378,999917329072070806),(1383,8117540287063193264261),(1385,1004420927289032734),(1387,1135029716073283614),(1392,3837174986504583413768),(1395,96718677547955176494858271),(1398,12987070831177568362525),(1399,77078319199900433626169534),(1400,1040449725718405270),(1403,3837215534296473141280),(1407,1148550411701772454),(1408,1148550411634417830),(1413,118761685827719),(1414,118761685852295),(1415,1153061707238965410),(1417,1603338648726937645),(1419,1040453574143418569),(1420,122060287959187),(1421,1153061708514517214),(1422,1148557008704381135),(1423,1004420927825969182),(1424,17114521759),(1425,111225787599528250737033264),(1426,12987070831177568526368),(1427,954848886466486293),(1428,972865491113812104),(1431,1878069770600489028),(1436,9445881515601102094542),(1438,999917878962102407),(1440,871608923411475773052359835680),(1444,127008023060633),(1445,1148538315999994054),(1447,13023964321523876667448),(1448,1148548761762758818),(1449,3837215535395783286809),(1450,12986944728737324933137),(1464,4612122919271846379549),(1466,11363577191111296720925),(1467,106390084249006641368277023),(1470,122610110881982),(1473,4169401061504159514656),(1486,990909029500002437),(1487,8194885795656482901275589967519776),(1490,72846340934460285912645768),(1492,118761685901462),(1495,122060287959175),(1503,111225344864159680946511889),(1505,77380661380308926490812592),(1507,1148541614534877337),(1517,140203907670209),(1523,206715165876277),(1524,1693415587197755445),(1526,131956832010345),(1530,131957436235919),(1534,96716463925153882997776413),(1535,5903665252851260653701),(1538,968391028141875336),(1545,12986944727637813633041),(1546,3837215535395783442464),(1548,12752044055),(1556,12987016787981436035104),(1557,118210252030105),(1559,140204713033921),(1560,1035941177416278183),(1563,206715769921592),(1565,12544240880419003080729),(1566,14429765785),(1568,1387212592837468180),(1570,12544348975607361216585),(1573,1711436585125765173),(1574,725163654659670032),(1578,13577312605488242360365),(1587,1144000073769394261),(1593,7121298999746992775313),(1603,13577744987886713684072),(1604,12987016787981905371153),(1607,15384967399179978973213),(1608,4612194980716792684564),(1609,111225344864159682556985361),(1610,96718234970215894479208465),(1613,774710406245769366),(1614,84627500890423567606513681),(1620,9408979020801432109213),(1625,122060220833945),(1632,126459139653737),(1636,66498779238544706290983045),(1637,84627500890423567606530065),(1643,140198873915545),(1646,139654084493417),(1649,15385147562959034818633),(1650,84627943571747291191779350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30f429d8c31151d 0x169c17586350992 0x29cc2e282d10646 0x1cac37f8177023e) (w 0x22c42f086490c4e 0x134c15a899484b3 0x236c14dc62705f2 0x4c40f782590693)) (q (w 0x90430a87a084b3 0x5dc159826f100a 0x74c194426f99c6 0x1d4c25a83e3032a) (w 0xb44478c1304de 0x14ec15a82eb05fa 0x96420080c109a6 0x189c391872b0dfe))) (q (q (w 0x4c40f78051047e 0x240c276869c83a7 0x2a5453981370632 0x6bc0bb85e1023e) (w 0x65459441778c92 0x5dc25a87530f76 0x5de0d781c10336 0x7f60fe86990e1d)) (q (w 0x74e09882e703a5 0x223c39b83c1133d 0x134c17c8631132e 0x330440285bf11b6) (w 0x1d6408f806c847f 0x134c4e388b10186 0x66c0e0817711b6 0x330440282db047e)))) (q (q (q (w 0xc3a028c05103a6 0x1c8c492806d8c36 0x1004028803d0c4e 0x2494163834882ef) (w 0x24520e0c6270e46 0x22c40e080b50176 0x5dc028803d0976 0x1a4459083aa8177)) (q (w 0x1cac37f87810e5a 0x311445741c18c4e 0x134c20f8281100a 0xcac0df8b25098a) (w 0x222445c88b310c6 0x5dc05d81c10ef2 0x1cac34889250dfe 0xf4313872d0e46))) (q (q (w 0x26fc3bf40bb80a2 0x7062df88da82ef 0x2014660417782ee 0x228402880bb02ee) (w 0x22c2028c8bf109e 0x1ea205dc0510b3e 0x236a0bbc78702b2 0x189c391892500da)) (q (w 0x1b65f680bb07a6 0x1b43bf80d50369 0x2ec1e986270e46 0x236a036c84f17da) (w 0x74e03680bb8802 0x144036865300c1 0x28dc40288c880c3 0x23645f686270e46))))) (q (q (q (q (w 0x76c0e48742847f 0x201404388c884b3 0x9be5f686270e46 0x188c46785c70595) (w 0x9bc3d380a3100a 0x2fb431387230e0a 0xf411f82fd05d6 0x22c40e9806d00c2)) (q (w 0x186450888f109e 0x1e8c1918bfd0f81 0x236c16481d110a6 0xb6c313872d0d86) (w 0x1b645881c100a2 0x189a0e0c1fd02c9 0xa9c3bf82db0396 0x1b6028851700da))) (q (q (w 0x144036823d02f5 0x1b645881f100c2 0x12a434540bb8176 0x14428b80610c9e) (w 0x145c327864283a7 0xa8a0fec5a70646 0x29e4165820901c6 0x5ec12081fd05d6)) (q (w 0x144051801503e2 0x2ec314806d00c2 0x5ea036c1d3007a 0x144036823d0452) (w 0x213c45088b100c2 0xa8c0338bfe80a3 0x75409683b1023e 0x1b6131805080c3)))) (q (q (q (w 0x193421b83170c81 0xb7418a40bb866a 0x1cac37f872d0d22 0x141c49387a283a7) (w 0x236c10680bb0802 0x14445f86870f82 0x7f61ea831483ab 0x8d431181bb02cd)) (q (w 0x15bc10a85990596 0x294c4028125046e 0x22d414589530702 0xb741ed4125825a) (w 0x1f0426981a90896 0x22fc46c888f0efe 0x2fb40288687024a 0x75403684bb017a))) (q (q (w 0x236c0c8809e817b 0xaf411a409f8ca2 0x644111412594e6 0x59e00386510f0e) (w 0x28aa003c007013d 0x1d8c19a82230786 0xbac417409f8ca2 0x19443bf822305ba)) (q (w 0x1fdc145822283ab 0x1b4003865103aa 0x1e45f8051017a 0x1b60b38a1b013d) (w 0x22840288a29000d 0x3a417d40079162 0x146255834f01ba 0x7c40038b750f46)))))) (q (q (q (q (q (w 0xb6c313872d02fe 0x137c14c40bd909e 0x159c1c68393074a 0xb4206ec4ab0192) (w 0x118426186130c72 0xc40f683a5046a 0x20dc12d80dd110a 0x47c03c834f14e6)) (q (w 0x1fc0f880bd0af6 0x315203cc0070956 0x110447a40bd8bae 0x12c0b4835881bb) (w 0x1b645cf8327064a 0x1cb43618c2901ba 0x2a643918925058e 0x1a9a025c72b0dfe))) (q (q (w 0x34c33786630dfa 0x2a6c570824f0216 0x1e142f1821d19ca 0x5fc34886c30096) (w 0x1c8c49282c70e5a 0x1e0405a87c10c4e 0x7561488c9282cf 0x1cfc09581c504c1)) (q (w 0x34c01c805e8453 0x33945cf8ae10cfe 0x325411481bf01aa 0x1cb434886c30f02) (w 0x8a63138723124a 0x98411ec1c50eb1 0x191c2eb812b03aa 0x1ca438d82290646)))) (q (q (q (w 0x2462114c52b0c4e 0xdec01a80ef00ea 0x5cc16281f50902 0x5c40cc800102aa) (w 0x2fd402980d30072 0x4ac3578ae104c2 0x178c0df8ce5068e 0xefc31482290f0a)) (q (w 0xb1c396817f0d22 0x6143138723124a 0x198454a41558a56 0x8a40aa87a28453) (w 0x5fc1df8b7502ce 0x5561e986270e5a 0x2b8436d80d31061 0x6a454c80dd1852))) (q (q (w 0x1cac37f82ef0f62 0x189c3918925058e 0x59e3b780d507a6 0xd414b891901dd) (w 0x1e541bd817102e6 0xb140fa899d0902 0x34c01c80010172 0x3394570819900a6)) (q (w 0x984357819b17ea 0xd1c09586610c52 0x59c0c2852b152a 0x55442a876f01aa) (w 0x1a443c08007077e 0x2494163872d02fe 0x1e41e986270e46 0x171458740b9917e))))) (q (q (q (q (w 0x2ae400486350a42 0xc6465486490bc2 0x1bf435140ef8f0e 0x2a6c08588310cc6) (w 0x131c0af879282ab 0x132400489030a42 0x1f2423f83190bc2 0x93c08380d302aa)) (q (w 0x35410e8ce515c2 0x1b0c3c081f101de 0xa6c396817f0d22 0x189c3918925058e) (w 0x874069815482bf 0xe143c58ae1049e 0x2d40af85c90ec6 0xb1c34886c30f02))) (q (q (w 0x2494396817f16ea 0x57e1e986270e46 0x3be0f8820f01dd 0x26fc46d852b1581) (w 0xf4c313872301de 0x26fc560817681df 0x57c29580ef0ec6 0x1cb40bf83bf16ea)) (q (w 0x22fc42783d30c4e 0x2e603c80070172 0x26fc077c61b11b5 0x5720afc77f110a) (w 0x32a4004852109da 0x1e8c32485e10632 0x7c45ba815d91b6 0x1bac4ce815c82cf)))) (q (q (q (w 0x26fc0b381f10d66 0x213c1e9815f0efe 0x2e603c80b9117e 0x13e426485c908fd) (w 0x30c178415d80ae 0xf2c10b807700ba 0x3e459e8b190efa 0x7c41df87850f0e)) (q (w 0x72c46d405d85b6 0x5fc253851700ba 0x1c8c492815d0e5a 0x3a02ec2db0c4e) (w 0xd7c3b1400f8bc2 0x2c6404c8a1b0052 0xa62538787167a 0x72c0aec22702ed))) (q (q (w 0x3c16d86270052 0x17428b864f13fa 0x159c17c85b48053 0x1b7c1c9820711b6) (w 0x2cf458c80990796 0x129c28b81f1077e 0x354442857b05b6 0x57202ec0070efe)) (q (w 0x145c32789fd001e 0x5744e6877e82bb 0x145c32789fd0992 0x2e403c802900ba) (w 0x32014c84f000e 0x129c235855307da 0x145c32789fd001e 0x3e01488a0801b))))))) (q (q (q (q (q (q (w 0xca2014c1af0095 0x12cc0eb807f148e 0x3e00788b08097 0xbac1208a010595) (w 0x14ec28382b5161e 0x17cc45a8a8709a6 0x1cac37f8723124a 0x15ac3cf405d802a)) (q (w 0x29e434087a280f3 0x236c2558051069e 0xf402e862680a3 0x236c330805100bb) (w 0x17cc45a88bf0802 0x23aa028c00f000e 0x189401840b98802 0x1fc2558805069e))) (q (q (w 0x2a6420f810e8063 0x136c37f8ae7164a 0x1cb4391872b0d86 0x1f04269862707b6) (w 0x5446d877f007a 0x80c20080311642 0x22fc46c886f0fee 0x3c00383bf00a2)) (q (w 0x146458884f0f02 0x1dfa0aec6c7000d 0x1c02884a7178e 0x2d44055853482bf) (w 0x2ae31182090596 0x2c641e582370f46 0xefc46d856b0146 0x17cc25381f10a2e)))) (q (q (q (w 0x17cc0ae800702be 0x576427800f00a2 0x1e120afc00f0801 0xdcc0f34167978e) (w 0x1d340a48a3302b6 0x904065846b0406 0x28c590817b1632 0x11ac32789fd02f2)) (q (w 0x7c428b8167001a 0x1c007815f094e 0xf2c11b80aa8197 0x15ac3d380a31632) (w 0x145c1df885511d6 0x22055c4a703e2 0x7c427b84e702d6 0x145c32789fd094e))) (q (q (w 0x9041b983ca8293 0x2c840bd8b1903ce 0x5240f885170146 0x80c0a4c64f02f2) (w 0x57c06581310156 0x1c1df84a702ba 0x1464588051001e 0x17cc055c8051109)) (q (w 0x1dfa065c051001e 0x11d4028857b0062 0x43a018c00f000e 0x156435e8ae70706) (w 0xa0c54c8b77083e 0x134c43788c9169e 0x1e043e088bf11b6 0x10045908015100a))))) (q (q (q (q (w 0x3c02880cb077e 0x213c01882df000e 0x2ac00681488063 0x1442bd800f077e) (w 0xc400384a703e2 0x44c150400d9162 0x24ac26b821a801f 0x6fc15c809d1626)) (q (w 0x189c39188fd0e0a 0xb34139822a8063 0x3600688a080a3 0x2ae3e481a90f0d) (w 0x50a065c9d311b5 0xd3c53982bd0376 0xec4255811f0f8a 0x7fc639410f916a))) (q (q (w 0x44c15780188227 0x32220a1c1ff00fa 0x236c3ac84d30dca 0xcd445a861b0286) (w 0x43c3bf80d5120e 0x27fc46d4143842e 0xb740a1861b0f46 0x85c087877f117e)) (q (w 0x2a72087c007001a 0x17b461788bf0276 0x8540cd85070186 0x1f14204834f1752) (w 0x1842558c2b023e 0x1860068335000e 0x1dfc06a80cb1191 0x190205dc8bf0176)))) (q (q (q (w 0xcd432684371882 0x32c09d847e8197 0x1cb4391817f124a 0x22143bf82dd0c4e) (w 0x18405d88bf0b92 0x28a40068907021e 0x2322030c8b1001a 0x30c09d88db1922)) (q (w 0x8dc16580f5117e 0xa2c2008381100a 0x340308907116a 0x2284458800d1452) (w 0x8d40b1856680c3 0x148455380c90b82 0x8045e185910012 0x2205dc6510406))) (q (q (w 0xcec18885250986 0x492065c6511786 0x1b403f83b1023e 0x82c0f882010406) (w 0x340308007069a 0x2c4133861880db 0x29c0f4846f00fa 0x8045e180cb0176)) (q (w 0x4c445886510406 0xdb40c88a2b00da 0xcd41dd82230786 0x1843288201000e) (w 0xefc04b81f1001a 0x3403085f3000e 0x17cc0f9406d9142 0x34030806d077e)))))) (q (q (q (q (q (w 0x10342394007800e 0x24405b842f04d2 0x83c30d8786801b 0x1dd43c28be90e46) (w 0xea030c2db06b6 0x112c0a389d70186 0x1edc62680c506fe 0x1b0c0148c950f7e)) (q (w 0x1c6c39586ff0daa 0x1cb40bf8b750e52 0xa1400885648077 0x1e3c1fb8c150b76) (w 0x2841bf81af0e22 0xec44a88cf0f8e 0x29cc0338323049a 0x47c490870105aa))) (q (q (w 0x1c1449281ef0f02 0x189c39586ff0e46 0x2502008c2db0fea 0x275c3b283a10256) (w 0x1e143be844b0052 0x1b5400887750976 0x1843fa86270e56 0x1e04003816f03e2)) (q (w 0x30f43bd401185b6 0x46003816f0022 0x5bc0088c3d0edd 0x7d41b04011800e) (w 0x43402f82c514de 0x14c3c0802903aa 0x34c394871b0072 0x1cb40bf8723124a)))) (q (q (q (w 0xec30d82248077 0x34c17f867d0d0a 0x1cb4391817f124a 0x4c45f38ae10ba2) (w 0x175c2ab80d505ba 0x1c0b782050ae6 0x186c4df839b037e 0x230c12888c48077)) (q (w 0xb7430d803b1116 0x7140e7800c8077 0x1d5c23287bf10c2 0x2e0c64e89db0a0e) (w 0x1c8c492869103e2 0x17440838ae100a6 0x5fc16182eb037e 0x3543fa86270e5a))) (q (q (w 0x19643db400d85ba 0x416281f5001a 0x1e04003816f0052 0x1c8c49280d3058e) (w 0xe4313872d02fe 0x3540df8ae10ba2 0x616e803b0fea 0x444a8c3b119d)) (q (w 0x1fd43138723124a 0x22f2000c2dd0076 0x2494000888b13b6 0xec3fa86270e46) (w 0x1ec2000c0d505ba 0x212c61b81d30cb2 0x4420884510aa 0x5bc3c0801105ba))))) (q (q (q (q (w 0x1341694001800e 0x5bc1028575030e 0xa466b87ba801b 0x189c45988b70ef2) (w 0x5bc456800d0fea 0xdfc457401185b6 0x1bcc36a861b10ea 0x160c26584d10e56)) (q (w 0x2a2461b81d31706 0x222443188b3116e 0xb6c0df89bf1172 0x44248011115a) (w 0x3e43d44001800e 0x3cc46740118f42 0x153464380848073 0x2564249820700de))) (q (q (w 0x2efc39f81db0552 0x1d8c394815b0e36 0x25b40418be90b06 0x145c3c387750f0a) (w 0x4542ba861b06b6 0x8142b985d710f2 0x1541c7403b82de 0x2a6c57085d1049e)) (q (w 0x160c06a82db034e 0x1cb40bf86910d86 0x4ac0c0404d97d2 0x21fc026c04d0f92) (w 0x2fa42c181190606 0x256448082d680bf 0x23ac0c982070192 0x8142ba83a100be)))) (q (q (q (w 0x256416b405f82de 0x159c1a982070646 0x27cc1bd85a90bee 0x1bac35e873d0902) (w 0xb0c359895b02fe 0x225c0e582f90c4e 0xec06a805f112a 0x1c0b782050c36)) (q (w 0xee16d80010f02 0x12f40d080650bf1 0xc3404d80090b52 0x323c19f85d70ec6) (w 0x7441ff8b1d14ee 0x167c3be87870c96 0x1ca438d85170f02 0x189c3918925058e))) (q (q (w 0x19c0a7405f85b6 0x75c0ba84a9023e 0xbe451b80110efa 0x1c8c02f862912da) (w 0x1dd43c282db0c4e 0x463fa8517054e 0x73c00480ad0201 0xc6c18681db0122)) (q (w 0x25a407987a10eae 0x2c7453b801b067e 0x192c0e883ff10a6 0x17e28b82a703e2) (w 0xb6c46880c50099 0x1e0402f82f1058e 0x5fc1468723124a 0x7c400880d5193a)))))))) (q (q (q (q (q (q (q (w 0x1fd4313872d0d22 0x400382db0076 0x1fd431387230072 0x401d801105b6) (w 0x174201cc1f1000e 0x69c026cae102aa 0x3140fb88971126 0x87401c888d0396)) (q (w 0x2494163801101aa 0x1c8c361869102fe 0xec3fa86270e5a 0x1c3c081f105b6) (w 0x1c00080170002 0x3600680068023 0xb4c2d980e90711 0xc6c3bc863503ae))) (q (q (w 0x1e7458e801b063a 0xdfc45c8c8f0c96 0x1c8c00688af01f2 0x222445b82db060e) (w 0x40b780111092 0x116a000c00703e2 0x12ac5a5816d12ae 0x361d4821f00fe)) (q (w 0x461d4821f04f1 0x201cc3a904f1 0xb3a01dc0070022 0xbd400c82571202) (w 0x17e0b7821f00fe 0x402f803b0ef1 0x186c45c4061800e 0x18401d88ad137e)))) (q (q (q (w 0x17441a38c1880cb 0x22dc01481bf0f76 0xb6c31388ad1166 0xa606a800702de) (w 0x1940148435116d 0xec424803b00c2 0x1c02f80008053 0xa9409082d68077)) (q (w 0x1eec10f816f10ba 0xd4c10381a70646 0x16a42fb856706b2 0x1cf424089f306f6) (w 0x256c0bf86eb0d7a 0x72c31382c30d66 0x1ad430d88b905f2 0x35416d8007043e))) (q (q (w 0xadc02687ba80c3 0x1b0c459886310a6 0x192c313872d0d22 0x22e410e81f7018a) (w 0x189c39681cb02fe 0x35403088af0afa 0xefc16d803b0ef2 0x1c00086b5116e)) (q (w 0xa435a88490052 0x1a000c0070002 0x5bc2b9402986b6 0xa7c000403b8bb6) (w 0x92c1d14001800e 0xb3c088833f00ce 0x2c02026c16f05a6 0xc7c003406182de))))) (q (q (q (q (w 0x45400440018002 0x1962ed865101fe 0x1b63c285830ee9 0x4ea04bc00104e1) (w 0x25a416f8a890412 0x99442b88c5112e 0x1c042008305059e 0x7c404b84bb02de)) (q (w 0x25e00080b9000e 0xb82050c0010801 0x25c10f80a102de 0x16dc4264097800e) (w 0x212a02ec05d108a 0x15ac3d3407980f2 0x82403c805d10aa 0x1fd415289690106))) (q (q (w 0x201438080a3059e 0x1c0f8835b02de 0x25c31486610002 0xb3c17482a480bb) (w 0x87c0b787010146 0x1c8a02ec00700ba 0xa7c02e4079965e 0x1dc152405d800e)) (q (w 0x73c05b409780d6 0x22e2048c1c50122 0x29e02e80010802 0x8c4165806b025d) (w 0x25a41a38241076a 0x5bc02f82d3059e 0xdfc03c405f843e 0xafc44488af0432)))) (q (q (q (w 0x7c402f8001100a 0x29c02e8001000e 0x174456805d1092 0x7e450e806480bb) (w 0x19610086510bb6 0x176003831f00b9 0x25a2035c0011009 0xb4c167862301b2)) (q (w 0x76c0b780a31642 0x1a413e87a90ebe 0x1c8c39589250daa 0x994468803d186e) (w 0x215c44b8a7f0182 0x1ad403587f511d6 0x1c000805d0802 0x21c391406983e2))) (q (q (w 0x1e643d087a700f3 0x5c16f856b0c4e 0xa944b480830412 0x1c04051835b059e) (w 0x1ac35a87f502de 0x7c4003805d0002 0x1e410c405d80d2 0x201402f88af1112)) (q (w 0xafc000800703e2 0x212405088b9116e 0xc7c003829f00ba 0x186c4544001800e) (w 0x1574162405d8002 0x1bbc1e685f90da6 0x138443a8423084e 0x2e0c25f837d00e2)))))) (q (q (q (q (q (w 0x1ddc0df8a89051a 0x227c42f88a30052 0x1c8c382872d02fe 0x1c6c39586ff0daa) (w 0xb6c44086270e52 0x227445388870896 0x4423805d0002 0x5a2014c0070022)) (q (w 0xc9425f850b09ae 0xf445c183db15ee 0x1760d7844b0b06 0x1cac01886ff01b9) (w 0x150c3138325064e 0x24e43bb889f1102 0x6bc02e8887001a 0x1c0b78a950f72))) (q (q (w 0x4453885f1146 0xa431482f90cc2 0x442382db113a 0x1c18f80011136) (w 0x226a014c007053e 0xc600080290b3e 0x1aa4223843f07d5 0x116c14485f9097a)) (q (w 0x26c18683570b52 0x1e6c17686c30e36 0x169c126872d0e52 0x175c4408c3716a6) (w 0x29dc191833f12d2 0xffc30d8887034e 0x15c3dc851703a2 0x2c7400d88531136)))) (q (q (q (w 0x1c0f8864b045e 0x229c014885f1146 0x4018877705ba 0xb0c50b832e8037) (w 0x169c4b986990582 0x160c17c81a703ca 0x23f4396817f0d86 0x15e16e8c370e46)) (q (w 0x221c02b86590f71 0x228c18f86b5002e 0x1c0b788a70052 0x6c45480310eee) (w 0x6e000889b0002 0x193c2ed851f0c7d 0x6c0c4889a8063 0x6e00080070052))) (q (q (w 0x1ddc10481ab0f35 0x2014440835b12b2 0x226c0b782cf0646 0xb4c454884712d2) (w 0x10040b7831f059e 0x400d800703e2 0x2e0a000c007053e 0x6a43b74007816a)) (q (w 0x14740a9401b95a6 0x17e26b8a668053 0x54a034c33510ad 0x2f4323406b864a) (w 0x127c1cc86da80f3 0x1cc2043c1071062 0x78a04dc06300de 0x1dfa050cae70466))))) (q (q (q (q (w 0xce2053c0011966 0x1c3ba40b1894a 0x18ec05880078f0a 0xb6c05385070a56) (w 0x2de00086610802 0x2c0018a331615 0x22d4000818b094a 0xc01e80068007)) (q (w 0x2dc54a80a70a0e 0x2003c0030ef6 0x25cc5cf400b8c3a 0x17fc369866f051e) (w 0x1c409c8407018e 0x37402b808702b2 0x1cb434886c30f02 0x273c394871b0daa))) (q (q (w 0x1bfc4d38b83097e 0x63c02c80550e56 0x2de31381bf0896 0x223c00084790f82) (w 0x2a5446c8001039a 0xc01e800b0cc2 0x223a05cc00717da 0x23640df85071706)) (q (w 0x2c7c05088968177 0x247c5c1844110b6 0x2860df85070a7a 0xc01e80bb0171) (w 0x4241c74003800e 0x5fc361824f0ba2 0x25ca003c6270e5a 0x19bc5cf832300f2)))) (q (q (q (w 0x16400380c70da6 0x1cb4361818f00aa 0x1e31387290e36 0xe4278003117d) (w 0x1b4430e86611671 0x30144a6403d8002 0x47c03f88df0936 0x2b3c07240558946)) (q (w 0x26543b180798992 0x1e1c05a82f916e2 0x2e6251876f0ef6 0x41c12e8aaf0935) (w 0x30c37a813902ee 0x1bfc29d84c9091a 0x189c396872b0d22 0xe2c2518b0d077e))) (q (q (w 0x188444240bb80aa 0x15405a80ba817b 0x14ec03c87948177 0x2ec42b801b04ba) (w 0x2f4313872b0dfe 0x15405c83d30946 0xe2c01e8507116a 0x198440581cd08b6)) (q (w 0xc30e87490da2 0xad2001c8bf0002 0x1bfc17e8aed09b2 0x10cc323401b8e56) (w 0x2043f6875e807b 0x1e6098885702ee 0x1fb41cb8a370ead 0x3343d140b989e6))))))) (q (q (q (q (q (q (w 0x20405c81350272 0x1a44391813105f2 0x213c16e86270e5a 0x167408384a100f2) (w 0x1b2c05c87988103 0x225c3db82f9157a 0x41c2508081108a 0x1cb434886c30e46)) (q (w 0x2062ce82dd0c4e 0x2af43ae87ed0f4d 0x215444a87c71996 0x1a442ce89590102) (w 0x2fb416e86270e5a 0x10a43038107014e 0xf2447184330f9a 0x73400180010942))) (q (q (w 0x31c21c40818002 0x8cc06e813d00be 0x1cac37f81a91372 0x189c3968691012a) (w 0x164043405f85ba 0x17c11989a7031e 0x1cac37f86d50352 0x21e22582dd0c4e)) (q (w 0x22fa04ac20d11b5 0x1f043c08bed00be 0x1b3c0838375012a 0x29c1dc850d092e) (w 0x15b205cc081025a 0x25404040bb8116 0x7fc04d80ba812b 0x1cc4083871f0e86)))) (q (q (q (w 0x21c3c58253093e 0x1a4412e803d139e 0x29c16e86270e5a 0x204096833517da) (w 0x25405c841b0f02 0xcd4168812b117e 0x14743ee403d8102 0x31c119878f027a)) (q (w 0x23ac3e389b90352 0x1a4401e887b1186 0x189c39586ff0e5a 0x8345f680a705ba) (w 0xb4409581070f02 0xa1c4478081066a 0x7340408001025a 0x974557403d8002))) (q (q (w 0x187446d877f0103 0x32cc03b8379092e 0x25641a18021077e 0xf425186d1158a) (w 0xf600081cd0002 0x1fd200dc1b90035 0x18743c340958c42 0x2e60008cb3014f)) (q (w 0x198402e8a950ec9 0xf4c3c0862905f2 0x1dec3b7878503de 0x2c5c3ba80b90177) (w 0x2e60008cb3007a 0x225c54a80b70f91 0x2c33088c510ae 0xf4c01e8b1708f2))))) (q (q (q (q (w 0x2de05c80011966 0x2de05b800b11d5 0x2ad44e1805d0f7d 0xbe431089f3142e) (w 0x1c143c0803d162e 0xf4c313872311fa 0x198454a80011966 0x37404340c18c52)) (q (w 0x210442287b10352 0x1e0401e8b170182 0x2e4313872b0dfe 0x2a540008cb307a6) (w 0xa2043c6290cc2 0x1d2c1358ae703ca 0x225401b87c7037e 0x2c5c043887b10aa))) (q (q (w 0x1cb43618781007a 0x1cac37f872311fa 0x32cc1e980b90c4e 0x18a43308a950002) (w 0x212c02b87bc806f 0x2a5401b88c31116 0xf458b86290cc2 0xde00080b90f02)) (q (w 0x1cac37f84f107b5 0xdc05b40878c4e 0x26ca01bc03d063e 0x4d404280b78d7a) (w 0x30c07b8023036a 0x191c1bd8569091a 0x1e1c07382f90cae 0x18840b78785066e)))) (q (q (q (w 0x1a011c001005e 0x1f2403c81a70876 0x1e0443f88eb112e 0x181c083859d0942) (w 0x430e8cb307a6 0xbe51b87be800f 0xbe401780570d61 0xa140568646805f)) (q (w 0xd6404581db0646 0x332c0d3875d06aa 0xbc44a87c70f4e 0x5fc146800705f2) (w 0x1cb439186c30d22 0x41c3c08b170c4e 0xf4c30e80230c42 0x181c4ac831f002e))) (q (q (w 0x128447186450b3a 0x401e8cb3006e 0x401e8b17012a 0xe92003c001039a) (w 0xd0c1a2894d12c6 0x5e0f886d10946 0x330200dc2db0035 0x9743d140238c42)) (q (w 0x1dfc01bc017005f 0x187446d84a3092e 0x187446d403d8002 0x1ac3e040798002) (w 0x79457b85a704d6 0x23f439686c305b6 0x1bfc28e82f90e46 0x223c3c08be70e56)))))) (q (q (q (q (q (w 0x465980b510de 0xc4c1b3406b80f2 0x8043288aa7066a 0x9740f8884f0f46) (w 0x1e403580858efe 0x22fc0008cb3000e 0x1e8c0c6823c80d7 0x7042ae888f0efe)) (q (w 0x23a41d68c4b003a 0x5fc47e81e50472 0x1cb4391826b0d86 0x2f9c00d8af70b4e) (w 0x66c0c282db05f2 0x32cc00385f3010a 0x65c24c83750f02 0xd1c00086cf0092))) (q (q (w 0x1ac45f80790256 0x12344f78762803b 0x1cb426484d90d22 0x32cc16d8be707b6) (w 0x2912024c43b0002 0x9743ca406b8ca2 0x465980490ede 0x67c46d806b117e)) (q (w 0x11bc22b835103d2 0x5c1c8807707d2 0x125c58c81070546 0x128c5628749175e) (w 0x1c30e801d0406 0x1c14f80011966 0x22fc01e8022803b 0xec00e80011966)))) (q (q (q (w 0x734003801d0af6 0x193c345401d8002 0x7425080210312 0x1dd2003c001000e) (w 0x6c3b1401d8176 0xa8200dc1ef0ede 0x30140a8803d81e2 0x1a418f80b08093)) (q (w 0xb74005878710ae 0x2c203cc00105b6 0x236a042c11f0552 0x6bc5c188eb053e) (w 0x2c4628ad70a0e 0x1c28b83bf00f2 0x2c603288da815b 0x2140558b8311d6))) (q (q (w 0x2314056885700d2 0x141c00080790016 0xefc003852b0a2e 0x3a034c001039a) (w 0x3e252883b028a 0x66c3fc81950091 0x145c14e4049894a 0x1c041824079800e)) (q (w 0x129408f816f06e2 0x145c000801d0006 0xaec2b0401d800e 0x14f437d870511fa) (w 0x1c02055c5ab0896 0x44c4828a2b042a 0x6b439f80ad8126 0x2e60f887650336))))) (q (q (q (q (w 0x1df405c80ab1705 0x141c34188290c42 0x149c29080090a56 0x1b43c2812d000e) (w 0x1a400e8335010a 0x1d8a036c3bf0002 0x2143b2806d140a 0x141c000801d066a)) (q (w 0x1a41df80070a56 0x47418f818a80db 0x1b43bd801d094a 0xefc00385170002) (w 0x7940a9406d80d2 0xc9436188fd0dfe 0x1cb4391872b064e 0x21617c8be707a2))) (q (q (w 0x215204ac0950001 0x6a45c1887b010a 0x2843e340ab85ba 0x1b0c37f80ab15a6) (w 0x254313872d0e56 0x241fe852b0a0e 0x18a41df85270a42 0x1b416e878100d2)) (q (w 0x9ec38040a1800e 0x24c0ec80b3120a 0x14f43ae843b03fe 0x189c39586ff16aa) (w 0x1a0c41486210fea 0x14ac2838b830f4e 0xefc29385210012 0x2ae0968001000e)))) (q (q (q (w 0x1d0c34188290159 0x66c0de81a90f16 0x28409683350156 0x24295800104ba) (w 0x1a400385270a42 0x2860f8806d05ba 0x1a0c4148b7d0919 0x2ac486879e8157)) (q (w 0xcd40bf8321072a 0x30dc425872d025a 0x2843de88c300ae 0x145c000806d05ba) (w 0x149c29080090a56 0x1b63c08069000e 0x13407687270421 0x41e984a5023e))) (q (q (w 0x2d404240a183e2 0x7c4026818a8157 0x2ce31080da815b 0x2b4055c76f0156) (w 0x145c00080a10146 0x148400483fd0a56 0x1a41df80070a4e 0x2860f7806d0f02)) (q (w 0x2e616d8a050f29 0x2ee0428b710f29 0x1d40008c3d0165 0x66c25288008167) (w 0x2cc31380bb0036 0xff428380010172 0x1c29385210012 0x7bc3c08069077e))))))))) (q (q (q (q (q (q (q (q (w 0xf4c055401b8142 0x145c000801b015a 0x148400483fd0a56 0x1a41df80070a4e) (w 0x6e0f7806d0f02 0x6c3b280a30159 0xefc003852b0002 0xc9c3ec401b80da)) (q (w 0xf4457b8ae703ca 0x1cb436182f9010a 0x216313872311fa 0xdac135843d0d59) (w 0x150c57b81e50a7a 0x1ecc56982f9016a 0x241fe852b0a2e 0x1e0403485270a42))) (q (q (w 0x1b0c098806d0be6 0x2d5439188fd0e5a 0xb74313872b0dfe 0x28600d80070a0e) (w 0x4f4063810b0265 0x1b4a055c1a9027e 0x1b6c05580590faa 0x1e3c11980851082)) (q (w 0x1cac34886ff16aa 0x6a416e86270e5a 0x1b040f2816480b3 0x1c34344868f11fa) (w 0x1e3c1e386a10156 0xdac2c082dd0a7a 0x60a042c1a905f2 0x2b9c0f289f3064e)))) (q (q (q (w 0x1bec36188fd0e96 0x2ce0d482dd0e06 0x21205cc62110d5 0x2e401385810166) (w 0x241fe80590b02 0x188443840278be6 0x400d80270142 0x149c290852b0a0e)) (q (w 0x1e0403483bf000e 0x145c1ae401b80da 0x3444184027800e 0x1aac1498c9d1996) (w 0xd640f28973106a 0xc9c361869111fa 0x189c2d3872d0e46 0x1660d382f905b6))) (q (q (w 0x1642c086211179 0x219c3de884b004e 0x14ac28b80010036 0x17cc3c08069000e) (w 0x2dc404f401b80da 0x66c515802f03e2 0x1ac1b380790786 0x8040328651015a)) (q (w 0x1b400d812d066a 0xefc00385070002 0x40e681f100d2 0x9e05a876e8037) (w 0xb6c1e980551089 0xbe0f8801b0002 0x34034c61d112d 0x2a44149406d814e))))) (q (q (q (q (w 0xc9c41a86a90d56 0x7943d28af70b4e 0x1cb436182f915ce 0x1bfc119872311fa) (w 0x1c9203cc6270e56 0x1e54422876f0946 0x1b45b8847b00f2 0x1cac47e86ff0a7a)) (q (w 0x400186270e46 0x241fe85170a0e 0x6c00385270a42 0x225a017c02f03de) (w 0x2036c61d0e4a 0x29c006801b00d2 0x145c001801d0002 0x145c0018039000e))) (q (q (w 0x36017857b000e 0x3458f80550ec9 0x6c003852b0002 0x1fc4a3400d83e2) (w 0x134447401d8406 0x148400484a5003a 0x6c00080070a4e 0xea43bf401d83e2)) (q (w 0x128c1c5846107be 0x3400e87750406 0x149c29080090002 0x912006c01b000e) (w 0xbe46f8b9d092a 0x225c1c5807f052a 0x29c252806d0c3a 0x148400485170002)))) (q (q (q (w 0xe600d80070a4e 0x3c3cc850716e1 0x149c29084a5023a 0x1b600d8001000e) (w 0x1fc602802f0545 0x474007806d0716 0x2428b8001094a 0x18a400385270a42)) (q (w 0x13f40a280e4805f 0x1dfa036c38b0946 0xcd4190807706ee 0xe401787750946) (w 0x7c4000801b001a 0x5c0f4806a805f 0x11844a383df00fa 0x1dd410184a30716))) (q (q (w 0x340178201003a 0x2429585170002 0x6c00385270a42 0x1e540d187b0801b) (w 0x6bc422401d826e 0x1c94013402f963e 0x7600e802f0946 0x129408e800f0091)) (q (w 0x118c00b83e0801f 0x1cfc3b1802780fa 0x6b40d184a30716 0x2400787650eea) (w 0x145c000800d003a 0x149c29080090a56 0x40e6801b000e 0x14f403c8068801b)))))) (q (q (q (q (q (w 0x141c313872b0dfe 0x149c290800907fa 0x2c7c00682dd0002 0x6c448885b000e) (w 0x25401d888e801f 0x6c422800f0af6 0xfa41018002801f 0x2b84083805315e2)) (q (w 0x10ec24680c30ba2 0x1bfc29d853d0992 0x3428386270e56 0x241c584a30a2e) (w 0x400385270a42 0xe7437a80fa8007 0xf7c02080770816 0x128c1d48af107ca))) (q (q (w 0xf7a00ec1f10716 0x2f423088db006e 0xe2c001857b003a 0x400784a30c3a) (w 0x1c29385210012 0xe00682dd0262 0x24c029803f015d 0x8cc3cc80ab03b2)) (q (w 0x7fc30e889704ba 0x14ac483825501ba 0xb7429385210012 0x224442d8b1f0006) (w 0x10ec39686910036 0x3439586ff0a7a 0x3e00385070002 0x189c0078065111d)))) (q (q (q (w 0x6c001800d05ba 0x8a017c095001f 0x4007802f00ca 0x20446d400f8006) (w 0x41c578849b002e 0x132424680c30ba2 0x189c39586ff0a76 0x3416e801b0a0e)) (q (w 0x3c1c5861d0946 0x1c29385210012 0x5c55740238002 0x2c4230825d07be) (w 0x8c2bd801d017a 0x3c251861d0716 0x149c29080090002 0x34098801b000e))) (q (q (w 0x118c04740038006 0x13f400b898d0dea 0x1e2c3a184a30716 0x6cc0de81a9163e) (w 0x149c29080090a56 0xc0e6400f83e2 0x1c000800d001e 0x15444540038036)) (q (w 0x1c28b80010036 0x222a006c1f10006 0x24000801b00da 0x145c00185270a42) (w 0x334052400f800e 0xb74007879f06f2 0x222c251800d0ef6 0x1c28b801b0006))))) (q (q (q (q (w 0xaac00e400f8002 0x24007857b117e 0x222c25185270a42 0x1c28b801b0006) (w 0x9c3aa400f8002 0x128c0ce81a50f3e 0x343bd40178716 0x24000800f002e)) (q (w 0x14ac3de85270a42 0x145c00d80031116 0xe00081cd000e 0x361ad800791ba) (w 0x1e22007cc671155 0x23b2006c003001a 0x266c22d40178006 0x1f2c37988ef0836))) (q (q (w 0x7f46148ab70996 0x22ac22589a71706 0x1a4400188ed1106 0xf5439586ff0e5a) (w 0xb7431387290e36 0xc44c4023801a 0x23b400789a6804f 0x1cac37f80270046)) (q (w 0xc00682dd0c4e 0xbe30d88648047 0x2adc37988ef1682 0xff400188ab03a6) (w 0x1c6c1ea86d50046 0x12fc4e7844b0e52 0x189c39586ff134e 0x23b400682dd1706)))) (q (q (q (w 0x8e00188990006 0x2455b899b11dd 0x3aa01bc41b087a 0x11fc26584810de6) (w 0x1f2c0e28469006e 0x239c3b081d30442 0x1c8c49282c70006 0x1cac37f83f701aa)) (q (w 0x354570805b00a6 0x3445582dd0c4e 0xc44c80230006 0x2494007847e8047) (w 0xb7459386270e46 0x22ac0118003001a 0x7fc158400f8006 0x6f43e588590ec2))) (q (q (w 0x66c00681a9037e 0x29d2011c003001e 0x7fc6158365042a 0x1e2442c8761152e) (w 0x68c0dc81b711de 0xc3d58a1b0366 0x3c01181f10336 0x8b2007c0031156)) (q (w 0x186c4774023804a 0x3c00189bf10da 0x21e4011400d801a 0x5bc011c20104ee) (w 0xc46e885919ba 0x36007800d0af6 0x3600680031155 0x22007c32502d1))))))) (q (q (q (q (q (q (w 0xa8a012c45d08ce 0x133c455403780c6 0x22c03780a88073 0xee0f881c71992) (w 0xebc15185ef0665 0x9e443c87010ae6 0x2201fc20502de 0x106253890b0d1a)) (q (w 0x26d2024c1f10659 0x7c4515405383e2 0x18e0f88a3880ab 0x2182032c1f11935) (w 0x7c4121406983e2 0x1360f8804c80d7 0x142036c1f102f9 0x7c41bb405183e2))) (q (q (w 0x2060f8821280f3 0xed2042c1f10515 0x1241b4408f83e2 0x12602981c70376) (w 0x24a2049c4ef0011 0x1d6a03ec37b00fa 0x32411a85670612 0x25611d81ed0b82)) (q (w 0x15cc11d85e900d9 0x1b6102816f12ee 0x192040c0970101 0xac02a406582de) (w 0x51a015c0530092 0x38401e404980ce 0x70c4fd8048807b 0x11ca024c0ed022e)))) (q (q (q (w 0x7ec2178035072a 0xd60e7830b011a 0x120a029c5e5074d 0x6541cf405589ba) (w 0x1d4198408d83c2 0x6c203ac9fb0546 0x1d40ff803b0136 0x13ec456403b93f6)) (q (w 0xde037803680eb 0x1161ef80450779 0x1b2037c12b0559 0x141c0c7403f807e) (w 0x35c55e406d96aa 0xdf428480870db6 0x1f2c0d4878f1706 0x22ec006806f08f2))) (q (q (w 0x112c44188e7077e 0x1c14396817f0d22 0x189c39586ff0e46 0x66c014406f85ba) (w 0xac13680630f96 0x1eac62585f9050a 0xc042d58b230cba 0x234c037862904ba)) (q (w 0x220c47388dd007e 0x1c8c47e88ed0896 0x1ca438d872b0dfe 0xb741df8cdd0c4e) (w 0x22ec30e800c8053 0xd2015c3bf11de 0x1ac04d82a31052 0x1d8409489fb038a))))) (q (q (q (q (w 0xe436588bb0f96 0xac31482f900ae 0xa345c187ab0a0e 0xa442c81bf1512) (w 0x189c39686c302fe 0x337447688dd11ce 0x1e2446382dd077e 0xc00588b88053)) (q (w 0x48c490402b8052 0x5bc081841b028a 0xc458879d0de6 0xc7c3ca4035830a) (w 0x12e401a800080c7 0xf544e780290006 0x160c1df87290e36 0x13345c1851d04ba))) (q (q (w 0x30dc39586ff134e 0xaa201ac02b05ba 0x17c4248107066a 0xc45887bb00ae) (w 0x1ca438d83d5139e 0x160c1df82dd186e 0xd60158029006a 0x1e8c427803b0eb1)) (q (w 0xa8c09389208077 0xc7c577852d028a 0x5bc03189fb0206 0x12e400083470076) (w 0x18a41df80290006 0x6f40df802b04ba 0xc7c3e0402b806a 0x6fc0d4802b0f62)))) (q (q (q (w 0xc45b8029006a 0xc456402b8052 0xc3bc802b0052 0xbc24040298052) (w 0xefc47788ab01aa 0xb7461b8723124a 0x14424402b84be 0x30dc1c3872c805f)) (q (w 0x16743c5403585ba 0x20a436e8a368077 0x13cc01f86bf11a6 0xd446e87ab03ba) (w 0xb7461b8723077e 0x14643a1405f8942 0x96427980470a9e 0x128402b80350076))) (q (q (w 0x1cb436182f90d96 0xd0432f82dd186e 0xd645d862900be 0x234c08c803f0681) (w 0xefc46e88ab00f6 0x1c8c014802b006a 0x212201dc2dd186e 0xec44d86710232)) (q (w 0xb7461b8029006a 0x22e2015c8e70056 0x187445c402f805e 0x212201dc003006b) (w 0xc16e831f036a 0xec16e8c370e46 0x48a01fc02b0002 0x244034834b0116)))))) (q (q (q (q (q (w 0x1d4c01289fb0136 0xc40388490112 0x724061851f0c52 0xb8c000810309e6) (w 0x401d8003007e 0x2122012c0290056 0x22c44598057063e 0x9400187bb0006)) (q (w 0xc00088b10076 0x22dc00b80258056 0xc3bc4025804a 0x9601280298f12) (w 0xae0de844d00d9 0xee44e800d1135 0x8e0b781f90045 0xfe46e80031161))) (q (q (w 0x186c45580f311a5 0xfc14f88ef0c3a 0xb743138723004a 0x15e30d886c808f) (w 0x2c6c027843111c1 0x15c0018649115e 0x23bc00d88b8809f 0x6e2c083bf009e)) (q (w 0x13e47780031171 0x94023801b007d 0x1eec00187ca8037 0x21640018848808f) (w 0x2f6c01188ba80af 0x1bfc02d802a8047 0x8c02b402b8e56 0x1d8202dc03f004a)))) (q (q (q (w 0x7b401582d9006e 0x21b403289fb0c4e 0xc09587ab020a 0x2bfc45d402b877e) (w 0xec0b786210056 0xb741df825d137e 0x231a015c03f03f2 0xac01bc8ad0006)) (q (w 0xee06481928057 0x35401d886d1225 0x167409588ab00ca 0xefc01580311176) (w 0xfc0fc82f905ba 0x16040ef88ae8057 0x218c45d80590bb6 0x2582018c5f31166))) (q (q (w 0x64c0fa8735078a 0x16443685dd01aa 0xc4001888311ce 0x7e40158047034e) (w 0xfc16e85f3077e 0x6c012805b05f2 0xbc456401b8052 0x226449c88d2804b)) (q (w 0xfc18f816f1176 0x226438080808057 0x155c18f816f1176 0x231a015c03f0056) (w 0x13c0128003000a 0x15c00d802a800b 0x234c00188ae804b 0x5e00b88b68057))))) (q (q (q (q (w 0x14a4291801d0011 0x6c0134009962e 0x1e403b8602803b 0x72017caf10946) (w 0x22ea00ec0070022 0x7445c801d0016 0x1600280568017 0x22aa00ec0271111)) (q (w 0x2610f80030012 0x23f41798a1712a1 0xae42a188cb0e46 0x22dc015857d17ce) (w 0x1d445d80610c42 0xbe429980470012 0x74012800b137e 0x2600d8781007e))) (q (q (w 0x9e001802f1155 0x1bfc04e80dd003d 0x1c8c39588fd036a 0x16ac2be8be70e0e) (w 0x188445b802b06c6 0x9c03a88bb00c2 0xbe40df89bf0012 0xfc3c0801d004a)) (q (w 0x2c29982dd0036 0x7e00088aa8013 0x105c3a684e30125 0x1d4a013c2030c42) (w 0x15f405f870700fa 0x12b401082f90b56 0xbc310802a805f 0xe2c06f402f843e)))) (q (q (q (w 0x1d34013829f008a 0x84101846b0c42 0xbc45b4027895a 0x8431488bb004e) (w 0x2372013c0211162 0x9c00088bb0022 0x24012801d006e 0x26014800b0036)) (q (w 0xe240a0898103d5 0x2d241cf82d3116e 0x2e0b783bf00fe 0xd6c4448581115d) (w 0x12c400540118012 0x6e2bd80090022 0x22fc45880211981 0xcc5d2401b8036))) (q (q (w 0xb4c45688b70712 0x1fc5a482f5122e 0x15ec0b78011077e 0xdec02a40218012) (w 0x12c03f8ba50f46 0x228466088d90966 0x2400d8021117e 0x174c1db40258af6)) (q (w 0x22dc06783890236 0xecc1ad8433115a 0xfc013c00903be 0x4c0204025804a) (w 0x47c04c865508d6 0x236c45f8cc111b2 0x6c01080011162 0x9c07740138012)))))))) (q (q (q (w 0x199442740138026 0x840ab88bf1982 0x9419e811f05b6 0x235a00dc0090026) (w 0x213c0a58665012a 0x6c01388bf11b2 0xcf416d8003023e 0x242bd8013004a)) (q (w 0x22145a488ae8007 0x15f42f9800910ee 0x42f780188027 0x10cc444862100fe) (w 0x5bc0ef83b306b6 0x3f413a401b8012 0x47c03f868d0082 0x6c45f88b117da))) (w 0x17cc2c189170026 0xe2bd80090006 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089172),(1,7047217205),(2,8322285632),(3,1884375),(4,1245237),(5,70126220906305176936325232),(6,968390481539768373),(7,18777495598732707710884520403459776543),(8,1040456871670784053),(10,4362502177),(11,1966192),(12,127555161342088),(14,1638472),(15,1736788),(17,16175128769),(21,1867876),(22,103364361756724),(26,14363041916),(28,1144052858045079645),(30,117108257235078),(31,230),(33,1148541614333370521),(35,1294366),(36,117108659953817),(38,140203907670169),(40,860291443683680392),(41,9408884439712907468966),(43,1572928),(46,20771479608897130626028072467532546079),(51,10268852361),(56,2515281262251981731506388558430236),(57,10268778629),(63,13490135177),(65,105013562023960),(66,12953559092),(70,1013428677709602961),(71,127556033757348),(81,1761415),(91,15348488242198546415648),(103,1892502),(113,86321663205428),(122,86321663090740),(124,15385147569556372856885),(130,17047003220),(176,118210453405843),(183,1892519),(230,1744948),(247,548888),(252,16175145191),(271,15638257865),(280,127554490237064),(283,11074052148),(288,11611185204),(291,69823399088004176815374468),(292,1013427027301343385),(306,138546787024920),(319,8560257634635324358809),(335,17114734823),(337,9798992004),(357,103365100077108),(370,1040449721691349126),(399,17114652865),(414,14361763893),(429,15503909017),(439,8523364153085175996551),(446,881519697280694527320983674912),(452,10268893316),(504,96718677764131257143500817),(512,2072628),(628,1139542661952872654),(695,103363288014900),(723,3837215535396253270048),(744,3837174986504583430164),(769,139652406370436),(779,623994323761687709795039846473),(863,127008090284167),(865,3547457),(895,3514721),(898,3416421),(899,4612172464368527114300),(960,107),(967,12986944720490987782175),(1026,1876020),(1076,139654084722793),(1183,1040448625401127065),(1403,3837215534296473141280),(1444,127008023060633),(1486,990909029500002437),(1534,96716463925153882997776413),(1608,4612194980716792684564),(1643,140198873915545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x22dc458829f1175 0x6e1ad80088027 0x1d4a009c03f0026 0x924046879d07e2) (w 0xbe435e870706f6 0x2425785ab01f2 0x4457833d006a 0x2122010c8ad1176)) (q (w 0x22ec00080210086 0x4c0018009115a 0x4e00d803e8007 0x188400040038006) (w 0xe00980031176 0x41408880670461 0x240b7804d019e 0x24fc3dd401383f2))) (q (q (w 0x3e405b40219692 0xac0b7800b0032 0xb6c17c8021035e 0x24258821f00fe) (w 0x9fc1c882468017 0x87c03f83a906de 0xe242748b9c8033 0x4c45d82d300a6)) (q (w 0x2c00c88b902de 0x2e23c8009043e 0x6608f82e50299 0x185c02e8049008d) (w 0x4c40f7862905f2 0x5c16d834d0012 0x2ff40078af68043 0x14241be807105ee)))) (q (q (q (w 0x6bc3c7853d0a7e 0x22ec0108cd70f76 0x24015813103de 0x4c00b844b02de) (w 0x1c1439686c308f2 0x189c39586ff0e46 0xf400c400f85b6 0x4400784a50d7e)) (q (w 0x1e04004800b003a 0x22ea005c0030c42 0x2c02b831f0036 0x3e00088ba8017) (w 0x2d2400640118016 0x24001800b0022 0xc00388b10007 0x2012003c1cd0007))) (q (q (w 0xc16540098006 0x3600184008017 0x992008c0030add 0xc07140138006) (w 0x6600180f4802f 0x5200dc003046d 0xc12040158006 0x86001802c803b)) (q (w 0xa8a001c0030109 0x58415140198032 0x76051801d0036 0x14200bc0170031) (w 0x3400940198036 0x600380008027 0xe2403980190041 0x5bc16982cf0106))))) (q (q (q (w 0x42009c013007e 0x5bc00d8231011e 0x4430188ba8023 0x2a008c29f03f2) (w 0x169c00d80c305d6 0x5445d86030ba2 0xc8c434810705be 0x5bc1698011059e)) (q (w 0x40048013007e 0x1e003801e8023 0xe4009c0c31921 0xc006800b11de) (w 0x11e4469800f003a 0x240088859000e 0x23b401188dc801b 0x4442c800d002b))) (q (w 0x74009800a801b 0x1eac00a84dd0006 0x74001800b002e 0x3400780050146) (w 0x2164469800708f2 0x80090022 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  intro h20 h44 h58 h59 h60 h64 h91 h92 h122 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4010,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,(R u37 Z1908 37),Z2887⟩,⟨⟨Z189,Z4100,Z189,Z189⟩,(R u85 Z1170 85),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3359⟩,⟨Z509,Z1518,Z2376,Z3763⟩,⟨Z722,Z1727,(R u60 Z2661 60),Z3934⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4029 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 Z982 91),(R u37 Z1961 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z343,(R Z4117 u51 51),Z343,Z343⟩,Z1219,Z2250,Z3519⟩,⟨(R u91 Z550 91),Z1551,Z2420,Z3854⟩,⟨Z780,Z1765,(R u37 (R u21 Z2710 21) 37),Z3953⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4065,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1064 85),Z2019,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4136,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R (R Z1310 u25 25) u58 58),(R u101 Z2304 101),Z3618⟩,⟨Z592,Z1595,Z2465,Z3896⟩,⟨Z797,Z1830,Z2792,(R Z3974 u51 51)⟩⟩,⟨⟨⟨Z172,Z4082,Z172,Z172⟩,(R u85 Z1109 85),Z2049,(R Z3316 u124 124)⟩,⟨⟨Z489,Z4155,Z489,Z489⟩,(R u21 Z1449 21),Z2354,Z3670⟩,⟨Z660,Z1646,(R (R Z2563 u49 49) u58 58),(R Z3917 u63 63)⟩,⟨Z821,Z1866,Z2840,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4016 u63 63),(R u65 Z23 65),(R u65 Z23 65)⟩,Z926,(R u101 Z1932 101),Z2901⟩,⟨⟨Z247,(R Z4104 u43 43),Z247,Z247⟩,Z1191,(R u122 Z2160 122),Z3433⟩,⟨Z513,Z1530,Z2386,Z3780⟩,⟨Z747,Z1735,Z2677,(R Z3939 u63 63)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4035,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1022,(R u101 Z1985 101),Z3158⟩,⟨⟨Z379,Z4122,Z379,Z379⟩,Z1223,Z2256,Z3525⟩,⟨Z556,(R (R Z1579 u27 27) u63 63),Z2426,Z3862⟩,⟨Z784,Z1799,Z2753,Z3959⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4069 u43 43),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1069 85),Z2025,Z3292⟩,⟨⟨Z463,(R Z4141 u51 51),Z463,Z463⟩,(R Z1314 u58 58),Z2329,Z3635⟩,⟨Z613,Z1599,Z2478,Z3901⟩,⟨Z807,(R Z1839 u44 44),Z2796,Z3979⟩⟩,⟨⟨⟨Z176,Z4086,Z176,Z176⟩,Z1128,Z2053,Z3321⟩,⟨⟨Z496,(R Z4161 u63 63),Z496,Z496⟩,(R (R Z1496 u89 89) u125 125),Z2361,Z3712⟩,⟨(R Z668 u69 69),(R Z1655 u92 92),Z2626,Z3921⟩,⟨Z825,Z1870,Z2851,(R Z3997 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4021 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,Z932,(R u101 Z1937 101),Z2907⟩,⟨⟨Z287,Z4108,Z287,Z287⟩,Z1202,Z2203,Z3439⟩,⟨(R u91 Z541 91),Z1538,Z2409,Z3816⟩,⟨Z754,Z1753,Z2685,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4039,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1039 u92 92),(R u101 Z1995 101),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z402,(R (R Z4126 u43 43) u51 51),Z402,Z402⟩,Z1227,Z2264,Z3566⟩,⟨Z565,(R u91 Z1584 91),Z2432,Z3868⟩,⟨Z789,Z1810,Z2767,Z3966⟩⟩,⟨⟨⟨Z139,Z4073,Z139,Z139⟩,(R u21 Z1078 21),Z2031,Z3299⟩,⟨⟨Z473,Z4146,Z473,Z473⟩,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2340,Z3654⟩,⟨(R Z617 u92 92),Z1623,Z2485,Z3907⟩,⟨Z813,Z1845,Z2802,Z3983⟩⟩,⟨⟨⟨Z180,(R Z4090 u51 51),Z180,Z180⟩,(R u85 Z1156 85),Z2057,Z3327⟩,⟨Z500,Z1506,Z2367,Z3746⟩,⟨Z698,Z1659,(R (R Z2641 u113 113) u123 123),Z3926⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1891 101),Z2858,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4025 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z971 91),Z1957,Z2911⟩,⟨⟨(R Z297 u69 69),(R Z4113 u63 63),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1215,(R (R Z2219 u105 105) u123 123),Z3491⟩,⟨Z545,Z1543,Z2415,Z3828⟩,⟨Z776,Z1759,(R Z2694 u124 124),Z3949⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4044,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),Z3246⟩,⟨⟨Z406,(R Z4131 u43 43),Z406,Z406⟩,Z1288,(R Z2274 u124 124),Z3610⟩,⟨(R Z588 u44 44),Z1588,(R (R Z2456 u44 44) u64 64),Z3877⟩,⟨Z793,Z1814,Z2776,Z3970⟩⟩,⟨⟨⟨Z156,(R Z4078 u63 63),Z156,Z156⟩,(R u85 Z1104 85),Z2044,Z3306⟩,⟨⟨Z478,(R Z4150 u51 51),Z478,Z478⟩,Z1406,Z2345,Z3663⟩,⟨Z648,(R Z1632 u64 64),Z2553,(R Z3911 u51 51)⟩,⟨Z817,Z1854,(R (R Z2832 u51 51) u63 63),Z3989⟩⟩,⟨⟨⟨Z184,Z4094,Z184,Z184⟩,(R u85 Z1166 85),Z2117,Z3339⟩,⟨Z505,Z1513,Z2371,Z3757⟩,⟨Z718,(R u101 (R u65 Z1698 65) 101),(R (R Z2646 u113 113) u123 123),(R Z3930 u43 43)⟩,⟨Z903,(R u101 Z1898 101),(R Z2880 u64 64),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4013,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,(R u37 Z1910 37),Z2888⟩,⟨⟨Z190,(R Z4101 u63 63),Z190,Z190⟩,(R u85 Z1171 85),(R (R Z2142 u41 41) u58 58),Z3399⟩,⟨Z510,Z1519,Z2379,Z3764⟩,⟨Z723,Z1729,(R u60 Z2664 60),Z3935⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4030 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,Z985,(R u37 Z1969 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z344,Z4118,Z344,Z344⟩,Z1220,Z2251,Z3521⟩,⟨Z551,Z1553,Z2421,Z3859⟩,⟨Z781,(R (R Z1791 u43 43) u51 51),(R u37 (R u21 Z2716 21) 37),(R Z3954 u51 51)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4066,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1065 85),Z2020,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z459,Z4137,Z459,Z459⟩,(R (R Z1311 u25 25) u58 58),(R u101 Z2311 101),Z3619⟩,⟨Z602,(R u91 Z1596 91),Z2468,Z3897⟩,⟨Z804,Z1831,Z2793,Z3975⟩⟩,⟨⟨⟨Z173,(R Z4083 u43 43),Z173,Z173⟩,(R u85 Z1110 85),Z2050,Z3317⟩,⟨⟨Z491,Z4158,Z491,Z491⟩,(R u85 Z1475 85),Z2356,Z3689⟩,⟨Z663,Z1647,(R (R Z2565 u49 49) u58 58),Z3918⟩,⟨Z822,Z1867,Z2841,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4017 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,Z928,(R u101 Z1933 101),Z2903⟩,⟨⟨Z284,Z4105,Z284,Z284⟩,Z1192,(R u122 Z2163 122),Z3434⟩,⟨Z517,Z1532,Z2391,Z3782⟩,⟨Z748,Z1749,Z2679,Z3940⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4036,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1036 u92 92),(R u101 Z1986 101),Z3178⟩,⟨⟨Z398,(R Z4123 u63 63),Z398,Z398⟩,Z1224,Z2258,Z3545⟩,⟨(R u91 Z557 91),(R u91 Z1580 91),Z2427,Z3863⟩,⟨Z785,Z1800,Z2764,(R Z3960 u63 63)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4070,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2028,Z3293⟩,⟨⟨Z469,Z4142,Z469,Z469⟩,(R (R Z1335 u89 89) u92 92),Z2330,Z3642⟩,⟨(R Z614 u92 92),Z1603,Z2482,Z3904⟩,⟨Z808,(R Z1842 u44 44),Z2797,(R Z3980 u63 63)⟩⟩,⟨⟨⟨Z177,Z4087,Z177,Z177⟩,(R u21 Z1131 21),Z2054,Z3322⟩,⟨⟨Z497,Z4163,Z497,Z497⟩,Z1500,Z2362,Z3713⟩,⟨(R Z669 u69 69),Z1656,Z2627,(R Z3922 u20 20)⟩,⟨Z827,(R u37 (R Z1888 u5 5) 37),Z2852,(R Z3998 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4022 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,Z934,(R u101 Z1938 101),Z2908⟩,⟨⟨Z288,Z4109,Z288,Z288⟩,(R Z1205 u20 20),Z2205,Z3467⟩,⟨Z542,Z1540,Z2411,Z3823⟩,⟨Z772,Z1754,Z2686,Z3944⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4040 u43 43),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1040 u92 92),(R u101 Z1996 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z403,(R Z4127 u43 43),Z403,Z403⟩,Z1228,Z2267,Z3569⟩,⟨Z566,(R u91 Z1585 91),Z2435,Z3874⟩,⟨Z790,Z1811,Z2768,Z3967⟩⟩,⟨⟨⟨Z141,Z4074,Z141,Z141⟩,(R u21 Z1080 21),Z2034,Z3300⟩,⟨⟨Z474,(R Z4147 u63 63),Z474,Z474⟩,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2341,Z3656⟩,⟨Z618,(R Z1628 u64 64),Z2486,(R Z3908 u43 43)⟩,⟨Z814,Z1848,Z2803,Z3984⟩⟩,⟨⟨⟨Z181,Z4091,Z181,Z181⟩,(R u85 Z1157 85),Z2058,Z3328⟩,⟨Z501,Z1507,Z2368,Z3752⟩,⟨Z699,(R u37 (R u1 Z1666 1) 37),(R (R Z2642 u113 113) u123 123),Z3927⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),Z2859,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4026 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,Z972,Z1958,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z308,(R Z4114 u43 43),Z308,Z308⟩,Z1216,(R (R Z2220 u105 105) u123 123),Z3495⟩,⟨(R u91 Z546 91),Z1546,Z2416,Z3829⟩,⟨Z777,Z1760,(R Z2695 u124 124),Z3950⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4045,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1060 85),Z2011,Z3247⟩,⟨⟨(R u65 Z434 65),(R (R Z4132 u43 43) u63 63),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1299,(R Z2275 u124 124),Z3613⟩,⟨(R Z589 u44 44),Z1589,(R (R Z2458 u44 44) u64 64),Z3878⟩,⟨Z794,Z1815,Z2777,(R Z3971 u43 43)⟩⟩,⟨⟨⟨Z159,Z4079,Z159,Z159⟩,(R u85 Z1106 85),Z2045,Z3310⟩,⟨⟨Z479,(R Z4152 u51 51),Z479,Z479⟩,(R u60 Z1407 60),Z2346,Z3665⟩,⟨Z650,Z1634,Z2554,Z3913⟩,⟨Z818,Z1857,Z2837,Z3990⟩⟩,⟨⟨⟨Z185,Z4095,Z185,Z185⟩,(R u85 Z1167 85),Z2135,Z3351⟩,⟨Z506,Z1515,Z2372,Z3759⟩,⟨Z719,Z1712,Z2647,Z3931⟩,⟨(R Z904 u20 20),(R u101 (R Z1904 u69 69) 101),(R Z2881 u64 64),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4014,(R u65 Z21 65),(R u65 Z21 65)⟩,Z923,(R u37 Z1911 37),Z2895⟩,⟨⟨Z192,(R Z4102 u63 63),Z192,Z192⟩,Z1182,(R (R Z2143 u44 44) u58 58),Z3424⟩,⟨Z511,Z1527,Z2380,Z3776⟩,⟨Z724,Z1732,Z2674,Z3936⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4032 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1018,(R u37 Z1970 37),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R Z349 u69 69),Z4119,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1221,Z2253,Z3522⟩,⟨(R u91 Z554 91),Z1556,Z2424,Z3860⟩,⟨Z782,Z1796,(R u101 (R u85 Z2736 85) 101),Z3956⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4067,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),Z2022,(R Z3262 u123 123)⟩,⟨⟨Z460,Z4139,Z460,Z460⟩,(R (R Z1312 u25 25) u58 58),(R u101 Z2317 101),Z3620⟩,⟨Z606,(R u91 Z1597 91),Z2474,Z3899⟩,⟨Z805,Z1834,Z2794,Z3976⟩⟩,⟨⟨⟨Z174,(R Z4084 u43 43),Z174,Z174⟩,(R u85 Z1111 85),Z2051,Z3318⟩,⟨⟨Z492,Z4159,Z492,Z492⟩,(R u85 Z1481 85),Z2358,Z3708⟩,⟨(R Z665 u69 69),(R Z1653 u92 92),(R Z2567 u58 58),Z3919⟩,⟨Z823,Z1868,Z2849,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4019 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,Z930,(R u101 Z1934 101),Z2905⟩,⟨⟨Z285,Z4106,Z285,Z285⟩,Z1196,(R Z2165 u105 105),Z3436⟩,⟨(R (R Z538 u27 27) u43 43),Z1536,(R (R Z2403 u43 43) u63 63),Z3810⟩,⟨Z751,Z1750,Z2680,Z3941⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4037,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1037 u92 92),(R u101 Z1987 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z400,(R Z4124 u43 43),Z400,Z400⟩,Z1225,Z2260,Z3551⟩,⟨(R u91 Z558 91),Z1582,Z2428,Z3864⟩,⟨Z786,Z1801,Z2765,Z3962⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4071,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,Z2029,Z3294⟩,⟨⟨Z471,Z4143,Z471,Z471⟩,(R u91 Z1384 91),Z2332,Z3644⟩,⟨(R Z615 u92 92),Z1606,Z2483,Z3905⟩,⟨Z810,(R Z1843 u44 44),Z2799,(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z178,Z4088,Z178,Z178⟩,(R u21 Z1133 21),Z2055,Z3323⟩,⟨⟨Z498,(R Z4164 u63 63),Z498,Z498⟩,Z1501,Z2365,Z3715⟩,⟨(R Z670 u69 69),(R Z1657 u92 92),Z2630,Z3923⟩,⟨Z830,(R u101 Z1889 101),Z2855,Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4023 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u91 Z967 91),(R u101 Z1939 101),Z2909⟩,⟨⟨Z291,Z4110,Z291,Z291⟩,Z1213,Z2214,Z3488⟩,⟨Z543,Z1541,Z2413,Z3825⟩,⟨Z773,Z1756,Z2689,Z3946⟩⟩,⟨⟨⟨Z87,Z4042,Z87,Z87⟩,(R Z1041 u92 92),(R u101 Z1997 101),(R Z3208 u125 125)⟩,⟨⟨Z404,(R Z4128 u43 43),Z404,Z404⟩,Z1230,(R Z2270 u124 124),Z3570⟩,⟨Z582,(R u91 Z1586 91),Z2437,Z3875⟩,⟨Z791,Z1812,Z2770,Z3968⟩⟩,⟨⟨⟨Z150,Z4075,Z150,Z150⟩,(R u21 Z1083 21),Z2042,Z3304⟩,⟨⟨Z475,(R Z4148 u51 51),Z475,Z475⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2342,Z3658⟩,⟨Z645,(R Z1629 u64 64),Z2487,Z3909⟩,⟨Z815,Z1849,Z2804,Z3987⟩⟩,⟨⟨⟨Z182,Z4092,Z182,Z182⟩,(R u85 Z1158 85),Z2060,Z3331⟩,⟨Z502,Z1511,Z2369,Z3755⟩,⟨Z700,(R u37 (R u1 Z1672 1) 37),(R (R Z2644 u113 113) u123 123),Z3928⟩,⟨Z883,(R u101 Z1895 101),Z2871,(R Z4003 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4027 u20 20) u51 51),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 Z979 91),(R u37 Z1959 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z331,Z4115,Z331,Z331⟩,Z1217,(R Z2221 u123 123),Z3496⟩,⟨Z547,Z1548,Z2417,Z3830⟩,⟨Z778,Z1761,(R Z2699 u124 124),(R Z3951 u43 43)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4046,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1061 85),Z2016,Z3257⟩,⟨⟨(R u65 Z437 65),Z4133,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1300,Z2276,Z3615⟩,⟨(R Z590 u44 44),(R u91 Z1591 91),(R (R Z2460 u44 44) u64 64),Z3879⟩,⟨Z795,Z1817,Z2778,Z3972⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4080,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 Z1107 85),Z2046,(R Z3311 u124 124)⟩,⟨⟨Z486,(R (R Z4153 u51 51) u63 63),Z486,Z486⟩,(R u60 Z1410 60),Z2348,Z3666⟩,⟨Z651,Z1635,Z2560,Z3914⟩,⟨Z819,Z1859,Z2838,Z3991⟩⟩,⟨⟨⟨Z186,Z4096,Z186,Z186⟩,(R u85 Z1168 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3352⟩,⟨Z507,Z1516,Z2373,Z3760⟩,⟨Z720,Z1724,(R u60 Z2658 60),Z3932⟩,⟨(R Z906 u20 20),Z1905,(R Z2884 u64 64),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4015 u63 63),(R u65 Z22 65),(R u65 Z22 65)⟩,Z925,(R u37 Z1913 37),Z2897⟩,⟨⟨Z193,Z4103,Z193,Z193⟩,Z1190,(R u122 Z2157 122),Z3427⟩,⟨Z512,Z1529,Z2382,Z3778⟩,⟨Z745,Z1734,Z2676,Z3938⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4033 u20 20) u63 63),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1021,(R u37 Z1972 37),(R (R u60 (R (R Z3078 u44 44) u58 58) 60) u64 64)⟩,⟨⟨(R Z352 u69 69),Z4120,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1222,Z2254,Z3524⟩,⟨(R u91 Z555 91),Z1561,Z2425,Z3861⟩,⟨Z783,Z1797,(R u101 (R u85 Z2742 85) 101),Z3957⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4068,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1068 85),Z2023,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z462,(R Z4140 u63 63),Z462,Z462⟩,(R (R Z1313 u25 25) u58 58),(R (R Z2325 u105 105) u125 125),Z3632⟩,⟨(R Z612 u92 92),(R u91 Z1598 91),Z2475,(R Z3900 u20 20)⟩,⟨Z806,Z1837,Z2795,Z3977⟩⟩,⟨⟨⟨Z175,Z4085,Z175,Z175⟩,(R u85 Z1112 85),Z2052,Z3319⟩,⟨⟨Z495,(R Z4160 u63 63),Z495,Z495⟩,(R u85 Z1487 85),Z2359,Z3710⟩,⟨(R Z666 u69 69),(R Z1654 u92 92),(R Z2590 u113 113),Z3920⟩,⟨Z824,Z1869,Z2850,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4020 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,Z931,(R u101 Z1936 101),Z2906⟩,⟨⟨Z286,(R Z4107 u51 51),Z286,Z286⟩,Z1197,Z2201,Z3437⟩,⟨Z539,Z1537,(R (R Z2408 u43 43) u63 63),Z3813⟩,⟨Z753,Z1751,Z2683,Z3942⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4038,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1038,(R u101 Z1988 101),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z401,(R Z4125 u43 43),Z401,Z401⟩,Z1226,Z2262,Z3564⟩,⟨Z560,Z1583,Z2430,Z3866⟩,⟨Z787,Z1808,Z2766,(R Z3963 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4072 u51 51),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1077 21),Z2030,Z3298⟩,⟨⟨Z472,Z4144,Z472,Z472⟩,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2335,Z3653⟩,⟨(R Z616 u92 92),Z1620,Z2484,Z3906⟩,⟨Z811,(R Z1844 u44 44),Z2801,(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z179,(R Z4089 u51 51),Z179,Z179⟩,(R u21 Z1144 21),Z2056,Z3325⟩,⟨⟨Z499,(R Z4167 u63 63),Z499,Z499⟩,Z1504,Z2366,Z3745⟩,⟨Z671,(R Z1658 u92 92),Z2639,Z3925⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1890 101),Z2856,Z4000⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4024 u20 20) u43 43),Z35,Z35⟩,(R u91 Z970 91),(R u101 Z1941 101),Z2910⟩,⟨⟨(R Z296 u69 69),Z4112,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1214,(R (R Z2217 u105 105) u123 123),Z3489⟩,⟨(R u91 Z544 91),Z1542,Z2414,Z3827⟩,⟨Z775,Z1758,Z2692,Z3948⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4043 u51 51),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1052 21),(R u101 Z1998 101),Z3245⟩,⟨⟨Z405,(R Z4129 u43 43),Z405,Z405⟩,Z1231,(R Z2273 u124 124),Z3608⟩,⟨(R Z587 u44 44),Z1587,Z2439,Z3876⟩,⟨Z792,Z1813,Z2771,Z3969⟩⟩,⟨⟨⟨Z152,Z4077,Z152,Z152⟩,(R u85 Z1103 85),Z2043,Z3305⟩,⟨⟨Z476,(R Z4149 u51 51),Z476,Z476⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2343,Z3661⟩,⟨Z647,(R Z1631 u64 64),Z2541,Z3910⟩,⟨Z816,Z1851,Z2806,Z3988⟩⟩,⟨⟨⟨Z183,Z4093,Z183,Z183⟩,(R u85 Z1159 85),Z2061,Z3333⟩,⟨Z503,Z1512,Z2370,Z3756⟩,⟨Z703,(R u101 (R u65 Z1692 65) 101),(R Z2645 u123 123),Z3929⟩,⟨Z901,(R u101 Z1896 101),Z2872,(R Z4004 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4028 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z980 91),(R u37 Z1960 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z334,Z4116,Z334,Z334⟩,Z1218,(R (R Z2222 u105 105) u123 123),Z3517⟩,⟨(R u91 Z548 91),Z1550,Z2418,Z3832⟩,⟨Z779,Z1763,Z2700,Z3952⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4049 u63 63),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1062 85),Z2017,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),(R Z4134 u51 51),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1305,(R u37 Z2278 37),Z3616⟩,⟨(R Z591 u44 44),(R u91 Z1592 91),(R (R Z2461 u44 44) u64 64),Z3895⟩,⟨Z796,Z1818,Z2791,Z3973⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4081,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u85 Z1108 85),Z2048,(R Z3312 u124 124)⟩,⟨⟨Z488,Z4154,Z488,Z488⟩,(R u60 Z1413 60),Z2353,Z3668⟩,⟨Z654,Z1640,(R (R Z2562 u49 49) u58 58),Z3916⟩,⟨Z820,Z1865,Z2839,Z3992⟩⟩,⟨⟨⟨Z187,Z4099,Z187,Z187⟩,(R u85 Z1169 85),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3357⟩,⟨Z508,Z1517,Z2375,Z3762⟩,⟨Z721,Z1726,Z2659,(R Z3933 u51 51)⟩,⟨Z920,(R u37 Z1907 37),(R Z2885 u64 64),Z4009⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
