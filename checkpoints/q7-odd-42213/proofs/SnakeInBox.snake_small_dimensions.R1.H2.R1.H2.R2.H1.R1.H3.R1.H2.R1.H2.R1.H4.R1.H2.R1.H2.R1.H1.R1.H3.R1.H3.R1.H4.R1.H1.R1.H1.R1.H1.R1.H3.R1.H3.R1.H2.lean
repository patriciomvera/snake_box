import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2743026 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162479) (lf 155653) (lf 155653)) (lf 127005875314855) (lf 1630403) (lf 1941613)) (node (node (lf 7379454317793297612932) (lf 131951999451166) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 91277957943850287122137102) (lf 15906513101) (lf 843863)) (node (node (lf 99516339626117) (lf 14362001475) (lf 99516339626117) (lf 99516339626117)) (lf 1499191) (lf 1843415) (lf 3293443)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 15504023779) (lf 3424567))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (lf 101716168335525) (lf 12027736546106338197510) (lf 139104127590573)) (node (node (lf 1171471) (lf 1925155) (lf 1171471) (lf 1171471)) (lf 62126769446959) (lf 14966989007) (lf 208915598639164)) (node (node (lf 100615582834835) (lf 1925320) (lf 100615582834835) (lf 100615582834835)) (lf 106115288719529) (lf 14967087323) (lf 3260687)) (node (lf 8191210140627843104918) (lf 9298023808194401632412) (lf 13208364209916567142438) (lf 3522881))) (node (node (node (lf 2617434119) (lf 131951059927056) (lf 2617434119) (lf 2617434119)) (lf 10994736881380318609442) (lf 14027399365) (lf 16040911023)) (node (node (lf 10035389090457605750792) (lf 100067638165556) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 106114751766697) (lf 132505178595529) (lf 17248936127)) (node (node (lf 12416458905) (lf 138553498501216) (lf 12416458905) (lf 12416458905)) (lf 4228358203) (lf 15101305037) (lf 3522845)) (node (lf 1368227) (lf 106115691372719) (lf 66528037642343) (lf 3178833))) (node (node (node (lf 13745036271621) (lf 10469269532) (lf 13745036271621) (lf 13745036271621)) (lf 15906250925) (lf 1925325) (lf 9445818464107210014928)) (node (node (lf 12013707411) (lf 15772074038) (lf 12013707411) (lf 12013707411)) (lf 6863008549520194945170) (lf 1728709) (lf 17249018049)) (node (lf 51129237020685) (lf 68723570860085) (lf 15101321431) (lf 3195179)) (node (lf 125906229502117) (lf 175926223028272) (lf 128108608430249) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (lf 127005875298439) (lf 1459208065340948484) (lf 68727060930637)) (node (node (lf 9887797112474236461060) (lf 12080930868) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040468655) (lf 14832738445) (lf 25233924200)) (node (node (lf 6641530511650192507012) (lf 15436636262) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105015777091735) (lf 1843401) (lf 3416479)) (node (lf 10551960965571011592206) (lf 106115557138589) (lf 1603340847951945796) (lf 3277117))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (lf 101716168319113) (lf 127008023109831) (lf 9298240007368015970476)) (node (node (lf 9961593105864873598982) (lf 16644333688) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 35737416572945) (lf 13893165199) (lf 141304224768221)) (node (node (lf 118209782145171) (lf 123159664394326) (lf 118209782145171) (lf 118209782145171)) (lf 136901614297257) (lf 16846119067) (lf 3277077)) (node (lf 88521357631633) (lf 35738356244535) (lf 131407143526599) (lf 3227973))) (node (node (node (lf 11208302727) (lf 92369177608216) (lf 11208302727) (lf 11208302727)) (lf 1532079) (lf 15638012041) (lf 1974385)) (node (node (lf 6493974569610265067656) (lf 123157382692916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607917) (lf 123709085556881) (lf 16040845503)) (node (node (lf 10404369013426501148690) (lf 131956831289446) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12685107379) (lf 16980353229) (lf 3522847)) (node (lf 29140078370853) (lf 12953575599) (lf 62129454227497) (lf 3293521))) (node (node (node (lf 84122371432583) (lf 13423050780) (lf 84122371432583) (lf 84122371432583)) (lf 12684992653) (lf 1794243) (lf 9445818464106941382832)) (node (node (lf 1220629) (lf 12885450816) (lf 1220629) (lf 1220629)) (lf 169328817643540) (lf 1810581) (lf 141304224751841)) (node (lf 10478164980977407000588) (lf 68723839311925) (lf 14967038159) (lf 3326251)) (node (lf 8412490009117514285188) (lf 141300197728441) (lf 128108474212521) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (lf 22542605918217) (lf 13490495621) (lf 110016824881924623630434348)) (node (node (lf 95117487743109) (lf 1335363) (lf 95117487743109) (lf 95117487743109)) (lf 16040583343) (lf 5436465223) (lf 16980599003)) (node (node (lf 47830433718291) (lf 16644595832) (lf 47830433718291) (lf 47830433718291)) (lf 855785096552530070) (lf 1646745) (lf 3383707)) (node (lf 88521357615255) (lf 139101174472861) (lf 130307497681061) (lf 3244351))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (lf 8560118005452542083208) (lf 8486430125394151096454) (lf 13503521126143666995278)) (node (node (lf 113810124972175) (lf 100066832859176) (lf 113810124972175) (lf 113810124972175)) (lf 91882494582086001678942224) (lf 8781650092566125265038) (lf 139104127525053)) (node (node (lf 118209782145159) (lf 15772336214) (lf 118209782145159) (lf 118209782145159)) (lf 136901614280873) (lf 53332555816989) (lf 3375385)) (node (lf 123708011454621) (lf 35738356146207) (lf 1071984270166999206) (lf 3293511))) (node (node (node (lf 13355835527) (lf 13423018008) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 745549) (lf 13577312605488510992432)) (node (node (lf 7674638256168252850312) (lf 105565330604086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030800529) (lf 8265082710607389065360) (lf 140753462083774)) (node (node (lf 120407060603027) (lf 16643981419) (lf 120407060603027) (lf 120407060603027)) (lf 16845889723) (lf 9298167940976811278492) (lf 3260711)) (node (lf 55528894275589) (lf 12819325087) (lf 136904835916005) (lf 3539287))) (node (node (node (lf 110512261111943) (lf 136349911810076) (lf 110512261111943) (lf 110512261111943)) (lf 1433647) (lf 6241787981) (lf 2056371)) (node (node (lf 29139004497941) (lf 126456722931776) (lf 29139004497941) (lf 29139004497941)) (lf 99517816152213) (lf 6376054807) (lf 9482761497348356702400)) (node (lf 103914654638235) (lf 68723570810925) (lf 1843297) (lf 3211569)) (node (lf 56628003282983) (lf 9445602264933595545776) (lf 8855486620552901755048) (lf 3391845)))) (node (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940892388331929636) (lf 125907840311429) (lf 139104396091597)) (node (node (lf 112710479093893) (lf 14362001443) (lf 112710479093893) (lf 112710479093893)) (lf 35737416622121) (lf 7449731143) (lf 2072701)) (node (node (lf 30238247673863) (lf 15034024032) (lf 30238247673863) (lf 30238247673863)) (lf 106115288719541) (lf 6376104027) (lf 3326221)) (node (lf 122606352326799) (lf 139100905906333) (lf 1044961022799544484) (lf 3408193))) (node (node (node (lf 1105927) (lf 105562780467216) (lf 1105927) (lf 1105927)) (lf 483373) (lf 14027399367) (lf 132507192058031)) (node (node (lf 927837191354310790) (lf 117659019165736) (lf 927837191354310790) (lf 927837191354310790)) (lf 132503030849705) (lf 62128917192781) (lf 1139548160517701820)) (node (node (lf 1261021641035644936) (lf 125359358771296) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 9150418326558640242840) (lf 12839492372788972978204) (lf 3490073)) (node (lf 1335331) (lf 11732412989545260630046) (lf 1908841) (lf 3244363))) (node (node (node (lf 7305658333200028598407) (lf 126454038577176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 90673421238059478307602444) (lf 12175328519692063703106) (lf 132507192107241)) (node (node (lf 1812111379) (lf 117659958689846) (lf 1812111379) (lf 1812111379)) (lf 12550840499) (lf 1794259) (lf 17249050849)) (node (node (lf 981886983952621714) (lf 136355548954736) (lf 981886983952621714) (lf 981886983952621714)) (lf 1548349) (lf 53332690001999) (lf 3457321)) (node (lf 125905692598437) (lf 12819226783) (lf 132506789404873) (lf 3293533))) (node (node (node (lf 110512261111941) (lf 10603749406) (lf 110512261111941) (lf 110512261111941)) (lf 7449485359) (lf 7315497029) (lf 137454121795762)) (node (node (lf 12147925139) (lf 136352327729216) (lf 12147925139) (lf 12147925139)) (lf 846777897163571348) (lf 14430036119) (lf 3227907)) (node (lf 8117288054694580748428) (lf 95509714816837451367415836) (lf 193520556802128) (lf 3424565)) (node (lf 88859811120685952352403462) (lf 9445602263833815416992) (lf 1941739) (lf 3195245))))) (node (node (node (node (node (lf 286725) (lf 3211631) (lf 286725) (lf 286725)) (lf 127004935774343) (lf 1728707) (lf 68727060930661)) (node (node (lf 7379454317793767399558) (lf 136350046027806) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 11879702695) (lf 15906480325) (lf 843831)) (node (node (lf 10537312389) (lf 14362894422) (lf 10537312389) (lf 10537312389)) (lf 34638307581975) (lf 1761481) (lf 3318163)) (node (lf 1302559) (lf 139100906021045) (lf 8634112179769926238370) (lf 3522871))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (lf 101716705222823) (lf 127007486189767) (lf 130307497500845)) (node (node (lf 17043571204103) (lf 1925283) (lf 17043571204103) (lf 17043571204103)) (lf 35737416605737) (lf 16040730831) (lf 1711436585126035516)) (node (node (lf 100615582834823) (lf 16107765872) (lf 100615582834823) (lf 100615582834823)) (lf 106115288719513) (lf 16846135515) (lf 3457297)) (node (lf 8191210140627843104910) (lf 9298010295745849426076) (lf 131407277777095) (lf 3547567))) (node (node (node (lf 4765048839) (lf 136349106503696) (lf 4765048839) (lf 4765048839)) (lf 1433773) (lf 15638012101) (lf 131407143362735)) (node (node (lf 10035389090457605734408) (lf 105565196386356) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 97318390276241) (lf 114912858284177) (lf 17248805055)) (node (node (lf 1269787) (lf 126459138850916) (lf 1269787) (lf 1269787)) (lf 4094124059) (lf 16980386013) (lf 3359007)) (node (lf 1466531) (lf 106115691372703) (lf 62129454243881) (lf 3211601))) (node (node (node (lf 22541666164741) (lf 98966515908636) (lf 22541666164741) (lf 22541666164741)) (lf 12684992677) (lf 1695939) (lf 9445818464107210014896)) (node (node (lf 14161191059) (lf 131953610063926) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 1728661) (lf 17248952513)) (node (lf 51131384569877) (lf 68723570860061) (lf 15101321375) (lf 3244331)) (node (lf 125905692565637) (lf 175926223011888) (lf 136905372803301) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 13758963909) (lf 68726792429645)) (node (node (lf 9887797121270329483268) (lf 12215148598) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226791) (lf 15906480269) (lf 17249018041)) (node (node (lf 1237015) (lf 1925187) (lf 1237015) (lf 1237015)) (lf 105015642841255) (lf 2040033) (lf 3449251)) (node (lf 10551960982613777399830) (lf 139101174472885) (lf 1603340847951945764) (lf 3309885))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (lf 6789194545579406164104) (lf 127007486173319) (lf 9298226494919463764140)) (node (node (lf 87420906365063) (lf 16912449571) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446953) (lf 16040845519) (lf 141304224768189)) (node (node (lf 100615985488007) (lf 125358687682646) (lf 100615985488007) (lf 100615985488007)) (lf 136901614297241) (lf 9224371956933029675162) (lf 3211543)) (node (lf 106113677910173) (lf 35738356244511) (lf 127008828350631) (lf 3293509))) (node (node (node (lf 13355786375) (lf 98966247473176) (lf 13355786375) (lf 13355786375)) (lf 1053944579064430754) (lf 8560226109437932765320) (lf 62129722499121)) (node (node (lf 7674566190327676371080) (lf 131953475846196) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030833297) (lf 132505178579089) (lf 140754267521246)) (node (node (lf 87421711769747) (lf 136354877866086) (lf 87421711769747) (lf 87421711769747)) (lf 12685107355) (lf 14832738461) (lf 3227941)) (node (lf 55528357437477) (lf 12953575583) (lf 66527500738601) (lf 3342673))) (node (node (node (lf 92918464454791) (lf 117658213859356) (lf 92918464454791) (lf 92918464454791)) (lf 15906349229) (lf 1053962173398220994) (lf 9445818463007429755056)) (node (node (lf 15944596496403) (lf 13423345728) (lf 15944596496403) (lf 15944596496403)) (lf 169328347742228) (lf 1613973) (lf 141304224751809)) (node (lf 10478164998020038606868) (lf 35738221912093) (lf 14967038111) (lf 3391789)) (node (lf 8412526040113556504708) (lf 106115557105825) (lf 136905372803241) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (lf 26940786663433) (lf 125907571875973) (lf 139104396091621)) (node (node (lf 112709673787525) (lf 1597603) (lf 112709673787525) (lf 112709673787525)) (lf 16040452239) (lf 6376005711) (lf 16980598971)) (node (node (lf 17044108140551) (lf 16912449603) (lf 17044108140551) (lf 17044108140551)) (lf 828762948696850582) (lf 2039961) (lf 3178761)) (node (lf 122606352326811) (lf 103915996946589) (lf 130307766132901) (lf 3277119))) (node (node (node (lf 13221601413) (lf 86871082516496) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034123400) (lf 8486466157489704943750) (lf 13503516619794991923246)) (node (node (lf 113810124955783) (lf 105564391079976) (lf 113810124955783) (lf 113810124955783)) (lf 91882494649641645491191824) (lf 1712209) (lf 1153060609606910172)) (node (node (lf 7895918115861830975622) (lf 131955757547606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136902151184553) (lf 68725987057741) (lf 3408153)) (node (lf 8264866511433774596240) (lf 11732417495893935570990) (lf 1044962122311188646) (lf 3342663))) (node (node (node (lf 11208417415) (lf 117657945423896) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 745551) (lf 13577312605488510795824)) (node (node (lf 7674638256168252833928) (lf 12214362166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607889) (lf 8855446076609906933904) (lf 137454927200446)) (node (node (lf 120409073885339) (lf 16644923512) (lf 120409073885339) (lf 120409073885339)) (lf 12550824091) (lf 1826911) (lf 3326247)) (node (lf 88255274378863047984037892) (lf 105015642808479) (lf 128108608659657) (lf 3359067))) (node (node (node (lf 92918464454789) (lf 138548935098396) (lf 92918464454789) (lf 92918464454789)) (lf 3288719399) (lf 7315529805) (lf 1859795)) (node (node (lf 29138736029701) (lf 12885778496) (lf 29138736029701) (lf 29138736029701)) (lf 103916265447573) (lf 1540282755446259734) (lf 3162371)) (node (lf 86322065875085) (lf 68723570810909) (lf 53332690051153) (lf 3244337)) (node (lf 30239321546759) (lf 9445602264933595545760) (lf 9150666052578913616040) (lf 3424613)))) (node (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (lf 10920940888539839889416) (lf 15369543813) (lf 139104396091565)) (node (node (lf 112711552966797) (lf 14362632278) (lf 112711552966797) (lf 112711552966797)) (lf 26941189333009) (lf 7449862223) (lf 68726792364093)) (node (node (lf 47830433718279) (lf 15302459492) (lf 47830433718279) (lf 47830433718279)) (lf 101717107974313) (lf 6241869851) (lf 3162383)) (node (lf 87421577519247) (lf 7084401006900703232156) (lf 1062975421309026468) (lf 3440961))) (node (node (node (lf 1006706695) (lf 9664225296) (lf 1006706695) (lf 1006706695)) (lf 385059) (lf 15638012103) (lf 16175194319)) (node (node (lf 44533509398537) (lf 123156577386536) (lf 44533509398537) (lf 44533509398537)) (lf 106114751783057) (lf 53331750395921) (lf 1153060608667254972)) (node (node (lf 153933305790472) (lf 126458870415456) (lf 153933305790472) (lf 153933305790472)) (lf 9150449853405433495704) (lf 16980353243) (lf 3522841)) (node (lf 303139) (lf 106115691405495) (lf 62129454243941) (lf 3260747))) (node (node (node (lf 1122313) (lf 131951596797976) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 1695949) (lf 141303419363565)) (node (node (lf 1812127763) (lf 123157516910646) (lf 1812127763) (lf 1812127763)) (lf 12148170899) (lf 1728659) (lf 17249050817)) (node (node (lf 1286173) (lf 138554572243056) (lf 1286173) (lf 1286173)) (lf 35738222026805) (lf 53332690001951) (lf 3506473)) (node (lf 99517145063557) (lf 7084410014100092207262) (lf 132506789404841) (lf 3162463))) (node (node (node (lf 110512261177481) (lf 13423067166) (lf 110512261177481) (lf 110512261177481)) (lf 4228243495) (lf 7315628109) (lf 991335)) (node (node (lf 10537345173) (lf 138551351017536) (lf 10537345173) (lf 10537345173)) (lf 828761849185206420) (lf 118211661586583) (lf 3252619)) (node (lf 8117414157133615939732) (lf 106115557187765) (lf 15101321377) (lf 3473717)) (node (lf 100617059377319) (lf 565315) (lf 1958123) (lf 3244397))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3285391) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 1859779) (lf 62129722662989)) (node (node (lf 7379454317793767399556) (lf 138549069316126) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 12819243183) (lf 13758931085) (lf 712759)) (node (node (lf 12147990677) (lf 15301640259) (lf 12147990677) (lf 12147990677)) (lf 1396149973036613654) (lf 2040023) (lf 3326211)) (node (lf 52231030431767) (lf 139100906021021) (lf 1876069) (lf 3178813))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (lf 128104984289447) (lf 113812943986823) (lf 139104127393965)) (node (node (lf 9961593097067841052678) (lf 16107044899) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 35737416605713) (lf 14966972615) (lf 1711436585126035516)) (node (node (lf 118209782161559) (lf 16644636792) (lf 118209782161559) (lf 118209782161559)) (lf 136902151184567) (lf 14832853147) (lf 3522833)) (node (lf 8191210140627843072142) (lf 9298023808193998979228) (lf 131407277777063) (lf 3178821))) (node (node (node (lf 9597689991) (lf 138548129792016) (lf 9597689991) (lf 9597689991)) (lf 1532077) (lf 13490495625) (lf 16040714415)) (node (node (lf 97316511015053) (lf 13423247412) (lf 97316511015053) (lf 97316511015053)) (lf 132503030833321) (lf 132505178579145) (lf 16846282975)) (node (node (lf 50029859676187) (lf 136354743648356) (lf 50029859676187) (lf 50029859676187)) (lf 4228341787) (lf 15101304989) (lf 3408159)) (node (lf 1859747) (lf 12953575607) (lf 66527500754985) (lf 3244369))) (node (node (node (lf 22541666230281) (lf 100066027552796) (lf 22541666230281) (lf 22541666230281)) (lf 11611185293) (lf 1794255) (lf 8892402629997261095088)) (node (node (lf 10403111059) (lf 136351656640566) (lf 10403111059) (lf 10403111059)) (lf 33538661720085) (lf 14161584277) (lf 17248821441)) (node (lf 51131384569869) (lf 35738221977645) (lf 14967070935) (lf 3260715)) (node (lf 125906229436549) (lf 106115691389089) (lf 132506789388489) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 125907840344261) (lf 68726792429613)) (node (node (lf 9887797121271134789636) (lf 12885426211) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11745419407) (lf 8707854109071898083468) (lf 140754200363192)) (node (node (lf 17044108140563) (lf 16107044931) (lf 17044108140563) (lf 17044108140563)) (lf 105015642742935) (lf 1843353) (lf 3514795)) (node (lf 10551960982613777399822) (lf 106115557073053) (lf 1603338648727093284) (lf 3162431))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123428) (lf 127008023044231) (lf 1957999)) (node (node (lf 96216999387271) (lf 16912769148) (lf 96216999387271) (lf 96216999387271)) (lf 62125695639569) (lf 14966972559) (lf 139105067180253)) (node (node (lf 118208171532423) (lf 126458199326806) (lf 118208171532423) (lf 118208171532423)) (lf 106115288703145) (lf 1810525) (lf 3277079)) (node (lf 106113677910161) (lf 35738356211759) (lf 131407143297191) (lf 3342661))) (node (node (node (lf 10134610055) (lf 100065759117336) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 647245) (lf 62129454063665)) (node (node (lf 7674638247921714299016) (lf 136351522422836) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751733905) (lf 132505178546321) (lf 140754267521214)) (node (node (lf 102815008792731) (lf 138553901154406) (lf 102815008792731) (lf 102815008792731)) (lf 16845873339) (lf 16980353181) (lf 3162407)) (node (lf 55528894308389) (lf 105015911309471) (lf 66528037642281) (lf 3359063))) (node (node (node (lf 110510650499207) (lf 123155772080156) (lf 110510650499207) (lf 110510650499207)) (lf 15906218125) (lf 1679437) (lf 2056419)) (node (node (lf 29138736029715) (lf 117660629778496) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136010772) (lf 120960373522580) (lf 141304224686273)) (node (lf 10478164998020038557708) (lf 68723839311917) (lf 14966972575) (lf 3440943)) (node (lf 1368103) (lf 106115288670369) (lf 132506789159081) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (lf 26940786647049) (lf 15369609413) (lf 132507057823949)) (node (node (lf 95118293082253) (lf 1638435) (lf 95118293082253) (lf 95118293082253)) (lf 8781505959783715618958) (lf 7449747535) (lf 2056411)) (node (node (lf 30238650343447) (lf 16913031292) (lf 30238650343447) (lf 30238650343447)) (lf 855785096552431766) (lf 16711950537) (lf 3293449)) (node (lf 88521357582479) (lf 139100905971885) (lf 1062977070778040516) (lf 3350935))) (node (node (node (lf 11074183301) (lf 92368640737296) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034107016) (lf 13490512069) (lf 16175194343)) (node (node (lf 927837190414786694) (lf 13087604776) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751783081) (lf 62128917192783) (lf 1153060609606910140)) (node (node (lf 1253401) (lf 136353804124246) (lf 1253401) (lf 1253401)) (lf 136901614182553) (lf 53332555702301) (lf 3424537)) (node (lf 8265006124671624773784) (lf 11732417495893935570974) (lf 1071984270166769830) (lf 3162443))) (node (node (node (lf 13355901063) (lf 123155503644696) (lf 13355901063) (lf 13355901063)) (lf 4094009381) (lf 876623) (lf 13577312605488242360368)) (node (node (lf 1204243) (lf 13087719478) (lf 1204243) (lf 1204243)) (lf 8855301943827497320616) (lf 8855446076609772716176) (lf 17249050873)) (node (node (lf 981871590655615122) (lf 16912449643) (lf 981871590655615122) (lf 981871590655615122)) (lf 16845856923) (lf 53332690034775) (lf 3408169)) (node (lf 99517413531813) (lf 12819292335) (lf 128108608659625) (lf 3244381))) (node (node (node (lf 110510650499205) (lf 100066161770526) (lf 110510650499205) (lf 110510650499205)) (lf 4228259887) (lf 5436448781) (lf 1859763)) (node (node (lf 10182836931262867980292) (lf 15772155968) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 101716973625493) (lf 14967038151) (lf 3187075)) (node (lf 103914654638229) (lf 68723570745373) (lf 193520556818524) (lf 3309873)) (node (lf 56628540153895) (lf 9445602264933595480224) (lf 893035) (lf 3359079)))) (node (node (node (node (lf 872488965) (lf 3506553) (lf 872488965) (lf 872488965)) (lf 10920940892388331929608) (lf 8412634141899923931268) (lf 132507057627309)) (node (node (lf 918828891648401540) (lf 15301640227) (lf 918828891648401540) (lf 918828891648401540)) (lf 62125695688745) (lf 6375989263) (lf 208915598770268)) (node (node (lf 47832447000599) (lf 15436677222) (lf 47832447000599) (lf 47832447000599)) (lf 101717107974297) (lf 6376087579) (lf 3211535)) (node (lf 122606218076311) (lf 9298023808194401697964) (lf 1062977070777794724) (lf 3473729))) (node (node (node (lf 1543577607) (lf 13422952464) (lf 1543577607) (lf 1543577607)) (lf 483375) (lf 13490512009) (lf 16175194287)) (node (node (lf 10035244958226898321416) (lf 131952670539816) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 132504104607919) (lf 62128917192721) (lf 17249034431)) (node (node (lf 153933305774088) (lf 131956428636256) (lf 153933305774088) (lf 153933305774088)) (lf 9150449853405299277976) (lf 14832853149) (lf 3277083)) (node (lf 319523) (lf 106115691405471) (lf 66527500755045) (lf 3293515))) (node (node (node (lf 13745036271623) (lf 136349643374616) (lf 13745036271623) (lf 13745036271623)) (lf 12685025453) (lf 1679555) (lf 132507192107185)) (node (node (lf 10134659219) (lf 125356540198966) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 14698569875) (lf 17249018097)) (node (node (lf 51131384569883) (lf 138555109113976) (lf 51131384569883) (lf 51131384569883)) (lf 35738222026781) (lf 53332689936415) (lf 3522857)) (node (lf 125906229469349) (lf 1581121) (lf 136904835915977) (lf 3211615))) (node (node (node (lf 6198790635083801870468) (lf 117658348077086) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449468967) (lf 14027432133) (lf 991319)) (node (node (lf 99516071190661) (lf 1638467) (lf 99516071190661) (lf 99516071190661)) (lf 846776247694688404) (lf 122609976533143) (lf 3260675)) (node (lf 8117414157133615939724) (lf 106115557187741) (lf 17248821457) (lf 3506485)) (node (lf 127005338443943) (lf 581699) (lf 1925347) (lf 3309933))))) (node (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (lf 127005338427527) (lf 1613893) (lf 62129722662957)) (node (node (lf 1155085) (lf 11275624488) (lf 1155085) (lf 1155085)) (lf 11879702671) (lf 15906611405) (lf 2039929)) (node (node (lf 12147925125) (lf 15435874371) (lf 12147925125) (lf 12147925125)) (lf 105015777091751) (lf 1761433) (lf 3350935)) (node (lf 10551816850382935736334) (lf 106115557138605) (lf 59930430971941) (lf 3195197))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (lf 101716168335497) (lf 127007083520135) (lf 8855504637150434525356)) (node (node (lf 9961593105863934074886) (lf 16643981347) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62126769446957) (lf 16040714439) (lf 1711436585126035516)) (node (node (lf 100615985488019) (lf 16913072252) (lf 100615985488019) (lf 100615985488019)) (lf 101717107875993) (lf 14967070931) (lf 3178773)) (node (lf 8191210140077751713934) (lf 1564735) (lf 128108608413863) (lf 3195205))) (node (node (node (lf 10134560903) (lf 85772107743256) (lf 10134560903) (lf 10134560903)) (lf 1925293) (lf 14027399305) (lf 8855513644349823500462)) (node (node (lf 114909770817679) (lf 117659824472116) (lf 114909770817679) (lf 114909770817679)) (lf 106114751766673) (lf 114912724066449) (lf 16846282943)) (node (node (lf 10404369013426366930962) (lf 138553766936676) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12819341499) (lf 139103322218653) (lf 3440927)) (node (lf 1351717) (lf 106115691307167) (lf 66528037642341) (lf 3260753))) (node (node (node (lf 9740061023700435124228) (lf 105563585773596) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906218149) (lf 1925327) (lf 9445818464107209818288)) (node (node (lf 7748434236364146507923) (lf 138550679928886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 169328817643556) (lf 1810629) (lf 141304224751857)) (node (lf 10478020865789331144716) (lf 35738221977629) (lf 14967070879) (lf 3309867)) (node (lf 6641602578041397330052) (lf 106115557171377) (lf 132506789388457) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 15369576645) (lf 110016382146554406048989228)) (node (node (lf 86321394720901) (lf 12886237248) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 1695823) (lf 2072827)) (node (node (lf 30238247673875) (lf 16643981379) (lf 30238247673875) (lf 30238247673875)) (lf 855785096552530086) (lf 2040009) (lf 3547567)) (node (lf 10551960982613777367054) (lf 139101174472877) (lf 13134568226422339960868) (lf 3211583))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (lf 8560081976655523119240) (lf 7896134315035445444742) (lf 62129856897071)) (node (node (lf 96217938927759) (lf 98967321215016) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446929) (lf 16040714383) (lf 141304224653533)) (node (node (lf 118209782210711) (lf 14362173526) (lf 118209782210711) (lf 118209782210711)) (lf 136902151184565) (lf 68725987057755) (lf 3293463)) (node (lf 106113677893777) (lf 35738356211743) (lf 1071984270166999238) (lf 3227975))) (node (node (node (lf 11208351879) (lf 105563317338136) (lf 11208351879) (lf 11208351879)) (lf 3288703013) (lf 630851) (lf 13577312605488510992464)) (node (node (lf 7674638256168252850316) (lf 138550545711156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607913) (lf 8855446076609906966728) (lf 140754267390142)) (node (node (lf 120407194837147) (lf 16107044971) (lf 120407194837147) (lf 120407194837147)) (lf 12819325107) (lf 139103053652125) (lf 3227943)) (node (lf 55528088969221) (lf 12819325111) (lf 132506789404901) (lf 3408215))) (node (node (node (lf 92919001325703) (lf 10469859356) (lf 92919001325703) (lf 92919001325703)) (lf 8707709976289488437388) (lf 5436448837) (lf 2056403)) (node (node (lf 15944596496389) (lf 123158187999296) (lf 15944596496389) (lf 15944596496389)) (lf 101716973740197) (lf 1761367) (lf 141303956250817)) (node (lf 88521223397525) (lf 68723839311901) (lf 8265145767599913156766) (lf 3178801)) (node (lf 30239724216359) (lf 7121298999747529801888) (lf 9150666052579048063144) (lf 3539297)))) (node (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (lf 10920688686960707141640) (lf 13758931077) (lf 132507057823917)) (node (node (lf 112710479126669) (lf 1638563) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 5436465167) (lf 2056379)) (node (node (lf 47830836387863) (lf 14362935382) (lf 47830836387863) (lf 47830836387863)) (lf 855784546461073558) (lf 1117015867253129368) (lf 3195149)) (node (lf 122606352326807) (lf 139100905971869) (lf 1062977070778040484) (lf 3375425))) (node (node (node (lf 13221798021) (lf 100065222246416) (lf 13221798021) (lf 13221798021)) (lf 385069) (lf 110514274869385) (lf 132507192058063)) (node (node (lf 927837191354318991) (lf 13423149096) (lf 927837191354318991) (lf 927837191354318991)) (lf 97318524493969) (lf 53331750412305) (lf 1153060609606779068)) (node (node (lf 153933305790484) (lf 138552827412566) (lf 153933305790484) (lf 153933305790484)) (lf 7084382990303170461848) (lf 68725987057693) (lf 3473689)) (node (lf 8265006124671490523280) (lf 11732417495893667069982) (lf 1071983720075411622) (lf 3195211))) (node (node (node (lf 13356032135) (lf 125354526933016) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 745539) (lf 13577312604388730732592)) (node (node (lf 1543675923) (lf 13423263798) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 1761491) (lf 17249050865)) (node (node (lf 981886983952629915) (lf 16913358972) (lf 981886983952629915) (lf 981886983952629915)) (lf 9224227824150620029082) (lf 53332690034719) (lf 3424553)) (node (lf 95119098552453) (lf 12819292319) (lf 136905372803303) (lf 3277149))) (node (node (node (lf 92919001325701) (lf 105563719991326) (lf 92919001325701) (lf 92919001325701)) (lf 3288719375) (lf 6241755205) (lf 1728691)) (node (node (lf 10537312403) (lf 131954281152576) (lf 10537312403) (lf 10537312403)) (lf 846777897163571364) (lf 14967038103) (lf 3195139)) (node (lf 103914386137229) (lf 95507501207548606221221916) (lf 193520556818512) (lf 3391797)) (node (lf 56627600613383) (lf 9445602264933327044768) (lf 909419) (lf 3178861)))) (node (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (lf 10920940892388331913224) (lf 1630279) (lf 139104127590605)) (node (node (lf 918828892453707908) (lf 15436374118) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416622097) (lf 14027448519) (lf 208915598770236)) (node (node (lf 84023517546408279781031942) (lf 1638507) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 136901614297269) (lf 1558297154291458074) (lf 3244303)) (node (lf 7010483411371519295630) (lf 9298023808194401697948) (lf 1892455) (lf 3506497))) (node (node (node (lf 4764803079) (lf 117657408552976) (lf 4764803079) (lf 4764803079)) (lf 876591) (lf 128106595147913) (lf 16040911055)) (node (node (lf 10035389073414974177288) (lf 136350717116456) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 132503030849681) (lf 12396716465226540220432) (lf 17248936159)) (node (node (lf 10805780631) (lf 136354475212896) (lf 10805780631) (lf 10805780631)) (lf 1531963) (lf 139103053766813) (lf 3490077)) (node (lf 1351843) (lf 12953575611) (lf 57731273498665) (lf 3342667))) (node (node (node (lf 22541666164743) (lf 138548666662936) (lf 22541666164743) (lf 22541666164743)) (lf 11879686285) (lf 1794253) (lf 141303419347177)) (node (node (lf 10403094675) (lf 126456051843126) (lf 10403094675) (lf 10403094675)) (lf 12282388627) (lf 1810643) (lf 17249018081)) (node (lf 33537050976269) (lf 68723839311931) (lf 12913148743045081579550) (lf 3162411)) (node (lf 125905424130181) (lf 175926223028284) (lf 136904835915945) (lf 3293535))) (node (node (node (lf 7379382255801213173892) (lf 126454441230366) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449600047) (lf 14832771277) (lf 991287)) (node (node (lf 12147957909) (lf 1638595) (lf 12147957909) (lf 12147957909)) (lf 846777897163456660) (lf 999917328870719638) (lf 3285391)) (node (lf 8117414155484147122316) (lf 139101174472891) (lf 15101206689) (lf 3522869)) (node (lf 100616656707719) (lf 1614019) (lf 2056427) (lf 3342701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9c35c854d10e1 0x13642b7495f86b2 0x1f9e40c87e692c3 0xb5c18849638e6a) (w 0x4040ed82fe92cb 0xefc1e4824a8203 0x1fc641487f0877f 0x1cc438887cd09e5)) (q (w 0x25a62ad813b12cf 0x13ca4b5c4850139 0x20c43e6496d8ab6 0x25c6414882692df) (w 0x15d434e89738fca 0x25de305853312eb 0x25e602f80630009 0x5624bdc6750b61))) (q (q (w 0x25f60bc81810696 0xbe24bfc68f0d65 0xba24c0c2fd0452 0x45c4b6498381e2) (w 0x1d46402875092db 0xf1e1de83c70495 0x23344c2c50f1189 0x262628788ea930f)) (q (w 0x1444492498b91f2 0x143c428498d8a26 0x26344c8c85d131f 0x1a3c36d86b6931b) (w 0x265641487989327 0x265e37086d511f5 0x1ada4ccc8230f6d 0xe2c4c9499b8d1e)))) (q (q (q (w 0x267e41887e2933b 0x23e23bcc8190ef1 0x265e4cb895d0db6 0x1a3c1e286350d99) (w 0x21d443f88851102 0x26861eb831490ff 0x1f324d1c3d70621 0x8042d9499f933e)) (q (w 0x1fae3f687ea934b 0x26a62bb89a78f3e 0x1ad24d5c9950eed 0x1bfc39049ad8d1e) (w 0x1c8636c899a8dff 0x92a4d7c5bd1271 0x3fc43149b183aa 0x26d6160824a9367))) (q (q (w 0x26de29686010d71 0x1cba4dcc6130d75 0x1c3439f47038e06 0x1d9c3f087bc8e1b) (w 0x92a397c24108b2 0x26ee2fd873f8c7a 0x26f607c82db05f1 0x1ada4dfc0f90031)) (q (w 0x5a40b3852d06b2 0x904383876882cf 0x2706349824a8ed3 0x1dda07dc0fb1365) (w 0x244400c49b39052 0x1fb43be49119152 0x271610085b49387 0x92a4e3c1fb0629))))) (q (q (q (q (w 0x26ac1f143cf879e 0x272e36a868c9393 0x27360df81c10461 0x1e6c40bc819102d) (w 0x1fd641887f4939f 0x9024e8c6770625 0x150c39047678ece 0x13740a8852a93a7)) (q (w 0x5b629b816c82a3 0x7040e183131115 0x10a4211891689bb 0x1de63bc882a93ab) (w 0x14dc1b986a105d2 0x206441549d781e2 0x26fe08389be93b3 0x73415589c905d9))) (q (q (w 0x277629b86a093b7 0x209a4efc5971255 0x20a43aa4995932a 0x172417382190eee) (w 0xb9a4f0c1cd0556 0x20643cd49e38ef2 0x103c2cc49e58eae 0x27a634786ca93cf)) (q (w 0x1be23c0c8190f01 0x143b189eb9022 0x1664133862893db 0x99c11a49ef8b2a) (w 0x92a4f8c62904c2 0x20643ab49f3872a 0x864404c80913eb 0xe0e1c189f293ef)))) (q (q (q (w 0x116400289eb0f71 0x1af635e831093d7 0x27ce38488270d41 0x15e44fcc9730d41) (w 0x26c64d882fa93f7 0x1a7a4fec41b13dd 0xbea4ffc709104e 0xb641254a0185ae)) (q (w 0x281630f85949407 0x92a503c61f0b2d 0x1c121ccc3850732 0xb6c07347058e0e) (w 0x282616e86788e0f 0x1724505c1cd0431 0x283e16e824a941b 0xfca4b9c9730af1))) (q (q (w 0x269c1ef4a118776 0x180c4714a138aea 0x26ac1ef48dd91ba 0x11aa50ac2e91357) (w 0x19a4331849f0c3a 0x27e42ba4a178802 0x19a4130866093f3 0x286e4cf85749433)) (q (w 0x82c50ec33307b5 0x1b4434b828b060e 0x143c21784a50d96 0x15c0e084010d1a) (w 0x288627a86d0943f 0x1a7c300860313bd 0xf7c3cc8709104e 0xcc411088c706d2)))))) (q (q (q (q (q (w 0xc1c1e5820b11da 0x129436883a70516 0x287c346850f085e 0x15c0e084010a0a) (w 0x165c34288dc93bf 0x1c24413869f0c02 0x23761b483df0f32 0x230646e86851181)) (q (w 0x884460868511a1 0xc1c1e5820b0662 0x129436883a70516 0x15c0e08401085e) (w 0x1a344ef84ef0c92 0x169c2d685ab0a1e 0x129434a856e9183 0x258250fc6d10d9a))) (q (q (w 0xd3c3658679094a 0x82c19983db06a2 0x1a3450f828b060e 0x15c44ef84ef1182) (w 0x16b42d380570382 0xd3c33c43518b56 0x1a34145833307b6 0x1b2c252856f0a4e)) (q (w 0x15c0e0828b0416 0x1a5c50e868c869f 0x704145820b069e 0x2374465434f80ae) (w 0x8841118a1711ee 0x1a54125868d0662 0x15c0e0820b0bfe 0x149e287842e8447)))) (q (q (q (w 0x88c36588c1894a 0xa2c1a783cb07a2 0x15c2b88401074e 0x2304368422389de) (w 0x15c2008223069f 0x10041a7422389de 0xd3c183868c869f 0x169c02b84ef0446)) (q (w 0x88e1a885ab0b5a 0xa0c1a7c6970495 0x12943348a190d96 0x24cc287842f093e) (w 0xd4411185051262 0x169c02b81c10802 0x265434f42238b5a 0x23061b483e306a3))) (q (q (w 0x25a246ec50f11ad 0x1c3c39d4961822e 0x1bec37c80048e77 0x19a4240862a92d3) (w 0x5340d0462b8cc6 0x246c301892293bf 0x287e032813a943b 0xbda511c10b026d)) (q (w 0x1f9c3ab4a2585ae 0x1d76387875c8fcf 0x623c1c70f0f05 0xbe40808a2785b6) (w 0x28a60fe824a8203 0x1dfa515c14d02f9 0x27b4120477f8e1e 0x28b618f8a0093db))))) (q (q (q (q (w 0x11623b1c7630481 0xdec12547b98f72 0xe4c1c0824a945f 0x40619881010703) (w 0xbfc17c81db144d 0x19c41a689b08727 0x203440549b18bfe 0x195c3f4c7e91017)) (q (w 0x53c2954a278af2 0x4f2518c6950ace 0x20a43994a3380b6 0xaac5064a358eee) (w 0x22dc49188c51236 0x195c387880e946f 0xd417c470f8f42 0x28ee13182f89473))) (q (q (w 0x20f2137c09504dd 0xc7c5124a3d897a 0x1bec37c8978947f 0x1bee31085968df3) (w 0x1bce37a86f30009 0x1cdc37ac80d0eb1 0xd3e2ff834e8eb3 0x25e634a85670da5)) (q (w 0x4060e081010415 0x1cd2520c1190275 0x290e3cd87359032 0x291e1f08a45826e) (w 0x1b32524c2dd06ad 0x10042934a4b8d1e 0xbaa526c5050a4f 0x12944f44a4f946a)))) (q (q (q (w 0x16b402b85050a4e 0x1c243bb82e894a3 0x2942529c7e50eef 0xbc00c4a518daa) (w 0x8d433b82db09da 0xe4c0ea825d05f6 0x136c00c4a55937e 0x26fc17d867903b6)) (q (w 0x4042a88a551406 0x10bc22d846508ce 0xe4c4d885050a1e 0x169c10081fd0662) (w 0x70402b89bf0b56 0xd1c36941018802 0x16621a6c24b069a 0x1a1448b43938836))) (q (q (w 0x81446b850f1363 0x4ea501c5050a1e 0x295e1f18a559486 0xd3252cc9e5042d) (w 0x143c2178467094a 0x28b417c82630a0a 0x280c105831f05ae 0x15c420089bf0202)) (q (w 0x29442d680570382 0xd361eb86d28203 0x149a501c0f30279 0x52c0bd4a2d80ae) (w 0x297621188d694b7 0x297452fc5051459 0x297c34289d494bb 0x270c17449d594ba))))))) (q (q (q (q (q (q (w 0x297609b89c38e72 0x14144764a618216 0x137c33c4a638d0a 0x13cc4cf857689bf) (w 0x299e370898894cb 0x249a534c9f30e65 0x29ae52f8a510846 0x298435ec6710d79)) (q (w 0x299c53583690d16 0x21a2530c98f13aa 0x99413180e502fe 0x100420d85970032) (w 0x13b4300834f143a 0x1a7c29686dd0cde 0x25b448b4a6d8d42 0x27f451b4a6f90f6))) (q (q (w 0x29bc09380190dba 0x1c4438487cd0eaa 0x10045368825104e 0x1c262ff8369083e) (w 0x3a4384868b0d79 0x28b422d842314c2 0x169c02b81ed0382 0x8040808a510b56)) (q (w 0x29ac4c789d5040a 0x28da384c50514ce 0x138438589ef0eae 0xc2c1ef86790f36) (w 0xc2e0f686d3074e 0x1c2e09d810b0349 0x20a435e87331445 0x14dc35088270d16)))) (q (q (q (w 0x1b74185870901e2 0x29442d685ab0b4e 0x129422d84670202 0xda44ea898f0846) (w 0xb7c33c430b94d6 0x52c073446789b6 0x136c16f80e781ee 0x40418588c48d7b)) (q (w 0x2752080ca670846 0x239a080c1010402 0x1b42185c9370d0a 0x88c346830b060e) (w 0x169c25284290202 0x15c5268a510b5a 0x88e3be82e88203 0x19a2080c5130201))) (q (q (w 0x26ac173430b8dce 0x1c461b989f88e13 0x19e23abc6030d39 0x1f721a9c35506a6) (w 0xd562af84591332 0x2d21a5c34b0739 0xaa41f140b5851a 0x1f361b98866873b)) (q (w 0x28ba3eec36913c1 0x9141d24825870e 0x188c2ca439f873e 0x250449e87dd1272) (w 0x286445d88c911de 0x10bc21c84350a2a 0x1a541a784a508d6 0x288436686d10bfe))))) (q (q (q (q (w 0xc94183831f1496 0x7b44ea8201040a 0x169c02b84010382 0x1a3408085ad0b56) (w 0xc7c34643a58b4e 0x16ae415869e8a2b 0x24622ffc8090439 0x4041d286df0846)) (q (w 0x29141f143a594be 0x19a424086628fbb 0xa3614680b8904f 0xfdc1f982bb1049) (w 0x22ee05780d09057 0x1744464c5810b65 0x2400381329273 0x26ae320824a9333))) (q (q (w 0x28fa4eac9d90fe5 0x20f24ecc2d71472 0x255c41249e180ca 0xe3412549578716) (w 0x158c367437d86fa 0x1e9e41187a69443 0x15c1894a2d8f86 0xd44884a2f80aa)) (q (w 0xb5c17c8a2501ba 0x28e61328180946f 0x16c24dfc401137d 0xa2c1064a458b02) (w 0x294633b89d10622 0xdf252fc2bd07ed 0x29861fb83f90782 0xaf4125837d1421)))) (q (q (q (w 0x1fca508ca610592 0x180c34f47f39032 0x1b342d2830e9033 0x27543524a67878a) (w 0x7b408583128d4b 0x29ae14183f693ab 0x29b61c38825078e 0xfcc1fc82c7078d)) (q (w 0xaec057829494df 0xe1c4128a6d078e 0xb241254a6d94de 0xfcc1fc83bb0782) (w 0x29ce102830e94e3 0xd5a53ac3bb0495 0xf141874a77829a 0xac01682fe94f3))) (q (q (w 0x29f60a6817a94f7 0x82a2e2c5c51239 0x82e145830d00a6 0x1b3253fc6130d69) (w 0x19d417b4a818cda 0x2a1633a82fa9507 0x12144c2890d99 0x9842cd47058e0a)) (q (w 0xf04535830e950f 0x2a26104831294d7 0xf3a545c0ab01a1 0x71c17d43cf87aa) (w 0x2a3e0f282fa951b 0xf54366828f061d 0xa2c1894a918d1e 0xbea145c2d712ca)))))) (q (q (q (q (q (w 0x18b43694a3b9476 0xaac15488409527 0x2a5e3018350952b 0xb523d0c7a30f41) (w 0xf144b24a9984b6 0x12c605884b092cb 0x2a4616b8a910705 0x20f254dc34f0d99)) (q (w 0x92a54ec923055a 0xe8a54fc38f06fe 0x252a1d1c2430492 0x19c43664aa18b86) (w 0x2a962c085ae9547 0xf823a4c7a30e91 0x18f41a74aa7939e 0x21a2554c6d10d9e))) (q (q (w 0x248a555c92706de 0xb241fc4aad8b9a 0xf443674aaf870e 0x7a2558c34f0496) (w 0x25aa559c03104ca 0x13c146496b8066 0x13e02780b4851b 0x2aca05ac1c10415)) (q (w 0x70c170420b837e 0x10ce200843285c3 0x10c2323c5fb0c8d 0x10142c144318802) (w 0x10be200842e8b07 0x83220ec3ff0839 0x17e4313420d8382 0x18a62fc86288c4f)))) (q (q (q (w 0x79a0f4c1bf03d1 0x6fc0f541e7837e 0x259618c896483d7 0x183a308c5f50c21) (w 0x6f40fc460f8bea 0x10861fe842083f3 0x18ca204c3fb0811 0x17dc31846338bee)) (q (w 0x74e0dd81d28c63 0x285a4ecc31f13b1 0x17e44f84247848e 0x27c60d68a6e8bf3) (w 0x29b2388c5370e21 0x1c040024a17835a 0x1bde37b80048e03 0x902002c6fd0009))) (q (q (w 0x1d8412046fd8ebe 0x9063b282408ebf 0xa0212cc76b04b1 0x1ed422c42818eda) (w 0x1d963db84588ec3 0x11623b5c7bb08b1 0x1efc22c476d8f7a 0x147e3e9851e88b3)) (q (w 0x147a3a1c8310e85 0x20a412c451f9062 0x1c8e406872284b3 0x1d0239cc7ed0e71) (w 0x1e8c39247418f46 0x1e36410878c8e4b 0x1d3238dc8210e35 0x20843ed474d9042))))) (q (q (q (q (w 0x1ed641088008f47 0x1d8237ec8210df9 0x208c38b47619042 0x1e1e41187868e2f) (w 0x1bda3dbc8230ff1 0x208c3af46f79046 0x1d9641187648ebf 0x1d3a3a5c8110e95)) (q (w 0x20443d4474f9022 0x1ebe40887ae8f53 0x123ddc8050f8d 0x20141204005900a) (w 0x1dae402876a8483 0x1eaa38ac7e10e29 0x1f843d847ab8fc2 0x1ef63f087c88f63))) (q (q (w 0x1f7a3dfc7e10fb1 0x1f8438047c78fc2 0x1db63f0876c8e03 0x1c623a9c7950ea5) (w 0x118c00c47198f2a 0x100e201801888c7 0x621ffc3ff0031 0x101400c44018802)) (q (w 0x117622e8018880b 0x62234c4690031 0x23fc00c4795916a 0x1f4e48a80188f93) (w 0x623ecc9030031 0x242400c47db91aa 0x5e00b846a8033 0x11aa3efc89308d5)))) (q (q (q (w 0x4c235400d801a 0x11ae45187de8027 0x10122c1c1c50b05 0x221c3ca4405838a) (w 0x1f2644b87c88f2b 0x1f623e9c8ad0fa5 0x222c3ed47d99136 0x6644f80188fb7)) (q (w 0xb9a3efc1cd05d5 0xda443947e1839a 0x172c48d47ed86ce 0x20064d987e08ff3) (w 0x3400980171221 0x1fc42c5480592a6 0x180c4f1869e901b 0x9ac35b4811839a))) (q (q (w 0xbe2411c6271043 0x19c434b8a3b0742 0x20a61e783108743 0x1cba418c9cf07bd) (w 0x16342fa825308f2 0xa441ed44798b16 0xf6e34789e90d9e 0x246a439c1db05f5)) (q (w 0xdbc43148938b8e 0x208c359486386d2 0x227e20385889047 0x228e31a82010b61) (w 0x195a45ac5e70b02 0x19425e821f1012 0x272417348d5855a 0xaec1638a7491ff)))))))) (q (q (q (q (q (q (q (w 0xfda481c3f907e6 0x101c27649098782 0x245601a82f6880f 0x272624382670c4d) (w 0x1aec35b82611381 0x7c40fb89ec9383 0x27b634786ce83ef 0x29b616382bb0495)) (q (w 0x1162537c05b01a5 0x1ae253ac4b50972 0x25c17e86270ce2 0x2ace0c0820b012a) (w 0x4f255ac6050c9d 0x26dc32b4ab781de 0x155c2ba49b78af2 0xde41dc85311573))) (q (q (w 0x1d7c53a87850f1e 0x2aee1a087690dfa 0x87255ec2d914ed 0x1b2a181c13b0606) (w 0x19442ba862d0aa6 0x26b435b86010a5a 0x29bc09d4abf8d1e 0xf8a537c1150966)) (q (w 0x17dc3284ac18556 0x6ec10c4ac38bea 0x1cec4074ac5837a 0x23844458a6c958f) (w 0x1cec1814ac9906e 0x1439643038eba 0x6bc432472d823e 0x4643824acb906e)))) (q (q (q (w 0x4bc1e18310959b 0x1d8a567c2d70632 0x17244a24ad183de 0x275409b4ad38b9a) (w 0x18044d649d58432 0x2b561fd89050b12 0xed61da823d076d 0xede1e283cb10e9)) (q (w 0x289256bc10d026d 0x121c3134ad98632 0x15944024adb8d6a 0x2b7652589ed0956) (w 0x2b7e1bc82410f11 0x13b4559826d12d5 0x153408286b90302 0x60410582fc92d7))) (q (q (w 0x25aa559c54d020a 0x1ca24b5cab30ce2 0x45409d4ab3800a 0x162c0e7840895c3) (w 0x3a44ea4ae38b12 0x275651282f9038e 0x2afa572c2d70632 0x202c40e87eb0db6)) (q (w 0x2afe56986891036 0x219a573c0eb02d1 0x107241cc8390352 0x140c4344ae9806e) (w 0x192426b896b15d7 0x140c475496b841e 0x43c075813695db 0xc0c37c876295df))))) (q (q (q (q (w 0xdac1f083a9075a 0x1d7456287a107c6 0x207c576873b15de 0x13fc2d485828607) (w 0x235c16b812f0cf2 0xe9c36985fb0a06 0x15ac37ccaed07c2 0xc0c26b881f0f42)) (q (w 0x2b4c40d880b1586 0x2bce281887a95e3 0x1a641718abb0762 0x2bd64db8ac3158a) (w 0x2bb41f1836b07c2 0x1e844b5830315e2 0x2afc561881f0eba 0x202c40e87eb0d1e))) (q (q (w 0xc0e56986891036 0x19444b5c25715bd 0xeb41d386d30c5a 0x20e41f083e30752) (w 0x2ba21d4cac30ad6 0x13b417f85030906 0x6d42a681050d72 0xb8c180833b0752)) (q (w 0xea634784d70d32 0x180435c854d15d5 0xe9c369862d0ca2 0x1a3c2b5883907c2) (w 0x120c1268626875b 0xf8c35c84ed15ea 0x2bb42a6810507c2 0x4d41d483ad036a)))) (q (q (q (w 0x2b14324820f0ae2 0x1a3c4db84bd09ae 0x19fc37c43a995a6 0xea40ad81b50ad6) (w 0x4d455f868f0606 0x20743f587a10ae2 0x206c405881f0eba 0xc0e26b8ad30d12)) (q (w 0x23f21d4c67f11a5 0xc0e18183ad8a06 0x207c3ae873b13a9 0x19fc46c82d70d12) (w 0x1ae237cc30315a6 0x71c30082fd09d2 0x9ec13f82190ca2 0x95c12a858a9073))) (q (q (w 0x1a3c4db88391576 0xc6447683e107c6 0x19fc46c82d70df2 0x2b0c18189011256) (w 0x1fc43f5880b158a 0x207440d87a10eba 0xb8c344881f102a 0x1ada12ac69915a6)) (q (w 0x26b456e8303890e 0x14ec40246f98d1e 0x1a3c4d686b7090e 0x26de28189249073) (w 0x95612a89d5926a 0x1e841f18aed11d9 0xd645698689103e 0x9564ea82550716)))))) (q (q (q (q (q (w 0x2aee047807501a5 0x27b255fc6db07e9 0x1b45454add8db6 0x2b7e1e583f49517) (w 0x15e2574c3190621 0xedc55f4af18972 0x12bc05c4abf8306 0x44c09d4af580da)) (q (w 0x2b3c41b4af780be 0x162c44e4af9835a 0x2bd44f4489d8376 0x154c06980cf11ae) (w 0x15d413688370966 0x189c1e283c90af2 0x26b41fa852d0a92 0x192455f86db1326))) (q (q (w 0x20743f582ad052e 0x264a41bcad30d12 0x19fc41b4abf8a5a 0x2bd61558aec906f) (w 0x29bc46c4837906e 0xf142bc826d10fa 0x14b42a486270796 0x1b6c4c989ad07ea)) (q (w 0x192441b88ed107e 0x95415582ad052e 0x20743f5881f0e76 0x20ca41bcad30d12) (w 0x235a419c1af0356 0x1b3c1e28a6f8a06 0x15d257dc68f0db6 0x2bd457d8553157e)))) (q (q (q (w 0x2b4c344881d0fd6 0x1ea45714abf8cfe 0x12e42ab8afb8f72 0x18042bc8575096a) (w 0x1b6c4c989ad0a5a 0x23b441f81ad10fa 0x2afc480892f1256 0x95415582ad106e)) (q (w 0x20743f588150fe2 0x23b241bcad30d12 0xaac41b838b15ea 0x3bc566483784aa) (w 0x2afe09e8aef0276 0xf940238a7b0101 0x12bc27f80cf019a 0x9b44f484a3094e))) (q (q (w 0x20e42a486270ad2 0x140c4c989ad0df2 0x210c1c584d7132e 0xaac41b893511f2) (w 0x1a6412a8297055a 0x206324820f026a 0x241448986030b11 0x1a7c4aa425587f6)) (q (w 0xf141f746f98bea 0x20e62818926906f 0x107244fc89f09d9 0x60427684850066) (w 0x1e945714905820a 0x17dc24d8afa94f7 0x20543f885770c9e 0x1fac301881b1016))))) (q (q (q (q (w 0x2a7224dc689103a 0x135c2818905035e 0x12d43018afa953b 0x21bc1ac8a9c959b) (w 0x9543248acd0df2 0x2bb429785330936 0x180c34e852d0a6e 0x25c43f882551072)) (q (w 0xaac5698689102a 0x1be6281891a8937 0x102224dc0810936 0x2a7610f858f00c6) (w 0x12e434e852f15f5 0x1fc43018657096a 0x202c561881512e2 0x1a82561c6891036))) (q (q (w 0x2b0c37c436386c6 0x1fc412a849b1072 0x2b4c0408689102a 0x111405680d08937) (w 0x13b412587d90882 0x19dc16c82db120a 0x82c047809505fa 0x4141c481af0302)) (q (w 0x1a74296853710d6 0xab4155883f11da 0x226c498820f052e 0x24dc561892b0c06) (w 0x25c412a849b1256 0x2b4c34488150fe2 0x2a2c48840818102 0x140c49a40ad9576)))) (q (q (q (w 0x20604089d48417 0x199a12ac6db1359 0x44c4f5449b8c5a 0x186c1df89ec920b) (w 0x2a2e37689eb84aa 0xbfc17e82d70675 0x4ec020821a9577 0x2b0e3ae873b00be)) (q (w 0x1dc2566c3d713d9 0x2bd615986110f6e 0x2bee3b087f70c21 0x2bea57ec0630435) (w 0x2bfe1298afb8bea 0x163a56fc6e315bd 0x1d843e04b01804e 0x253c4868b03897e))) (q (q (w 0x1f0c3d38ae2929f 0x94c3084ae3897e 0x1f0c3db8ae30c23 0x1c143d64b05897e) (w 0x2c1e1fd80270812 0x2c2616b831905f1 0x18d4585c6d713d1 0x4f2586c8e311be)) (q (w 0x2a2c4714b0f804e 0x23aa545c8e11116 0x18d42c14b118552 0x1b5c4f482d70cf2) (w 0x235c589c4d70d1e 0x234258ac9231242 0x2c4e47b88f51626 0x7042fd828f0705))))))) (q (q (q (q (q (q (w 0x2c6634786d2962f 0x19fc2a980811629 0x20743f585750a06 0xe1c5544b1b8d12) (w 0x1b8c18c83c507e2 0x24164828354963b 0x21d258dcb1b1071 0xfbc18c88e315be)) (q (w 0x1a7258fc3b70712 0x6ec10d4b218bea 0x94435341bd837a 0x1a82591c60d04a3) (w 0x182c25f4b2586be 0xacc3ba87bd0d3a 0x124c40a89711646 0x1a2440e87eb0af2))) (q (q (w 0x29bc16b82fc964f 0x86c0748b29838e 0x207c3ae873b027a 0x22c57383769657) (w 0x1f0c38b87870dee 0x1c5e031805f097e 0xd6438b867f1655 0xb8c1aa86a10a3a)) (q (w 0x25c4590881f0e82 0x2b9e2498689102a 0x2094595c1ad15bd 0x2434474883b10f2) (w 0x21e657388911216 0x241c30086350ccd 0x23a42d085890dc6 0x1fc41fe83fb121a)))) (q (q (q (w 0x168640987f5102a 0x2c8443c85571605 0x1684249881512e2 0x20743f585790966) (w 0x182c34e47f58d12 0x9e413987f49027 0xa5c5938271047a 0x20544b888131646)) (q (w 0x1eac3ba42798d12 0x8ec2c682b30812 0x2c8c13c80030376 0x20543f889711026) (w 0x1ef425f423b8d12 0x204c2498b210ece 0x2c9440e87eb0af2 0x9e6344881512e2))) (q (q (w 0x10243baca2d097d 0x9e400181bb0b1a 0x124c591823b0532 0x20743f585791026) (w 0x1a2440a87f112e2 0x8ee55980f48007 0x21ec3d5c1ab15bd 0x1ef6281892310d2)) (q (w 0x1ef23fac5031621 0x25c41b186a106b2 0x2b0a3dec689102a 0x3bc4b481191652) (w 0x115c350835906ee 0x1d8c3e387850abe 0xb8c3de87670dfa 0x20544b88b21103e))))) (q (q (q (q (w 0x1ef606b80e90d12 0x6f448281cf0b19 0x21e64b288d28f8f 0x4540898b070f8e) (w 0x35c3fa87bd0aae 0x4f409d81bd0216 0xc03282a90536 0x2042bc84931026)) (q (w 0x207c3ae873b052e 0x2c8440e87eb0fe2 0x20544b88b1b1646 0x71c55d40038d12) (w 0x1fac0018574837b 0x239a001c689103a 0x2b3c43f47bd961a 0x23ec56688768f8f))) (q (q (w 0xbfa3fac7bd0f8e 0x137618c84dd12ae 0x223443fc38b13d5 0x6e445088ab114a) (w 0x22460318b0e8373 0x4f409d80d70e09 0x23ea450c215039e 0xe2c58449079626)) (q (w 0x256c4568b1c9217 0x27ae39d881e92af 0x1a3c1eb856b0d9d 0x28b647d887711a2) (w 0x1022559c56b1109 0x18d43344ae788de 0x51e0a3818c961b 0x2bf2580c1cf1601)))) (q (q (q (w 0x1fdc3ff86f31142 0x23d41c182fc9143 0xb5c26e88fb111e 0x23a41c58ad489bb) (w 0x125c0534ad59226 0xacc11c83b3031e 0x1c7e3c8871f0ee6 0x1e4c15982390765)) (q (w 0x29c38d86ff0ede 0x3640c58189092e 0x4dc031871f12d2 0x12fa053caf70276) (w 0x292a228c45308a2 0x23ec47b863d07aa 0x1f6a26ec4dd12ca 0x15a40068013002e))) (q (q (w 0x26b45458521090e 0x2344470838b1326 0x1e4c1d946ff91ce 0x63c0c483450482) (w 0x8e423d8afa868b 0x163a1d9c4790b16 0x14e223cc47708f6 0x25a43eb871f81d6)) (q (w 0x23a23b9c7b90ed6 0x1e46489890d0dda 0x2323edc25315e9 0x19c435b408d82c2) (w 0x11ec57f48e185fa 0x1c6404680be91cf 0x2bfc3ed87ff093a 0x23628c847b0c22)))))) (q (q (q (q (q (w 0x1ffe4aa899d11e5 0x23ce36b86db11ed 0x19ec3de8965120d 0x1e8c2af49558cfe) (w 0x8ec07a81130e4e 0x35c28c844d0a6a 0x42c2a989549517 0x207c39d82150276)) (q (w 0x2c0448249558d12 0x239e06b851911ce 0x2343ed8023017d 0x1274583858f04a6) (w 0x4ec09e80d711ce 0x2b5c382402388f2 0x14641aa84590ee6 0x23cc4ab88fa811b))) (q (q (w 0x162a05fc7f50f7a 0x1ffc01180650fb6 0x1c9439d85730a5a 0x255423c881f1586) (w 0x8e34488150fe2 0x157433d867f017d 0x9cc10d8063011a 0x255456184790046)) (q (w 0x154c29687ff052e 0x1fc440f875d0e76 0x6e2011c689102a 0x2b52046c8ab11e6) (w 0x1fc404680230f22 0x8e2a98689102a 0x23cc4ad86e311f5 0x1bfc3e38a2c811b)))) (q (q (q (w 0xbcc54840bf811a 0x223c47a868f0d6e 0x1bfc26e896511f6 0x9dc0c741b9811a) (w 0x27ac344427384ea 0x42c1aac13b05e7 0x1b420dcc52d0372 0x2534559849d8c6a)) (q (w 0x19fc0dc44dd92b6 0x86a0dcc1c7042a 0x1d3403280a303f2 0x9cc3fb83450fb6) (w 0x162c05f82530c22 0x1d0c37a84790cf6 0x1ccc39887370fe2 0x14e2051c52d0ffe))) (q (q (w 0x102407587a90faa 0x242c57640bf960e 0x28c09b80e91072 0x2bb2051c08d0dfe) (w 0x23437f810b12ca 0x19fc01181b90146 0x2232011c0810006 0x14b401188ab133a)) (q (w 0x133433240238006 0x253449386350bb2 0x2c52046c95b108a 0x2212051c8390a06) (w 0x28a0dcc4dd07ae 0x238a139c0810aa6 0x15ac44043458dae 0xc5c58b86d70da6))))) (q (q (q (q (w 0xf7c1d3834505ae 0xf7455d83590d56 0x137626b84ec868b 0x1aae3de856b10e9) (w 0xe9c18b8b171495 0x238437fc35907be 0x19ec35581b905ae 0xaa4582474d8216)) (q (w 0x1dce34488150fe2 0x42c1a28ab30145 0xd0c0c640a381d2 0x25a43b183ab07be) (w 0x28c3a6418d95ee 0x1dcc22a8497031a 0x83c09a82730aee 0xa64001852d0102))) (q (q (w 0x1fac3a487a10546 0x3a40e781c7103a 0x85409d813d01ae 0x8c344881f0e76) (w 0x11c454585768147 0x73c09d813d0146 0x1cec00182e3042a 0x1a2440e87eb103e)) (q (w 0x9ce28c83b28147 0x1edc20486110b1d 0xd0e25f87c30f4e 0x20743f582730aee) (w 0x18c40a87f108f2 0x1a2440f873b0276 0x22843df871e868b 0x2fc2c786110ffa)))) (q (q (q (w 0x18c109834508a6 0x1d7439d813b026e 0x1fc423c881f1586 0xd0a05fc689102a) (w 0x19ec0fc421388f2 0x9cc10985768687 0x9ce28189228427 0x18042c543458dae)) (q (w 0x23614b8345011a 0x1adc1d3835907bd 0x2340dc868f13da 0x154c2ae867b0f7a) (w 0x1fc440f87a10a5a 0x1cb21a2c689102a 0x1bfc35b43b3831a 0xb5c04681b90d1e))) (q (q (w 0x19ec1d9810d0d56 0x11541a28577092e 0x1e84151852d0426 0x20743f587490e76) (w 0x20543f8881f1586 0xa6405f810b0d12 0x22442c6408d8552 0x204051808d017f)) (q (w 0x1fc440f873b0006 0x19fc0118689102a 0x1a3c30086b28047 0x229444e808d8dae) (w 0x2342c440a39156 0x8c1fd8913121a 0x1a2440a87f10146 0x8e001852d0102))))))))) (q (q (q (q (q (q (q (q (w 0xacc204860d0b1d 0x162a046c76f0f4a 0x41420340a38bea 0x21842c681b989ae) (w 0x259453741bb8376 0xace16b8ae88427 0x8ec08c821315d9 0x4ec09e810b01ae)) (q (w 0x6ec40f873b05c6 0x1a241d688150fe2 0x73c10a852d0a6e 0x157c25f85768427) (w 0xece1028380868b 0x7042818921123a 0xb5c18b8aeb1576 0xf7c1d3840794de))) (q (q (w 0xd1422a86fd06be 0x14dc0dd852f0a66 0x1e8c1ee81c70a5a 0x464089867b0f76) (w 0x3d411d87270e52 0x4f408580e901ae 0x84c15482990276 0x4d41278215039e)) (q (w 0x1cec3d0820f05c6 0x1fc40dd87eb103e 0x1a2440e83ad102a 0x8ea07ac52d0a6e) (w 0x125c2bb421381ae 0x1cb422c855d031a 0x140c48e418d8e0a 0xdc1ff43458412)))) (q (q (q (w 0x70420384dd08a7 0x29bc16b8317068a 0xd7c1ef83a7020a 0x163a1a2caeb07ba) (w 0xee420483df0d36 0x1d7c37e878f0f4a 0x19ec1a244078146 0x63406a810d080e)) (q (w 0x14bc299820f026a 0x1fac3a4873b0f42 0x14dc0dd881d075a 0x20543f880a30a5a) (w 0x42c344881f1586 0x20543f8873b017e 0xd120c6c689103e 0x14cc2038af3025e))) (q (q (w 0xd1629685370376 0x101e1af83ab07bd 0x15dc22ac4970311 0x125e203872f0aba) (w 0x29bc24b867b0689 0x18c11d80d501b2 0x4d40c6813b026e 0x14bc299820f05c6)) (q (w 0x1fac3a4873b0f42 0x14dc0dd881d075a 0x20543f880a30a5a 0x19fc344881f1586) (w 0x8c07a82990546 0x21920c6c0810006 0x2bcc5678af9163e 0x9d413b8146868b))))) (q (q (q (q (w 0x1164046855d047a 0x1438286f30e7a 0xa5c5768345021a 0x51e05f80a30376) (w 0x4f406b80bf0475 0x6ec171814700ca 0x15740538576817f 0x18c051808d0ec2)) (q (w 0x61a046c13b00ca 0x364046827504ee 0x194576823b068a 0x2fc09d813700c6) (w 0x1cec14b82e31586 0x63433f81bb0e92 0x1fc43f583ad01ea 0x1a2440f8815103a))) (q (q (w 0x8c299852f0a6e 0x1be404080030a5a 0x8e02f8a408007 0x29ea046c25304a1) (w 0x2b1440a87f10dfa 0xf8c1f083410eba 0x29e344881f0f42 0x1bc205fc1051575)) (q (w 0x3d636786d30c6a 0x8640e380bf15d5 0x4d405380bf84f6 0xd643ae83dd041e) (w 0x207c3d083e107c6 0x6f410c40a78d12 0xdb4053414784f6 0x1a2440f87a107c6)))) (q (q (q (w 0x21bc0dc8588814f 0x14cc29b869b014e 0xf8c40a87f10a5a 0x29e344881f0f42) (w 0x72c10c8ac30685 0x1e3c3c9875f0ea2 0xd041dc875d158a 0x207c3d083e107c6)) (q (w 0x1d4c3d641878d12 0x87a0c6ca9d03f2 0x2b5a0dcc1cf00c6 0x1e14380837901d6) (w 0x6320ddc6fd0ece 0x95c10c84790cf6 0x61c57b81bb0396 0x2b1440a87f10e76))) (q (q (w 0x1e841f183e10682 0x1a2440f875d0372 0x636281891e830f 0x6ee28c84510aed) (w 0x1134238855f0aed 0x1eec3df81bb0a72 0x1e143c4878b0f46 0x1b5c0b341bb86f2)) (q (w 0x58c0ae88390d1e 0x1940dd816504e6 0x8dc1d8827b043a 0x1fac3a0875d05c6) (w 0xf8c1f08341103a 0x576344881f0f42 0x6340ae83ad030d 0x20433f82e3014e)))))) (q (q (q (q (q (w 0x10410940a78006 0x2b1410e813b027a 0x8640748a8c82bb 0xc3c08581ed026e) (w 0xf1418c82d70566 0x1cec3ae8aed14de 0x4da0b3c689103e 0x1bd410e418785e6)) (q (w 0x1d6410f418d8e6e 0xc0b341bb827a 0x18d42da40a7814e 0x29e33f80a682cf) (w 0x4f410f80e90379 0x8de3f8858c837b 0x6ac0ac423d8eaa 0x135c08284ec84a3))) (q (q (w 0x9ce0df845284af 0x9de1f189cf0d11 0x4d439d875d0379 0x43c53741bd841e) (w 0xdd4568410f8dee 0x12fc03286a1043a 0x8c57789690f8a 0x124c40f875d0e76)) (q (w 0x20743f585790aea 0x1a2440a897106c6 0x2a605480bc8687 0xd641b680bf0ebd) (w 0x4d413b83e1164a 0x1d7456287a1041e 0x20544b88b21103e 0x1f0c0018aed0d12)))) (q (q (q (w 0x20544b88813097e 0x1fac2bc85750926 0x2040538689103a 0x2fe1b78276817b) (w 0x1d941ba851d0e2d 0xd8c05f88e90d42 0x2b143a082e3017a 0x2c84001881f0eba)) (q (w 0x204c03284bf0f86 0x15d4249881512e2 0x1a2440e87eb0af2 0xf8205ec081014e) (w 0xd640de43458762 0x20544b8881f0d42 0xc05e844d8d12 0x11bc3ba40bd814e))) (q (q (w 0x9ec4b5445395ce 0x1fc410c80a30b1e 0x207c3ae8ac5102a 0x11442af40a38682) (w 0x1e143c487a30f76 0x124c05181cb06f2 0x1c643e540a38682 0x22e23a808b097e)) (q (w 0x1eec002844f097d 0x36c28e81490e7a 0x3a409b808b02d2 0xdac2c681c71576) (w 0x17c03284530146 0xf841ac8341037a 0x83c171813504ee 0x1fc43a0873b0f42))))) (q (q (q (q (w 0x1d740dc8ac5102a 0x15e42ba8493103e 0x2bb4344881d0fd6 0x2aec0e3858c800b) (w 0x4dc03280e908a6 0xf841ac8185037a 0x1e84107813504ee 0x1d740dc88150fe2)) (q (w 0x1a2440f873b0926 0x22c33f89068117 0x15e40018081000a 0x20743f585750aa6) (w 0x1605e80a70d12 0x21945648acb163d 0xd041d4810f060a 0x72c1088377067e))) (q (q (w 0x2b143c182e3046e 0xf7440f875d0372 0x19402f8689102a 0x115c2af408b8f0e) (w 0x207c3ae8ac50686 0x1fac2bc85750926 0x20544b88b21103a 0xa02051c3b50d12)) (q (w 0x84433d80a30c62 0xd8c1ba875f046e 0x1a841ac8ae50116 0x1c6c3d187b5014a) (w 0x12fc3e187c10f1a 0x205c02f806508a6 0x1d740dc8ac50e76 0xf742ba8493103e)))) (q (q (q (w 0x1fac2bc88131642 0x1a2440a8971103a 0xb8c1d6815c8117 0x1d7c0f788d28147) (w 0x7bc05440a58dee 0x1cac3e1811f097e 0x57c57280a50e3a 0x28c1b186a106b2)) (q (w 0x87402080d70396 0x22c09d813d043e 0x6e456287250e76 0x15d4249881f0eba) (w 0x1fac2bc88131642 0x1a2440a8971103a 0x84424d85a08083 0x20ec2c682d30dc6))) (q (q (w 0x253c3e186010eca 0x19422984bf15c6 0xf7425988150fe2 0x45443c89048117) (w 0x22c09d810b021a 0x2c8440980410aae 0x2b1440a89710e76 0x124c40f875d0372)) (q (w 0x20743f585790aea 0xe2c41c40418d12 0x29633f8a6e8147 0x207c3ae873b15ca) (w 0x1402080a30d12 0xe05380030102 0xe54002c61b1359 0x28e36b899a8083))))))) (q (q (q (q (q (q (w 0xfd2001c0030df1 0xf2c0d58aa90592 0x1ff430740a78dc6 0x2d427f40a98eda) (w 0x140c3fc40b58da6 0x258c09d40038006 0x15c409a8516817b 0x19cc44f40db8006)) (q (w 0x52610a858a821f 0x46455d83b311b1 0x86c5808213038e 0x7b40a4813b027a) (w 0x1994300810f0b62 0xb8c09a85d90c6a 0x226444d8931041e 0xa5c43581051202))) (q (q (w 0x23b4154883f099a 0x52633d892c8233 0x207c3ae873b0232 0x172c34488150fe2) (w 0x5a631a85b08233 0x86449681ed0bb2 0x2aec08781c70cf6 0x46413b83590d36)) (q (w 0x4d429b886b020a 0x1fc440f875d041e 0x172c4768689102a 0xf7c1d38a4a821f) (w 0x1b5c1c183590c7a 0x24c408789370146 0x1a2440f87a11136 0xe0a087c5cb11da)))) (q (q (q (w 0x28c36b89e90c7a 0xa6415182788233 0x20743f585750552 0x51a0c2c5cb0d12) (w 0x1944358279020a 0x113405f835906da 0x2fe0c2827707c2 0x15d42a98119126e)) (q (w 0x24cc1078135021e 0x1e8444c889b1262 0x20743f5881f0eba 0x43e2e588ed0d12) (w 0x46614c82a30ecd 0x51e31c82050b61 0xc4958081021d 0x4d405f40db81b6))) (q (q (w 0x1d743d08899041e 0x20743f58575103e 0x2fe2e588ed0d12 0xf3c087c67f11b1) (w 0x1b5c44d893113da 0x2fc49b86d70082 0x15d42a980811266 0x20743f580db0a5a)) (q (w 0xc49585cb0d12 0x414584810e817f 0x24dc29b886b0712 0x22a06dc52d133a) (w 0x155c08a813b00c6 0x1eac584887d11b2 0x1cec4978389020a 0x204c2ba8493103e))))) (q (q (q (q (w 0x25c440e87eb0af2 0x24cc06d8689102a 0x1c5c35041858b96 0x18c032808b0a3a) (w 0x124c40f874107ba 0x172c40a89711026 0x1d8c14d84508117 0x8c55f89690f96)) (q (w 0x3bc4b2890511b2 0x4ec09e810b01ae 0x61443583630116 0x24bc480889905c6) (w 0x15d4249881f0e76 0x20743f585791026 0x25c406d8b23052e 0x24ac2e58689102a))) (q (q (w 0x194169883e8047 0xb8c435815d030a 0x207c3ae81b90e76 0x240449985cb0d12) (w 0x2c741648aa88117 0x22a0aec6e3078a 0x24bc48088990686 0x6e440a89711026)) (q (w 0x57446c881f0eba 0x20743f585750aa6 0x226c06d85cb0d12 0x8e49580231266) (w 0x5c00680130fb1 0xefc554408b9262 0x226c371887e81b7 0x18ec36641859262)))) (q (q (q (w 0x121c0c285210116 0x1a3c0208255077e 0x8c49b838b133a 0x226c49889330dc6) (w 0xe0018081017e 0x2752011c0b90199 0x6a405640038006 0x2b63c983b88103)) (q (w 0xf7a05fc66d0da5 0x36a0c2c7350f36 0xefc54d40db8dc6 0x6f637182c9057a) (w 0x8461c481051611 0x209a10ac5491009 0x18d40de85d90c6a 0xa3c12542378dc6))) (q (q (w 0x19b434985b30b5e 0x9e635d86b70c36 0xa0626084c51009 0x247214dc6930d69) (w 0xd0e2eb833f8d06 0x7a21b1c5050005 0xdd618f8a2513b2 0x16c21bbc6390b69)) (q (w 0x1b7431a86cb0cda 0x19b42d743798bae 0xde431a81010d96 0xf7a1bcc6dd0bae) (w 0x15ac43d435186a2 0x86e37a821a872b 0x26b21d4c12f1345 0x1d6409d43b38daa)))))) (q (q (q (q (q (w 0x195a226c21d076b 0x129c369444f8c06 0x20ac148882488a3 0x114e0d689f1142e) (w 0x15d222bc4bb0af1 0xaf4125446f8a6e 0x6fc17b42c98592 0x1041df44798386)) (q (w 0x125e4b185768083 0x71c46a449b827a 0x21ec229883c897f 0x160a229c8971242) (w 0x245417c451d8bfa 0xc0e18183b28abf 0x25fa2c1c63d0d99 0x1b322c6c6190a92))) (q (q (w 0x24b22d0c63d07b2 0x2a441ba45fd8d06 0xd8c48b4375863e 0x18361e98a7286c7) (w 0x1846082838105f1 0xe001850f06c5 0xdd435a8267147d 0xc7c36a868f1522)) (q (w 0xdd6197868c86c7 0xd12318c50f122d 0x120c20e46ab853e 0x34401480ce8def) (w 0x1bfe15283e28df3 0x228a38bc55d0aed 0xe942d8471b8bb6 0x1a7a38ec5af074b)))) (q (q (q (w 0x13f4217471f86d2 0x56227ec055094a 0xa404f472781ca 0x10ca014c0cf01a2) (w 0x184c35944a5894a 0x2a7c16489088e53 0x1622395ca7106fe 0x18d40de472d8fe6)) (q (w 0x1cf630a866a837b 0x2a7c1f8865d04a9 0x292a32eca4b0c7a 0x1bb4395474d8db6) (w 0x2abc1df83f28e57 0x1d4e4b986a68ea3 0x13b23acc09501a5 0x175c346476189b2))) (q (q (w 0x16bc08085b08ee7 0x1dd62ad85768203 0x16523c1c5810b2d 0x24e23c2c5d10b02) (w 0x10432e47878412 0x19045518a788083 0x14c106465d840a 0xe442a689928f13)) (q (w 0x17442c081008f17 0x1e462e8868c8f1b 0x162a3c9c26107e1 0x6740bc458b8b76) (w 0x2341f1419d832e 0xda4408408d86da 0x1e8e07881368b77 0x16ba3d2c63d0da1))))) (q (q (q (q (w 0x1eae31f87a78846 0x79a3d6c6350d95 0x15b436847b584ce 0x153435c47b78c76) (w 0x1a3c1c786b48f77 0x16044f347bd8c42 0x1f0619782f88f7f 0x189a3e1c2a907c1)) (q (w 0x4b427f47c58906 0x1f1e31181e6825b 0xa6a3e5c36705d1 0x9b4314429b8c26) (w 0x1f6e2c085988fab 0x19523f9c26b0c51 0x25c06947f58556 0x130433444cb8996))) (q (q (w 0x1fde2ad85748cd3 0x19cc2cc87b50b29 0x1ffe10082308ffb 0x1a3c30986d70d65) (w 0x205e373868c9027 0x25fa415c8150d11 0xc4a41dc5430db2 0x1e4c4d648458402)) (q (w 0x21862eb88168f27 0x79a0fcc74f03f1 0xf5c18b474f84ca 0xc6c0ee8a0090df) (w 0x13ae275859890eb 0xeb633e83ad1201 0x250a43cc36907bd 0x2af243fc92b0d02)))) (q (q (q (w 0xd3c1c0888187a2 0x221616582bf0496 0x22360ee82d905ed 0x198a448c2b51369) (w 0x1aec1cc86390572 0xde01b81e6913b 0x19b42cb859504c6 0x1b9c30989b90d66)) (q (w 0x22862c089a4913f 0x1aea258c4c30961 0x1c1a451c3910dda 0x292a383c4db01f2) (w 0xd1c12548a5879e 0x22ae35b86b304d6 0x8ba469c37313b9 0x1ce03981d70586))) (q (q (w 0x191a450c5d51141 0x27e2149c293095e 0x13ca470c53706de 0x143c44a48e3883e) (w 0x6160c2813691cf 0x2252439c10710e5 0x19f445348958a06 0x39409948a791ce)) (q (w 0xb5c43940e583fe 0x81452248738636 0x229c44a889891cf 0x2266032813c912b) (w 0x292a453c67705f5 0xd6435c48e98c6a 0x195c13b852d0c02 0x23ce15784bd0af2)))))))) (q (q (q (q (q (q (q (w 0x16a633c85a909fd 0x13fa47ac6dd0d19 0x1a32482c6d30cde 0x1b841ba46df8dbe) (w 0x241e29b857886eb 0x18aa1bbc1fd06ed 0x2232486c6e30c6a 0x297a1bdc32d06f6)) (q (w 0x1d445578825077e 0x16c4253842e8ea3 0x245620784ec9227 0x19a24a7c9131349) (w 0x18d438e46698c76 0x122c136862692ab 0x139e273878492af 0x22ea4b5c66f09d9))) (q (q (w 0xb7453b4973856e 0x273e1308626936b 0x239a4aac5d712a9 0x122c3ea48e78c82) (w 0x1ef636d87bc8fab 0x2caa474c6d711d1 0x176c1bb49d585a6 0xe8634783a086ef)) (q (w 0x1d42181c68f0605 0x1b8c02047518dc6 0x22762ed889c8083 0x20e04180070109) (w 0x21626a845b09a5 0x8da181c6d50605 0xf5432e423788c2 0x134e2f1889e88c3)))) (q (q (q (w 0x135645f807b1085 0x197645f80711221 0x60244fc9e110a1 0x1ea420449d992ae) (w 0x27a23d4c7b90813 0xca434649dd8db2 0x205e2f5881693c3 0x2782468ca6311a1)) (q (w 0x1a044a549eb8bd6 0x19e250bc67d13e3 0x7fc1184a2d8d1e 0x10d4276406f80de) (w 0x224c4914a41937e 0x291632085b49127 0x1b4a087c67d021d 0x1a1449a4a5f8c82))) (q (q (w 0x29be08788e514c7 0x24fa4cfc99f09e5 0x19f44944a778cfa 0x236e34288da94f7) (w 0x26aa2c5c6a50b15 0x248a2fdc5b70bf6 0xc8418a46a5897a 0x1ecc21049ab8786)) (q (w 0x2a3636c8acc9517 0x4ea54dc67309d9 0x11c42ba4a9d822e 0x22540fb44718aee) (w 0x1bce44a86f283ef 0x25a2382c8950e09 0x22543804969912a 0x1d9e44a87668e03))))) (q (q (q (q (w 0x1d8a3b4c8950ed1 0x225437e4763912a 0x1d7e44a875e8dfb 0x1cba120c8950481) (w 0x225408c472f912a 0x8ee44a823a8233 0x15ba109c8950425 0x141c49a48958a42)) (q (w 0x144c4294aa390ba 0x1f5a551caa30a0a 0x1efc496476b8ed6 0x62a3dfc9171256) (w 0x1cba06bc0d701b2 0xc4a152cb03054a 0x37c29547d792f6 0x99c12d866481bf))) (q (q (w 0x19c37987128ccb 0x5fc0c981808de7 0x8cc016822c8327 0x2abe33886b28e27) (w 0x9b6136826b0301 0x1672514c1c11451 0x15543dc41e383c6 0x7ec5074ab38ab2)) (q (w 0x1b4a507c3150622 0x41c2764abd879e 0x2b0e2878920957f 0x16ba562c5cf0b61) (w 0x1082564c5b100ae 0x4b23d7c7b90f5e 0x454182412d885a 0x2b2e37086cc860b)))) (q (q (q (w 0x1e2618787890621 0x2a2a567c0650439 0xdc2ca4a8b8e0a 0x106c2cd40378b2e) (w 0x254e33e895295a3 0xb9a553caa70d11 0x2b5e3cc8ad59366 0x201a571c36d0e5d)) (q (w 0x15c21848078ed2 0x2b9617283e28863 0x181630386050e5d 0x87a303c03503cd) (w 0x39a573c1cb0546 0x39e26d82df024e 0x7ce3b181f312d1 0x29d24a9cac312a5))) (q (q (w 0x2b0e2ba85770a5e 0x254c49885031241 0x44408d87049243 0x254e1b0869e9263) (w 0x1672043c08701a5 0x115a21bc43f086e 0x20c4344443f8a66 0x1aac25b872e88af)) (q (w 0x20c62b18a8c8d57 0x67a546c065043d 0xe345544ae9829a 0xd7c34f40a7814e) (w 0xc8c1e283108d3f 0x2bb610485b295d7 0x162577c5d902cd 0x18d45524af38156)))))) (q (q (q (q (q (w 0x223c1e74aa58b9e 0x1672447c921078a 0xb9a57ac6130bca 0xec43b14af786c2) (w 0xd1c39f4af98756 0x6fc1318aa913d2 0x24843478a7f15ea 0x1d3e018874e8e7f)) (q (w 0xc3a53fc3c515b9 0x2b12554c1c30382 0x1b3a562c5810c6a 0x19b42ca4af5878a) (w 0x277632089dc95f7 0x79a57ec5cf0b29 0x160457e4aff8c42 0xefe49083be95fb))) (q (q (w 0xf1a125c9210495 0x24844fe43c79242 0x18ae490862a93fb 0xe021ccc9210731) (w 0x24844f743819242 0x2096490882493df 0x29821bec92106f9 0x24841e74a619242)) (q (w 0x29c64908a70879f 0xe0a54fc921153d 0x248455843839242 0x2a464908a909563) (w 0x32414c9211051 0x2484481400d9242 0x270649089c09207 0x4a536c92114d9)))) (q (q (q (w 0x248400b40139242 0x9e64908278802f 0x184206dc92101b5 0x248402046119242) (w 0xb2649082c88083 0x1d421b1c92106c5 0x24840de47519242 0x1cae490872a837b)) (q (w 0x22aa508c9211421 0x248445248ab9242 0x22464908890914b 0x221244ec9211139) (w 0x248448648859242 0x2af64908abc921b 0x283a514c9211451 0xa7432b49219242))) (q (q (w 0x195a507c64f0c66 0x9b43134b018556 0x60405186b90916 0x1f4e00b87d2960b) (w 0x2c161cb868f1609 0x179c0ec86170b2d 0x76430b859c960f 0x5c3ca4b0f8bce)) (q (w 0xeec4484795801a 0x24221fcc3f907e6 0xfe41bf8a9f1122 0x16862d08ab087f3) (w 0x92a3d2c3d90f49 0x223c367490987b2 0xc3c0c880e4911f 0x248412582dd06ae))))) (q (q (q (q (w 0x24861b486a681cb 0x1f4a3edc5d50fb5 0x1d9a3e9c00d0026 0xbea588c35b06ca) (w 0x1cfa589c1c3037e 0xf6452f473f8dae 0x163e301858e94bf 0x66c1cc82b70191)) (q (w 0x66e04781790302 0x4ea58ac0af0191 0x5341254b1780ba 0xe640c0817b012a) (w 0xf4c1e6824a82f7 0xad416080e4879b 0x1aea072c3c507e2 0x19c45104b1b84c6))) (q (q (w 0x2c76240844a9443 0x198a58fc2df1089 0x2c8e2ed8635058a 0x92a3cac0130f29) (w 0x18bc32a43bb8776 0x17a444882348c5f 0xeea1bdc1dd06f6 0x277c12543bb8782)) (q (w 0x184c57d4b27879a 0x8b257dc7290bce 0x2442594c71303d6 0x16ca595c12b024e) (w 0x22aa489c5df1226 0x154c5494b2d87aa 0x2cbe36a899a9527 0x1bea598c5df0d19)))) (q (q (q (w 0x18e42d84b3383b2 0x92c1a78880966b 0x2cde2b388049103 0x210a59cc2af1085) (w 0x1bec1254b3b81a2 0xa0c1c1888d1506 0x2aca11ac231046a 0x1e84407428392d2)) (q (w 0x7744e68234911b 0x195c24a8650846b 0x2cf639d8a9c892b 0x1b4a59fc63b1009) (w 0x28c4402856d0c8a 0x18fc40246458cee 0x1854206859c9683 0x2cde2b68b369687))) (q (q (w 0xdf41c6863d0c55 0x69414986d2871b 0x18ae10089128527 0x211418a86c112f5) (w 0x269c1f14b458402 0x28d409b4b478af2 0x2d2e51784009693 0x1ffa5a6c5df1689)) (q (w 0x12f42bc4b4f8baa 0x277e1e889de96a3 0xc5a5a9c96915f1 0x12f432a43d387a6) (w 0x2d5615783e08cab 0x2d525abc0b101a1 0x292a5acc4bd1352 0x1c825adc64107b2))))))) (q (q (q (q (q (q (w 0x2b322a3c5470732 0x1c862ad88830aa6 0xc841fc868f01c9 0xddc1cc827881cb) (w 0xdde08b813684f3 0x15da5aec3990d6d 0x1a32327c64f0fd2 0x216642888590bba)) (q (w 0x27b25afc7bd077d 0x2d8634786cd0956 0xb1c3498adb1381 0x27061fa8a6d0576) (w 0x29b256dc35905d9 0x6b448183f706fe 0x18dc2da4b638786 0x2d9e30d83be96cb))) (q (q (w 0x20125b4c26303cd 0x26b44c984870a42 0x1d345b08641153e 0x22a43de83bf13da) (w 0x165457f85988f7b 0x23a45b38662935b 0x166257fc1bd0c6a 0x8ca5b3c41303ca)) (q (w 0x1d324e6c9cd1122 0x19042d8474d8c82 0x104c0ef87da96d7 0x2bfe2ec8afe8827) (w 0xc3a5b6c1171105 0xefc3a64b6f8776 0x1f223a6ca9f071e 0x2dc600b800d0026)))) (q (q (q (w 0x2ca619081fb1651 0xb225b9ca3505d9 0x108c5b2429b8536 0x2c8e30d8b2296cb) (w 0x2dae1258a2916d5 0x92a502c40d1409 0x40431c863708d6 0x186c33686910d26)) (q (w 0x186c12546918c32 0x175c2ec892496eb 0xc1c21c8aee96ef 0x9743314b799432) (w 0xafc45d4b7b8c36 0x18de31b87a69177 0x2b323d3c9b50495 0x196445249b5966e))) (q (q (w 0xf4448446598c36 0x1e0e2e7878287a3 0x2292183c3070b69 0xf343d349098c82) (w 0x2dc23d3c6b90c42 0x4ea5bec5670ada 0x4440fb4b7f80be 0xf4e10283d283ef)) (q (w 0x1bee3108b1b0df5 0x2c4258dc2630b35 0x54c1ab4b818542 0x92c1e7880505ba) (w 0xe6435c86210c3e 0x54e34788a911ce 0x2be25c1c63f0699 0x7e61d783b103f2))))) (q (q (q (q (w 0xb9a1d7c9a907c5 0x17945a141c98392 0x2d0e2ec8b649353 0x18da037c32700dd) (w 0xff454546378bb2 0xdee196837a9517 0x2d321c0c3811101 0x1b844f048818652)) (q (w 0xfe619083f8969b 0x1962348c5d70d21 0xff43d746598cbe 0x17d62fa860487fb) (w 0x392053c3cb014d 0x19c432240e58db6 0xe36371838c8c0b 0x9e20cdc00b0335))) (q (q (w 0x1b8c05342798bb6 0x18161ec8604814f 0x1e9a1c6c3910719 0x6a40cd46458732) (w 0x27b44ee88aa8337 0x1aec3498b748cbf 0x2132349c3990d6e 0x2caa19ac3350652)) (q (w 0x19c418b46bb811e 0x1e963d286928f4f 0x12c62b6863f0961 0x54e2c087ab02a5) (w 0x682319c8070c65 0x16c22547af829e 0x18fc38e48078276 0x1da238ec5810ba2)))) (q (q (q (w 0x1ad24eec2a70542 0x18d41e7861b16f6 0x1ad634786d711d2 0xf3a4f6c6750621) (w 0x2c8e36b88e91646 0x1c6e59181c50e35 0x24724d7c9af1275 0x2d9648d8b238b7a)) (q (w 0x5a60e081c502d1 0x4c00b800d0809 0x19d416e8b6a96eb 0x2dee10083cf061e) (w 0x24723d8c7b10841 0x16ca5c2c9230b82 0x7144548b43149a 0x7062ec80110382))) (q (q (w 0x1ad25c3c0651085 0x1f7a0e0c5d90382 0x2e2e3998b899366 0x1ad25c6c50b1231) (w 0x7060e0889716ee 0x704472833710c1 0x15344cd41c187ba 0x276c1ac836710e2)) (q (w 0x22fc4a28959119a 0x293c1bb4b8f8a1e 0x4445a482ea9723 0x259e4b381369693) (w 0x1d541f0827b1419 0x1c045888b890f32 0x2d240dd805f00c6 0x73456982ab13b6)))))) (q (q (q (q (q (w 0x243c45f894512b2 0x23323aac6d512a2 0x7045c787550daa 0x1adc2a688688eab) (w 0x276c506c35906ce 0x24925c7c68f1236 0x22dc4918b8f0daa 0x1d560e08755118a)) (q (w 0x24fa2eec5dd116d 0x15345974b8f8a12 0x276c1ac8367108e 0x212c424885710b6) (w 0x7060e0875510ba 0x134e30984e709a5 0xbb45be81c7140d 0x1e6443d89b3159a))) (q (q (w 0x28343ee83e3022e 0xaac46b868f0daa 0x160428784d31246 0x2012269c1c10ba2) (w 0x2822273ca0909b2 0x139c125475589b2 0x99c34788e70f56 0x281420789e70b2a)) (q (w 0x249445485810ba6 0x142449244e791ca 0x134c2734847927e 0x15243ca44d38382) (w 0x1d543ca44e78a76 0x1acc37d861f0496 0x239c38e86d509ce 0x221c45885d10d1e)))) (q (q (q (w 0x7042c084d3117e 0x2bca0e0c991130e 0x109c09584d380da 0xc9446b44e78412) (w 0x1ace47586eb0d1a 0x21ea37dc3c516c1 0x4dc41e811716c6 0x225c5c487331132)) (q (w 0x235c37583251236 0x70428788c511d6 0x1e562878b8c8eab 0x45c2bb8963026d) (w 0x177434648498ab6 0x22c445983250dd6 0x174428786b28bbb 0x17760e085dd0eaa))) (q (q (w 0x2162359c74d1325 0x213442783250dd6 0x17760e0859f0bba 0x25644548aff1249) (w 0x6b456d89c08eab 0x1943f788430efe 0x734454849b0aee 0x1ce4519449b928a)) (q (w 0xbb4057877d01a2 0x27041ac8a9f07ce 0x12f44218b63035a 0x22a41e1849b0966) (w 0xf9e4a281cd0c92 0x7341f38b911105 0x23343de8721128a 0xf9e3aa885d117e))))) (q (q (q (q (w 0x23941f38699132d 0xf9e2ee81c111f2 0x24fc24dc5430d65 0x17741f388a911f2) (w 0x258c3fb41c18382 0xbcc09e43e786ee 0x1a3c410897e85e7 0x1d563828a748bbb)) (q (w 0x134a3dec35b0231 0xf82269c209084e 0x602410c3df1702 0x692047c08f0206) (w 0x174c4f3484b8162 0x1284068484d8b02 0x187c20a859a909f 0x70633e81c090af))) (q (q (w 0x23e442cc7cb10e1 0x221e2ef89e090b7 0x257c174485b90b6 0x220a458c88111f2) (w 0x22c2459c8051706 0x42c42d86a90d5e 0x221c39046af8a9a 0x1aa436a88b28e43)) (q (w 0x15d43fb85530e42 0x1abc09b873b0fde 0x1abe296853b0a92 0x177c31580551349) (w 0x1c4c13381ea8c57 0xf844c5485b845a 0xa5c09b87390f3e 0x1ae418783a710b6)))) (q (q (q (w 0x18ac33686750b02 0xca4440850f0216 0x216e10084ef0bbe 0x2cdc3698a311681) (w 0x215c30248b18c4a 0x2c4438081d1128a 0x21c4458824b04e2 0xbac17481c706ce)) (q (w 0x19d433b82dd0d72 0x243c4a883170f4e 0x220c1eb88f91152 0x42c08b81110236) (w 0x154c47141d18402 0x22c41258a5f0bf6 0x19dc33a87a71152 0x2492138c31705ba))) (q (q (w 0x107c4d286058bc2 0x21c4138888312da 0x19d435c82e906ce 0x25bc10083170f4e) (w 0x9c647c81370e62 0x62c3b4851b14e9 0xa842ad83e70eea 0x1c6c1eb89591106)) (w 0x6141f0836506b6 0x1d0c4878951074e 0x1fbc39c879f0e62 0xc2c1370e76)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(2,1153060609002537133),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1035908187637710950),(17,4219251282054889266484086431613062),(20,515044718053547161499015979150),(27,71335183677961894102401192),(32,9335137974922451001506),(39,113260906021007),(55,8560113501852780404871),(57,8560068465856640852101),(64,5030552625516973389041000359534712),(65,900812294652559497),(66,1080987069898621072),(67,7674638256168252801037),(69,981902380337037398),(70,14020966716625669070893),(71,8117414157133615865989),(81,139104395952316),(82,14429896825),(83,8892330548759025148061),(84,2271899778577775274351287710793772),(86,14757679017633627095070),(90,619041958920279965994392551591),(94,194065480204296),(95,130857119236286),(107,10551960982613777358867),(109,1085489568940392610),(111,75566055071195379098886291),(114,626462344531041791558292881560),(115,100615985537171),(122,623997346814183088106639982782),(125,84122639171612),(128,9187550532977523703905),(135,14362787961),(140,14905446628855839596585),(150,8523395679382683246727),(163,8892375605650314944687),(164,126458199482454),(168,9224371956933029240979),(169,42041865978753672238946917777914699896),(174,8892330548760434614434),(179,1085495069048881318),(180,132506722295971),(182,85838345315539249942134796),(189,5131994375935408803559223275454609),(194,189339731944670545975797673377001832931305432329404436),(195,544992731194376212),(198,10367538570177045381128),(201,67405731857672160349945996),(205,42041297915282561720822145164371886213),(206,67405731727066671241920652),(220,89464348029139843910148101),(221,31433842382078812268691464),(222,1085494516742758562),(224,626467481986069718775355588628),(228,1387141674136084521),(232,1888223846078719783517709664968462384373722370007296565268),(233,10773348923201055662084),(241,8707908163811694452869),(243,810742502202318980),(244,1026915284316102788),(245,1026919682631049348),(249,17613609726801645310645872814238875652),(251,144296839149656700434263349706304727998468),(252,262474118335261271873208705030),(261,136352931709014),(262,1035923583082487942),(264,106115154485405),(265,19949194611138482535448580),(266,9335169515515287289976),(269,15680200859556904206344),(273,235299515310100),(282,76473118411300978417803400),(283,8892371087755358773410),(285,19949194611137382822494212),(286,1337626270712234020),(288,1806001728584532012),(291,633898146676441616215547707565),(293,102266259734690),(296,65893578449967793822720146),(298,139104060186812),(299,990910128676315293),(300,126034501461787381667758092),(310,8744747577974843482260),(311,71333560125763489279221905),(312,1038062037303736231904865666833974012985317440367322856825073839554580),(313,108312969494662),(315,544992733879042096),(316,5192923329041010049393837890355357),(320,9150670547930928717944),(321,2150175607069896720337864199553028),(324,1153058956312453295),(325,828762948898250902),(326,113260906135695),(329,619042563678369192688057835670),(333,633901773564567400001813487778),(338,152464114477142015958780054190553332850734),(345,869299193969549462),(356,1085473625552068770),(368,837769598330101906),(377,544992731194359816),(385,139104932700348),(386,11437260579115939127321),(387,71939646596761015520010423),(389,76473745654672370307825840),(410,1121498023382663192),(415,15436677175),(417,1121528814004404279),(418,1441187618108071967),(421,9298023808193998979227),(422,1126030763625996447),(423,138000387637410),(424,563009331411796028),(425,124258908332187),(426,544992731194376200),(433,76473745596095335159365794),(442,136904768495797),(443,1261055726500126740),(444,1121528813870366817),(445,69218419633349396719222920),(446,869298643609600157),(448,6678505075586893078685),(449,1139514621721690274),(454,596757225045675537248810188957),(457,1044961022799282309),(458,122609976541214),(460,1139514621251829917),(462,1441187618913329169),(463,1135012671898681500),(464,9261130317297867784340),(465,1135011022027219100),(466,9187550532977523704007),(468,968375087236792479),(470,991299),(471,3579091732649453518896),(473,139104932954300),(474,163279154626568),(475,106115690315806),(477,869299743725289634),(479,106115691282594),(483,869299742987010207),(486,860288145685758111),(487,105015642783906),(488,105014904504479),(489,8523220018653901873302),(493,77380587507742247090569374),(508,77380587377132908953485472),(510,32040297760945562395926534),(511,887298196832829572),(512,896305396087570564),(513,950348591616016516),(514,124804368744580),(515,1441220604597854239),(516,218258158952452),(521,1040457421494231173),(526,1026932878649892996),(528,1468229558850871302),(535,963883583378350214),(536,1035941177416278183),(537,1035945575865442438),(539,8707894637619850805385),(543,1585335794821341201),(550,31433842382079911780335624),(551,111225787599528250737033264),(552,1126021966526472382),(553,77378632022261646301052944),(554,86441664455166845994090518),(555,544992733879058492),(556,15053020595190753755202),(558,923326993851793540),(560,9445773403368434622639),(561,932334193106534532),(563,137454121574547),(564,986377388634980484),(565,119860593524899),(567,1585335794821480477),(568,193520556818509),(572,103366442524835),(586,13577312604388730724400),(587,154487894032464),(589,1139537714418819234),(590,1153054011261960382),(594,1035950524204638342),(600,8523328117690885988497),(607,408554369103544751602471739409),(613,72845344589573134576918664),(617,69822882498108619129757831),(618,9150490359409638965264),(622,120960709066900),(623,137454121885874),(627,8523301086194899755143),(629,1044961022799282325),(638,122608969900183),(650,1153058409375260853),(654,15436906723),(655,1860038329325281306),(659,1121513968785481862),(675,1139534412461129885),(687,846777897163571333),(705,1153058959735111855),(709,309519165960709828213360525348),(710,140754468872397),(711,107599010140684363212816420),(720,77380476912862689488027807),(724,619042261483807790925434208406),(725,230905831325756),(733,4612194980714980483113),(738,1035937873579024425),(750,140754468700333),(762,279807395833728110513388732462),(764,623994324093810174514053849224),(765,69823804902881143901438114),(766,126458199195703),(767,13614165527149926465544),(770,1117020816196051064),(771,810742502202318997),(774,8523224525002509770911),(775,13429734148748914294828),(776,6789217068525882196125),(787,1080994217999302828),(788,1135039063399170220),(789,616563963369094323335022846103),(791,111225344837137533896097839),(792,16711860310),(793,33551602663459632861003820),(795,1085494518957596873),(802,5132068668962635871980456785469597),(803,1080995317645164718),(807,34156213174255431157792848),(810,111225344864159682556985361),(812,9335137999114995163298),(814,74960817064825511073480744),(815,633901773896617818122308255906),(818,8892402627796626940069),(820,9445818460806728720560),(840,76473819477679111768170593),(841,77380587593326032367927453),(847,1711436585125814331),(850,1080973868241920017),(853,3568263527607189246879915393821370851401130001),(855,28136727877345126152254816876339747854355697704980),(857,1139537714083274914),(858,9335137996366081876130),(861,614073573708567749238702841976),(862,824246153520529555),(879,136904768757944),(889,19948751844240868136501252),(890,3481897),(891,1067478469435760772),(892,7674638256168252850309),(893,1153060606720876727),(894,1751958533056086060),(895,1441187618913361937),(896,1823994134176776196),(897,3318039),(898,1842008532686258180),(899,99516138307731),(900,292768064666509348),(901,693313524393284977233418723336),(902,3514653),(903,11843318661460032880688),(904,563003286043926557),(905,8560118009301034123397),(906,3318025),(907,1585320400517718047),(908,3350797),(909,1139543212379529385),(910,136904701681871),(911,1711436585125814325),(912,5192923326016924383199722054869079),(913,3481873),(914,3547409),(915,981886983952621719),(916,9445872513900143747292),(917,76473450290564718738555040),(918,1896074823731028036),(919,262470492037476332793191841836),(922,3449113),(924,3514649),(925,3547417),(926,77380144830940816776732848),(927,9335137994716210602180),(928,3547421),(929,3383583),(932,3547423),(933,3252517),(934,1139537712271302818),(935,98967322140813),(936,8892199939423304171680),(937,4612172460519632535612),(938,2292174757820739162940198124306436),(939,1711436585461653596),(940,62870636653085369849487496),(942,3547433),(943,1769972931565568044),(944,120960977502356),(945,1783483730447679532),(946,14499618272979467206722),(947,1819512527466643500),(948,1842030525603495980),(949,12876304794493026664514),(950,14942340130748496445506),(953,1153058409979633848),(954,1585320400987488287),(955,229252201357332),(956,3121461),(959,3547445),(960,3449143),(961,1085497268072390820),(962,1121526065091354820),(963,9187519006128649724039),(964,69520245219352135872135336),(965,16980123805),(966,1121527164602982497),(968,1153058409308528824),(969,77380587377136758519431341),(970,2039904),(976,3547457),(977,1261037034668236822),(978,633901773564535889646083891357),(979,1130507972356915350),(980,32039854985043497856811012),(981,1044962122311262409),(982,1153058959735447774),(983,67103463518288104782012566),(984,1824013929413140486),(986,1067452079008948356),(987,1153054009651085471),(988,14610298737421724516418),(989,1139548160517439645),(990,122105418783588687511167017),(991,8560253110688288637014),(992,9187347846801680384148),(993,1441187619047546897),(994,1080994217999245484),(995,71637304344289428509073540),(996,109960961769604),(997,1387144422915022868),(998,7084252354570109820981),(1001,1135026966690889852),(1002,138554573168781),(1003,71939646596753318401589398),(1004,963850593599782998),(1005,1040457421158686884),(1006,2398346971949840908308),(1007,1387164214124421140),(1008,1387164214594281513),(1011,2892073),(1012,3023201),(1013,3514721),(1014,1134992872366907445),(1016,3416421),(1017,1135039063399170237),(1018,111225344864159681416273961),(1019,1585320401323089951),(1020,1026930674324283433),(1022,70126147096801536703266948),(1023,70126220762173494038659208),(1024,1878056573977665577),(1026,1117012568181407864),(1027,693316547372101469488722157590),(1028,3023145),(1029,3481969),(1030,1878060425221546020),(1032,4612194980714644938793),(1033,139104396026076),(1035,1139547611097137321),(1036,1711436585461653564),(1040,122113314206249757130080309),(1041,77380587633869427754893516),(1042,869298644079460514),(1043,9445818464106941358256),(1044,6789226075725002719382),(1045,27918278760),(1048,139103321907359),(1049,869283249304879120),(1051,7121289990349184696480),(1052,16913195132),(1053,16980476129),(1058,8523224525002509721750),(1059,16643981408),(1060,3579060207449779937300),(1061,67103020796430335752716433),(1062,127008962584740),(1063,67405252188283597323616392),(1067,1139536614974398628),(1068,93096438398014523319951380),(1069,192333344217947059173069861305851188881128024260681748),(1072,1139547611097522360),(1073,810733703222796349),(1079,824256599485046934),(1081,100617462030469),(1082,1031424932129874068),(1084,1441220604597878837),(1087,126459139768420),(1088,9482747977199800098966),(1090,72844459150362295791755409),(1091,1153058409308151977),(1094,3023169),(1095,9445858987704206065728),(1096,869296994543542434),(1097,1080989268317249641),(1098,8265145769249180598430),(1100,1261030437329993745),(1102,5192923329041194566386265514852509),(1103,900803498021822473),(1104,1040457421293019305),(1105,9335137998564367016093),(1106,9445872507299181199522),(1107,950360688592978068),(1109,77380587633858430155210914),(1114,1085494519158726825),(1117,72845455265533977341075592),(1120,563009331411722288),(1124,1044962122512515238),(1128,136902084051008),(1129,1711436584387518493),(1130,279807093712985176152765308945),(1133,123157516910679),(1134,16711598134),(1136,563003286044024861),(1139,1044962122512392367),(1140,139104396042430),(1145,61151627840759837748313717404443615249),(1146,136905372795064),(1151,292766964685078564),(1153,633883637721715641268445642897),(1154,8781650096413811916950),(1155,1585335794821365789),(1156,77380587548269695196299426),(1157,1139516820879220884),(1158,623994626140793147029368209580),(1160,1116972980930379896),(1161,616563963369094323334083297414),(1162,1031445275041407124),(1168,14020088505352482988085),(1176,15089828501747556081668),(1180,1121523316177813670),(1191,4706091024657542299553403883536518),(1193,1711436585125765173),(1194,136905372786914),(1195,131957302001805),(1200,3579060201952221798408),(1201,2892057),(1202,106115154485398),(1203,3468379737509561810964),(1204,1787965337157812228),(1205,138003474841748),(1206,12618009843414641926169),(1207,3383639),(1208,3416445),(1209,62870599741582824055120008),(1210,563009333559541852),(1211,563005485268844621),(1212,130856582103199),(1213,1071984270166614182),(1214,544759509646406076895413289100),(1215,140754468831452),(1216,6936791021115222950025),(1217,1387141674135953433),(1218,16711581748),(1219,12080578612),(1220,16711680064),(1221,12885884992),(1222,983064),(1223,16711352344),(1225,139102986444988),(1226,3121473),(1227,141295566651456),(1228,963857191877664901),(1229,140754468700348),(1230,139102986444981),(1231,1589822351347335190),(1232,828762947891486870),(1233,828762948696793238),(1234,8560329705973257527465),(1235,2892097),(1236,1085493418036633764),(1237,7121267464103569645718),(1238,626467786025566774630070681732),(1239,8486529217774857560160),(1240,14362935351),(1241,3416373),(1242,77380587624842434270453880),(1243,16644759672),(1244,9445872508951536042172),(1245,1085498914319466658),(1246,103366442524819),(1247,896315842521899142),(1249,154485410668564),(1250,8781695141206178586793),(1251,7010591510958125162646),(1252,1080994217999442085),(1253,139104932921528),(1254,70124818818631641123307656),(1255,1080994217999302833),(1256,950360688727212182),(1257,16980385980),(1258,1085473625686139025),(1259,563003283292266521),(1260,594282856124500891624589729940),(1262,15089945617330784911409),(1263,8191196629828961018006),(1264,1153058409375260841),(1265,209460992057380),(1266,2629929),(1267,1044961022799585444),(1268,140754468847838),(1269,1153058409979240617),(1270,1022421581367271574),(1271,76171182117838041390874820),(1272,136354877866071),(1273,229256563753020),(1274,3449129),(1275,13614165527149926465572),(1276,563003286044246076),(1277,563003285909930044),(1278,76171182117838041390874757),(1279,229256563884092),(1280,828762948898160788),(1281,1261037034399662085),(1282,9335097462319832735945),(1284,1126024165750956215),(1285,89464348029142593159110694),(1287,7464832940408710983637451789680681),(1288,633898145016018457555637633181),(1289,3579091739246523301948),(1290,292768064666509332),(1291,16644882519),(1292,9445818464106941382829),(1293,188572754493532),(1294,1080989268317282413),(1295,1261030437330010129),(1296,1153045212417122463),(1297,153941761531924),(1298,846777897297813668),(1299,34156139369260889183748144),(1300,1040433780048076967),(1301,66497856896837421320347788),(1302,139103389237426),(1303,896317493198864519),(1304,990912328638914717),(1306,2531609),(1307,614075085788296581294037450872),(1308,66497856833789775383339156),(1309,828761849185280148),(1310,900799097895395409),(1311,1121499673590669476),(1312,66498668616648501276983430),(1313,2629913),(1314,1044962120431952038),(1315,2398355979149095649300),(1316,9224227824150620070042),(1317,140754468847806),(1318,136903023714438),(1319,154484940767252),(1320,569516195697485668369336287366),(1321,194067829268500),(1322,176473294159880),(1323,2398346971949840908296),(1324,11843025890646184722440),(1325,66497856775239681491239059),(1326,270245116378267668),(1327,1126026915335233695),(1328,633883637574137181230851162269),(1329,136353804124215),(1330,3579091736498750930966),(1331,633900866575063791049565986994),(1332,154489773064252),(1333,77378373727311667765043360),(1334,869296994543485073),(1335,16644751542),(1336,633898145016036472505312231584),(1337,8523251547150365376687),(1338,123314603042287727034376258),(1339,136354475016279),(1340,869295895434641574),(1341,123159664599136),(1342,66497856896837421320347796),(1343,139103120662711),(1344,140753462124734),(1345,1022420481855627428),(1346,1022418282630906004),(1347,8449626707038779580580),(1348,8523224525002509566087),(1349,3763487110841554223108),(1350,89464347790445215033270289),(1351,8449437547608159715461),(1352,77380587359119061139497122),(1353,137451705065567),(1354,1080943079768596521),(1355,1445724207446794300),(1356,8855301943827497287845),(1357,124809335308436),(1358,1261055726500126728),(1359,1139516821281816738),(1360,9150620954452514644009),(1361,8053768216),(1362,132506655170758),(1363,544992733879058480),(1364,104465954168995),(1365,1135017067729657917),(1366,1080973869852729385),(1367,1153060608667254963),(1368,9445732860525622345887),(1369,119687567288493311217205314),(1370,111225344864159682825683021),(1371,1261023840260128773),(1372,1585320401323122719),(1373,614076294861681134167680811156),(1374,9224444015624163000482),(1375,990907379897245829),(1376,1441214007528095785),(1377,1010265462141191375150966882370),(1378,132506655170726),(1379,3023129),(1380,1071984270166999175),(1381,1126036812013772990),(1382,1153060607727427743),(1383,89464347790445215167488017),(1384,1062975421308764293),(1385,1117018059497611305),(1386,229252201357348),(1387,176475643224100),(1388,869298094457921700),(1390,139103120662718),(1391,8892199941621991866527),(1392,1261038134314082312),(1393,20771337592410081520240230993746149422),(1394,11806208970290171781141),(1395,89464348029149190027550728),(1396,57430876234641815261855886),(1397,869295345343078550),(1398,8560329705973257527431),(1399,1085494517279801510),(1400,1585329197751697485),(1401,59847953106111429574983815),(1402,1153058958460068023),(1403,1387177408666705956),(1404,14610298723676822274079),(1405,77380587593330983257538729),(1406,1085497268072390852),(1408,111225344855152482161532969),(1409,277330608654923736974124138512),(1410,76472970796814341418229908),(1411,1085493419445690537),(1412,869298094457921684),(1413,139104396099806),(1414,9445818460808339390640),(1415,1085493417432424617),(1416,14905446628856040955950),(1417,101167217795220),(1418,53199193144132843315757192),(1419,1261021641035620359),(1420,139104194642110),(1421,8707894651363545030829),(1422,71637415024765417651994760),(1423,8523224525001905586323),(1424,208915598762076),(1425,1035937873579024485),(1426,1711436584052072507),(1427,4503148070659668846165739286274198),(1428,4706083587042524787242653369860265),(1429,9150409306713055330424),(1430,77380587633858430155284642),(1432,1153058409308160169),(1433,9335097462319832473769),(1434,8892375605650314879142),(1435,1117015316825890936),(1436,9150233644884560453681),(1437,614081130122143145027645145104),(1438,1950106469487812616),(1439,9150670559476404813944),(1441,1085494517682479270),(1442,77682044239922806981468310),(1443,3579082725450198777904),(1444,3209972179398599802899),(1445,60150848751903525773131908),(1446,1121523863517585577),(1447,69823915520293541906776200),(1448,1585329197751697425),(1449,2150098845719631791801134055735300),(1450,1441214007528112145),(1451,62871780364728738858016904),(1452,4169401061503622692881),(1453,1153060608331341983),(1454,77380587633858429014261917),(1455,1139536612759691426),(1456,140754468593854),(1458,1035953272043544681),(1459,8560320698774204096645),(1460,851279296895164548),(1461,70126220951326327857029282),(1462,9150296695277598482455),(1463,58337460022481582682325154),(1464,119860593524936),(1465,1265544484197007380),(1466,124809201172684),(1467,132506789404792),(1468,42540184515161372906173747155338453165),(1469,70126220762173494240026786),(1471,1261030437330010119),(1473,9224412490428382109855),(1474,1080990367828877417),(1475,9150233644879728287753),(1476,1878056573507805204),(1477,1265567024185417748),(1478,16711745632),(1479,136352931709024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743026,get4 s2743026 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743026 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210c492807b0335 0x6a459c419b897a 0x191431689d90ca6 0x15dc2a98a5f0da6) (w 0x1a3c45481030336 0x2cac300871b12b2 0x2b612080ac8337 0x1cdc405819b10b1)) (q (w 0x66e09b873b0fde 0x112c117840b139d 0x22840e3807b0bc2 0x107c1758843124a) (w 0x1dd44b684b3097a 0x1ae44ac819b1106 0x614138868f0e36 0x1cc439d896f0fde))) (q (q (w 0x216c47c81d1026e 0x70410086af1336 0x66e29d8214830b 0xba20e8c2850495) (w 0x6160c2821586b2 0x92c1cd81a912e5 0xc5c16e8aaf04d6 0xf7c05d83a71086)) (q (w 0x12cc4cd835907c6 0x220c02d810b0a5a 0x4f409b85750aee 0x221c45488f906ee) (w 0x2202120c2010e42 0x154c5c142719446 0x14b4354819b0aea 0x2dac0398910850b)))) (q (q (q (w 0x210c49285e109a6 0x19d416e82df097a 0x15dc38d886f12b2 0x145a039c8a90402) (w 0xf9e117839b8bc2 0x134e100826704c2 0x1ae412e826307cd 0x297c16e824b09a6)) (q (w 0x1cc2a9868f10de 0x220c02d810b050a 0x22a41bb813d026e 0x1fac3cc824104e2) (w 0x6143be89b30e72 0x1ce0e0820109de 0x6162ef83291395 0x1ce0e08073127e))) (q (q (w 0x70403981851199 0x61634886b680e7 0x1ce03988dd11c9 0x253a120c6e9110d) (w 0x8544e942718402 0x8561bb87331366 0x233410a88311105 0x142c47242158482)) (q (w 0x1ce0e08073042a 0x1c4a10ac6eb110d 0x2cac16e88910736 0xc841e189ab061e) (w 0x392120c8a90402 0x39610a88a909de 0x1ec035858104e1 0xfac0d989cd1652))))) (q (q (q (q (w 0xe441c7837f153e 0x80419083f901ca 0x13bc10a82411152 0x18141ee8699132e) (w 0x854454849b042a 0xccc3758b3080d7 0x704039806b11ca 0x99c130822e80d7)) (q (w 0x101420089a480e7 0x151c2ee890881cb 0x1d9a0d9c5430db2 0x197a10ac35d06d6) (w 0x8be34786d90ac6 0xc5a035c67d00d5 0x272a120c3cf05ba 0x19f442e85df066a))) (q (q (w 0x8ba035c1c100d6 0x1a1403541c18a86 0x8be07b8a5a80d7 0xd94176824f07c5) (w 0x9c62878918849f 0xffa142c54d16b9 0x10542358013002e 0x10441ff43358836)) (q (w 0x1c943f7439b8a2e 0x46c5bf43e78186 0x177c44089e087d7 0x10740038a4c87f3) (w 0x184c1858a9b093e 0xc2e15c8b350c32 0x1e7c202cae5043d 0x4ec39b87390dea)))) (q (q (q (w 0x248c2e4891a8937 0x6160c288a2893f 0x227413c81fd0615 0x1a4c31c850f0bae) (w 0x61213cc6e70a9a 0x616373854d0722 0x21a2185c67d10e1 0x6ca1c8c86d0a12)) (q (w 0x134e28488d7112e 0x150e3478b5b0509 0x15342ee89090509 0x134c53b45478d1e) (w 0x1a1403580f10722 0xc2e078830a8723 0x19dc104839b09d9 0x153435e8311062a))) (q (q (w 0x189a1cdc3d71552 0x29141cc87bb00e6 0x13b448a84350816 0x11142f0854d0d1e) (w 0x13b2039c54d09da 0x6444cc44458816 0xc5c1cc818102fe 0x201436086410132)) (q (w 0x1eac2d884270802 0x19cc26d84d9134a 0x8042f080730cee 0x1ce45485470a9a) (w 0x7340d488d51085 0x2514569860113b2 0x18341cc86450f76 0x2cac20884ed0cee)))))) (q (q (q (q (q (w 0x153434785710736 0x1cc45f89591152 0x2c4402f87008323 0xf841f1813b0762) (w 0x2b4a1ccc7a10e76 0x17c24d85b902a6 0x25b43ba84b51516 0x45c1cc87d10fde)) (q (w 0x22fc15581911106 0x167c2778073067a 0x153407680f301d2 0x24944ac890f12a2) (w 0xc2c3c5867d11f2 0x13bc537839100d6 0x54e34288e480e7 0x22a443886d70a8e))) (q (q (w 0x1cc03580f10cfa 0x1e843ae840480e7 0x61413c83368323 0x3c4434418590c2) (w 0x9e444b854684f3 0x4ea13cc6d50a1e 0x5a435a430b892e 0xe6634288648723)) (q (w 0x225c2a1439b81e2 0x9e436a850f0736 0x116c22f856e8737 0x28a40088912880b) (w 0x1a343208337050a 0x143c2c085d10f1a 0x1adc1c285dd0f16 0xa1634786d50a9a)))) (q (q (q (w 0x208c2eb81690309 0xf6c46d8405050a 0x15343c586b7070a 0x1b5413c839b0732) (w 0x3a4277850b0d1e 0x1ae039806b01e2 0x2614035867d1199 0x6a40bd407380d6)) (q (w 0x5ee29a872e82d3 0x1cc0c2c67d10b9 0x20d2039c073131e 0x2c7a13cc2ab055e) (w 0x32a142c3270242 0x19dc18743378156 0xe6608e8a1e870b 0x621cdc4d90cf1))) (q (q (w 0x97433340198d02 0x2e2a1edc4a10c36 0xb8224dc7a301e2 0xb8633c84ed01c2) (w 0x4f2269c0f114b9 0xd9c269454396e6 0x166c30384ec89a7 0x22941ed89e88a8f)) (q (w 0xf2c3db43db8c76 0x15be08e8a5c8ac7 0x190c103842b0b6d 0x181606e8108840f) (w 0x5fa303c5d516d5 0x11ac201425184a2 0x4663b6811888d7 0x2afa306c5350af1))))) (q (q (q (q (w 0x1a0447846198822 0x33c13480288c37 0xe3c1c580368053 0x184c39489b90cda) (w 0x9a615f824a806f 0x9da23cc4791111 0x183231cc2ab0b9a 0x414582460d8972)) (q (w 0x1dac29c46438a9a 0x19161028a448a73 0x2ada329c0631261 0x18c501465f80c6) (w 0xdac15183e28d23 0x15d42988a748d27 0x4743d146a98aee 0x3cc07687048d5f))) (q (q (w 0x1af62618b568d6b 0x112a36cc6d70f49 0x8d2373c5e9081e 0x17a44f342358bd2) (w 0x120423e85948dd3 0x3c43e5447d899e 0x151e58d85468dd7 0xc5a389c4d91461)) (q (w 0xab4546471b8256 0x1c6e104871a8e43 0x235a394c1e515a1 0x1a0449d476b8d0a) (w 0x1e8e340891c8f1b 0x24923d2c8010fc9 0x13bc53747b78cfa 0x225c1b1876a8f97)))) (q (q (q (w 0x144c3d180730f6e 0x129c323476b8f6e 0x1e9c27f828f0b5a 0xa3e36786d10cde) (w 0x51c2d782470495 0x1b3433686950d2e 0xf143718635037a 0x247c281892e828f)) (q (w 0x129e0838a8e848f 0x164c13386590c4d 0x2a4451f83b30606 0x7bc0f943038a2a) (w 0x180c2e4865083df 0x434089870483e7 0x71433c43b388b2 0x15c18b41c38386))) (q (q (w 0x145633e889a838b 0x1c4a2c9c89f116d 0x10a42d746478a7a 0xdcc4c146598c7e) (w 0x4ec00f81368e27 0x20c634786b8803f 0x20d62c085d10b5d 0x15e55280571589)) (q (w 0x2c0a0e4c3710391 0x16aa14fc29f0542 0x12e455a45ab8e5a 0xdbc07d82f88e5b) (w 0x166207dc2e306b2 0xd2453348598ba2 0xfcc12e824b069e 0xd261e2846107ee))))))) (q (q (q (q (q (q (w 0x284a1f9c37d0301 0xb2242dc55b0a6e 0xb263c483f705ba 0x1ffa099c0dd0265) (w 0x3923ffc3290bbe 0x804118806f00ee 0x231a037c285064e 0x135c0e140e58cfa)) (q (w 0x22b433e87d90d1e 0x12a425789048387 0x1de44694327834a 0x22241c584788953) (w 0x1b4458c86f088f3 0x21961b9881090c3 0x2032440c5051151 0x140c28a4887839a))) (q (q (w 0x2c4888889912e 0x20aa448c011002a 0x143c44b482b9712 0x6ea448c891113b) (w 0x19f448841bb8556 0x229615783e29147 0x1a723e4c5030f91 0xb5c51648ad8c12)) (q (w 0xb5c41287c09163 0x20ae2e6882a8f83 0x1f24045850f1145 0x1174231846916e2) (w 0x25c43ab408b9122 0x166c1318a3888bb 0x96c543446384da 0x16bc10085f288d3)))) (q (q (q (w 0x14a400b45f38b6e 0x1d5e2c084290cf2 0xd4e38384db06a5 0xe6a451c5d31249) (w 0xb4225439b8d2a 0x1654133848103ce 0x45450f48b393de 0x25940298a7891a7)) (q (w 0xbe2029c2d70632 0x1b419b48db81fe 0x1a8c4ca8ac0866f 0x9d41dc48e386de) (w 0xed61da821e8773 0x4ea478c5330af1 0x241608e82e7146a 0x1c22484c2bb06f9))) (q (q (w 0x14f4006491386d2 0xdcc176494f8a96 0x2c5c158495f81e2 0x1d7c38087710236) (w 0xf8c1ef82750ece 0x5e41a581808ebf 0xd2e2c0885882f3 0xe962c083a51069)) (q (w 0x38601a80e10801 0x4223b8c5031189 0x12f424b4109800e 0x2a040804497943e) (w 0x20d61568ace8203 0x216653089091205 0xa6a481c4c50e79 0x2bf214dc2bd153e))))) (q (q (q (q (w 0x242619a82bd8c2a 0x1eb2374c1df0dd1 0x185c57e47ad8dc6 0x2d444d388a492e7) (w 0xa6e376829a9307 0xa24c2cb5f16c1 0xa615d81ad015e 0x2c2a4c2c6db1309)) (q (w 0x16324c7c63b0ad2 0x4a4189458d8dae 0x1094373499185be 0x3dc276442580e2) (w 0x422373c40f09b6 0xdf45154109801e 0x13724cac2bb14da 0x1b8c24e49978836))) (q (q (w 0xf8c1d88ae2893b 0x27a24cdc40707c2 0x1a3c36788ab0522 0x26ec55e42918dae) (w 0x16042ea8b329157 0x1b4c338830e934f 0xd1c12e81d09357 0x976263833683a3)) (q (w 0x6a453683bd15d1 0x3c41b98a5c866f 0x2574438898710ba 0x4e62c98138868f) (w 0xef642980f110d5 0x3c44624593918e 0x14040c28852918b 0x12320c2c50d0a16)))) (q (q (q (w 0x2d4a049c4170126 0x25a2463c10d0226 0x1bf24dcc10d0226 0x2bb237ec3b10756) (w 0xd3c33c49bb884e 0x542c082d709b6 0xbf24e0c2450492 0x165c13589cd81f2)) (q (w 0x1604102824b03c2 0x273e4e0801505ae 0x38c18b86c70cf1 0x273c2d882d701ba) (w 0x9ac17e40e38b02 0x92a135c1e10b2e 0x2704071826b11ce 0x38e16b8581002a))) (q (q (w 0xffe2cc839307fd 0x16bc104840103ca 0x224407185810b62 0xffc0f2808a9383) (w 0x9ac272859887ff 0x1b1c1e7867903c2 0x8242d98055062e 0x38c16b858107fe)) (q (w 0x2bb2071c9c11122 0x188c1e7426b885a 0x270652a8ac089cb 0x1002451c5d11145) (w 0xf3418b8055024e 0x273e16b81e503c2 0x38c2e885d30f6d 0x1ede07185d3122e)))))) (q (q (q (q (q (w 0x1ca429184870019 0x273c0ab4523932e 0x1394276859b0a96 0xc5c3ab8529082a) (w 0x1004094870706a6 0x135c4df86790a46 0x169c3db842d0852 0x38c44882d70b02)) (q (w 0x152c2b5815689cb 0x14a426b841509da 0x55c2b4801682af 0x1c1c1a984ff0a52) (w 0x135c33c84e50252 0x1fca0abc58105ae 0x1ca417e86ad090e 0x16da0f2c99703ca))) (q (q (w 0x4c410484ff0d8a 0x79608381e486a7 0x7943e480f902ad 0x160426b867906a6) (w 0x139407185cf05ae 0x79633e88f882af 0x1ae21a9c6970bf5 0x19f445c44e58a92)) (q (w 0x14a633e89168a47 0x228c0ab80e30ba6 0xa6405640e381c6 0xa8415380ac82af) (w 0x20940f08ad88533 0xe6c00945a78776 0x4c4544439b8c7e 0xb5c51d88288b9f)))) (q (q (q (w 0x215c5b484e48cf3 0x160418b83cf134e 0x187c347820901c6 0x1b162c088568d2f) (w 0x181a272c68f09c9 0x1b142728b6904c6 0xb7430f80e30b02 0x145a131c0130d2e)) (q (w 0x16cc49c85d31076 0x98c02a81230262 0x4c10485810c3e 0x61c462886884c7) (w 0x1c9c0c2817d1146 0x79c24682450afe 0x15042cd8b690e9e 0x4c40958517066a))) (q (q (w 0x4c071810b0246 0x174c2dc89391142 0x139610485810b66 0x2dc43783d71441) (w 0x13242be808300b2 0x212041c541091a 0x13742468109035e 0x2154078886c816f)) (q (w 0x1dfc3f582eb0aea 0x1dc4344881f103a 0x2dc296854b124a 0x1afc18a833d07ea) (w 0x135c27f85530d92 0x16e449c80830a2e 0x16dc32085b30ba6 0x166c3a781c70412))))) (q (q (q (q (w 0x20e45080e30b02 0x233447c891312b9 0x1fb43e688fa816f 0x218c56044c985ce) (w 0x233c46188cb115e 0x207c3d0877f0992 0x2de05b857d8d12 0x50418a83a7078a)) (q (w 0xc8c41b41418412 0xc8c2be89248647 0x16e4009854b0282 0x22ba0a0c2090b66) (w 0x202c26488cb0fea 0x1a2440f881b0efe 0x1b3c1d380b68993 0x1c4205bc6f10ce2))) (q (q (w 0x23b447788670ab6 0x132446188fb10ee 0x220c3f6885a8993 0x25744388935127e) (w 0xe9c26488cd11f2 0x5f419180b7062e 0x1640ac8405018e 0x12cc042806915e6)) (q (w 0x141c2868141091a 0x79c12284690106 0x166c0e38b690e9e 0x228400980e3066a) (w 0x16cc2e985b91272 0x8242c085b70c5a 0x22c448826309ca 0x4e433e859280b3)))) (q (q (q (w 0xd1c344881f0e76 0x15ec4be80cb030a 0xf7437284e3111e 0x11c026833d0a2e) (w 0xc3c08581230262 0xb7438d8a09062e 0x120412583cf06a6 0x1643ea8623090e)) (q (w 0x16dc2dc85d30c82 0x16042d988a11272 0x98c009820901c6 0x165202cc8910116) (w 0x92c3118069866a 0x1b3416e85a30c82 0xf1437287a7062e 0x90412540838b02))) (q (q (w 0x17543ed88e703b2 0x5f42bf848c810b 0x188c08485470136 0xb741e784ed02b2) (w 0x28bc18a89d11342 0xcd42a08085067a 0x15404180e30b02 0x224428582090026)) (q (w 0x1e12041c08b00b2 0xfe419a834b0f6a 0x10b407180830a2e 0x22c02c8055084e) (w 0x20e33e893680b3 0xcd403487c70695 0x1e12042c5d10b02 0x25ca05bc48b090a)))))))) (q (q (q (q (q (q (q (w 0x11cc39740c7881e 0xf8c1ef86a704ea 0x25a2046c08d164a 0xe9209cc65f07d6) (w 0x19fc44541418ba2 0x68a0bec3c5077e 0x2654069414d829a 0x90636d86fa830b)) (q (w 0x382122c6e30ac5 0x1b5c00240e1837e 0x6fe2f28902800b 0xf6a131c3c10b4d) (w 0x1b5418142758dae 0xc8e2b683268607 0x265201bc6ed006d 0x2c4c33c4327835e))) (q (q (w 0xd4e0768b48868f 0x8fe152823f053d 0x2e2046cb210119 0xa1e06980cb050e) (w 0xa7e4a685bd128d 0xa963ea826d02f1 0xe9616f84130115 0x1bfa15ec40d0579)) (q (w 0x22241e743db86da 0x104e006808a87bf 0x1232234c5190d41 0x2dba04dc09b0c3a) (w 0x50c0b544738632 0x25c12e416b8342 0x12161928a1084bb 0x77c20d8a9b0b31)))) (q (q (q (w 0x271c583824a8837 0x132618882dd13da 0xd24535820d14f1 0x19422644e58246) (w 0x18d45bc83ce8a1b 0x1b7431a81008a33 0x122624480ce8a83 0x16522a3c6e31619)) (q (w 0x1aa22b1c40d163a 0x25a4382857b9566 0x20c4ae457d8476 0x168e28985070b27) (w 0x162a2d3c2d70625 0xbe417d8359038e 0x894272458b8c06 0xf14346813f07ee))) (q (q (w 0x4fe5758a790dc2 0x24b2112c38f0f25 0x194c09e438f81c6 0x29d447844e5826e) (w 0x15642aa84590b6f 0x1dc407245bd9586 0x181e08b89c081cb 0x9a2072c0e5130d)) (q (w 0x14dc5a342698596 0x267c3fb465386de 0x18ac1fc46798ab6 0xfe427c88a08c57) (w 0x17540ec806e87f3 0x1fc01781e28d2f 0x2d3c1618261086e 0x2dec0ec8697045a))))) (q (q (q (q (w 0x80445085d500aa 0x92c1a78a0883c7 0x10de24389ee84c3 0x16b627f85ad0da5) (w 0x24d4537867b071d 0x1a5e41280e4871f 0x1ea2353c38b01c9 0x13ac17f46a9804e)) (q (w 0xc9c58a44eb9506 0xf1c0a646c586fa 0x21120a6ca6d058e 0xe8407241e383c6) (w 0x22741978750858f 0xe862878922865f 0x22a197c0e5065e 0xb221e3c10301ee))) (q (q (w 0x1cac3b983a3078a 0xc942428a7113d6 0xb2644b86ef05c6 0xcfc0a0c6350281) (w 0xe8e16488d71236 0x63a242c635067d 0x3241bc80a10aa6 0x21ec04a891d022a)) (q (w 0xe9c1e583bf0d06 0xcfa04ac2d3112e 0x254565866d12aa 0x86a04ac48500b6) (w 0x16e448e877b03ea 0xd641c689550fc2 0x1bbc56583f50cda 0x3260e68585112e)))) (q (q (q (w 0x3241e58ae110f5 0x2561698485012a 0x21ec48b8395014d 0x29e44b88d30732) (w 0x27541d3830510f5 0x3b407981ef07ea 0x1f7c0e48af706b2 0x1d1c4d987810fc2)) (q (w 0x20f416980950e8a 0x247c47e86ef014e 0x22541364095839a 0x198c2828adf0942) (w 0x6f4486854706f2 0x1a0c48e8b770c6a 0x1f843ef835901d2 0x1a1c04a87331366))) (q (q (w 0x1a6444b85710dde 0xf2c0b540958b0a 0x1c3448b887b072a 0x1df4085811d022a) (w 0xdcc29b87130936 0xe8c04a886901e2 0xe8416488d7116e 0x1a3204ac32f0a1e)) (q (w 0x1bbc04a83330bd6 0xccc40b40958742 0x19ac2518b70814f 0x184c29d85490cc6) (w 0x1dac2f180370536 0x245a064c8970dde 0x249c05380c90a0a 0x2561d0850f012a)))))) (q (q (q (q (q (w 0x254053c6871319 0x245a04ac50f171a 0x1bbc28287730f46 0xc941a188d68193) (w 0x151c2bf8918822b 0x454341891d0a82 0xc941f683e511ae 0x25628780950192)) (q (w 0x12a44af40c98742 0x5ae0758282822b 0x92c0be834f06ad 0xbfa0e4c16f031f) (w 0xe2c12a899d1392 0x140c33e893283df 0x21cc072421b92b2 0x248c064821a84ab))) (q (q (w 0x86e18c80e48193 0x9b609881290115 0xc52141c67d0291 0x39214dc049008e) (w 0x40c53e415d82ba 0xc1633d891c8593 0x217a108c21101c9 0x11c429c43198b46)) (q (w 0xcce33e892c865f 0x245a19fc6e10f21 0x17442c089bb04d6 0x21ec32388688687) (w 0x25bc4d9896d0e26 0xda456087970f32 0x26ec4934379916e 0x5a1c5c5d10b02)))) (q (q (q (w 0x119c34a871d010a 0x248a042c0e30b02 0x107c02c838b06f2 0x22c3c3842b0686) (w 0x18ac0538135010a 0x5042c080e301ca 0x1b3a02cc5050a1e 0x230449343438d16)) (q (w 0xd2c0ef860104f2 0x10643c280e301ca 0x29641ce427980b2 0x21041b4889f152a) (w 0x71c13c895b117a 0x38c072834b03be 0x16cc20c851303da 0x1744003845b085e))) (q (q (w 0x16428281410b02 0x6641a189a284f3 0x34c066828d032a 0xf3c54c867704f2) (w 0x16cc1028261069e 0x77c0168505085e 0x11f43c2834b0c46 0x160422d80b70832)) (q (w 0x22441ee85710ba2 0x27f402c80070282 0x1640a085d10b02 0x2de473826080b3) (w 0x18aa02cc50f00b1 0x245a0cac58107f2 0x38c02c819980e6 0x2374289850f0a0a))))) (q (q (q (q (w 0x9e62b387ae80b3 0xcfa02cc0591311 0x16646e8059064a 0x22a19fc50b1281) (w 0x160420a89fd010a 0x22cc48c40858ba2 0x16043c380850696 0x149a042c0e30ba2)) (q (w 0xd2c13381e7000e 0xd0e38e80e30f0a 0x2141a184351231 0x237402c85050a16) (w 0x1cc2858928810b 0x38c28280850a26 0x1660a088dd00b2 0x6540f189bb0749))) (q (q (w 0x237402c83291122 0x18aa02cc5810ba2 0x21633a89a509f2 0xca45a286c1061e) (w 0x5062ef89e10402 0xca418780850629 0x502042c5df0402 0xb0c03f41418a1e)) (q (w 0xca42ef87ff045a 0x29a409d407f8402 0x65642a833f06d2 0x65448b867910f5) (w 0x96c119805b11d6 0xa14276852d00fe 0xca44488401083a 0x116c20f85df0402)))) (q (q (q (w 0x1ba03fc50f085e 0x392037c99903ae 0x100406e8a3b00fe 0x272c36f83d700de) (w 0x19cc0858b4d157a 0x13f402a84f90cda 0x27142d887d712f6 0x80428780850282)) (q (w 0x177c44880590652 0x1fe50d84f280df 0x216047822f0115 0x25d2037c06f11b9) (w 0xdb43b4408f8aaa 0x1b440cb813281bb 0x29e41a485a50f82 0xdd402983c508c2))) (q (q (w 0xb5c18f89650dc2 0x6561ea8a728283 0x23da0f1c3c114e5 0xc1c080422f8192) (w 0x249c2dd891a8203 0x23ac142c0e50332 0xc7c192832b0742 0x1bc45b805911ba)) (q (w 0xf8c4a989dc860f 0x1fac3cc882f0b7a 0xda43be89b30efe 0xc1e2878306864b) (w 0xc1a194c4e50b79 0xf1411243078a0a 0xe00180e4844b 0x246a021c04303f1))))))) (q (q (q (q (q (q (w 0x1b8442c41f980b2 0xdcc41e8869035e 0x249c301881111aa 0x734475891700d6) (w 0x224409a828503f2 0x141418383a111ba 0x7e602c849f05c6 0x143c0fc851310a1)) (q (w 0xa1628788b683f3 0x5020fcc06f03f2 0x238a09fc2d7027e 0x180c43481418a6e) (w 0x143c308891b11d6 0x224409f82d7032a 0x143c493413f850a 0x3944488363027e))) (q (q (w 0x164183850503f2 0x9c41d088dd00de 0x66449340598a16 0x4fe400873280df) (w 0x15020ccc5050c61 0x1e5402c85d707ae 0x146443d41f991ba 0x175c448854103f2)) (q (w 0x237402c87730f2a 0x107c2598a6483f3 0x15041e781011432 0x1dcc46e85d70c6a) (w 0x66408b855b00b2 0x22443ca80a703f2 0x273202cc0590dba 0x270c357410185b6)))) (q (q (q (w 0xeba0fcc0f106e6 0x9440c04271855e 0xc1e21184b084a3 0x392195c70701c9) (w 0x153443540ff81fe 0xd0e006846a867f 0x344065825f013d 0x5c0098412813f)) (q (w 0x18fc2b489e8802f 0xd26352884084bf 0xd0a082c10501c9 0x14144d840138026) (w 0x16602c850f0687 0xd2e29f854f002d 0xd8e29d8549002d 0x258c5a843798d66))) (q (q (w 0xcc4072438b9132 0xe261c480e48663 0xa1445f85030a45 0x157c0724285916e) (w 0xe662228516871b 0x2321d0c56d1095 0x162c07243a388d2 0x2acc00e8968874b)) (q (w 0x11bc0b6811b0222 0x1f943868137027a 0x3c43bb82230e66 0xebe1b489c2803b) (w 0x5be0d3816f0349 0x69e25c86090ea5 0x27e216dc2db01c9 0x12ec3a943c18a5e))))) (q (q (q (q (w 0x75407243e58c16 0xbde17b80e483ab 0x39217dc2fb01c9 0xc7c07242f985f2) (w 0xe1e1c380e4863f 0x39217ec2fd01c9 0x3e407242ff85fe 0x3f607e80e481f3)) (q (w 0x392083c10701c9 0xcb407242f585ea 0x76e0ed80e4865b 0x3921f6c98101c9) (w 0xc74072431b8636 0xb5e16b80e4863b 0x392177c2ef01c9 0xb6407242f185e2))) (q (q (w 0x7760ee80e485b3 0xcf20f0c1e101c9 0xb8c19c433d85c6 0x79e17181e68673) (w 0xe7a0f5c2e303d5 0xe5c072439f85c6 0xfe651280e4872f 0x392200c96501c9)) (q (w 0xe0c07244139476 0x106651b80e48707 0x392145c28b01c9 0xacc072441d950a) (w 0x10ae48580e48567 0x39212bc25701c9 0x2c24072442f9576 0x11ae4ce80e4888b)))) (q (q (q (w 0x39223ec61101c9 0x114c07240418082 0x12163a880e488a7 0x39224dc2e30ff9) (w 0x2804072449f90ea 0x12a644280e48943 0x392258ca4101c9 0xdd407244bb937e)) (q (w 0x13b655f80e486eb 0x3921bdc37b01c9 0xb8c4d643818702 0x13e65b380e489e7) (w 0xb82035c2e300d5 0x8d407242e185c6 0x13f632180e4846b 0x39207dc0fb01c9))) (q (q (w 0xb8c03943038606 0x144e171860480e7 0x5e228cc8db01c9 0xb8c459417985c6) (w 0x149e1718b688a47 0x39229cc9bd01c9 0x22c4072405380a6 0x38e07180e48a7f)) (q (w 0x392131c26301c9 0xffc0724347868e 0x426171810887ff 0xa92253c4a701c9) (w 0x11cc07242a585c6 0x15062d380e488e7 0x3922a3c8a701c9 0x13ac072438f871e)))))) (q (q (q (q (q (w 0x40608080e489d7 0x1ba2a7c61901c9 0x7bc072406f85c6 0x4ac09387d881cb) (w 0x14f42a58016824f 0xb8e54d859a83df 0x16d22afc0590bf9 0x27143368673016a)) (q (w 0x10a42b486590c7e 0x159e0fa88e4816b 0x54a2bfca171269 0xa434b458b95ea) (w 0x107620e85988053 0x168e25984bd1675 0x69a06ec35f01b9 0x11fc40245a58a66))) (q (q (w 0x19fc46f45a78a42 0x1a542b286ca8b7b 0x25a423887b88ba3 0x38c00145d781e6) (w 0x89636d82248bbf 0x103430a85e50b29 0x276018809c881b 0xda41b3833f126d)) (q (w 0x1c7c23d860e867f 0x167223dc3690d42 0x24d22f1c5e903ba 0x176448b455f8abe) (w 0x24cc44d8149028e 0x24d20a4c10f11da 0x24cc4768149012a 0x52619f88ec812b)))) (q (q (q (w 0x1dda2fec29d0c5d 0x14c40bd460586e6 0x182634188e482f7 0x15445ba861300d1) (w 0x24dc4eb88528c1f 0xaf4219461190d6 0x130421242bd88b6 0x136c009849b0806)) (q (w 0x100e2f2840f1122 0x10e455285030505 0x153429d860e884b 0x136c26c80128873) (w 0x183e2818a7a8027 0x186616786e3037d 0xc5a307c5090c1d 0x188e2258049008e))) (q (q (w 0x1b4a02ac0550389 0x10e20e2c5a10cb6 0x1b5c40986610956 0x103c309858d0e7e) (w 0x2fa21cc5090bca 0x136420144ab8ada 0x22ac1cf8a488807 0x14f4290852501b6)) (q (w 0xa0a1cfc3cf0d2a 0x143c2818a6f116a 0x140c42682828a4b 0x3421182828b43) (w 0xb422582bd073e 0x103c44881e7000e 0x168421285030bca 0xcf43c4400d8a4a))))) (q (q (q (q (w 0xa0a15ec6e30d82 0x10e4281800d018e 0x143c2818a6f084a 0x108e0718282801b) (w 0x2362006c00d0a06 0x3428185258cfa 0x140c537400d8cfe 0x18ec05f45a18a1e)) (q (w 0x19aa315c4a50c27 0x19d412d8665057a 0x31c30b85950b3a 0x14442078243161e) (w 0x1684212850f0bca 0x1f6402b8282857b 0x19f430880e70206 0x168430785030a22))) (q (q (w 0x188a307c4250872 0x144225405580aa 0xae40fd8071052a 0x279c12581e70c7a) (w 0x103c02a867505ba 0xaf41e784250bca 0xc5a028c5a11122 0x8a4110844b01c2)) (q (w 0x179420781e70992 0x224415e83cf084a 0x183c02881330b42 0x10ca070c5110a06) (w 0x1b8c2c142218c56 0x89c19e820d0573 0x27b418b82210896 0x3844f3866d0cea)))) (q (q (q (w 0x144420780510266 0x109428785030bca 0x224415e83cf0c1e 0x88422540518b42) (w 0x1c01a802b13ce 0x140c2f2840f00a2 0x224415e83cf084a 0x160405b402b8b42)) (q (w 0x179444882bd0056 0xa0a015c4e30b42 0x245420680130c6e 0x140c207802b1536) (w 0x140c2d08423001a 0xae038837a801b 0x127c12a80f91221 0x2de4268a1680a3))) (q (q (w 0x143c281800d126a 0x24d40718a1681c3 0x29bc287800d0a06 0x201a099c50f0a06) (w 0x1fc3f7841f0e76 0x130421c407f8aea 0x886287800d0336 0xe9c44185530389)) (q (w 0x1fac43c87f70aea 0x2484417882d0f42 0x148459f41c58c02 0xefc37180db0d9a) (w 0x19b430b81c511f2 0x22444d489e70b3a 0x142449f85e5081e 0x25742968503126a))))))))) (q (q (q (q (q (q (q (q (w 0x4cc287800d0442 0x19b42d3858a838b 0x96c2ca866b0cd2 0x714371840f0c2e) (w 0x143c0068503126a 0x7e447242278bca 0x257429e839f10e2 0xb4c5c3854283f3)) (q (w 0x3c430c81bf117e 0x2574438855106e6 0x45c03f42558dc6 0x1b44441855300ff) (w 0x152c402863b048a 0xefc0fc828104aa 0x103c44886e3044e 0x142449f898d0bca))) (q (q (w 0x14b40998503126a 0x71c287800d0442 0x278c04641f9838a 0x1f942ac85550af2) (w 0xda44f989f90f32 0x7140e381f91316 0x243c296822112ba 0x3449a8509127e)) (q (w 0x71609985030a1e 0x210c57b843f047d 0x39c41780810efe 0xf8c2bc8883011a) (w 0x1f942ac85550ab6 0x243c4f989f90f32 0xf8a046c36912a2 0x7e61b488790772)))) (q (q (q (w 0x262c099836915ad 0x1de457b4221801a 0x1bfc0fc80a90d3e 0x39c04088430442) (w 0x156c3b288830f1e 0x254448785850ab2 0x14cc297830106d2 0x24d4099898b011a)) (q (w 0x3449f86490a06 0x2a20fcc5090a1e 0x20bc2bb869f096e 0x2bdc3be877f0fd6) (w 0x8fc1f140a98472 0x26cc3f587990aee 0x8861b482e70efa 0x1bfc17680f30ebd))) (q (q (w 0x1e8439d877f073a 0x88425b85770fde 0x2a61a983690152 0x245454d840d0025) (w 0x2db2110c1c5081e 0x3a407b8a5d0102 0x266419e8a50844f 0x20420180070dd2)) (q (w 0x88426d840d0c6e 0x210c11389151536 0x14bc29981f90152 0x103c4488585011a) (w 0x254448786490a22 0x26340e28503126a 0xda4284850f127e 0x236006898b0266))))) (q (q (q (q (w 0x25a42bb843f1565 0x1df402e80610fd6 0x88407482ed0a86 0x12cc26684c11086) (w 0xd4c1b48951121e 0x142449f898d1316 0x140c287800d126a 0x2b5409940a98266)) (q (w 0x45608a887083f3 0x1e641f18297011a 0xda405485a103f2 0x24fc4c6898b0266) (w 0x236284850f001a 0x34046881312b9 0x2360e381c50a1e 0xde01b86ed15f5))) (q (q (w 0xfc41fb81750229 0x24540a983bb0642 0x263444881bf0806 0x140c49a8509127e) (w 0x71401b895d038e 0x4cc287800d0bca 0xb3c0ef840f161e 0x2a604686e3011a)) (q (w 0x13344218a4f1131 0x22fc19c83c500aa 0x5d61e28608822b 0x244408a86e307e1) (w 0x19d412d85270dce 0x252c0ba86170b2a 0x245407481e7018e 0x71428880a90936)))) (q (q (q (w 0x71c046840f0bca 0x143c006898d0266 0x15bc18b88e4822b 0x4242898373041a) (w 0x19d40ba811510e2 0x185c074894b0b2a 0x79c48a8243018e 0x140c49a898d0936)) (q (w 0x714046803712ba 0x4cc288840f0bca 0xde006850f0152 0x2a6c1108637142d) (w 0x24d42078037006a 0x714281850f001a 0xd63408934801b 0x298a006c00d01c1))) (q (q (w 0x39c0a940378a06 0x220c2ad807e811b 0x111c49a893f011a 0x140c29685450892) (w 0x1d4036808b0dce 0x1fe288885d081e 0x24d408b80bd0fed 0x14b4288885d0a06)) (q (w 0x23602d8545127e 0x2e3c054c4bd1091 0x210c006895901d2 0x217403f8503126a) (w 0x2744f340bd8a22 0x2a6c4be844908c6 0x103c04686e7017a 0x220c232845b00fe)))))) (q (q (q (q (q (w 0xf2c59b816e811b 0x40c48880b3008e 0x276046845b01ee 0x11c59b83cb0349) (w 0x2cda059c45b0166 0x12bc05f40bd88b6 0x52c2f481a313de 0x1444207891100fa)) (q (w 0x1c2a063c45b001a 0x1cec39280c10142 0x180417140a190ba 0x203c5a886570a5a) (w 0x252c2e180a10fde 0xb445f884d055a 0xf2c3c580c700f2 0x2f4284893f097a))) (q (q (w 0x344ac840f0166 0x1fc421805b0a22 0xe22046c09d011a 0x24440c080710a4e) (w 0x279c2ca802d0916 0x245454d84490026 0x2340f786e7081e 0x281429189e6813b)) (q (w 0x12c224800d081e 0x1b9c081891100e2 0x274082808d03de 0x112427989ee8097) (w 0x1c4082840f0096 0x1b9c04e81031222 0x12e006808d03de 0x1bd410e886f0acd)))) (q (q (q (w 0x226405487371106 0x14244a5893f0b86 0xab402586750b02 0x244432e80470092) (w 0x24d404e80e90206 0x2340f785030dce 0x344ac807f1086 0x12e02d851110ba)) (q (w 0x239408e81f50899 0x2a5419e85c30626 0x11c03880490cba 0x16c4ac800f00da) (w 0x239203fc85d11f2 0xcf4441810b1346 0x83c30389c10d0a 0x23647c836910ba))) (q (q (w 0xda4046898309a9 0x16c296854d12ba 0x1fc488408d91f2 0x2343738a9b0206) (w 0x140c2848935127e 0x344ac8511081e 0x1fe2c0894b0cea 0x1b9c2a5854d13dd)) (q (w 0x99c0f3820f0cba 0x11244f38595005a 0x1fe006840f00fe 0x103c2f187f307d9) (w 0x1fcc217408d801a 0x52c441409d8b22 0xed408581170656 0x170c04e859d038e))))) (q (q (q (q (w 0x252c04688bf0556 0x152c2a689ef0b02 0x256420786e705b6 0x16c288885d001a) (w 0x414281893511f2 0x152050c44900fe 0x45c4728883079a 0xb41da8911023a)) (q (w 0x170c2ce81c703c2 0x252c45f809d0556 0x27bc33a8581011a 0x103c448854b0a9a) (w 0x144442e800d12b2 0x140c49a88f900b6 0x111c224807f020a 0x170c46a408d8142))) (q (q (w 0x19742d988431296 0x1b402481c70c02 0xffc4f3859509f2 0x24fc050808d1536) (w 0x22442848449087a 0x144442e8959081e 0x126006807f020a 0x24d408b855b0615)) (q (w 0x16c288885d0a06 0x344ac84bd1106 0x6c449f81af1086 0x126024804b0356) (w 0x2574025c06b142d 0x16c09e87330c0a 0x2174024887101e2 0x2d7c56e406b8a22)))) (q (q (q (w 0xd6408e8a5680ff 0xabc32e810111ca 0x1c403c81dd00a2 0x344ac88bf09aa) (w 0x14602d851110ba 0x236061816116a1 0x1cd439187eb1132 0xaac3cd879d0f3e)) (q (w 0xf9c5a8409d897a 0x28625e816302be 0x1cdc0b287230185 0x2294050813d0716) (w 0x27615584bd013a 0x1fac050c60d0af9 0xed4077875b0236 0x252c2e181bb043e))) (q (q (w 0x40419d81c701c6 0x21744a8890f0a72 0x35447c82ab041e 0x4f41f580a08153) (w 0x1e7c39a87eb0cbe 0x2a41ac8ac10f36 0x1d4036891101aa 0x23e4028809d1086)) (q (w 0x21c402d8951121e 0x2564288885d0092 0x1222028c06b001a 0x1a5c01482bb015e) (w 0x11145374029835a 0x14b43fb88830052 0x136c03e8915088e 0x13bc02488910012))))))) (q (q (q (q (q (q (w 0xe4107805100d6 0xab404640298a22 0x22c03a8843097a 0xfac39b87230052) (w 0x243c306857d0072 0x344ac805b12a2 0x3bc07580e900d6 0x144442e804910e2)) (q (w 0x47420088e48053 0x1fbc39d813b0216 0x144442e805b0052 0x87a014c05100d6) (w 0x71c2bc86a30c96 0x252c25085370b86 0x10ac071821b12ba 0x244407c853906b2))) (q (q (w 0xb5c10d84a70536 0x1bd43f787cb04c6 0x1ccc39b873b12e2 0x16c4488029027a) (w 0x144442e804910e2 0x144035800d12b2 0x244407c841c8053 0xac03c81dd065a)) (q (w 0x14401482850bd2 0xa6207889100d6 0x82a015c9d712b9 0xaca014cb8f0052) (w 0x98c253857f04da 0x54c44880e305ae 0xb5c5a540498416 0x3c003803711ca)))) (q (q (q (w 0x10ec1ff400f9122 0x12ec2588a9b09b6 0x3e2078891001e 0x2c041c182071541) (w 0x12cc4f780170c02 0x224422585630b2a 0x1e744058029081e 0x23e400689591582)) (q (w 0x285a01bc3590092 0x22fc01b80518ba6 0x129c17c81dd1222 0x136c26c84e30a8e) (w 0x140c49a86770ce6 0x14449a4037801e 0xa2c472406b8a06 0xe0c3ee810b023a))) (q (q (w 0x7da03ec0e906b2 0x2b0409b821906ba 0x1e8439d875d0d26 0x6ec32b8063101e) (w 0x13ac41881c70c02 0x170c329895d00fa 0x25644a8890f0556 0x21c4074893f11f2)) (q (w 0x12042fc407d820a 0x3420785e3046a 0xbc41cd85ae811b 0x252c2c0884d0ac6) (w 0x12cc04688bf00fa 0x3e4488806b0896 0x224401b84ed122a 0x144442e800d081e))))) (q (q (q (q (w 0x24d428480490052 0x10da007c00f0a06 0x174c3d5859506c6 0x103c340894b0b02) (w 0x3e105800d001e 0x1fcc01bc4e905f9 0x12435880368093 0x137a01bc487001a)) (q (w 0x7842c886290d5a 0xde243800d006e 0x12633a82ef13cd 0x1ae4a585030069) (w 0x12401b85950b02 0x82c028800f081e 0x3c17a80b6806f 0x2b02007c503126a))) (q (q (w 0x128c009404986b2 0x109c564844b0ac6 0x103c44885d307fe 0x245454d806b09b6) (w 0xdc014840f001e 0x760d3801c801f 0x3c288802b10b9 0x160450b402b971e)) (q (w 0x103c01bc5e913de 0x29a41f54051801a 0x1ae07980ed12d2 0x1ac111873909c9) (w 0x123c2aa8ab308b2 0x27e44878951034e 0x140c49a8051117e 0xac43881ef0a96)))) (q (q (q (w 0x344ac851110ba 0x14b4007895d171e 0x13941f586b48057 0x2c40a685a280a3) (w 0x220c2a988431066 0x1fdc2ba8b510af2 0x2c450f884280d7 0x2cdc0d081a30216)) (q (w 0x108203ec1ab0796 0x1f4441896d0d02 0x11642aa851f0286 0x243c1f580510f66) (w 0x1f64b7848f12a2 0x103c03e8037117d 0x1f8c3f7873b001e 0x2e3c281893500d6))) (q (q (w 0x2564288885d0052 0x25c44568891001a 0x140c49a806b0fca 0x23e443881ef0a96) (w 0x2244015836906e6 0x2e3c00689590052 0xae296800f12ba 0x61443883730039)) (q (w 0x254442e890f035a 0x21843208ab0803b 0x2d44421801d0de2 0xf4434e882d0fd6) (w 0x25d42a9855b1106 0x764ae89590ae2 0x3d452f81ab07e5 0x19448288e4806f)))))) (q (q (q (q (q (w 0x1b141be884307a6 0xb9a035c3590356 0xd6403588f9064a 0xf4401b8193033a) (w 0x25742b88951121e 0x1d5201bc8bf10ba 0x156c4b08a6500be 0xdc441406b822e)) (q (w 0x19bc33b835300d6 0x40c20d8915117e 0x21c4373808b0036 0x109c00e85370a5e) (w 0x122c2408601083e 0x16540e382670ac6 0x16042e9884d13de 0x2544487840f1122))) (q (q (w 0x257400689590052 0xac2818935001e 0x285c288885d171e 0x2cb200ec503126a) (w 0x24d2014c68f0d86 0x3c00e85030096 0xc0a015c51110ba 0x94c38f4037863e)) (q (w 0xba2025c36907c6 0x8fc4cd406b86b6 0x124c1b483a280fb 0x27605d83e2811b) (w 0x5a050c07313e1 0x19fc2af40a98c3e 0x2de27d83168167 0x608f800100cd)))) (q (q (q (w 0x19e44d874d0505 0x264c1b1824114dd 0x392033c0670d0e 0xe2417f40418082) (w 0x2f651e83488177 0x22ec25487590701 0x92c14483f08183 0x14dc35140c3877e)) (q (w 0x5143dc40c786e6 0x38e118828481c3 0x15a432c866d0f59 0x1b8c1df83f481cb) (w 0x3de23483c081eb 0x6645480590031 0x62080c1c31101 0x6608087d90a2a))) (q (q (w 0x2ca080c5ed0509 0x5400c40b38d0a 0x660978126802b 0x2422084c1a904b9) (w 0xf2415c411588b6 0x49e16b8472823f 0x17f2099c5f70c65 0xda407d41438b86)) (q (w 0x51602c85f281f7 0x1aa20a5c3fb0f51 0x6a4042415f87f6 0x5360d5814c810b) (w 0x1dda0b0c05910c1 0x11e4020416386d2 0x23e297808e8083 0xa120b2c4bd04e1))))) (q (q (q (q (w 0xb04142416f8bd6 0x606161828482eb 0xa120c2c2c50509 0x754142419383ae) (w 0x68615a8284833b 0xa120d1c2cd0509 0x179c14241a7859e 0x6ee2ea82848363)) (q (w 0xa120dfc5db0509 0xc8414241c38bc2 0x7561968284838b 0xa120ebc2d10509) (w 0x1ec14241dd856e 0x1de03b828480f7 0xa12038c0710509 0xc6c14241db83b6))) (q (q (w 0x7d60fd828483c3 0xa120fbc1fd0509 0x80414241f98406 0x7660ec828483f7) (w 0xa120efc1df0509 0x8a4142407980f2 0x7fe0ff828483fb 0xa12100c3310509)) (q (w 0x8ac1424203845a 0x82e1198284840f 0x7a2106c20f0419 0x83c0f341e9841e) (w 0x87e10782d483cf 0x17ba110c20f0be1 0x83c19e4227841e 0x8a62978ab8841f)))) (q (q (q (w 0x1462115c1a70415 0xbaa116c2d7063a 0x264404540218042 0x8aa0fec02d03fa) (w 0x140c041422b838a 0x64c1dd4231924e 0x8ce0e280e3061e 0x8d60fd81c514f1)) (q (w 0x8e630a84150b39 0x83211fc5010a51 0x114067420d8156 0xc40f3404581a6) (w 0xc62cd848d04ca 0x22a05dc1050175 0x1e32067c1230242 0x16d2069c93f00b2))) (q (q (w 0xe4a090c42703f2 0x48e0dd858103be 0x7ac12582dd0465 0x82c07181750342) (w 0xbfa071c1c303f6 0x92a07ec0fd03b6 0xf3c16e831503ea 0x9f450541a19052)) (q (w 0x2120f3c29d03e6 0x3ec56041eb83de 0x23d20fcc31d05ae 0x3448c416f82de) (w 0x24ec4d785c1127a 0x1a5c0fa81268417 0x4400a4127870e 0x18d4090400b8016)))))))) (q (q (q (q (q (q (q (w 0x17443e940118202 0x2e0058635046e 0x5614f800d124d 0xd8c2b280a912fd) (w 0x68203fc98500fe 0x71453f822509ee 0x120c1bf82e08153 0x11ac411897f0d6e)) (q (w 0x97c1bc41218d1e 0x185c0c2866a8343 0x2bc10641858362 0x18840ec8596841b) (w 0x8de0ed82fa8467 0x9062b583d70525 0x91646387011041 0x7840ff81310a81))) (q (q (w 0xf5c097828e84a7 0x277422c42558ad6 0x1d2c3fd425b9336 0x9e400b41d383a6) (w 0x74c23d425d8646 0x97e058801683a7 0x1952131c4b50e2d 0x146c0c44265855e)) (q (w 0xc340e882068313 0x9c633d85bc83a3 0xf7c1308677016d 0x232447385810466) (w 0x98205bc1fb0376 0x11841c28675044a 0xf140e281fb046a 0x39400b41bb8db6)))) (q (q (q (w 0x39631a86e30ba2 0x1c603880790115 0x18d40df882701c9 0xa5203cc1a70dc6) (w 0x7dc1ec80af03ba 0x1ef422b40af8c82 0x154c14940e5954e 0x7de03388ec83bb)) (q (w 0x6943d3820d009d 0xf5c09782410646 0x19443008830809f 0x69653f81610c5a) (w 0x5840d2863f0695 0x21a443d83d714fe 0x19dc2d641a591ae 0x2be4072420d9342))) (q (q (w 0x1dfc4b48701049e 0x43408980630f42 0x1a240c382f3103e 0x4bc338820c81cb) (w 0x17c4b4420d8752 0x39457c80ed0322 0x1cec34887a107c2 0x9dc1b28689103e)) (q (w 0x1c142db87b88323 0x61c02f80ed12d2 0x207c39d86910276 0x20743f5822904c6) (w 0x2bc2112c5cd0d12 0xecc11242338a66 0x1cec34882630452 0x20743f58233103e))))) (q (q (q (q (w 0x96a112c5cd0d12 0x4341224241880e 0x1dfc3d0824f030e 0xc12086c689103e) (w 0x14ec00b42458a06 0x93e2c6898f0522 0x9b416b81e1046d 0x9e633f88d684b7)) (q (w 0x68644886db0341 0xc5c21682df0115 0x9f60fd826d09fe 0xa16283850310a1) (w 0x189426e80df002d 0x22c1ac88310dee 0xe9c1e7842d08ae 0x135c136827d09fe))) (q (q (w 0x91405b868f0a06 0x8a06fc89106c6 0x20c43e282430302 0x14ac41e828702e2) (w 0xbc00b84cf0c8e 0x40c26e84170066 0x23cc12280b70a06 0x206c405881d0fd6)) (q (w 0x37c003868f0d12 0x22441b184d7014a 0xa1428186eb10d2 0x23ac344881f0efe) (w 0x249c28189190a06 0x1e28189230a06 0x9f40918a1d0e3d 0x140c26b8879074e)))) (q (q (q (w 0x25c440f87a1048a 0x23ac0528689102a 0x16c10340238a06 0x23ac1f0813b052e) (w 0x1a2440f873b0f42 0xc24085826d0326 0x58427f83a7079e 0x8c003863f0852)) (q (w 0x7ec28184d7050a 0x1e44880a5048a 0x81c02d835510a1 0x42c13081750326) (w 0x26ac18a86750c82 0xf140e2823504fa 0x7ec28184d7000e 0x22440528507048a))) (q (q (w 0xb7c2d440078a02 0x9ac2d8808b0d8e 0x48c2c0826d04fa 0x7ec00385b91126) (w 0x91428184d7014a 0x22c083825a800f 0x78412989910a82 0x1c052802383f6)) (q (w 0xdf41374007848a 0x134442889d710d2 0x198c11c863b0a0e 0x2d9430b81d9030a) (w 0x82c12780150b72 0x36c12186e3034e 0x23aa017c891000e 0x1a2440f87a110f2)))))) (q (q (q (q (q (w 0x16c405f83a7124e 0x6fc03c850303f6 0x1c12782450c6a 0xc5a019c891014a) (w 0x22ac31d82dd0862 0xd3a06dc891157a 0x224406d87a703ea 0xc5c31d843081b7)) (q (w 0x7642cb8675017e 0x36e27f80db0c2e 0x265c1c98613129d 0x2974074808b03be) (w 0x36c08581310252 0x25c40e940db89ae 0x28541268799004a 0xe9c1e788790e12))) (q (q (w 0x275c1b4886901b6 0x2d94017885111d6 0x5410585031646 0x141c003824f0c92) (w 0x224401985b9014a 0x942c381d2805f 0x25c43848a1506a2 0xe9c12688790f32)) (q (w 0x19b405f8369157a 0x7ec2d8823111d6 0xbc31a80790a06 0x93c32480330b72) (w 0x1e44880a5000e 0x135c1a384bb09fd 0x41c11b40259122 0x94c01281290116)))) (q (q (q (w 0x29400382d703c2 0x141c42840078a02 0xd641b381a4804b 0x23ac15582770322) (w 0xc041238025124e 0x206c40588fd09de 0xc140038aad0d12 0x249a017c0a51246)) (q (w 0x140c182802f0342 0x2144112887a805f 0x91c34386f104aa 0x23f4017869909de) (w 0xce00380a50a0e 0x21ec43481ab009d 0x152c04c8250809f 0x277c1e3808b07d2))) (q (q (w 0x6ac073825d0c8e 0x954097812d041a 0x894027887b10d2 0xcc1e2802513ae) (w 0xbc277824709ae 0x248c00380a511fa 0x9628189190a06 0x2244012824f124d)) (q (w 0x26e45bf8968805f 0x2be407980ed0e76 0x115c072881f0546 0x542019c68904ee) (w 0x1a413986950a7a 0x98430b8afd0f06 0x2d4473858100ae 0x1c26b85b90ff2))))) (q (q (q (q (w 0x83443d404f9122 0x13c22b8033074e 0x275c1b48869060a 0x1a1c107885111d6) (w 0x23f42778247004a 0xbc00380a50a0e 0xf1424e8304805f 0x140c0528025005e)) (q (w 0xbe2818918804b 0x177c1824025804a 0x1c277850710a2 0xbc012850304f2) (w 0x147409040078a02 0x152436d81a100fe 0x9644884d70b1a 0x1772027c8910151))) (q (q (w 0xb740a285fb0d7e 0x13d427b83170cea 0x5c2a480290b1a 0x2dc44885690aca) (w 0xcd426e405783f6 0x16640ec826080ff 0x224c4738581066a 0x175a04cc8910b72)) (q (w 0x4f409d80ed0226 0x8e0118244814b 0x159400b858d1071 0xac2054c0070ad2) (w 0x1bf43b4876f14ea 0x1aac13b84570762 0x1e841b484070096 0x8a440a8971103e)))) (q (q (q (w 0x2d6344881d0fd6 0x2de2e281150ff1 0x15a4493800b0029 0xc12005c6e3000e) (w 0x235c05a892700ae 0x20743f5867f0aee 0x5c23685530d12 0x1c1ca85690aca)) (q (w 0x56448891f11fa 0x135c5c2809904f1 0x15e00385650ad2 0xc1404cc1fb02cd) (w 0x542dc805704f2 0x140c475800709ea 0x249c2c68922802b 0xcc0c883690556))) (q (q (w 0x2ab2019c91f11fa 0x23ac01980b5816e 0x15a42b28017072a 0x542818007050a) (w 0x960278024802b 0x25c02d8045050d 0x8a443480a5035e 0x68c012892713ae)) (q (w 0x15ac06480bd04c6 0x542b48565002e 0x1cec48f88fd072a 0x1fac2bb84b3103e) (w 0x1c2a98285103a 0xce0d8873c804b 0x1a2401280790609 0x11602b8025802a))))))) (q (q (q (w 0x3d433a81c91535 0xdf403481d908fe 0x185411c803310d2 0x2d944eb863d066a) (w 0x69c03c800b104e 0x16e4022858d0dc6 0x15a42b28017004a 0x224400a8285000e)) (q (w 0x684182400b8a06 0x540648225124e 0x247c47e83950016 0x63a012c007050a) (w 0x19d40bb8173023e 0x26c018848d0cda 0x5c19a861500fe 0x224400385690aca))) (w 0x63 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46196027622603199355924068726632161286),(1,8412152194057900466201),(2,139104395690157),(3,14899929209),(5,968340446848131112),(6,16175112393),(7,1117018615159128116),(8,1085494517279285288),(9,14161658060),(10,968379481121890357),(11,14631420108),(12,824246153117728854),(14,1135043460908785784),(15,153933305790469),(16,1387137823630499845),(17,968374533319196712),(18,8855405539259753177141),(20,9335056924973035085986),(21,136354811420792),(23,15034146912),(24,40047638589578431626840694596284358697),(26,136353804124263),(27,1139547607204642868),(32,9335079428127294914612),(33,262474118556631218402674139167),(36,1441255792191217705),(37,14020966716623857033261),(40,123622995624126565484666905),(41,106115154108468),(42,574467049787510335894369747079),(44,2040039),(51,1139528366421909590),(53,1387144423317872660),(55,8523359642335434473525),(56,110510717607976),(57,1139537709519003701),(59,84121834528808),(61,110510650499112),(62,3568289391559702271137946605895722058870374431),(63,8449599697538193670292),(64,5030552625516973389041000359534712),(65,138552827412601),(66,8117414156583860052102),(67,7674638256168252801037),(69,9798992004),(70,7708107968795214563182757821292597),(71,563009333559517271),(73,8707854109071897665669),(74,117655261069376),(76,8892375605648435896360),(77,72845898136035275568423069),(78,11806281034482084618249),(79,515044717463179285298995593348),(80,9335169477575558488117),(81,139104395952316),(83,2039832),(84,132505580568697),(86,32038858770779428822024222),(87,1040427731861512232),(89,1753143),(90,8043703764020259266601),(93,869295894159401012),(95,130857119236286),(96,4888575746503794659020376374313012),(97,633900865099130606520534139042),(99,14020088505352818434077),(103,100615582834820),(105,123153356161111),(107,10551960982613777358867),(110,15089999660526313381934),(112,980480550526275350749570637851),(113,38386083265389311663699432132508557352),(114,20106723629176317500433201660338315284),(115,100615985537171),(123,1711436584387829820),(124,10000425012),(125,6789203543979815608381),(126,6936804518167793008680),(127,10268876852),(128,132506789158952),(130,10537312308),(131,10000310324),(132,7564070381167729320071),(134,1349348909755331442425043676250750250863607812),(135,14362787961),(140,2150158270771006118245676664365097),(145,127008962027560),(147,7121294493397645951016),(153,4095636594410358423596),(156,983009019209995691254937231378),(159,1265567024655278121),(160,37783101313559910500605981),(161,13577312601638340780073),(163,8892375605648100352162),(164,8154424756458767228981),(165,3911115110478942609412),(166,549703714644382320567417708686),(169,136351656640599),(171,2150096369234905888838426198089758),(174,8892330548760434458676),(175,3911115110478942609429),(176,72544330867511510353576126),(177,1878069768452743188),(178,4169401061503622676497),(180,626464157218677831915835392145),(181,144295842390971137499199812168315419279364),(182,85838345315539249942134796),(183,136905372401704),(186,106114751766568),(188,5111711971772292256281481385705525),(189,2150175606465101724096830399414301),(190,106115691282553),(195,544992731194376212),(196,86441664509216638592270350),(198,10367538570177045381128),(200,20106723629176317500433205509300150297),(202,1040432681274720431),(204,2039894),(205,1139547059999326328),(206,95118829191208),(209,106114751537192),(211,132504104607784),(217,9335092956518296076445),(220,89464348029139843910148101),(221,9335092938926110031912),(222,1085494516742758562),(223,132506789404712),(224,1139537714418565279),(225,128108608430120),(226,106115288719400),(232,3874408231249658874001166062125096),(234,106115287646248),(235,132503030603816),(237,90718635196456),(238,619042563678225061007240380511),(240,101717106917416),(241,8523265057949247488175),(242,136352327458880),(243,7464659632430172956683038963916841),(244,1026915284114505769),(245,7600905322519992606854),(247,14832746653),(249,111225787599531549271654441),(250,100617059360808),(251,1139528361589784640),(252,792336939144157443855495888937),(253,127005875298344),(254,64986515060305552884154408),(255,100616522227752),(256,136901613223976),(257,8560118009300832780328),(263,9150449853403419287593),(264,106115154288692),(265,19949194611138482535448580),(266,14905446628856040898589),(269,106115288719412),(271,8855301943827497320489),(272,8855486620552901754921),(273,235299515310100),(274,20771641885507841357924629749487099929),(275,9150666052579048063017),(276,1585335794821455903),(277,72846340790326953545629736),(278,103366375186484),(279,16107044928),(281,1585335795895246925),(282,1040437629077045288),(285,19949194611137382822494212),(286,1337626270712234020),(287,15101132921),(288,53171655412403580108436261442482085919),(291,876630),(293,102266259734690),(297,968374534258720808),(299,990910128676118580),(300,126034501461787381667758092),(303,981896879624298639),(305,1585329197751590943),(306,111225344864159682557124625),(308,1085469776657268881),(309,8560329705974398378119),(312,15436529785),(314,9335137982619367956642),(315,544992733879042096),(316,13423263865),(320,9150670547930928717944),(321,15436791929),(322,1761304),(326,113260906135695),(328,1139543211775852706),(332,279806487811076218048559325214),(338,5111761502976050173704969630416949),(355,9261130317296189997108),(356,66497856896837421320347781),(363,12282388532),(364,12550823988),(365,12013690932),(377,544992731194359816),(379,846777896962129972),(380,846777896961998900),(381,828760198978109492),(382,846774597487591476),(383,846777896022474804),(387,1040445326866243729),(396,16912449560),(398,101717107744820),(399,136901614297140),(403,544751954487240799467821211788),(404,479164098140114835557433659434000065962004),(407,58488547095799759462933123253595029532),(409,126458199482470),(410,125908712800453),(411,477898356109135971996419629198),(415,8154424698183241670709),(417,16711745591),(418,1441187618108071967),(419,828762946817654836),(422,1126030763625996447),(433,16980353230),(442,136904768495668),(443,1261055726500126740),(446,869298643609600157),(448,6420241645857945133108),(449,1139514621251829812),(452,106115556941876),(454,846777896961876020),(455,1117018616031264820),(456,1139543212447031479),(458,122609976541214),(459,139100905775156),(460,614085967448978313798688637076),(462,1441187618913329169),(464,7637807818416556523665),(466,3732404118460760474107254697328692),(470,991299),(471,1265580219130355732),(474,31433842382078812268707848),(475,106115690315806),(478,7895909108658213396501),(480,563003286044237884),(483,10537312390),(486,860288145685758111),(487,105015642783906),(489,8523220018653901873302),(493,1441220604597739537),(495,105015642783865),(498,37782658542159797596684305),(501,1261055727171215367),(508,846777897297674292),(510,32040297760945562395926534),(512,106115154231348),(514,1008928926440464542),(515,1441220604597854239),(516,218258158952452),(521,828760199582089268),(524,614075085788296564800222068788),(537,1035945575865442438),(543,1585335794821341201),(550,31433842382079911780335624),(551,111225787599528250737033264),(552,1126021966526472382),(553,77378632022261637644009488),(554,86441664455166845994090518),(555,544992733879058492),(556,15053020595190753755202),(558,1878069771674361948),(563,137454121574547),(565,139102986444852),(567,1585335794821480477),(568,193520556818509),(574,6789203555527171481652),(578,8892199939422029086772),(586,13577312604388730724400),(587,34155733495824480477560849),(594,1035950524204638342),(597,1071981519777022111),(607,408554369103544751602471739409),(613,72845344589573134576918664),(617,292763114783580182),(618,9150490359409638965264),(627,8523301086194899755143),(638,1139536060789006388),(646,31433842382079911780335633),(654,15436906723),(658,117659958976566),(668,103366442246196),(671,1139534964633034804),(679,990907380232396852),(695,3210003715043230949396),(701,67798660490777699302040510613112242205),(702,3925084980185476490402000250748499459504652292),(710,16980517069),(711,107599010140684363212816420),(713,138555109851260),(722,563012082338471996),(725,4612172464368527114300),(733,4612194980714980483113),(743,8523364137141049639047),(750,140754468700333),(762,279807395833728110513388732462),(767,13614165527149926465544),(772,136351656640615),(774,1585329197751574557),(781,126456722808896),(787,1080994217999302828),(796,544997681681367081),(802,1044962120432017583),(803,14698143901),(807,34156213174255431157792848),(815,1261030437598470149),(828,3579082729298824781846),(840,1261037035473543173),(841,1441187617906696221),(843,869298643609600052),(851,139101174472756),(858,15089733919008555704326),(861,614073573708567749238702841976),(862,62569327548896197049720968),(876,76473450421188897732288669),(883,1031445274437066899),(885,1387144422915022873),(889,19948751844240868136501252),(890,3481897),(892,7674638256168252850309),(896,1823994134176776196),(897,3318039),(902,3514653),(903,11843318661460032880688),(906,3318025),(908,3350797),(909,8523251546600273862791),(912,89464680084040120937947153),(918,111225344864159682825822285),(919,262470492037476332793191841836),(922,3449113),(924,3514649),(925,3547417),(928,3547421),(929,3383583),(932,3547423),(937,4612172460519632535612),(942,3547433),(944,120960977502356),(945,1783483730447679532),(946,14499618272979467206722),(947,1819512527466643500),(950,14942340130748496445506),(954,1585320400987488287),(955,229252201357332),(959,3547445),(976,3547457),(977,15436677207),(978,1589826197825953833),(979,1130507972356915350),(981,1044962122311262409),(984,1824013929413140486),(988,14610298737421724516418),(989,1139548160517439645),(991,8560253110688288637014),(993,1441187619047546897),(1006,2398346971949840908308),(1011,2892073),(1012,3023201),(1013,3514721),(1016,3416421),(1019,1585320401323089951),(1024,1878056573977665577),(1026,1117012568181407864),(1028,3023145),(1029,3481969),(1030,1878060425221546020),(1032,4612194980714644938793),(1033,139104396026076),(1036,1711436585461653564),(1045,4464621028124498665492),(1048,139104060407996),(1050,89464680084040121072164881),(1059,16643981408),(1060,3579060207449779937300),(1062,127008962584740),(1063,67405252188283597323616392),(1074,4612194980714175078429),(1079,824256599485046934),(1084,1441220604597878837),(1087,126459139768420),(1091,15385071003414905135145),(1094,3023169),(1096,163),(1100,1261030437329993745),(1120,563009331411722288),(1128,136902084051008),(1130,279807093712985176152765308945),(1136,563003286044024861),(1140,139104396042430),(1145,61151627840759837748313717404443615249),(1151,292766964685078564),(1154,26296350433634148675690504),(1155,1585335794821365789),(1176,15089828501747556081668),(1195,131957302001805),(1200,3579060201952221798408),(1203,3468379737509561810964),(1204,1787965337157812228),(1205,138003474841748),(1206,12618009843414641926169),(1207,3383639),(1208,3416445),(1211,563005485268844621),(1212,130856582103199),(1222,983064),(1228,963857191877664901),(1229,53171655395067583412431608611286155295),(1233,828762948696793238),(1237,8781650082668976988326),(1241,3416373),(1242,77380587624842434270453880),(1243,16644759672),(1244,14647012049144898576388),(1245,8560329705973458854023),(1259,563003283292266521),(1263,8191196629828961018006),(1266,2629929),(1273,229256563753020),(1274,3449129),(1275,13614165527149926465572),(1276,563003286044246076),(1277,563003285909930044),(1279,229256563884092),(1284,1126024165750956215),(1287,7464832940408710983637451789680681),(1291,16644882519),(1295,1261030437330010129),(1299,34156139369260889183748144),(1313,2629913),(1315,2398355979149095649300),(1317,140754468847806),(1321,194067829268500),(1326,270245116378267668),(1330,3579091736498750930966),(1335,16644751542),(1338,123314603042287727034376258),(1353,137451705065567),(1355,1445724207446794300),(1357,124809335308436),(1358,1261055726500126728),(1361,8053768216),(1365,1135017067729657917),(1369,119687567288493311217205314),(1376,1441214007528095785),(1379,3023129),(1382,1153060607727427743),(1385,1117018059497611305),(1395,89464348029149190027550728),(1399,1085494517279801510),(1403,1387177408666705956),(1409,277330608654923736974124138512),(1427,4503148070659668846165739286274198),(1429,9150409306713055330424),(1438,1950106469487812616),(1441,1085494517682479270),(1448,1585329197751697425),(1450,1441214007528112145),(1452,4169401061503622692881),(1456,140754468593854),(1467,132506789404792),(1479,136352931709024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743026 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x18744b5817d0d99 0x18d40de86670906 0xbac33d80e9123a 0x21a4018891b039a) (w 0x9437180a913ae 0x15d42bb852d0966 0x207c40e877f0fd6 0x159400b85530d12)) (q (w 0x5414280070ad2 0x5c05a88910016 0x2c00385690aca 0x8c13c400b8a06) (w 0x12d449140158016 0x26e449387b90b1a 0x61c237865f0a62 0x1fc12b80e910d2))) (q (q (w 0x1fac2ba85770a5a 0x1a2440f881d0e76 0xe5400b846d0aa6 0xc19a891f11fa) (w 0xa1400584ef002a 0x2d400385690aca 0x15a42b28017002a 0x15840178503000e)) (q (w 0x97c0684007800e 0x75c005c1a90996 0x2d544468264802b 0x135400a88428047) (w 0x14144db40158502 0xbe3bf86ea804b 0xf3412582dd0621 0xebc09e40319122)))) (q (q (q (w 0x2264521839c8067 0x13e256884e808b 0x15e1b083710ec5 0x1fbc2ba808d0af1) (w 0x1ce439d89710f3e 0x7bc19340698e66 0x224419b80c50162 0x1fe448824a80f3)) (q (w 0xdf2046c8910d2d 0x22441e740979122 0x2a64488382814b 0x11f205ac89102b9) (w 0x224424240b79122 0x3164488380817b 0x702064c891164d 0x22440d940d19122))) (q (q (w 0x37e448816881b7 0xda07ac89104e9 0x22440a340379122 0x44e44882908207) (w 0x53208ac89104d1 0x2244014411f9122 0x48644886d88053 0x302061c8910185)) (q (w 0x22440e840c19122 0x38e44880e2825b 0x49a097c8910375 0x7c42ff41279122) (w 0x2caa098c143053a 0x5d4064807f0592 0xf0c0e2809707de 0x3260128a6e812f))))) (q (q (q (q (w 0x71404b86411355 0x25e0d583c503f6 0x50e01285710a2d 0x25c4d5863f03dd) (w 0x25e1e281fb038a 0x283a01ac0250069 0x25c5698051158e 0x1d9422c88711006)) (q (w 0x243c29985370ae6 0x2514301894b12a2 0x15642aa855312b2 0x9449a855b1106) (w 0x68c03d8086828b 0x210c028816d035a 0x12f453a873b0e82 0x31c3a9882f0966))) (q (q (w 0x254448780f106e6 0x7aa03dc025126a 0x210c043c30709ce 0x73440888d506b2) (w 0x1ec438809715a6 0x15542ad8883028a 0x32447c885d0aa6 0x249400e89450c06)) (q (w 0x252c039895d12b2 0x38a03dc025126a 0x212038c1c500e2 0xd64421809789ce) (w 0x2b4c0e6881111aa 0x23e442e80e700e2 0x744a286030192 0x21c42968959124a)))) (q (q (q (w 0x252c039895d0a6e 0x1c2063c025126a 0xed2038c23505be 0xff4397805f053a) (w 0x126425a864e81c7 0x1ad453a40e381c6 0x2584532896700be 0x31c441811701c6)) (q (w 0x2544487852f0a66 0x2b4c03d860310ba 0x20441b88361039a 0x32400e8071128a) (w 0x25744ac88f9124a 0x9449a894b00e6 0x1fdc043888280f7 0x235443887e51086))) (q (q (w 0xd6403d8865101a 0x1c456981cd1022 0x217400e89450c06 0x1cc4ae892511f2) (w 0x9449a80c91296 0x24d4340884712b2 0xf1c1cc401d804a 0x19b433788051376)) (q (w 0x191c0b086cf0c7e 0x154c2ad888307ae 0x24a03dc571126a 0x201404582a5098e) (w 0x39c18384e70352 0x1e6412040878c8e 0x193a049c60313fe 0x24c25a8a650932)))))) (q (q (q (q (q (w 0xfc59e40938c06 0xfe2bb8a650fde 0x1ad401f864d1181 0xda452e808f08b2) (w 0x1fbc3798b3c818f 0x31c25a8263007e 0x3b404388830126 0x243c52e80e901e6)) (q (w 0x23c2dd894b12a2 0x210c01589450c06 0xf744ae836902ca 0xfe4ac8025126a) (w 0x220c27383c7010d 0x594421803f022e 0x14cc29b887100f6 0xf7437880c90a5a))) (q (q (w 0x16ec0e183690ae2 0x257442e802b128a 0x74012893500e6 0xfe4a5814312b2) (w 0xa5c44180e70101 0x1fac1f188710fee 0x20b442187a1005e 0x1a8c25984bd105e)) (q (w 0x2514301803f0ea6 0x25741b481430056 0x24d44ac894b00e6 0x32442e801d004a) (w 0xd44a5401d806a 0x9405089348057 0x7600e8846806b 0x40a01fc70f07c5)))) (q (q (q (w 0x23e4064802b16ee 0x16344da402b803a 0x2fc2d8407b8dae 0x154c06481fb07ae) (w 0x21e00e8635037e 0x9449a80a112b9 0x14dc034813c8127 0x47426940a181e2)) (q (w 0x156c4418acd11ca 0x24d428486d7127e 0xac00e885d004a 0x2fe4388553124a) (w 0x241c04e84751605 0x1c343f5879902da 0x156405082230eee 0x211c07883670aaa))) (q (q (w 0x243c43880bf12ba 0x1924012893512a2 0x28642e802b003a 0x24fc2ad81211105) (w 0x24d44ae85090a9a 0x294c21f40bf8aa6 0x18603089691566 0x6a404089df0229)) (q (w 0x46c08880611086 0xebc09e81370216 0x243c2b788e501ce 0xa041b4855312a2) (w 0x217405f802b0c8e 0x24d42ad88830142 0x18600e8925004a 0x31e22c853307c9))))) (q (q (q (q (w 0x156c4418087142d 0xf8a043c025126a 0x1e7c2998af70232 0x1ccc39c80691366) (w 0x18ec1a6406986d2 0x268c2368671100a 0x4ec028810b08b2 0x83c0e680c900d2)) (q (w 0xf744a8890f010e 0x191c2ac85550aa6 0x251449a855b1106 0x28405f802b001a) (w 0x74492885d004a 0x17435a80c680d3 0x1e6429989f280bb 0xa5c35a83e308b2))) (q (q (w 0x210c00a800b00be 0x184034805b00ba 0x3432389450502 0x15542ac855b1106) (w 0x217449a8951121e 0x249405080bf06d2 0x2e3c0158025003a 0x1ec00e405d924a)) (q (w 0x45c441868511ca 0x24d4015887109a6 0x11ba030c85d004a 0x174030895d14a6) (w 0x21c4078802b06ce 0x15da030c84710ba 0x26cc3f58799013a 0x5401982e90efa)))) (q (q (q (w 0x1843238925003a 0x17452e81171106 0x24d4015809306d2 0x20200ac85d004a) (w 0x268c42182dd022a 0xa0400a820f008a 0x45c44180e70c8e 0x15bc52e88e50216)) (q (w 0xf7400e8025126a 0xda4030892510ba 0x56423802b0126 0x16c440286730731) (w 0x18d40fd852d1686 0x15c450b8a6f13f2 0x1740748101126a 0xda400e8925004a))) (q (q (w 0x191c015803512ba 0x287a019c061002a 0x2a022c39d1486 0x241447f805b052e) (w 0xc435d81788017 0x39c04082bf0596 0x3a40d4800b11ca 0x83c03086470502)) (q (w 0x7344fc852d07ba 0x5400689450066 0x24d402e801d124a 0xd44ae8369004a) (w 0x23fa005c85d0056 0x73400588430552 0x249400689450066 0xd44ae8369003a))))))) (q (q (q (q (q (q (w 0x10d454d400b8056 0x18d40fd8aef0b62 0x26450b40318202 0xc450b4033883e) (w 0x40401986790a5a 0x74492801501d2 0x220c34288e5022e 0x9449a885d0016)) (q (w 0xce40087ce802b 0x15dc019849112d9 0x4fc02884590f4a 0x220c00a89f90a66) (w 0x254448783c10016 0x251402e8025126a 0x74492885d001a 0xac01a895d06d2))) (q (q (w 0x24942888925171e 0x562a680de8017 0x44c365863b0335 0x1fa00ec6d70d1e) (w 0x204c2ee851d1412 0x292c0cd80130c7a 0x1b5c34788e916c2 0x3d40cd402b8b1a)) (q (w 0xac0528029000a 0x1a0446f4005803a 0xa602c87a2803b 0x960058025122e) (w 0x15ea005c50f0015 0x46c088893112d2 0x2c012402b8c1a 0x9602c861a8017)))) (q (q (q (w 0xce02c850f1239 0x15d201ac4c3002d 0xb943514051865e 0x15541e0405d901a) (w 0x1a633f800a80c3 0x2a03dc007021d 0x1c53740818cfa 0x24e0fa830e810f)) (q (w 0x2a02ec97100b9 0x1c4294099800e 0x2362050c00b013b 0x31e03480bf800e) (w 0x7f413586750b9d 0x69c0e2822b0406 0x24b2071c1fb037e 0x1c49b40f5800e))) (q (q (w 0x40e003887c8203 0x2fa087c00711d9 0x1c49441138cfe 0x4660038900822b) (w 0x1cec09b803d05e5 0x44a01ec689103e 0x2c08080f5025e 0x474087800a823b)) (q (w 0xbcc01e8000823b 0x1a2440f873b026e 0x20fc05780de8003 0x206fc8f30a9a) (w 0x207c3d080ad16aa 0x1d9c38187150d12 0x486003892a8003 0xf400080210219))))) (q (q (q (q (w 0x207c3bf806b05e6 0x6034800b0d12 0x22a00ac0af0029 0x15d2010c1230dce) (w 0x1cb43b685570312 0x4ec01d80211256 0x4cc38089b90072 0xe613187670ec6)) (q (w 0xe41ad83ab08ad 0x23cc41f80150206 0x21ac2a680db1252 0x3b4003868f122e) (w 0xbc00080e901e6 0x3d40808069017e 0x1fac40f87490e76 0x1a2440d880b103a))) (q (q (w 0x1c19f40018016 0x7ec3d386010d72 0xd6405f810b0ca2 0x19fc09b83a704fe) (w 0x1cec3d083e104ee 0x1a2440d880b103e 0x2c08082a10016 0x21ac06f8928802b)) (q (w 0x3c4003868f01a2 0xd14081801501d2 0x415080f50202 0x1e843f5880b023a) (w 0x1a2440f881d1036 0x38c08940018016 0x8bc07a8095021e 0x24ca00ac0010016)))) (q (q (q (w 0x524051402f800e 0x23a41d3845706b2 0x2c07a83dd0132 0x2c00a8101005e) (w 0x2a000c2470002 0x26ec0104015875a 0x119c04540218b02 0x4842c081231376)) (q (w 0x16e41c889330b8e 0x24dc06380398d1e 0x404c892d122e 0x7ba000c00b002a) (w 0x70c2c080210f56 0x1eac31f84aa802b 0x7bc1e380308043 0x460fd8b430022))) (q (q (w 0x6005867d0001 0x2a018c1c70f7d 0x24cc1b282a704ee 0x29409788e911da) (w 0x1cc03488d90072 0xccc0378001049a 0x264041800b0132 0x131c01a40018016)) (q (w 0xe60e3884c806b 0x1944358097107d 0xd641b381490206 0x173431c80e505e6) (w 0xee005892f1202 0x20fa01ec5d90721 0xef408180970e42 0x6441ac814905ca)))))) (q (q (q (q (q (w 0x24bc48086390076 0x1a2440f875d0556 0xf4499800b0b9a 0x19c0fb806911b2) (w 0x1bc000800b00e6 0x20c00580990666 0x5a000c00b0132 0x1e435e819f029e)) (q (w 0x424095806d0156 0xee0d583c3010a 0x6005867b0001 0x21aa01ec007122d) (w 0x20640184067800e 0x207c3bf836115ee 0x1c2018c81512e2 0x43c03480bf002a))) (q (q (w 0x275c033803d01ea 0xa62035c00b0002 0x1a2413b84570062 0x5449981210b8e) (w 0x275c03385030022 0x1a405f800106d2 0x3d401e81c300d6 0x57a018c00b048e)) (q (w 0x58c3f580f704c6 0x16ac40a881d12e2 0x169430185c70d12 0x4400a89330242) (w 0x1a405f80310a06 0xf4033806b06d2 0x44eb80f5048e 0x191c00b40118016)))) (q (q (q (w 0x19f400840158042 0x46005867b0016 0x2c018c5090079 0x2c08a808100d7) (w 0x55a008c0810022 0x21e413b80690096 0x20544b887a106d2 0x1a2440f877f15ee)) (q (w 0x12e0e6800b0b96 0x48402585030129 0x2c0178247001a 0x287a025c00b007a) (w 0x15743dc8b031372 0x1a6c30585750af2 0x1a441148801110e 0x205440e873b0fd6))) (q (q (w 0x4842e58689103e 0xf408c8247001a 0x36025800b005e 0x17407984770811) (w 0x180c415858f00ae 0x1d7440881cd03ce 0x202c40a87f1103e 0x2c2e686891036)) (q (w 0x2c1b48638805f 0xa0c01c82e68097 0x207c3bf85030016 0xe600585cd0d12) (w 0x15b400c811f0df1 0xec0f783a10162 0x140c41f8647006a 0x40c0d580bf076e))))) (q (q (q (q (w 0xf444c80198cfe 0x1734344881f0e76 0xee1ac800b021e 0xec17287210031) (w 0xbc090803906b2 0x8944eb8067007a 0x43c3ae8119048e 0x1734344881f0096)) (q (w 0x1ac08a800b001a 0x19f400880010016 0x22a000c0a10016 0x19f4000400d8822) (w 0x245a000c5110016 0x401e40118a22 0x6005867d0016 0x2e00083970f75))) (q (q (w 0x66343867d071d 0x289c1b5835d02f5 0x400c402f807e 0xe633e803c8033) (w 0x249200cc0070031 0x3e0008019001e 0x6633f86851545 0xee16d80f905f5)) (q (w 0xf600081d50175 0xca201dc0010075 0x183432f83eb02d6 0x143c007403f88de) (w 0x15e0cc800e8097 0x1e7c39a87eb007d 0x2aac4348ac10f36 0x214447e8923123e)))) (q (q (q (w 0x12c014403f8d32 0x302007c057001e 0x20d2014c0010352 0x22a025cb510fce) (w 0xbda02bc06d00ea 0x417d405d8002 0x1a600082f880cf 0xbf2035c0010435)) (q (w 0x417f406d8002 0x1c6000810480df 0x41a039c00101f1 0x416b40758002) (w 0x20600082d880f3 0xe5a041c0010d4d 0x41fc40858002 0x236000808c812f))) (q (q (w 0x104a04cc0010801 0x405440a18002 0x2a600084188147 0x2d2055c001058d) (w 0x423540af8002 0x2d6000823a8163 0xa05dc0010425 0x405b40038002)) (q (w 0x3060008452816f 0xe3205ec0010179 0x41ba40c78002 0x31600080c481a3) (w 0xda06dc00109f9 0x429c40378002 0x14e000805281bf 0xd1a071c0010a7d)))))))) (q (q (q (q (q (q (q (w 0x41d240e58002 0x3c6000857c81db 0x842079c0010a9d 0x407f40f58002) (w 0x3e6000831c81ef 0xe2207fc001063d 0x410041018002 0x10600080408207)) (q (w 0x76a082c00103a9 0x40f041078002 0x436000819c8213 0x3f2087c0010459) (w 0x40fc40fd8002 0x46600082528227 0x1a2000c001024d 0x45449f411d8202))) (q (q (w 0x1940c68898823f 0x37c063808a8247 0x1cc03a808a818f 0x1d40838066824f) (w 0x1cc09480e48257 0x42408c812b0116 0x41c037407380f2 0x472037c08b00ea)) (q (w 0x37c037407580e2 0x28605081e880df 0x88206fc52511c9 0x28403341078a1e) (w 0x279434940a1801e 0x4037411995ce 0x1be2cf82708003 0x47630680eb01e1)))) (q (q (q (w 0x36e00781a901b5 0x119a037c06f0c11 0x24a055c08b0156 0x24e084807907aa) (w 0x25a055c1270155 0x11c052810d025a 0x2ac0ff8313061e 0x42403c812b016e)) (q (w 0x147403780938126 0x1be00783dd0b3e 0x24a043c0870191 0x49a04bc00f0a3a) (w 0x174033812d008e 0xc4c18783df021a 0x1e41ee809703f6 0x3f2033c0870212))) (q (q (w 0x4240678077025a 0x22c023812c80ef 0x42403c803b00ba 0x43403b80731332) (w 0xc4c18780a507ae 0x19c4a5803b83f6 0x1bc04380790212 0x1760598505008f)) (q (w 0x237c282868111b1 0x176023805900ba 0x16428e83dd0125 0x11e007805d008e) (w 0x30a02ec53708b9 0x40401e8671021a 0xea01ec10500ea 0x201dc10900f2))))) (q (q (q (q (w 0xec28e809300a6 0x600780870212 0x2344000403b8a1e 0x16428e8093008e) (w 0x102033c00f0002 0x408180b109d2 0xf2020c00f00ce 0x1b8408180750102)) (q (w 0x25201ec00100ce 0x11c4a485050d02 0x4081816f00b2 0x141402c887e808f) (w 0x302037c00f0002 0x1743f287f716a2 0x245c49388690a6e 0x1414370803b1232))) (q (q (w 0x104000810300ce 0x142c023806f007a 0x27442e40018002 0x239433e80be8077) (w 0x4200cc0a70032 0x3dc07c80e5024a 0x263400c867d0076 0x133402b80288023)) (q (w 0xee05380108053 0x143201ec6850005 0xea020c0010552 0x11e0078001007a) (w 0x239202ec67d0005 0x11e03d850f008e 0x11c033c50f127d 0x131404d404780f6)))) (q (q (q (w 0x5406281ef0816 0x1e42ec83d30042 0x17401d401587ae 0x45202ec00f0002) (w 0x257202ec05d0cfa 0x256a002c50f000a 0x160028959006e 0x2bbc22582090019)) (q (w 0x1d2422a400d8bb2 0x299429787d11606 0x3420f867912da 0x35406c8a1712ee) (w 0x210c05a805b099a 0x287c1bb8a9d003e 0x25144a8800507d6 0x156c08b850f121e))) (q (q (w 0x3c000803b0006 0x11c4248807c801b 0x25b420387750452 0x1cec4b7879f0fde) (w 0x156c00687310e72 0x2544002803b0006 0x3c000850f121e 0x85c2df823c801b)) (q (w 0x73c01381ed1296 0x42c05d886f002a 0x1e41f58a1f1132 0x1940ad890f128a) (w 0x143c07380291086 0x85a00ac00f0002 0x1b405681c704f6 0xe741ed835906be)))))) (q (q (q (q (q (w 0x1ce437a879f0f86 0x19415480150e6e 0x220c07380291086 0xc040ad8071001a) (w 0x254401d800300f2 0x3c00080050a1e 0x562ad89f8801b 0x11400b846d1605)) (q (w 0x156427889790042 0x23844fd86350bb2 0xdbc0308537142e 0xf5c00780010006) (w 0x14dc1b780151106 0x2544487800d10e2 0x1401d80030a1e 0x2562002c00f0002))) (q (q (w 0x11c02e80050a1e 0x2842818998800b 0x2bc05e8127032e 0x23e4035809900a6) (w 0x403c822f0a1e 0x340028066801b 0xec09a804700ba 0xec3408002800b)) (q (w 0x17449280331232 0x160078001000a 0xe4492400d8a12 0x16002800d0a16) (w 0x72006c1530005 0xf400c401580b2 0x250a00ec00f0002 0x2b4c2e485c300b2)))) (q (q (q (w 0x28a00fc00f0002 0x27407c810f032a 0x1e418c83330cfa 0x3ec54b4007800e) (w 0x274090811301f2 0x3c0008079000a 0x6433d80070cfa 0xc08a4007931a)) (q (w 0x1c33e8001001e 0x246428189288033 0x86000800f0006 0x9e00c850f12b9) (w 0x13bc00e801501bd 0x6406980070042 0x38200ac0070042 0x4e40c5826308e2))) (q (q (w 0x3ac3a187350fd6 0x291c3cb879b0f3e 0x45c2ad82ab07c2 0x10c4b0401d8002) (w 0x408b8119089a 0x85425a87b08053 0x3a43ee884912ce 0x8c5498b588067)) (q (w 0x42c0ee4023803e 0x2b41a0804502ca 0x98c28d80508073 0x1d0c3f5818b0fee) (w 0xf8400e87970f3e 0x45c2ad80050556 0x87c066401d8002 0x56418b8249051a))))) (q (q (q (q (w 0xb422d845f098e 0x7a431380091332 0x1b44ab826702fe 0x1c4042854d0016) (w 0x26007800100f2 0xa3405c804d062d 0x10d4220809f0c8a 0x4c3b080f30886)) (q (w 0x1fa009c079002e 0xd5c036883104ce 0x136c32081550146 0x117c202839902c2) (w 0xdc03c83630026 0x4e3478009036a 0x24418b8205043d 0x13c04f80cb1332))) (q (q (w 0x18fc2618161095a 0x40da807908b6 0x5c0198012802f 0x21c4014805b00be) (w 0x741d383b10012 0x125c42186811296 0x7c0c1855b022e 0x13bc09a82ab07ba)) (q (w 0x25144a8893f0d1e 0x9c00a8037121e 0x1c00c86490042 0x260078001000a) (w 0x21c4015811d148d 0x1fac06d81b907d6 0x1e7c42189f50e6a 0x7c1f080230f36)))) (q (q (q (w 0x254434780050556 0x3c000890f128a 0x210c30084be8027 0x21406d800b00da) (w 0x4347801f00e2 0x46409880388017 0x210c0db8065097a 0x4d41ee801f0c92)) (q (w 0x220c4a28951127e 0x3c000859f10e2 0x12942288432802f 0x15c01a80550896) (w 0x119c26c84e1002e 0x167c28e822701c6 0xc0434784ef0c92 0x24fc441800b07ae))) (q (q (w 0x3c0008079006e 0x3bc3f580f0802f 0x87409185350eb6 0x46c43781ed0096) (w 0xaac00f810b0222 0x40328079000a 0xd042fa802e803b 0x1142aa855904f6)) (q (w 0x12f400e84970082 0x400282ab003e 0x6c3f5802a803b 0x99c10c81e90eb6) (w 0x28c0368831038e 0x42c43783d303da 0x403c82ab003e 0x124036401b801e))))))) (q (q (q (q (q (w 0xed439c81c70f3e 0x4155801f0276 0x86440486508047 0x71c300827f04f6) (w 0xdac0368831015a 0xaac00f83590682 0x183407840298002 0x1f743cf80eb0fd6)) (q (w 0x17c03180291582 0xc1c1b1801b0046 0x1c6c093801d1086 0x2c43880171296) (w 0x2444183d70026 0x24fc4a88945121e 0x541808079006e 0x8400c82ab004e))) (q (q (w 0x3c0008007000a 0xd0c01b88d68013 0x640048925124e 0x2d43a180d68013) (w 0xaac1f08a470f2e 0xc08b855b000a 0x962005c001001e 0x3743cc81cb0112)) (q (w 0x29d44cd872f0e32 0x50415584b50972 0x1dd2009c0010c06 0xeac009844f0fd2) (w 0x17c031800b0762 0x156c08b84970046 0x50403c82ab003e 0x143018003011e)))) (q (q (q (w 0x1622005c00f0002 0x6e424a82330296 0x1fc44fa880b0fd6 0x1e643cd879d0f3e) (w 0x180c001808f003e 0x4e0078001000a 0x9fc13d89f703e5 0xdb403680ad038e)) (q (w 0x2b041f083590682 0x21c4038800b0026 0x251448786030282 0x64155801f12a2) (w 0x1e418080050012 0x143c0078001000e 0x2e00c8067002a 0x5403c80ff00d1))) (q (q (w 0x4c0388ac106b2 0x24644928003007e 0x24005891b123e 0x1415586490032) (w 0x3c0008007026a 0x2492004c509000f 0x1c2858009047e 0x1ec006893e800f)) (q (w 0x47a004c00f0002 0x2400840038006 0x3c00180108013 0x14c06340038002) (w 0x79403585930106 0x2403c800309de 0x19f4001400b800e 0x3b40f1894a8007))))) (q (q (w 0x2a40938537011a 0x3d404c805310e2 0x23e449f894500d6 0x2c00480790006) (w 0xe0078007000a 0xa004c67d0062 0xe00489250a12 0x1c01240098332)) (w 0x342003c0090006 0x1640028649020e 0x40078003000e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h36 h44 h59 h64 h106 h108 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743026 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3818,(R u1 Z5 1),(R u1 Z5 1)⟩,Z971,(R u101 (R u65 Z1698 65) 101),Z2753⟩,⟨⟨Z191,Z3977,Z191,Z191⟩,Z1154,(R u101 Z1934 101),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z502,Z4083,Z502,Z502⟩,Z1341,(R u108 (R u106 Z2250 106) 108),Z3325⟩,⟨Z723,Z1532,(R u121 Z2516 121),Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1017,(R Z1788 u36 36),Z2797⟩,⟨⟨Z300,Z4006,Z300,Z300⟩,Z1191,(R u101 Z1986 101),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z541,(R Z4109 u36 36),Z541,Z541⟩,Z1425,(R u101 Z2304 101),Z3386⟩,⟨Z773,Z1550,(R Z2617 u49 49),Z3619⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3914,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u108 Z1855 108),(R u127 Z2850 127)⟩,⟨⟨(R Z378 u16 16),Z4034,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1219,Z2043,(R u127 Z3246 127)⟩,⟨⟨(R u108 Z610 108),Z4139,(R u108 Z610 108),(R u108 Z610 108)⟩,(R u21 Z1449 21),(R u106 Z2366 106),Z3458⟩,⟨(R u85 (R u65 Z868 65) 85),Z1584,Z2652,Z3689⟩⟩,⟨⟨⟨Z152,Z3941,Z152,Z152⟩,(R u85 Z1106 85),(R u101 Z1892 101),Z2906⟩,⟨⟨(R u65 Z440 65),Z4060,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1282,(R u108 (R u106 Z2145 106) 108),(R u127 Z3297 127)⟩,⟨Z689,Z1507,(R u127 Z2414 127),Z3519⟩,⟨Z927,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2683,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,(R (R Z1734 u36 36) u42 42),Z2767⟩,⟨⟨(R Z269 u5 5),Z3984,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u85 Z1159 85),(R u101 Z1940 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z506,Z4090,Z506,Z506⟩,Z1373,(R u108 (R u106 Z2260 106) 108),Z3331⟩,⟨(R Z746 u16 16),Z1538,(R (R Z2562 u49 49) u58 58),Z3602⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1029,Z1808,Z2803⟩,⟨⟨(R Z326 u5 5),Z4012,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1199,(R u101 Z1997 101),Z3187⟩,⟨⟨Z554,Z4124,Z554,Z554⟩,Z1429,(R u101 Z2322 101),Z3417⟩,⟨Z805,Z1554,Z2632,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3922,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1066 85),(R u108 Z1864 108),Z2859⟩,⟨⟨Z400,Z4041,Z400,Z400⟩,Z1223,Z2052,(R u127 Z3257 127)⟩,⟨⟨(R Z644 u5 5),Z4150,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1478 85),(R u106 Z2372 106),Z3467⟩,⟨Z894,(R u127 Z1588 127),Z2660,Z3694⟩⟩,⟨⟨⟨Z172,(R Z3949 u36 36),Z172,Z172⟩,(R u85 Z1110 85),(R u101 Z1898 101),Z2910⟩,⟨⟨Z459,Z4065,Z459,Z459⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u108 (R u106 Z2156 106) 108),Z3302⟩,⟨(R Z693 u16 16),Z1513,(R u127 Z2425 127),Z3525⟩,⟨Z932,Z1645,Z2689,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,Z992,(R u106 Z1753 106),Z2777⟩,⟨⟨Z285,Z3991,Z285,Z285⟩,(R u85 Z1170 85),(R u37 Z1959 37),(R u121 Z3137 121)⟩,⟨⟨Z516,Z4098,Z516,Z516⟩,(R Z1390 u123 123),(R u108 (R u106 Z2264 106) 108),Z3341⟩,⟨Z751,Z1542,Z2574,Z3609⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1039,Z1814,(R Z2827 u63 63)⟩,⟨⟨Z335,Z4018,Z335,Z335⟩,Z1205,Z2009,Z3204⟩,⟨⟨Z558,Z4128,Z558,Z558⟩,Z1435,Z2333,Z3432⟩,⟨Z819,Z1561,(R Z2642 u123 123),Z3649⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3928 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1078 21),(R u37 Z1875 37),(R Z2881 u64 64)⟩,⟨⟨Z404,Z4050,Z404,Z404⟩,Z1227,Z2059,(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z651,Z4156,Z651,Z651⟩,(R u85 Z1488 85),Z2379,Z3503⟩,⟨Z903,(R u127 Z1595 127),Z2675,Z3724⟩⟩,⟨⟨⟨Z177,Z3958,Z177,Z177⟩,Z1129,(R u37 Z1907 37),(R u121 Z2941 121)⟩,⟨⟨Z471,Z4072,Z471,Z471⟩,Z1322,(R u59 Z2189 59),Z3316⟩,⟨Z700,Z1518,Z2435,Z3546⟩,⟨Z943,Z1654,Z2696,Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3861,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1011 u28 28),Z1757,Z2793⟩,⟨⟨Z291,Z3997,Z291,Z291⟩,Z1187,(R u37 Z1970 37),Z3158⟩,⟨⟨Z520,(R Z4105 u36 36),Z520,Z520⟩,Z1421,(R u37 Z2278 37),Z3380⟩,⟨Z759,Z1546,(R Z2591 u122 122),Z3615⟩⟩,⟨⟨⟨Z88,Z3903,Z88,Z88⟩,(R u21 Z1046 21),(R u108 Z1849 108),Z2839⟩,⟨⟨(R Z352 u69 69),Z4024,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1215,Z2025,(R Z3209 u122 122)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4133,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1444,(R Z2354 u42 42),Z3437⟩,⟨Z830,(R Z1579 u63 63),Z2647,Z3665⟩⟩,⟨⟨⟨Z139,Z3933,Z139,Z139⟩,Z1102,(R u37 (R Z1888 u5 5) 37),Z2886⟩,⟨⟨(R u1 Z411 1),Z4055,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1268 121),(R u121 (R u106 Z2096 106) 121),(R u127 Z3293 127)⟩,⟨⟨(R Z670 u69 69),Z4162,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1500,Z2387,Z3512⟩,⟨Z922,(R u127 Z1599 127),Z2679,Z3747⟩⟩,⟨⟨⟨Z183,Z3967,Z183,Z183⟩,(R u21 Z1133 21),(R u37 Z1911 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u106 Z495 106),Z4076,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1337 u122 122),(R u108 Z2205 108),Z3321⟩,⟨Z719,Z1525,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3566⟩,⟨Z962,Z1658,(R u101 (R u85 Z2736 85) 101),Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3820,(R u1 Z6 1),(R u1 Z6 1)⟩,Z972,(R u101 (R u65 Z1703 65) 101),Z2764⟩,⟨⟨Z192,Z3978,Z192,Z192⟩,(R u85 Z1156 85),(R u101 Z1937 101),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R u106 Z503 106),Z4084,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1358,(R u108 (R u106 Z2251 106) 108),Z3326⟩,⟨Z724,Z1533,Z2537,Z3579⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1020,Z1797,Z2798⟩,⟨⟨Z305,Z4008,Z305,Z305⟩,Z1193,(R u101 Z1987 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z546,(R Z4110 u36 36),Z546,Z546⟩,Z1426,(R u101 Z2310 101),Z3395⟩,⟨Z774,Z1551,Z2626,Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3915,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1060 85),(R u108 Z1858 108),Z2851⟩,⟨⟨(R Z379 u16 16),Z4035,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1220,Z2044,(R u127 Z3247 127)⟩,⟨⟨Z618,Z4141,Z618,Z618⟩,(R u21 Z1455 21),(R u106 Z2367 106),Z3460⟩,⟨(R u85 (R u65 Z873 65) 85),Z1585,Z2654,Z3690⟩⟩,⟨⟨⟨Z155,Z3944,Z155,Z155⟩,(R u85 Z1107 85),(R u101 Z1894 101),Z2907⟩,⟨⟨(R u65 Z441 65),Z4061,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,(R u108 (R u106 Z2147 106) 108),(R u127 Z3299 127)⟩,⟨Z690,Z1510,(R u127 Z2418 127),Z3521⟩,⟨Z928,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2684,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,Z983,(R u106 Z1749 106),Z2770⟩,⟨⟨(R Z270 u5 5),Z3986,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1166 85),(R u101 Z1941 101),(R u108 Z3097 108)⟩,⟨⟨Z512,Z4092,Z512,Z512⟩,Z1378,(R u108 (R u106 Z2261 106) 108),Z3333⟩,⟨(R Z747 u16 16),Z1539,(R (R Z2563 u49 49) u58 58),Z3603⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1036,Z1810,Z2804⟩,⟨⟨Z331,Z4013,Z331,Z331⟩,Z1200,(R u101 Z1998 101),Z3188⟩,⟨⟨Z555,Z4125,Z555,Z555⟩,Z1430,Z2325,Z3424⟩,⟨Z806,Z1556,Z2636,Z3639⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3923,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1867,Z2875⟩,⟨⟨Z401,Z4046,Z401,Z401⟩,Z1224,Z2053,(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z645,Z4151,Z645,Z645⟩,(R u85 Z1481 85),(R u106 Z2373 106),Z3491⟩,⟨Z896,(R u127 Z1589 127),Z2662,Z3696⟩⟩,⟨⟨⟨Z173,Z3951,Z173,Z173⟩,(R u85 Z1111 85),(R u101 (R Z1904 u69 69) 101),Z2911⟩,⟨⟨Z460,(R Z4067 u36 36),Z460,Z460⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u108 (R u106 Z2158 106) 108),Z3303⟩,⟨(R Z694 u16 16),Z1514,(R u127 Z2427 127),Z3528⟩,⟨Z934,Z1646,Z2691,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,Z995,Z1754,Z2790⟩,⟨⟨Z286,Z3992,Z286,Z286⟩,(R u85 Z1171 85),(R u37 Z1960 37),(R u121 Z3138 121)⟩,⟨⟨Z517,Z4099,Z517,Z517⟩,(R Z1391 u123 123),(R u108 (R u106 Z2265 106) 108),Z3351⟩,⟨Z754,Z1543,Z2580,Z3610⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3897,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1040,Z1817,(R Z2832 u63 63)⟩,⟨⟨Z344,Z4019,Z344,Z344⟩,Z1206,Z2011,(R Z3205 u122 122)⟩,⟨⟨Z560,Z4129,Z560,Z560⟩,Z1438,Z2343,Z3433⟩,⟨Z825,(R Z1575 u63 63),(R Z2644 u123 123),Z3651⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3930,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1080 21),(R u37 Z1879 37),(R Z2883 u64 64)⟩,⟨⟨Z405,Z4051,Z405,Z405⟩,Z1228,Z2062,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z654,Z4157,Z654,Z654⟩,(R u85 Z1490 85),Z2382,Z3506⟩,⟨Z906,Z1596,Z2676,Z3733⟩⟩,⟨⟨⟨Z179,Z3959,Z179,Z179⟩,(R u21 Z1130 21),(R u37 Z1908 37),(R u121 Z2942 121)⟩,⟨⟨Z473,Z4073,Z473,Z473⟩,Z1326,(R (R Z2192 u41 41) u44 44),Z3317⟩,⟨Z702,Z1519,Z2437,Z3547⟩,⟨Z944,Z1655,Z2699,Z3778⟩⟩⟩,⟨⟨⟨⟨Z35,Z3862,Z35,Z35⟩,(R Z1013 u28 28),(R u106 Z1758 106),Z2794⟩,⟨⟨Z293,Z3998,Z293,Z293⟩,Z1188,(R u37 Z1972 37),Z3178⟩,⟨⟨Z521,(R Z4106 u36 36),Z521,Z521⟩,Z1422,(R u37 Z2285 37),Z3382⟩,⟨Z761,Z1547,(R Z2592 u122 122),Z3616⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3904,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1049 21),(R u108 Z1852 108),(R u127 Z2840 127)⟩,⟨⟨Z372,Z4025,Z372,Z372⟩,Z1216,Z2026,(R Z3210 u122 122)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4134,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1445,(R u106 Z2361 106),Z3439⟩,⟨(R u21 (R u1 Z836 1) 21),Z1580,Z2648,Z3666⟩⟩,⟨⟨⟨Z141,Z3936,Z141,Z141⟩,(R u85 Z1103 85),(R u101 Z1889 101),Z2887⟩,⟨⟨(R u1 Z417 1),Z4056,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1271 121),(R u121 (R u106 Z2100 106) 121),(R u127 Z3294 127)⟩,⟨⟨Z671,Z4163,Z671,Z671⟩,Z1501,Z2389,Z3514⟩,⟨Z923,Z1600,Z2680,Z3750⟩⟩,⟨⟨⟨Z186,(R Z3969 u36 36),Z186,Z186⟩,(R u21 Z1140 21),(R u37 Z1913 37),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R u106 Z498 106),Z4077,(R u106 Z498 106),(R u106 Z498 106)⟩,(R Z1338 u122 122),Z2211,Z3322⟩,⟨Z720,Z1527,(R u108 Z2468 108),Z3568⟩,⟨Z967,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3823,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z980,(R u101 (R u65 Z1704 65) 101),Z2765⟩,⟨⟨Z193,Z3979,Z193,Z193⟩,(R u85 Z1157 85),(R u101 Z1938 101),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R u106 Z504 106),Z4087,(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R Z1362 u25 25) u28 28),(R u108 (R u106 Z2252 106) 108),Z3327⟩,⟨Z743,Z1536,Z2541,Z3598⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1022,Z1798,Z2799⟩,⟨⟨(R Z322 u5 5),Z4009,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1196,(R u101 Z1995 101),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z548,(R Z4111 u36 36),Z548,Z548⟩,Z1427,(R u101 Z2311 101),Z3399⟩,⟨Z775,Z1552,Z2627,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3916,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1062 85),(R u108 Z1859 108),(R u127 Z2852 127)⟩,⟨⟨Z382,(R Z4038 u36 36),Z382,Z382⟩,Z1221,Z2049,(R u127 Z3251 127)⟩,⟨⟨Z622,Z4145,Z622,Z622⟩,(R u21 Z1461 21),(R u106 Z2368 106),Z3462⟩,⟨(R u85 (R u65 Z875 65) 85),(R u127 Z1586 127),Z2656,Z3691⟩⟩,⟨⟨⟨Z158,Z3945,Z158,Z158⟩,(R u85 Z1108 85),(R u101 Z1895 101),Z2908⟩,⟨⟨(R u65 Z443 65),Z4062,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1305,(R u106 Z2152 106),(R u127 Z3300 127)⟩,⟨Z691,Z1511,(R u127 Z2420 127),Z3522⟩,⟨Z929,Z1638,Z2685,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,Z985,Z1750,Z2771⟩,⟨⟨(R Z272 u5 5),Z3987,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1167 85),Z1957,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z513,Z4095,Z513,Z513⟩,Z1384,(R u108 (R u106 Z2262 106) 108),Z3337⟩,⟨(R Z748 u16 16),Z1540,(R (R Z2565 u49 49) u58 58),Z3606⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1037,Z1811,Z2806⟩,⟨⟨Z332,Z4014,Z332,Z332⟩,Z1201,(R u101 Z1999 101),Z3192⟩,⟨⟨Z556,Z4126,Z556,Z556⟩,Z1431,Z2329,Z3427⟩,⟨Z811,Z1558,Z2639,Z3641⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3924,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,(R u37 Z1873 37),Z2878⟩,⟨⟨Z402,Z4047,Z402,Z402⟩,Z1225,Z2056,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z647,Z4152,Z647,Z647⟩,(R u85 Z1482 85),(R u106 Z2374 106),Z3498⟩,⟨Z898,Z1591,Z2665,Z3716⟩⟩,⟨⟨⟨Z174,Z3952,Z174,Z174⟩,(R u85 Z1112 85),Z1905,(R u121 Z2939 121)⟩,⟨⟨Z462,Z4069,Z462,Z462⟩,(R (R Z1314 u28 28) u58 58),(R (R u106 Z2168 106) u122 122),Z3305⟩,⟨(R Z697 u16 16),Z1515,(R u127 Z2428 127),Z3539⟩,⟨Z936,Z1649,Z2692,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1001,(R u106 Z1755 106),Z2791⟩,⟨⟨Z287,(R Z3993 u36 36),Z287,Z287⟩,Z1180,(R u37 Z1961 37),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z518,Z4100,Z518,Z518⟩,(R Z1392 u123 123),(R u108 Z2266 108),Z3357⟩,⟨Z755,Z1544,(R Z2588 u122 122),Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3900,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1041,(R u108 Z1846 108),(R u127 Z2837 127)⟩,⟨⟨(R Z349 u69 69),Z4021,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1213,Z2019,(R Z3206 u122 122)⟩,⟨⟨Z565,Z4130,Z565,Z565⟩,Z1440,Z2344,Z3434⟩,⟨Z826,(R Z1576 u63 63),(R Z2645 u123 123),Z3661⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3931,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1081 21),(R u37 Z1880 37),(R Z2884 u64 64)⟩,⟨⟨Z406,Z4052,Z406,Z406⟩,Z1230,Z2063,(R u127 Z3291 127)⟩,⟨⟨(R Z666 u69 69),Z4158,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1493 85),Z2383,Z3509⟩,⟨Z920,(R u127 Z1597 127),Z2677,Z3745⟩⟩,⟨⟨⟨Z180,Z3965,Z180,Z180⟩,(R u21 Z1131 21),(R u37 Z1909 37),(R u121 Z2943 121)⟩,⟨⟨(R Z484 u42 42),Z4074,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1328,(R u108 Z2201 108),Z3318⟩,⟨Z709,Z1520,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3550⟩,⟨Z945,Z1656,(R u37 (R u21 Z2710 21) 37),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3863,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1014 u28 28),Z1761,Z2795⟩,⟨⟨(R Z296 u69 69),Z4001,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1189,(R u37 Z1973 37),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z522,(R Z4107 u36 36),Z522,Z522⟩,Z1423,(R u37 Z2291 37),Z3384⟩,⟨Z763,Z1548,(R Z2593 u122 122),Z3617⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3906 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1050 21),(R u108 Z1853 108),(R u127 Z2841 127)⟩,⟨⟨(R Z374 u16 16),Z4030,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1217,Z2031,(R u127 Z3241 127)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4137,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1446,(R u106 Z2362 106),Z3446⟩,⟨(R u21 (R u1 Z842 1) 21),Z1582,Z2649,Z3668⟩⟩,⟨⟨⟨Z146,Z3937,Z146,Z146⟩,(R u85 Z1104 85),(R u101 Z1890 101),Z2889⟩,⟨⟨(R u65 Z434 65),Z4057,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1274 121),(R u121 Z2109 121),(R u127 Z3295 127)⟩,⟨⟨Z681,Z4165,Z681,Z681⟩,Z1503,Z2391,Z3515⟩,⟨Z924,Z1606,Z2681,Z3752⟩⟩,⟨⟨⟨Z188,Z3971,Z188,Z188⟩,(R u21 Z1142 21),(R u101 Z1932 101),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z499,(R Z4079 u36 36),Z499,Z499⟩,(R Z1339 u122 122),Z2214,Z3323⟩,⟨Z721,Z1529,(R u108 Z2478 108),Z3569⟩,⟨Z969,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2745 85) 101),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,Z981,Z1712,Z2766⟩,⟨⟨Z247,Z3982,Z247,Z247⟩,(R u85 Z1158 85),(R u101 Z1939 101),Z3052⟩,⟨⟨(R u106 Z505 106),Z4089,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1372,(R u108 (R u106 Z2253 106) 108),Z3328⟩,⟨(R Z745 u16 16),Z1537,Z2554,Z3599⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1023,Z1801,Z2802⟩,⟨⟨(R Z323 u5 5),Z4011,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1197,(R u101 Z1996 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z550,(R Z4112 u36 36),Z550,Z550⟩,Z1428,(R u101 Z2313 101),Z3412⟩,⟨Z776,Z1553,Z2630,Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3918,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1064 85),(R u108 Z1862 108),Z2855⟩,⟨⟨Z388,Z4040,Z388,Z388⟩,Z1222,Z2050,(R u127 Z3252 127)⟩,⟨⟨(R Z643 u5 5),Z4146,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1475 85),Z2371,Z3463⟩,⟨Z883,Z1587,Z2658,Z3692⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3946,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1109 85),(R u101 Z1896 101),Z2909⟩,⟨⟨Z455,Z4063,Z455,Z455⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u108 (R u106 Z2154 106) 108),Z3301⟩,⟨(R Z692 u16 16),Z1512,(R u127 Z2424 127),Z3524⟩,⟨Z930,Z1643,Z2686,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,(R u106 Z1752 106),Z2776⟩,⟨⟨Z284,Z3988,Z284,Z284⟩,(R u85 Z1168 85),Z1958,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z515,Z4097,Z515,Z515⟩,(R Z1389 u123 123),(R u108 (R u106 Z2263 106) 108),Z3339⟩,⟨(R Z749 u16 16),Z1541,(R Z2567 u58 58),Z3608⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1038,Z1813,Z2813⟩,⟨⟨Z334,Z4017,Z334,Z334⟩,Z1202,(R u101 Z2000 101),Z3198⟩,⟨⟨Z557,Z4127,Z557,Z557⟩,Z1433,Z2332,Z3428⟩,⟨Z817,Z1559,(R Z2641 u123 123),Z3645⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3925,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1077 21),(R u37 Z1874 37),(R Z2880 u64 64)⟩,⟨⟨Z403,Z4048,Z403,Z403⟩,Z1226,Z2058,(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z648,Z4154,Z648,Z648⟩,(R u85 Z1484 85),Z2375,Z3501⟩,⟨Z899,(R u127 Z1592 127),Z2674,Z3718⟩⟩,⟨⟨⟨Z175,Z3955,Z175,Z175⟩,Z1128,(R u37 Z1906 37),(R u121 Z2940 121)⟩,⟨⟨Z470,Z4070,Z470,Z470⟩,Z1316,Z2170,Z3308⟩,⟨Z698,Z1516,Z2430,Z3545⟩,⟨Z941,Z1653,Z2695,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1010 u28 28),(R u106 Z1756 106),Z2792⟩,⟨⟨Z288,(R Z3994 u36 36),Z288,Z288⟩,Z1182,(R u37 Z1962 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z519,(R Z4104 u36 36),Z519,Z519⟩,(R Z1393 u123 123),(R u108 Z2274 108),Z3373⟩,⟨Z757,Z1545,(R Z2589 u122 122),Z3614⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3902,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1044 21),Z1848,Z2838⟩,⟨⟨(R Z350 u69 69),(R Z4022 u36 36),(R Z350 u69 69),(R Z350 u69 69)⟩,Z1214,Z2020,(R Z3207 u122 122)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4131,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1441,Z2345,Z3436⟩,⟨Z829,(R Z1578 u63 63),(R Z2646 u123 123),Z3663⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3932,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1085 21),(R u37 Z1882 37),(R Z2885 u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4053 u36 36),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1265 121),(R u121 (R u106 Z2093 106) 121),(R u127 Z3292 127)⟩,⟨⟨(R Z668 u69 69),Z4159,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1496,Z2386,Z3510⟩,⟨Z921,(R u127 Z1598 127),Z2678,Z3746⟩⟩,⟨⟨⟨Z181,Z3966,Z181,Z181⟩,(R u21 Z1132 21),(R u37 Z1910 37),(R u121 Z2944 121)⟩,⟨⟨(R u106 Z492 106),Z4075,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1336 u122 122),(R u108 Z2203 108),Z3319⟩,⟨Z714,Z1521,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3564⟩,⟨Z946,Z1657,(R u37 (R u21 Z2716 21) 37),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1015 u28 28),Z1765,Z2796⟩,⟨⟨(R Z298 u69 69),Z4004,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1190,(R u101 Z1985 101),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z538,(R Z4108 u36 36),Z538,Z538⟩,Z1424,(R (R Z2299 u41 41) u61 61),Z3385⟩,⟨Z771,Z1549,Z2594,Z3618⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3908,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1052 21),Z1854,(R u127 Z2849 127)⟩,⟨⟨(R Z375 u16 16),Z4031,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1218,(R Z2034 u36 36),(R u127 Z3245 127)⟩,⟨⟨(R u108 Z598 108),Z4138,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1447,Z2365,Z3456⟩,⟨(R u85 (R u65 Z862 65) 85),(R u127 Z1583 127),Z2651,Z3670⟩⟩,⟨⟨⟨Z149,Z3938,Z149,Z149⟩,(R u85 Z1105 85),(R u101 Z1891 101),Z2896⟩,⟨⟨(R u65 Z437 65),Z4058,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1277 121),(R u108 (R u106 Z2144 106) 108),(R u127 Z3296 127)⟩,⟨Z688,Z1504,(R Z2408 u63 63),Z3517⟩,⟨Z925,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2682,Z3755⟩⟩,⟨⟨⟨Z189,Z3974,Z189,Z189⟩,(R u21 Z1144 21),(R u101 Z1933 101),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R u106 Z501 106),(R Z4080 u36 36),(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1340 u122 122),(R Z2222 u123 123),Z3324⟩,⟨Z722,Z1530,(R u108 Z2479 108),Z3570⟩,⟨Z970,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2746 85) 101),Z3817⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
