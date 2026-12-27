import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (lf 286725) (lf 1482805) (lf 139103322218701) (lf 12215287860)) (node (lf 113261375774854) (lf 1581121) (lf 7047258153) (lf 17047289928)) (node (lf 1318945) (lf 468418346611146760) (lf 16980598971) (lf 1318945)) (node (lf 1044931881915957384) (lf 114912858284177) (lf 3285391) (lf 1044931881915957384))) (node (node (lf 11074084997) (lf 100617260679318) (lf 140202699612375) (lf 1597622)) (node (lf 1220629) (lf 1153027620231151776) (lf 1941739) (lf 125359358771296)) (node (lf 303139) (lf 1695939) (lf 9445872513900345000124) (lf 303139)) (node (lf 7315365933) (lf 1744981) (lf 15771762704) (lf 7315365933))) (node (node (lf 13355786375) (lf 68723839311925) (lf 9445746397716005126304) (lf 123158187999296)) (node (lf 14295408773) (lf 117111747322053) (lf 139104127393965) (lf 2080875)) (node (lf 99517413499013) (lf 13758931085) (lf 141304224555201) (lf 99517413499013)) (node (lf 12819226791) (lf 122609976533143) (lf 14227767331) (lf 12819226791))) (node (node (lf 110510650499205) (lf 16980091061) (lf 9003056068993060733092) (lf 15302418532)) (node (lf 10067542152) (lf 127007486189767) (lf 2007219) (lf 10067542152)) (node (lf 8486285992611741450374) (lf 13893165199) (lf 3244331) (lf 8486285992611741450374)) (node (lf 4362477585) (lf 68725987057755) (lf 2080931) (lf 4362477585)))) (node (node (node (lf 1204357) (lf 3557064724) (lf 14832804045) (lf 109963242962996)) (node (lf 7674638256168252850316) (lf 35738289143840) (lf 7047028777) (lf 15436775508)) (node (lf 53330676293649) (lf 128106595147913) (lf 2072701) (lf 53330676293649)) (node (lf 1417379) (lf 123709085556881) (lf 10939924496) (lf 1417379))) (node (node (lf 13221601413) (lf 12819341499) (lf 1144036915530088654) (lf 15033876576)) (node (lf 12147925139) (lf 1597507) (lf 1941613) (lf 138553498501216)) (node (lf 1466531) (lf 1925339) (lf 141304358887647) (lf 1466531)) (node (lf 12684992677) (lf 5704810516) (lf 11275624488) (lf 12684992677))) (node (node (lf 13355901063) (lf 12953559227) (lf 1876069) (lf 15772155968)) (node (lf 14429642899) (lf 117111478853765) (lf 1648378493627121710) (lf 14429642899)) (node (lf 6641602578041397330052) (lf 1695823) (lf 141304157438144) (lf 6641602578041397330052)) (node (lf 16040583343) (lf 122060220711062) (lf 15033172003) (lf 16040583343))) (node (node (lf 11342585993) (lf 4362592315) (lf 128108608413863) (lf 16912449603)) (node (lf 14698111123) (lf 127007083520135) (lf 1859795) (lf 14698111123)) (node (lf 468400752277372936) (lf 53331750412361) (lf 3211591) (lf 468400752277372936)) (node (lf 97318390276241) (lf 68725987057741) (lf 11274838056) (lf 97318390276241)))) (node (node (node (lf 1335431) (lf 1098981675319574676) (lf 1826911) (lf 125356405981236)) (node (lf 10403094675) (lf 106115691421873) (lf 128108608430249) (lf 17047388244)) (node (lf 12953329809) (lf 1044945627757707400) (lf 68726725247036) (lf 12953329809)) (node (lf 1532079) (lf 1008921229322190992) (lf 105562780467216) (lf 1532079))) (node (node (lf 7231862348606289805445) (lf 16845889723) (lf 53332622934096) (lf 1925302)) (node (lf 117110136283283) (lf 1630403) (lf 8389501005) (lf 138553766936676)) (node (lf 55528894308389) (lf 7315529805) (lf 1153061709118554334) (lf 55528894308389)) (node (lf 15906218125) (lf 990909030104334484) (lf 1491107) (lf 15906218125))) (node (node (lf 40134926016521) (lf 16980091067) (lf 57181383196708) (lf 13423370312)) (node (lf 118209782145171) (lf 125907840311429) (lf 1144045712696787118) (lf 118209782145171)) (node (lf 100617059377319) (lf 6375989319) (lf 3227907) (lf 100617059377319)) (node (lf 35737416622097) (lf 14832853203) (lf 1884195) (lf 35737416622097))) (node (node (lf 1155085) (lf 106115691372719) (lf 1044962122311188646) (lf 116561655005256)) (node (lf 846764701211852940) (lf 127008023044231) (lf 16980549861) (lf 846764701211852940)) (node (lf 97318121824393) (lf 53331750395977) (lf 3260747) (lf 97318121824393)) (node (lf 797232803100295312) (lf 139103322218715) (lf 14362673192) (lf 797232803100295312)))) (node (node (node (lf 873787397950718084) (lf 100617327796375) (lf 140202833862875) (lf 138550545711156)) (node (lf 12013723795) (lf 141300197728433) (lf 128108407095464) (lf 1753195)) (node (lf 15100813457) (lf 1695949) (lf 141304224719037) (lf 15100813457)) (node (lf 1053944579064430754) (lf 14698602707) (lf 116557896908816) (lf 1053944579064430754))) (node (node (lf 4765048839) (lf 35738222026805) (lf 141302345474257) (lf 13087801408)) (node (lf 12147925125) (lf 46734412161093) (lf 110016824868412175078228012) (lf 16913318012)) (node (lf 125905692598437) (lf 14832771277) (lf 1148555359906676926) (lf 125905692598437)) (node (lf 11879702695) (lf 1098999269653250196) (lf 1335363) (lf 11879702695))) (node (node (lf 92918464454791) (lf 139101174472877) (lf 134705543946405) (lf 1753283)) (node (lf 10134659209) (lf 1630279) (lf 59380607877168) (lf 10134659209)) (node (lf 127004935774343) (lf 16040730831) (lf 3350935) (lf 127004935774343)) (node (lf 4362477613) (lf 14698569883) (lf 1925283) (lf 4362477613))) (node (node (lf 13758505101) (lf 140200551833775) (lf 860261) (lf 15436677192)) (node (lf 990895282450497676) (lf 1646665) (lf 16443547829) (lf 990895282450497676)) (node (lf 792726454291169416) (lf 53331750363153) (lf 3318163) (lf 792726454291169416)) (node (lf 12148170899) (lf 16980353243) (lf 11275165736) (lf 12148170899))))) (node (node (node (node (lf 286727) (lf 33538661720085) (lf 15101305037) (lf 105565196386356)) (node (lf 2951695242168969035784) (lf 35738356260913) (lf 57731139051561) (lf 14363033684)) (node (lf 4362346513) (lf 114912455614661) (lf 17114816731) (lf 4362346513)) (node (lf 1044931881915941000) (lf 123709085573265) (lf 3309935) (lf 1044931881915941000))) (node (node (lf 13221568645) (lf 104465886920854) (lf 140202699579599) (lf 13423263816)) (node (lf 46732801122323) (lf 9445602264933595480224) (lf 1958123) (lf 15436873824)) (node (lf 319523) (lf 1794255) (lf 9445872513899808129212) (lf 319523)) (node (lf 11879686309) (lf 51132995510293) (lf 138548129792016) (lf 11879686309))) (node (node (lf 11208351879) (lf 68723839311917) (lf 1153045214564843680) (lf 125357211287616)) (node (lf 14295670933) (lf 125907840344261) (lf 1067481769849749676) (lf 2081003)) (node (lf 125906229502117) (lf 15906611405) (lf 141304291885280) (lf 125906229502117)) (node (lf 11745419407) (lf 122060220809414) (lf 14228414548) (lf 11745419407))) (node (node (lf 11342520453) (lf 16980091053) (lf 9003074083391570215076) (lf 1884227)) (node (lf 10738647176) (lf 113812943986823) (lf 2056419) (lf 10738647176)) (node (lf 1384489) (lf 16040845519) (lf 3309867) (lf 1384489)) (node (lf 106114751783081) (lf 68725718605909) (lf 98967321215016) (lf 106114751783081)))) (node (node (node (lf 1335429) (lf 32988905898004) (lf 16980353237) (lf 116560312827956)) (node (lf 7674638256168252850312) (lf 292768064666468384) (lf 7047028777) (lf 14227955796)) (node (lf 1319057) (lf 1044949476249747652) (lf 8389492828) (lf 1319057)) (node (lf 1532077) (lf 123709085524113) (lf 92368640737296) (lf 1532077))) (node (node (lf 11074183301) (lf 12685107355) (lf 1843297) (lf 15302312036)) (node (lf 14295408787) (lf 565315) (lf 8389501029) (lf 17047486560)) (node (lf 1859747) (lf 1053962173398220994) (lf 141304358756543) (lf 1859747)) (node (lf 11611185293) (lf 50583239688212) (lf 12080021539) (lf 11611185293))) (node (node (lf 13356032135) (lf 139101174472891) (lf 59930162274341) (lf 138551351017536)) (node (lf 12282159239) (lf 125907571875973) (lf 140203773452495) (lf 12282159239)) (node (lf 8412490009117514285188) (lf 5436465223) (lf 3162371) (lf 8412490009117514285188)) (node (lf 1450033) (lf 999917328870719638) (lf 15033720928) (lf 1450033))) (node (node (lf 13490069641) (lf 4362592303) (lf 131407143297191) (lf 16913031292)) (node (lf 14698373275) (lf 127008023109831) (lf 1859763) (lf 14698373275)) (node (lf 468400752277356552) (lf 5436465225) (lf 3227975) (lf 468400752277356552)) (node (lf 106114751766673) (lf 68725718556749) (lf 13087604776) (lf 106114751766673)))) (node (node (node (lf 1597575) (lf 1098977826827436180) (lf 6510338139) (lf 15436513332)) (node (lf 12013707411) (lf 141300197744829) (lf 128108474212521) (lf 15034138720)) (node (lf 15100813457) (lf 1044949476249747592) (lf 68726725247036) (lf 15100813457)) (node (lf 1925295) (lf 14430150867) (lf 9664225296) (lf 1925295))) (node (node (lf 1105927) (lf 12550824091) (lf 53332622934048) (lf 16912924796)) (node (lf 1220741) (lf 1728707) (lf 8389500973) (lf 17047519332)) (node (lf 55528894275589) (lf 7315497029) (lf 1153061709118554302) (lf 55528894275589)) (node (lf 8707709976289488437388) (lf 1098999269653364884) (lf 12885426211) (lf 8707709976289488437388))) (node (node (lf 9740061023700435124228) (lf 106115557138605) (lf 486445941139210276) (lf 14227767363)) (node (lf 118209782145159) (lf 125908377182341) (lf 60480388137040) (lf 118209782145159)) (node (lf 127005338443943) (lf 7449731143) (lf 3252619) (lf 127005338443943)) (node (lf 4362477615) (lf 14832853147) (lf 1884323) (lf 4362477615))) (node (node (lf 9731940485) (lf 140200686117047) (lf 1071984270166769830) (lf 14362935368)) (node (lf 990879889287708812) (lf 7896134315035445444742) (lf 16980549845) (lf 990879889287708812)) (node (lf 128104984289447) (lf 5436448841) (lf 3293515) (lf 128104984289447)) (node (lf 864788446912544912) (lf 15101305051) (lf 123156577386536) (lf 864788446912544912)))) (node (node (node (lf 1409359877) (lf 105015642742935) (lf 123710025162959) (lf 17047126068)) (node (lf 14161207443) (lf 141300197630113) (lf 1925227) (lf 1925334)) (node (lf 15101075617) (lf 1679555) (lf 141304224653501) (lf 15101075617)) (node (lf 1417261) (lf 14430134419) (lf 14362476560) (lf 1417261))) (node (node (lf 9597689991) (lf 68723839311931) (lf 1153045214564942032) (lf 109964048269376)) (node (lf 14295408773) (lf 55530505183301) (lf 139104127590605) (lf 2080998)) (node (lf 99517145063557) (lf 15906513101) (lf 141304359002337) (lf 99517145063557)) (node (lf 12819243183) (lf 122609976631495) (lf 1597603) (lf 12819243183))) (node (node (lf 11342520455) (lf 16980123837) (lf 9003074085041039229124) (lf 15033172035)) (node (lf 87970997764232) (lf 43435608825863) (lf 2056437) (lf 87970997764232)) (node (lf 127005875364007) (lf 14027448463) (lf 3178761) (lf 127005875364007)) (node (lf 35737416572945) (lf 9224371956933029675162) (lf 16912449571) (lf 35737416572945))) (node (node (lf 13758472325) (lf 864796144299327662) (lf 7047258185) (lf 13422649416)) (node (lf 990895282853150860) (lf 468418346611163204) (lf 16443416757) (lf 990895282853150860)) (node (lf 1044931881915957412) (lf 5436416017) (lf 3309933) (lf 1044931881915957412)) (node (lf 12550856883) (lf 123709890928845) (lf 15771959336) (lf 12550856883))))) (node (node (node (node (lf 9518817198302440767492) (lf 4026966052) (lf 16980386013) (lf 12080144436)) (node (lf 6493974569610265067656) (lf 35738356260897) (lf 860233) (lf 123159530176596)) (node (lf 6509830161) (lf 128106595147973) (lf 17114816699) (lf 6509830161)) (node (lf 10994736881380318609442) (lf 123709085556937) (lf 3252619) (lf 10994736881380318609442))) (node (node (lf 10000375941) (lf 855784546461073558) (lf 1008928926708973774) (lf 14228570196)) (node (lf 46732801122309) (lf 1153027620231053472) (lf 1925347) (lf 15033262176)) (node (lf 1351843) (lf 1925327) (lf 9335178535360133824700) (lf 1351843)) (node (lf 12685025453) (lf 6174711876) (lf 17046831120) (lf 12685025453))) (node (node (lf 13355835527) (lf 68723570810925) (lf 1153045214430625952) (lf 15436611648)) (node (lf 117110136283269) (lf 112713432342661) (lf 1135037413930401964) (lf 17047715964)) (node (lf 125905692565637) (lf 15906480269) (lf 141304291885248) (lf 125905692565637)) (node (lf 16040452263) (lf 122060220809366) (lf 1753123) (lf 16040452263))) (node (node (lf 13490004101) (lf 9298023808194401697964) (lf 9003074085041038983332) (lf 1925187)) (node (lf 10738630792) (lf 127008023060679) (lf 2056403) (lf 10738630792)) (node (lf 468400752277372964) (lf 8781650092566125265038) (lf 3326251) (lf 468400752277372964)) (node (lf 106114751783057) (lf 53332555767885) (lf 12215189544) (lf 106114751783057)))) (node (node (node (lf 1597573) (lf 846776247694688404) (lf 16980353229) (lf 14362771508)) (node (lf 7674638256168252833928) (lf 35738289045536) (lf 128108608659657) (lf 15772319828)) (node (lf 1581217) (lf 936859236700815496) (lf 8389492796) (lf 1581217)) (node (lf 1925293) (lf 1008921229322191048) (lf 98965710602256) (lf 1925293))) (node (node (lf 13221666949) (lf 16845873339) (lf 53332690051105) (lf 1884342)) (node (lf 12147925139) (lf 581699) (lf 7315693645) (lf 15301697636)) (node (lf 1351717) (lf 1679437) (lf 140204578824383) (lf 1351717)) (node (lf 15906218149) (lf 121510330785941) (lf 12080930868) (lf 15906218149))) (node (node (lf 1122313) (lf 12685107381) (lf 59380608049220) (lf 17047224384)) (node (lf 14429642887) (lf 125908377247941) (lf 140203773452463) (lf 14429642887)) (node (lf 1368103) (lf 6376005711) (lf 3187075) (lf 1368103)) (node (lf 35737416622121) (lf 6376104027) (lf 15301640227) (lf 35737416622121))) (node (node (lf 110512261177481) (lf 106115691405495) (lf 1071984270166999238) (lf 2080835)) (node (lf 119859250946194) (lf 118211393151111) (lf 1728691) (lf 119859250946194)) (node (lf 97318121824421) (lf 6510223439) (lf 3195211) (lf 97318121824421)) (node (lf 106114751733905) (lf 12839492372788973043788) (lf 109962437656616) (lf 106114751733905)))) (node (node (node (lf 1335443) (lf 9002857884217955877012) (lf 6510338127) (lf 12080472116)) (node (lf 14161191059) (lf 141300197744801) (lf 128108541542568) (lf 15302574180)) (node (lf 15101075617) (lf 1044949476249731208) (lf 141304224768221) (lf 15101075617)) (node (lf 1532067) (lf 14698586323) (lf 13087408144) (lf 1532067))) (node (node (lf 2617319431) (lf 16845856923) (lf 53332622835744) (lf 2080950)) (node (lf 1482901) (lf 1859779) (lf 68726792429645) (lf 1884267)) (node (lf 99517413531813) (lf 7315628109) (lf 1153061709118423230) (lf 99517413531813)) (node (lf 4228259887) (lf 1098995421161226388) (lf 12886237248) (lf 4228259887))) (node (node (lf 9740205138888510980100) (lf 12953559221) (lf 128108474179749) (lf 14228676692)) (node (lf 963870385950048390) (lf 7822338331541218279556) (lf 60480388137008) (lf 963870385950048390)) (node (lf 100616656707719) (lf 14027448519) (lf 3293443) (lf 100616656707719)) (node (lf 35737416605737) (lf 14967070931) (lf 1925155) (lf 35737416605737))) (node (node (lf 95117487743109) (lf 140200686117039) (lf 1071983720075411622) (lf 123158724870216)) (node (lf 990895282853200020) (lf 8486430125394151096454) (lf 16980549813) (lf 990895282853200020)) (node (lf 128104984289445) (lf 6510223437) (lf 3342667) (lf 128104984289445)) (node (lf 12282405043) (lf 139103053766869) (lf 125355600674856) (lf 12282405043)))) (node (node (node (lf 9463472261) (lf 104465887019174) (lf 140202833862871) (lf 12886392896)) (node (lf 14161240211) (lf 869299194305052832) (lf 893035) (lf 16913186940)) (node (lf 123708011454609) (lf 1794253) (lf 9445872513900345131228) (lf 123708011454609)) (node (lf 4094042157) (lf 14698569875) (lf 123154966773776) (lf 4094042157))) (node (node (lf 10134560903) (lf 68723570860085) (lf 1013431976714698912) (lf 116561118134336)) (node (lf 14295670933) (lf 55531042054213) (lf 139104127590573) (lf 16912449643)) (node (lf 125906229469349) (lf 14832738501) (lf 141304359002305) (lf 125906229469349)) (node (lf 11879702671) (lf 122609976631447) (lf 13422362659) (lf 11879702671))) (node (node (lf 13490004103) (lf 12685058221) (lf 9003074085041039229092) (lf 15033983072)) (node (lf 87970997764232) (lf 1468216364241534982) (lf 2007267) (lf 87970997764232)) (node (lf 127005875298439) (lf 14966972615) (lf 3211529) (lf 127005875298439)) (node (lf 4362477609) (lf 1810525) (lf 16912769148) (lf 4362477609))) (node (node (lf 13758734477) (lf 9371810785588751548590) (lf 7047258153) (lf 15772221512)) (node (lf 6375612443) (lf 468414498119122952) (lf 17114833147) (lf 6375612443)) (node (lf 8560081976655523119240) (lf 6510223377) (lf 3342701) (lf 8560081976655523119240)) (node (lf 12282388627) (lf 139103322218709) (lf 138549740404776) (lf 12282388627))))) (node (node (node (node (lf 1106053) (lf 4026966036) (lf 139103053717709) (lf 13087703092)) (node (lf 7674566190327676371080) (lf 35738289143856) (lf 860201) (lf 125358553464916)) (node (lf 6510092321) (lf 110514274869385) (lf 16846119099) (lf 6510092321)) (node (lf 1433773) (lf 114912724066449) (lf 3219847) (lf 1433773))) (node (node (lf 11074117765) (lf 34088887476250) (lf 1144037465621479630) (lf 1753270)) (node (lf 1220755) (lf 1153027620096835744) (lf 2056427) (lf 15772418144)) (node (lf 1368227) (lf 1794243) (lf 9445872510601273245884) (lf 1368227)) (node (lf 15906250925) (lf 6174711828) (lf 11274616867) (lf 15906250925))) (node (node (lf 11208417415) (lf 106115557187765) (lf 15504023779) (lf 12885778496)) (node (lf 12282159251) (lf 125908377215173) (lf 1957999) (lf 12282159251)) (node (lf 125906229436549) (lf 8707854109071898083468) (lf 141304291655872) (lf 125906229436549)) (node (lf 12819226767) (lf 118211594469526) (lf 1753251) (lf 12819226767))) (node (node (lf 110512261111941) (lf 1564735) (lf 131407277777095) (lf 1925315)) (node (lf 12550627475) (lf 118210990497927) (lf 2056371) (lf 12550627475)) (node (lf 468396903785332744) (lf 1712209) (lf 3195205) (lf 468396903785332744)) (node (lf 106114751766697) (lf 68725987057749) (lf 105564391079976) (lf 106114751766697)))) (node (node (node (lf 1204359) (lf 1098981675319574692) (lf 9298167940976811344076) (lf 123157382692916)) (node (lf 10134659219) (lf 35738154827808) (lf 128108608659625) (lf 138552693194836)) (node (lf 1843361) (lf 8560226109437932765320) (lf 8389361724) (lf 1843361)) (node (lf 1433763) (lf 941365585509941392) (lf 12214992912) (lf 1433763))) (node (node (lf 13221798021) (lf 12819325083) (lf 53332689952801) (lf 1491051)) (node (lf 14295408787) (lf 1614019) (lf 7315693613) (lf 15772450916)) (node (lf 29140078370853) (lf 6241787981) (lf 140203773386943) (lf 29140078370853)) (node (lf 15906349229) (lf 1098999269653364932) (lf 1490979) (lf 15906349229))) (node (node (lf 40134925950983) (lf 139100906021045) (lf 59380608049188) (lf 13422362691)) (node (lf 14429905047) (lf 117111747289221) (lf 1076488969238724782) (lf 14429905047)) (node (lf 1324083581831888902) (lf 7449747535) (lf 3195139) (lf 1324083581831888902)) (node (lf 3288719401) (lf 14967087323) (lf 15302156388) (lf 3288719401))) (node (node (lf 13490266249) (lf 140200686117051) (lf 1071984270166999206) (lf 2080963)) (node (lf 12684894357) (lf 127007486173319) (lf 1126034062429536434) (lf 12684894357)) (node (lf 128104447402149) (lf 53331750412305) (lf 3244363) (lf 128104447402149)) (node (lf 864788446912544936) (lf 123709890978005) (lf 116559507521576) (lf 864788446912544936)))) (node (node (node (lf 1597587) (lf 1098981675319459988) (lf 123710025195735) (lf 15772057652)) (node (lf 10403111059) (lf 106115557105825) (lf 128108541313192) (lf 1884374)) (node (lf 12953329809) (lf 12175328519692063703106) (lf 139105067180221) (lf 12953329809)) (node (lf 1925307) (lf 14295916691) (lf 109960827043856) (lf 1925307))) (node (node (lf 4764803079) (lf 1548349) (lf 53332488618016) (lf 12885450816)) (node (lf 1745045) (lf 1613893) (lf 68726792429613) (lf 1925350)) (node (lf 95119098552453) (lf 14027432133) (lf 1153061708313116862) (lf 95119098552453)) (node (lf 7449468967) (lf 9003002017000365523092) (lf 1597475) (lf 7449468967))) (node (node (lf 9731907719) (lf 12953559213) (lf 130307497435301) (lf 1753155)) (node (lf 10805764245) (lf 8412670172895966150788) (lf 60480119504944) (lf 10805764245)) (node (lf 127005875314855) (lf 14966989007) (lf 3326211) (lf 127005875314855)) (node (lf 3288703017) (lf 14967070875) (lf 1335403) (lf 3288703017))) (node (node (lf 11611021453) (lf 140200551866551) (lf 1908841) (lf 125357748158536)) (node (lf 990895282853200012) (lf 8486466157489704943750) (lf 16443547861) (lf 990895282853200012)) (node (lf 128104984289417) (lf 6510223433) (lf 3277149) (lf 128104984289417)) (node (lf 12550840499) (lf 14832853205) (lf 15436415016) (lf 12550840499)))) (node (node (node (lf 10000343173) (lf 104465887019158) (lf 140202833862863) (lf 1491011)) (node (lf 7748434236364146507923) (lf 1153027620231151792) (lf 909419) (lf 2080982)) (node (lf 1335331) (lf 1925325) (lf 9445872513900345131196) (lf 1335331)) (node (lf 7315267629) (lf 8043744303020015894674) (lf 9664552976) (lf 7315267629))) (node (node (lf 11208302727) (lf 35738221977645) (lf 1153045214564941984) (lf 14362869824)) (node (lf 12147925125) (lf 97926090784102505085681668) (lf 130307497500845) (lf 16913358972)) (node (lf 125905424130181) (lf 15906480325) (lf 141304358772929) (lf 125905424130181)) (node (lf 16040468655) (lf 118211661586583) (lf 13423108168) (lf 16040468655))) (node (node (lf 9731907717) (lf 139100905971885) (lf 8707908163813707907236) (lf 15301640259)) (node (lf 10738647188) (lf 118211393167559) (lf 2007251) (lf 10738647188)) (node (lf 6715398561535624495238) (lf 16040714439) (lf 3227943) (lf 6715398561535624495238)) (node (lf 3288670225) (lf 53332555817045) (lf 2080803) (lf 3288670225))) (node (node (lf 918828891648401540) (lf 1144019871287689390) (lf 7047258185) (lf 138551887888456)) (node (lf 6375858209) (lf 468418346611163144) (lf 16980599003) (lf 6375858209)) (node (lf 1044928033423917192) (lf 123709085573321) (lf 3211631) (lf 1044928033423917192)) (node (lf 12550824083) (lf 15101305045) (lf 17047027752) (lf 12550824083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf5411283bd0849 0x138410b43bd89da 0x50412e820d841a 0x7d410f4141817e) (w 0x2fc09d820c842f 0x2cc05a814887ab 0x6a40d580f0884b 0x9bc13a81988d8f)) (q (w 0x1b26248830e84df 0x1fa365c53f0889 0x136c29146cd8682 0x95410845238a4e) (w 0x1b3e21183c28a4f 0x117e22f84dd08c9 0x14c2232c4eb08dd 0x8ac07646d189ca))) (q (q (w 0xec2369c0f301f6 0x14721d8c3b909be 0x9f21dcc4f309fa 0xf2213ec1ff03fa) (w 0x148236ac41b05be 0xeca36bc4fd0a7a 0x161c2b646d9817a 0x1b7627e85208db7)) (q (w 0x116a36fc53f087d 0x55c23846e18926 0x11c2372c2e50dc7 0xb941e346e785ca) (w 0x1bae16083ae8dd3 0x1b62376c4fd0a3d 0xb9c1e446d989f6 0x1b72378c41d0ddf)))) (q (q (q (w 0x79c0cc46dd8a76 0x1bd616083b08de7 0x149237bc2670519 0x15ca37cc3dd0952) (w 0x61418b85630af2 0x1bf60aa82208df7 0x6237fc1f90421 0x4d4106470185ce)) (q (w 0x6142ac85648e07 0x1c1608680e28acb 0x1482383c1fd043d 0x182a384c26109ea) (w 0xc4a385c0b5016e 0x10d2386c311066e 0x68c0cc470f8822 0x102405783b08e23))) (q (q (w 0x7f400c47138582 0x1c5e0ab84728e2b 0x66238cc2610421 0x1c3c1e2471b84ee) (w 0x1c0615887008e1f 0x1c76087810d0c81 0x1c7e092812702fd 0x1bba390c4a90a45)) (q (w 0x43c06e46ef882e 0x1c9627682208e47 0x1c222b1c5630309 0x1c541104709880a) (w 0xf6a38ac15705d2 0x392074c39d01d2 0x16c2393c10d016a 0x1ca609381290442))))) (q (q (q (q (w 0x1c660fa84f50e31 0x372395c4090de9 0x134072472d80d6 0x1ac071472f8202) (w 0x145628a84ee8e63 0x1182399c0b301c9 0x141c2774735858e 0xc5c36d857e8a0f)) (q (w 0x1b6e27e85308aff 0x116c23081ad0989 0x93c12f81988e6f 0x1ce625d845a84bf) (w 0x1172145c2370515 0x1404277473b8976 0x98c0cc473d83fe 0x15642ab425184a2))) (q (q (w 0x15660fd84ee8aaf 0x1bfa39fc2b708b5 0x4c40b246ff815a 0x6623a1c47d0e83) (w 0x4b4104474583f6 0x4c424184508e8f 0x1d2613682a08907 0x10da3a5c4ab0c55)) (q (w 0x774146474d86ee 0x1d4628281988e9f 0x10d23a9c4b30a19 0xaf41d2475586fa) (w 0x154c2a880048eaf 0x182415e86108aa3 0x1d66120850e8aa7 0x49c0ad8745043d)))) (q (q (q (w 0x1d760fa820e8eb7 0xbfa3afc1530331 0x1d723b0c3770912 0xddc17d47638286) (w 0x6162b081848ecb 0xc5a2b0c2670a71 0x91c0cc456f8ade 0x97412681988ecf)) (q (w 0x1da623d82fa849b 0xe6c39e476b857a 0x1db60ee87428e7b 0x165a3b7c1a90421) (w 0x3ea3b8c37706fa 0x12f422e477380e6 0x1dde1f283a48eeb 0x152e2a6854b0009))) (q (q (w 0xe922a6c4a70ea1 0x13f42994751856e 0x1dee16984608ef3 0x2223bec4ab0a15) (w 0x7f4277477f80ee 0x1e41c64781872e 0x22e08580850116 0x9fa3c1c05f010d)) (q (w 0x102c1d940e781ce 0x1e1e02682fe8f0b 0x13ba3c4c3930789 0x1e0a119c2350466) (w 0x8ac132423580e6 0x57c13b85388457 0x1e2e09381910a0a 0x8443b3c2530ecd)))))) (q (q (q (q (q (w 0xcfc22e478d82b6 0x70c040478f88c2 0x61c0c5827e8f23 0x1e5626681988f27) (w 0xf0a3cbc41b0785 0xf1a3ccc399082e 0x14d23cdc0d10736 0x6623cec273083a)) (q (w 0x159a3cfc24904ae 0x12c11045678b0e 0x4b410647a18092 0x1e961af84d08f47) (w 0x5823d3c44708dd 0xfc07147a98382 0x87c3d087a88f57 0x1ea606783c70442))) (q (q (w 0x2e407280210425 0xa9c138879e8f5b 0xe1422247af854a 0x12a428f47b18802) (w 0x1ca606787288f67 0x19439947a98f52 0x1ede255850c8f6b 0x37a3dcc4ab08a5)) (q (w 0x8323ddc0e3003e 0xdec18047bd816a 0xa923e0c0510f7f 0xadc1a347c38372) (w 0x1f161368198868f 0x8323e3c2730439 0x1e8a3e4c01f0042 0x14fc3ce47cb8142)))) (q (q (q (w 0x86c023815e8f3b 0x6ec38847cd8382 0x1f3e02084708e23 0x11d23e8c0bd0769) (w 0x11d424b47d3888e 0x1374275820e8fab 0x13ec1c987d08faf 0xa940df85328fa3)) (q (w 0xcec22247d984de 0x155e2ab80048fb7 0xc023eec41d0791 0x1f0c10e47df80a2) (w 0x57411047c384e2 0x1f8e0ef85a48fc3 0x1c6a3f2c22904fd 0x51c109471b84f2))) (q (q (w 0x71410e47e789f2 0x85c0e082208fd3 0x85c3f287eb83ea 0x1fb617483128fcb) (w 0xf123b7c76f0425 0x1c06a47ef883a 0x8dc3d140d58012 0x1fc626385388f47)) (q (w 0x85a3f9c1b90445 0x1f9410847f58e36 0x9cc10b47e583ea 0xfc02180848fef) (w 0x1fee023821c8ff3 0x6623fec3fd0765 0x1de2125c2590496 0xa923ffc24b037e))))) (q (q (q (q (w 0xed23f9c2710fe6 0x6ac0a548018046 0xa43664027804e 0x10e02187908d9b) (w 0x9a3c8c1270f99 0xac417b4027824a 0x133e25184ce85ef 0xbca17ac2b105e9)) (q (w 0xacc1cf42f38562 0xb5e15782d6873f 0x57a16ac2af05a9 0x49c0b0415f824e) (w 0x134625184d082c3 0x1312261c4a10985 0x4940a544c58942 0x52609281488297))) (q (q (w 0x1e92388c1250e21 0x2d429347a58946 0x12e624e84b88a4f 0x10920a7c123029d) (w 0xab416e4425824a 0xafe15582be85bb 0x1cea264c49f0991 0x13dc39a473b89e2)) (q (w 0x1dd627887748e6b 0x1dea11ac10b0469 0xac438a477b89ee 0x1f3614c87fe8e2b) (w 0x122aac5550009 0x15b418b40058a9e 0x15b62b883168a9f 0xc5a2b8c573062d)))) (q (q (q (w 0x161c00243178aea 0x153e2c3854e800b 0x15aa2afc5850abd 0x16042b6456b8b0a) (w 0x15562bc85548adb 0x622b8c5790ae1 0xc8400c45738cce 0xace15980188643)) (q (w 0x62157c2af0031 0xaa400c45758b6e 0xac615880188553 0x6215ac2b50031) (w 0xc9c00c431b8636 0x15e62f58018864f 0x622c0c6610031 0x195400c45858ca2))) (q (q (w 0x16de31c80188b0f 0x622f5c66b0031 0x196400c46398cde 0x188631080188ca3) (w 0x6232ac65d0031 0x165400c46078c0e 0x5e00b832a8033 0xcaa2cac5bb0655)) (q (w 0x4c195400d801a 0xcae2ec85948027 0x15d22b9c5d90ae5 0x16e41544575823e) (w 0xad609582b48553 0x16022bcc5a90af1 0x16fc2c245818b9e 0x161e2e185868b0b))))))) (q (q (q (q (q (q (w 0x17aa2cac5b50b6d 0x178431c45b78bba 0x16fe2e386508b77 0x19522f5c5b10c41) (w 0x16b430346218b96 0x662c480188c0f 0x1f022c4c75b0445 0xa443e646398912)) (q (w 0x194609882088523 0x812229c13108a5 0x31c15746558262 0x6bc29046598196) (w 0x6ec0f9465d8986 0x198638d821e83e7 0x12740cf83330df5 0x9ea199c44f08a2))) (q (q (w 0x13f436d85350392 0x1acc15e86808ccf 0x19be0f0828c8cd7 0x18aa3adc4790c21) (w 0x121433b47c188f2 0x11e434347cd88f2 0x1c940aa82b28fff 0x197632e851c9007)) (q (w 0x15e2402c3af067e 0x11ba403c0cb018e 0x9d4152480982ae 0x1f1213ac24b0522) (w 0xa9c15081e503d6 0x79413882a48523 0xa823e2c2910496 0x8dc147427584ea)))) (q (q (q (w 0x6ec0e380849017 0x2036015820e838f 0x9e106802701f5 0x10da407c3770601) (w 0x13f429a481186ea 0x7ac0f281989027 0xdb41ba8316902b 0x10dc37c84d8902f)) (q (w 0x206620984328df3 0x135240dc1dd051d 0x59240ec49d093e 0x12e240fc1230242) (w 0xea22bdc5710af6 0xf7c40c48218142 0x20961ef83a49047 0x2042413c3dd0e41))) (q (q (w 0xd0c290481187ca 0x20a616f86ce8687 0x1652375c4070dd5 0x20ae0068013002e) (w 0x1b0c00680130b75 0x20be29e8812905b 0x20c629283dd074d 0x127e24e849f09a5)) (q (w 0x20ce090844f0b99 0x113241ac0ed01ed 0xaac32f86690956 0x127428686bc906f) (w 0x20ee255844e9073 0x20f609085cd0bb6 0x205c41fc4150869 0x210e13985389083))))) (q (q (q (q (w 0xe92422c26b0519 0xb941e148478556 0x212e0fa82109093 0x2136091812102cd) (w 0x1132427c23b0a1d 0xb942364335866a 0x214e1c983b690a3 0x143242ac49d089d)) (q (w 0xaba0cec4b7033a 0x9a414444b7805e 0x152429a48578476 0x216e1c986e890b3) (w 0x20aa25bc125096d 0x1274226482b8c92 0x217e00b82b090bb 0xf2a198c3310a15))) (q (q (w 0xf2a430c5390436 0x10ca431c5390f22 0x7542b1486587ce 0x4c2df41cd839a) (w 0x75634d8017001a 0x219e17380d3078d 0x13ec12a80c31095 0x21261c9884890d3)) (q (w 0x20b636180171059 0x14e2435c4ab09b1 0xd541c6486d86be 0x21c61bc843490df) (w 0x128c25385310d85 0x21d61f3863290e7 0x217a43bc3e70749 0xac242fc2df05ce)))) (q (q (q (w 0x7140af48798162 0xc2a43dc47108da 0x84243ec3130046 0x6b4292480d901a) (w 0x22060e484ce90ff 0xc32441c8130db6 0x18603082c5070e 0xb1617380d30791)) (q (w 0x3ea442c39b0565 0x9ec29c488780f2 0x7460e888449113 0x20fa422c8470ca5) (w 0xb9c159488b86d2 0x223e026817c911b 0x1432448c4210785 0xd7c17a48938482))) (q (q (w 0xf04179446788ce 0x3b244ac04906ba 0x2d41084097812e 0x22661bf8442912f) (w 0x9d244dc0b901c9 0x33c06f427584e6 0x227e15e82fc913b 0x106c450c04105e9)) (q (w 0x117a451c3c5078e 0xfc3e748a58952 0x229e12087b68f9f 0x17d2454c0cf0789) (w 0x14f413a48ab88f2 0x22b629e877884eb 0x392457c3770869 0x22ce05988b180be)))))) (q (q (q (q (q (w 0x22d60678725078d 0x1e7a45bc37d09b1 0xaca3ecc2570fb2 0xd7417a48b980ba) (w 0x22f602f85789177 0x52e01784550295 0x115606f803d01c9 0x149245fc1010865)) (q (w 0x13ec10848c1897a 0x23161bb84309187 0x231e059805f01b5 0xf1a3f4c1c90fd1) (w 0x4442c548c98726 0x69e0d3829e9197 0x114214fc393075d 0x4743e248cd857a))) (q (q (w 0x97612e87628f8b 0x20da467c0bf0fcd 0xeca41bc65f08f2 0x211a468c3af005a) (w 0x4143aa484787ce 0x20de284883691a7 0x235606082c90761 0xaac15684850ec9)) (q (w 0x2366089843c91af 0x236e26582e108d9 0x83246ec48108a1 0x1ec36948df827a) (w 0x5b60b6846e80f7 0x238600b800d0551 0x2376155813111b9 0x148a471c1ad0291)))) (q (q (q (w 0x43407248e584b6 0x23a603780e091cf 0xed2475c4cb08e9 0xea432948ed858e) (w 0x198c374864e91df 0x13cc205852491e3 0x13f412c851e91e7 0x1ff228fc4bd09e2)) (q (w 0x7406e47fd89e6 0x110a47ac0b301f6 0xd741e348f78706 0x1a406d48f9878a) (w 0xecc19e83b491f7 0x23fe17586ce91fb 0xa32480c1070865 0xfec1d8490383b6))) (q (q (w 0xf0c02483c4920b 0xbb617683c8920f 0x1182484c1070519 0x43c21f490b85aa) (w 0x14c44408534921b 0x243e163845a9103 0x1baa476c4f711d9 0x1e12375c39309e6)) (q (w 0xe4c3c2c4f3016e 0x244e46b864e9223 0xf1c02080b701c1 0x211c33449158726) (w 0x22fe1ee88be922f 0xba4223815908e1 0x1f6e3ed85229233 0x246e1c282c30619))))) (q (q (q (q (w 0x1bbe36a86ef0025 0x2386332801311c1 0x1bba176c0cd05d9 0x17406682e71236) (w 0x246e05080dc8ddf 0x23b248ec1b10989 0x111c230491f872e 0x248e20f88e09243)) (q (w 0x249615582ad05f9 0x1d4a493c0650619 0xdec26b47538486 0x6bc262492983c2) (w 0x24b605582a89257 0x812497c1dd09ad 0xe6c37449318482 0x24b605d892c9267))) (q (q (w 0xc8249ac3570619 0x18c154493780ba 0xbd41e1493980b6 0x24f608382889277) (w 0xc4214fc2c7053d 0x217c470879b126e 0x24de30f86650b72 0xaa40fe80a7013d)) (q (w 0xe641e2886707ae 0x24de30f80cf126e 0x1ea409c8661084d 0xc7418c86650b72) (w 0xe6c30f80cf078a 0xb9422f82a903fa 0xc441c2833b05ce 0x24de49b861f062a)))) (q (q (q (w 0x7f41cd86e90f51 0x24dc037805d0552 0xf1249bc61f019e 0x424337493f8732) (w 0x19405980e09283 0x24de30f80cf126e 0x10d2477c0bd11dd 0x42c2c94943820e)) (q (w 0xaac15682fb06f2 0x88c0fd8710855b 0x55c0bf81810442 0x199424586630bd2) (w 0x2dc1da49458c3e 0x3824a3c39309ee 0x194c15583a90142 0x251e30f80cf128e))) (q (q (w 0x55c49c81fd0441 0x187c24586630bd2 0x8840ab88a29293 0x33c49c81fd0736) (w 0x252449248a38c3e 0x251e4a3804d019e 0x24de30f89370c9e 0x13a423088e308b5)) (q (w 0x24dc32b48e389be 0x252e08780e2926f 0x23be15580a111dd 0x247a4a6c15702fd) (w 0x174071491f8156 0x37a4a8c0cb129f 0x251c30f4953821e 0x193c2468662928f)))))))) (q (q (q (q (q (q (q (w 0x24de32b8937128e 0x187c4a3c0cf0cad 0x255e087865a92ab 0x19942dc871b0b11) (w 0x25244a249598c3e 0xea408c891a928b 0x198a2c9c0510b26 0x23742f4491b82ae)) (q (w 0xf3c20488e09293 0xf141e3835d0762 0x195c30f80cf0726 0x38c45f83ae92b7) (w 0x24b43d0804109c2 0xf141e3841112b6 0x195c30f80cf0726 0x24b61398222917f))) (q (q (w 0x2522478c47f11e1 0x2494327894980de 0x38438c804d0c0a 0xea442380a10cd2) (w 0x187c06782ab11e2 0x94429248f18ca6 0x11341ee86690952 0x19942dc8845108e)) (q (w 0x17a2422c6530556 0x187c240866302ae 0x87c0e0884512b7 0x139426f84ed0e4a) (w 0x211630f80cf11e2 0x24dc32f8657117e 0x24dc23c865e917f 0x24dc4a4865e91e3)))) (q (q (q (w 0x255e45f89569293 0x255c07189491145 0x24dc32f88dd0bd2 0x187c45f865b019e) (w 0xff427983ae9147 0x228e4518656917f 0x84a4a4c1570441 0x1faa4abc0bd09f6)) (q (w 0x4b4106824d128e 0x19942dc88ef08a2 0x181449b865f0556 0x228e478861f1146) (w 0x22d2477c2290a45 0x252a478c03f0082 0x235c492865b009a 0x228c163864f090a))) (q (q (w 0x246c30f4837906e 0x24de23b89449237 0x14d419f84191245 0xff427e853b0772) (w 0x1b741dc81af0e36 0x16e41fe866d0a76 0x13cc451861f0cca 0x88a491c8370cd2)) (q (w 0x197c46e85e91236 0x187c46b864f058e 0x113432f48dd9146 0x8dc29284a9097a) (w 0x99c38d81070512 0xaac33285b911ba 0x248c32d84f30c3e 0x102c41b866909fa))))) (q (q (q (q (w 0x237633688370cd2 0x2f43b787f50cd9 0x16e446e860503ea 0x19a4279861f0cca) (w 0x69c37648dd906e 0x7ec0e2824b0332 0x22b429e821f0446 0x237431b866d04e6)) (q (w 0x13cc30f86650b72 0x11c20d3c8370cd2 0x198c2f484eb0e2a 0x197c4ad84810442) (w 0x24dc32782c70592 0x11dc451861f0b72 0x69e30f8947034e 0x88c0fd81c90331))) (q (q (w 0x16e40ab81390442 0x36a31bc61f0cca 0x1341d480a1055a 0x69c32982ab124a) (w 0x1492156c64f126e 0x211c1d2866907ba 0x132c0d488e10a06 0x69c32982ab12b2)) (q (w 0xab4161845708b2 0x195a22bc66d1146 0x11b4489845985ca 0x187c32c844708ae) (w 0x164a22bc8a30b72 0xaac49b8925009a 0x195a2c9c1a70ca6 0x11c40ae82a90f36)))) (q (q (q (w 0xaa62c9864f08b2 0x228c2dc861f0cb2 0x115e22384570cb6 0x187c32c84470551) (w 0x19b2154c8a30b72 0x245c223877512b2 0x16e432c81a70ca6 0xaa432d84571146)) (q (w 0x24e40bf42a98c3e 0x11bc110863703fa 0x196415485e902ae 0x111c30f88a30b72) (w 0x235c2c9865a8553 0xb2c2c9864e88af 0x8c017894d0bd2 0x116630f88a30552))) (q (q (w 0xb2c22c82ad0cb5 0x187c4a388a30552 0x7d427c82128553 0x4f40548212855b) (w 0xaa4331445989f2 0x164e03780e28553 0x18de146810101c5 0x1966154848f0cc5)) (q (w 0x193c32b80cf08ad 0x19642f48663091a 0x2112154c61f0552 0x195c154865f034e) (w 0xaa44a9865a8553 0x194c155882112aa 0x107429841a7834e 0xaae2af814e8553)))))) (q (q (q (q (q (w 0xab222bc107051d 0x5c2c3464f827a 0x19663468013001a 0x196e05480b90b0d) (w 0xf241e282f11109 0x29c05985868cbf 0x5a4397828e8cc7 0x19b60df84d08cd3)) (q (w 0x83e09e81f7041d 0x522379c1e30de5 0x111c3714715805e 0x28c05285568e5f) (w 0x20de38d87789043 0x6bc422c2290331 0xa7a442c5210a3a 0xe64448429f89ee))) (q (q (w 0xde408284349123 0x235e06783c89147 0x12fe16884bf08c5 0x1f0a397c48f0e5d) (w 0xa843cf87d909ce 0x9923e1c2730a7e 0x24c2132c1870322 0x8723ecc5ab0242)) (q (w 0x47c0fa84fb0f1a 0x233c2ba478d8baa 0x23760fa80cb018e 0x23862e684ab1065) (w 0x872489c0cf078d 0x84c3b7816f0e36 0x245e0fa85d5023e 0x246e27d85df017a)))) (q (q (q (w 0x1dbc3fa871b0ff5 0x7d42ea811f017a 0xf7428747fb89f6 0x1dbc11b814b076e) (w 0x2c41cb82110426 0x177c0fa87fb0aea 0x1fee2e0891b09f6 0x1f9c48b878d0929)) (q (w 0x13ec062876f0e36 0x1e362ea811f03ea 0x15415f85670ab9 0x76c0b38451096a) (w 0x1e342d98669089e 0x48400180010246 0x177c48b85a708ee 0x13ec406823705f2))) (q (q (w 0x3140fa87e70b9a 0x1262000c7fb0b82 0x31448b81f50fce 0x177c2e084fb0ff6) (w 0x77440f40018002 0x235a15fc4770007 0x124c4704451883a 0x12d623b82bf0b4e)) (q (w 0x88405c81550ae9 0x7d446e864f08b2 0x159c46685cc8acf 0x12d42de84770242) (w 0x48446640018002 0x400185a6896b 0x23743fb400188ee 0x62ef80010b66))))) (q (q (q (q (w 0x428484771079 0xe37b821e8003 0x15d40aa80cb0441 0x7d448b80a90172) (w 0x177c00085db09ea 0x159c15f85a68acf 0xafc29385b2857f 0x42ed84f503ea)) (q (w 0x32c06385748003 0x5fc0a8824c857f 0x2e409d8063041a 0x42ea811f057e) (w 0x60c0d28844857f 0x47c09d8063041a 0x93410645278baa 0xafc3f585d5023e))) (q (q (w 0x1f9426f809e8acf 0x1fd40cc826d045e 0x149c2ba8567026a 0x1fac00085d5023e) (w 0xafc1108155042e 0x2e42ba400183ea 0x55400085278152 0x60fa82bf0442)) (q (w 0x1e9a15fc0cf0b89 0x121c2d3456782b6 0x1742334c0010c9f 0x7d4110852702ba) (w 0x48c0b3804d01c2 0x42d386690242 0xb942e84001857e 0xafe47880e282cf)))) (q (q (q (w 0x149e00980170ae9 0x42d74669801a 0x12a411b85248003 0x10dc26c828f07ba) (w 0x1e360f0837d0212 0xb523d3c44710a1 0xffc36c47e7867e 0xf9c46246d98726)) (q (w 0x207e1b180128ff7 0x20f6237835f05e5 0x2116065805b01b5 0x1b8a3ecc0010fb1) (w 0xcec22d483d907a 0x23761ee875090a3 0x130a3a4c7490de5 0x822470c3450362))) (q (q (w 0x28400085ab0242 0x8dc2028520922f 0x42d58121040a 0x248e1ab84449237) (w 0x1742492c2731159 0x24c623f85bd0dd2 0x43c20b88f50a4d 0x149e2e285d5080a)) (q (w 0x171425a81670b79 0x16bc06783c71262 0x13c42e684df0b8a 0x16ba0b3c4f30b82) (w 0x175433444b5819e 0x19a611b88268b83 0xc42372c4470dc9 0x24ca413c2cb00ca))))))) (q (q (q (q (q (q (w 0xe6440f49318192 0x1f3c37483c90e1a 0x209c4988575019a 0x175422382e508da) (w 0x169a2bac5d10b8a 0x207e026806f109a 0x170225ac4b50b89 0x1ba41e4839906ae)) (q (w 0x207c189870d096a 0x11e42e885c505ca 0x149a2bac5750b9a 0x1014087841b0fb6) (w 0x171448d84e5078a 0x16ac0908205046e 0x13f42ef45278002 0x37416c87868b9b))) (q (q (w 0x10dc20881010792 0x173429083dd0862 0x8dc29385c906ee 0x12d410482050142) (w 0x42d585c50242 0x15d42de8521890a 0xbc16a452782ce 0x20cc27287b2805f)) (q (w 0x14842de848d0dd2 0x4841028167046e 0x11dc00085ab0b8a 0x59e2e884b50a4e) (w 0x200a290c4010fb5 0x59c2ed45278736 0x1e7c3a441678fb2 0x175408f87f30f5e)))) (q (q (q (w 0x8dc15345758b5e 0x121c0b282050396 0x42d581210246 0x48c2ba85a68247) (w 0x59c2d984b5021a 0x18c48b80e08247 0x47c067880302cf 0xc6a2bac5c50736)) (q (w 0x17040fe815502ce 0x1084211821f0446 0x15d406783c50a56 0x177c09185c5023e) (w 0x1044457411f8b5e 0x59e08f864e8247 0x213402684b501c1 0x47c2d382090142))) (q (q (w 0x59c09080010b56 0x47e1a2891c8003 0x196a090c53d0a3d 0x13e412e4167817a) (w 0x83e27c820e84bb 0x74225ac48f0dc9 0x12742bd41d18206 0x15d62a087c48a3f)) (q (w 0x11622bdc10d0f85 0xfac198445983f2 0xf7c1f283168663 0x1d5c33484528b4f) (w 0x3ea229c47f0caa 0x16be29185ab91c2 0x1b6a099c1330411 0xcfc29142098a76))))) (q (q (q (q (w 0x16f627e84ee8b67 0x170606787290cc1 0x171602d815502fd 0x172606680c90b75) (w 0x21e22e6c3dd086d 0xe641e545d1818a 0x176e05c88b08bab 0x177e06480a901bd)) (q (w 0xc2327c11b01c9 0x4143a6411f823e 0x19a625187948cb7 0x20542cb46e588ea) (w 0x165e1bb837d0cfa 0x14923a4c923087d 0x55c3e34787880a 0x4c4240883a8f2b))) (q (q (w 0x135c0cf851e8f67 0x1041e447c389a6 0xb943cc47c5807a 0x137427483b68fb3) (w 0x10d41978432876f 0xcce0008332865f 0x122a5c0010a95 0x42ab40058002)) (q (w 0x154600085508aaf 0x158a2aac0010aa9 0x42b245638002 0x61600081848acb) (w 0x73237dc0010df5 0x441041cd8002 0x1f6e1b486fa8003 0x109a2b6c56d0aed)))) (q (q (q (w 0x12343d34577879e 0x200e1bb86728f4f 0x111c0ab848f08dd 0x20860348178903f) (w 0x135a2a5c54b0ab5 0x4c310455b86ee 0x209e3538017001a 0xf12419c1110545)) (q (w 0x16ca426c39b01a2 0x46c22245b3867a 0x6c40d780fa90f3 0x1d7e093875e9163) (w 0x238606687c501b9 0x245e27680cf043d 0x21248dc0cf0f11 0x247602f881500ea))) (q (q (w 0x5660ac82f108e1 0x88c33081510e89 0x248e38d85388e8b 0x2402499c8730019) (w 0x7c186493787ce 0x148a00fc2c90762 0x55c23a4939880a 0x1b0c1398630928b)) (q (w 0x116c017845c928f 0xbe25284a1063e 0x1afa4a5c3e7074d 0x12841ee83e70a46) (w 0x13dc246890e92a7 0x2312487c4a50942 0x9cc36149558822 0x304057857292b3)))))) (q (q (q (q (q (w 0x257602082f292b7 0x20ea4afc0b701bd 0x4c40b5483b8262 0x258e247845c92c3) (w 0x1294251817502d9 0x11bc025846c82db 0x12dc0b6814b02eb 0x84427681f9076a)) (q (w 0x1294251818d041a 0x128c0ba414b89f6 0x1e8423a4965894a 0x259e25284a302ba) (w 0x88244dc7c91135 0x23c0724969819e 0x32c2b9496b81c6 0x41421b496d818e))) (q (q (w 0x25c626f83ca92df 0xf9c1d382030a1d 0x3342b94203904e 0x1bea4b9c96b01c6) (w 0x2ec4b944b38966 0x2ec327497581ca 0x129c1c984ee8c9f 0x25de27d81f5094a)) (q (w 0x165e0cb85d90b2d 0x117a4bcc8f30d7d 0x209a0b6c4a102da 0x46c14d829712a6) (w 0xea41d280a101ca 0x1a34037816d056e 0xc9419486b7121e 0x1c5422d416d863e)))) (q (q (q (w 0x5b42fd429b88ba 0x11e4243867d0d5e 0x55c318416d890a 0x1294251846f0d6e) (w 0x1a6a487c6b70e2b 0x57c10f897b819e 0x1abc22e84e112ca 0x5340b28743025a)) (q (w 0x12942fd84a10326 0x72c0b6890f08de 0x1adc4a384a50946 0x1d0e23b883a82db) (w 0x88a487c5390d85 0x25964a3863112f6 0x1e0423182d30ae5 0x4b4101868d09ee))) (q (q (w 0x1afc3a181650d5e 0x129c29988ad0a7e 0xca4192831f0946 0x17ec23b84a50942) (w 0x1d0e05980da8407 0x1c1e2b9896d0e0d 0x72c0a682030d85 0x5b435b896502ba)) (q (w 0xbca101c631128e 0x88c23a80cf0196 0x80c24881730c62 0x129419284a302da) (w 0x85a0b6c6b7128e 0x5b430b894712f6 0xac412a889a8407 0x1a6c2ec811b0bbe))))) (q (q (q (q (w 0x36a3c0c16d0c2e 0xac408b80c90152 0x118c247814703e2 0xaf435784f9005e) (w 0xbfc17d804d056e 0xe843c086a70b2e 0x12840c985d9031a 0x5b430b82d9094a)) (q (w 0x1a6c172867d090a 0x14cc361402f8d6e 0x1a340b3814b0532 0x129c0b68617005e) (w 0xbe35b89470946 0x1adc01782f10d35 0x52e15e86ae805f 0x59e0b680b50c2d))) (q (q (w 0x59c06d82970419 0x11dc2fd8165025a 0x5cc0af8047007e 0x185c23a846d029a) (w 0x64c251816d0406 0xbc35b81cb094a 0x59e02387aa805f 0x64c0c6849103dd)) (q (w 0x2ac070416d805e 0x33c07141f18192 0xb404882b08407 0x2cc05382b08123) (w 0x7ba14bc10b01ba 0x7be0178193031a 0x23ca2cbc2d90ed5 0xaf43468287046e)))) (q (q (q (w 0x99c16c85490ed2 0x63429c86e510e6 0x65c2ec84a3094e 0x5cc0e584a50942) (w 0x123c357802f0c92 0x5b433e81ef06ee 0x20220b9c6c30d4e 0x1c523b4c4a50946)) (q (w 0x1afa0b9c1ef02e6 0x22fa38ac2410f0e 0xe4c46847818726 0xf123c3c3fd09e6) (w 0x33c31847ab8e4a 0x1c5611b87149013 0x18c40ab88090f55 0x1c54143487383de))) (q (q (w 0x13840fa82670c2e 0xbcc02489670446 0x1da423a816d10e6 0x129c0b9863102ae) (w 0x129425083250946 0x7bc01786490396 0x5ce08388ae82db 0x5dc11182670c6d)) (q (w 0x225431881570ed2 0x7bc01786490396 0x128c4a2402f82da 0x5b60f78631094a) (w 0x5b401782e50d35 0x8dc1208978805f 0x15120b6c4a1094e 0xbc35b41ef883a))))))))) (q (q (q (q (q (q (q (q (w 0x129c20e8538805f 0x33c11146378946 0xa401686d28e2b 0x128c25382a890e7) (w 0x8e411f85648553 0x226e0358312912b 0x15ca02ac54b00a9 0xf8c285454b814e)) (q (w 0x23ce0508206917f 0x22861e388a101b9 0xbd24a2c103051d 0x15c4b949478096) (w 0x45c2ef85db0ae6 0x12bc25686fa92cb 0x11602282f4895f 0x10da4b3c3e70ead))) (q (q (w 0xaee1b882bb066a 0xa1a19ac38b0879 0x8f4286496d83ba 0x25ce1f284368a1b) (w 0x8e44bcc1d30df5 0x13c4231497b847e 0xbea4bec4a50942 0x210a1a8c34d06a2)) (q (w 0x15ca421c4a3094e 0x25fe07187bb0f8a 0xec24c0c2550539 0xc1c22f49838046) (w 0xffc1d843078612 0x2134087897e8613 0x64c13d841d019e 0xaa429f8637032e)))) (q (q (q (w 0x18de120896c8553 0x1a9c36182a90d35 0x10d41bc85a08553 0x25fe05a80de8d4f) (w 0xaa44c2c1070e9d 0x10d41b685a6930f 0xaa4332849b0866 0x262e49e82a89313)) (q (w 0x1afa4c6c1070551 0x99c4c5498f8e32 0x264634d80cf042e 0xaa422bc1dd08ad) (w 0x28403180e09327 0x7f40aa82070ae6 0x264c2fd821f0446 0x264430b869b019e))) (q (q (w 0x2ec070499184ce 0x26464c886489327 0x18c44c8898b0c91 0xc1618283c69323) (w 0x37c08081170d4d 0x118c22e83050cfa 0x28409681310d5e 0x12942508207040a)) (q (w 0x13844c8869b0552 0x245c10b821f0c2e 0xc162fd869b019e 0x1d5401781011301) (w 0x25942d044a58552 0x1682252c69b094a 0x404154872d020a 0x1a445185a08eab))))) (q (q (q (q (w 0x4043aa80db0cfa 0x23ea3aac0a10552 0xde447dc5a1022e 0x1d5421a88e90cfa) (w 0x26423aac0a10552 0x25644c844a5894a 0xc02252c631094a 0x15cc1bc84590296)) (q (w 0x18c034805b0b42 0xc120a5c2a9009a 0xc164c8863112b2 0x23a433e88a311f5) (w 0x554059870688b3 0x1bc38248fb8446 0xf2c01285268e0b 0x55c0218947010a))) (q (q (w 0x168408b806902f2 0x109c382867d1146 0xc942ec88fb04e6 0xaa4215802f0652) (w 0x1d54105812d08b2 0x185c34d86310552 0x20244c88305094a 0x2d44c740258d36)) (q (w 0x1a344c6843307ce 0x1682105c2a912ee 0xaa408081090e5a 0x1a6c1058630860b) (w 0x137c418420b8c2e 0xf1a22cc4a1094e 0xaf424144a585ce 0x25f4293c6af0907)))) (q (q (q (w 0x1164252867d05aa 0x2cc05384250ae6 0x1a3418f818d0142 0x1ba435b44258bf6) (w 0x10cc1ee852509be 0x1a6c25084a7060a 0x9412086bf046e 0x231222cc20b0552)) (q (w 0x129c278852507ba 0x149c15482370942 0x5b434682410d7e 0x12862fd820b004a) (w 0x8dc34d842508b1 0x940b682410d7e 0x2024250867d0416 0x5e2212c6490d36))) (q (q (w 0x16c01781550e8e 0x29c2b9863108b3 0x1bea250c0a10166 0x16841b7c1d106de) (w 0x10d4197810b07be 0x1bc18280dd0866 0xc1615486650936 0x126e11181550e0d)) (q (w 0x41c29589530865 0x88407382f510c2 0xe6c0fe809f1292 0x64c25184a70ae6) (w 0x126c1548649064a 0x408089888937 0x126c019884508b2 0x42c35340018cca)))))) (q (q (q (q (q (w 0x36a24dc2a90202 0x19f424d800100c6 0x1a6c25083050c62 0x1a3411c823f046e) (w 0x1924105802502da 0x634d8809084a 0xbc08689590539 0x18c40008025046e)) (q (w 0x96086895e8003 0x128c2538267121d 0x152a017c0010822 0x424481416d8166) (w 0x17ec01789868417 0x129c29c402f8c92 0xc1600084110946 0x210c36144258d86))) (q (q (w 0xbc24dc6310822 0x1e24346402f8002 0xf9c4c7827a8943 0xde43618437060a) (w 0x36c080810b0b42 0x2d4474867d0296 0xaa401781970326 0x28422c816c8297)) (q (w 0x4241bc85cc88b3 0x1a403f85a101f6 0xc7c0c680db00c6 0x99c337418d8552) (w 0x42c2d086c3060a 0x211438344a38202 0x18c11b898b04ce 0x19f425180db031a)))) (q (q (q (w 0x636017845911d2 0x65c0c9827b0849 0x52c30b818d0327 0x126c000414b8c92) (w 0x104434d84a10296 0x5b407a414b8002 0xa541498197012e 0x3242b984111266)) (q (w 0xca418f8325019a 0x1b0c18280cf0326 0x103c000869b0296 0x24cc29e842b0742) (w 0x33406485730822 0x1b0c194831f064a 0x33c0c982a90002 0x3c207ac69b0296))) (q (q (w 0x1a344ad8975003a 0xc14149829501ea 0x64c2b986c31266 0x33c06680c9012e) (w 0x1a6c00084110296 0xca4192831f032e 0x11dc3b486b68003 0x1542000c02f0002)) (q (w 0x4318401d814a 0xbe29d88128003 0x136204bc3e30a1d 0x49c3fa40f583c2) (w 0x52e00081f50442 0x20720b6c0b50e31 0x5b430e418d83ba 0xaac0c241938c96))))) (q (q (q (q (w 0x5b60b68634832f 0x87a0c9c1930c05 0x574238429384e6 0x9c40938198852b) (w 0x410f822104da 0xaae0fa82208553 0xc161a5835309a5 0x1c6a18fc2bd08a5)) (q (w 0x89400082730b6a 0xca611e8204864b 0x616134826b0309 0x20ba073c0e7013d) (w 0x1504355434b84e6 0x14f429d864087c7 0x10941f1864c884b 0x1096139853487c7))) (q (q (w 0x9ba229c1dd09b1 0x40cc426f8002 0x116600085888333 0x932128c00104a1) (w 0x439b424d8002 0x128600087668937 0x1eba251c0010f3d 0x438844a58002)) (q (w 0x149e000871a894f 0x97a125c0010495 0x43fa425f8002 0x154600086608a97) (w 0xa42006c0010019 0x440a42918002 0x4e00080128ae7 0x9d200bc001002d)))) (q (q (q (w 0x442f42758002 0x168600086ee8b13 0x15ea2bac0010ae9 0x4442457b8002) (w 0x176600088368b6b 0x17022fdc0010de5 0x449145c18002 0x18c6000891c8c2f)) (q (w 0x1d12324c0010ebd 0x73c26c40018002 0x181a330c4d30992 0x1f1c2f54665801a) (w 0x113c3d185128cdf 0x22c4261467d8956 0x1a3607d8525068a 0x1a6e00680170bd5))) (q (q (w 0x9ba353c4910615 0x1abe15282a704ae 0x199600b80130cc9 0xa8415381e704dd) (w 0x44093866e854f 0x19be00a81290016 0x1ade00680170af1 0xa9613785fb0549)) (q (w 0x2482289c2410a25 0x8fc2b146bf891e 0x49410945638472 0x1e426146c38252) (w 0x130e07d852500ee 0x1bbe27c813d0d7d 0x1c0a379c80701bd 0x1c0e13c8527049a))))))) (q (q (q (q (q (q (w 0xa9c12482570549 0xa9613486fa8493 0xa9e05380b30c41 0x1fa13ac66f04e9) (w 0x4d42618525068a 0x237c07d820d09ce 0xd7c298407f912e 0x19be08080de8c43)) (q (w 0x1642000c5270001 0x404085843506fa 0x1bf60fa86fc8e0b 0x2522383c4c71251) (w 0x54c128471183fa 0x1ade00986b68e33 0x66234dc0130d35 0x5b430d471b84da))) (q (q (w 0x1cde0fa894882db 0x1fa3a2c4eb0dc5 0x1c6a03fc3d509ea 0x1e9440f427184e2) (w 0x215435643d58e5e 0x11ba38dc12d027a 0x9e42da472f8f4a 0x1d7e08f845e8eab)) (q (w 0x7d43b782a90fc9 0x1d9e20887f08553 0x1ef23b4c1390ee9 0x1dd40cc478984c2) (w 0x6e412f820f0fae 0xa720dcc17f0306 0x1f9c22e420f8222 0x934106477588c2)))) (q (q (q (w 0x1c7c0dc479f816a 0xb43f341b9827a 0x12ca38fc46108ba 0x100c00b44b38962) (w 0x96c30147a387e6 0x13641a784d48f5f 0x1ef60e48250869f 0x19923ebc4cb0411)) (q (w 0x22923f3c3f10802 0x132c17947f5856e 0x4fc165845e900f 0x4fc165811f0926) (w 0x20263d082b0823f 0x88240ac3610619 0x434124482f818e 0x7ec33484648493))) (q (q (w 0x124c48c4465843a 0x20c60f088b68cd3 0x20de20282510db9 0x9ba421c3790fbd) (w 0x211629a81218242 0x204a42ac0510ec1 0x14ce27e853306c6 0x52242fc1c50445)) (q (w 0x1943a148618352 0x225e0238470910b 0x17b2452c4871155 0x133445648ab890e) (w 0x22de266846e9163 0x1afa462c4870bc5 0x17e246fc2cb027e 0x6fc2b348fb890e))))) (q (q (q (q (w 0x1cbe3978470921f 0x22c2170c2e108e5 0x966125825904de 0x22c60cc8649116d) (w 0x117239cc2c30e71 0x14920d4c29b0352 0x3c214dc4ff07f2 0x133412848b78362)) (q (w 0x1de2131c2630bb2 0xcec32e45d9899e 0x176629985d88ef3 0x148a3bcc7790a39) (w 0x246612881990982 0x159a48ec1d30ac5 0x4bc1024567899a 0x1dce0598772825f))) (q (q (w 0xe7a490c3d701d9 0x198a04ec09d07b2 0x10842ea439f816e 0x17560fa88ce87b3) (w 0xcd20c6c4870319 0x69c02a43358232 0x19e033811e80ab 0x12ca08fc00b0c61)) (q (w 0x127425744b3893a 0x1fe130807e895f 0x1bfa318c7050e39 0x47a331c4f504c2) (w 0x434318411f822e 0x1bfe23c867c8c63 0x1472382c2bd0751 0x139c112471d867a)))) (q (q (q (w 0x248e0d084d4919f 0x24ce1c2837f0019 0x15921a1c3430dd9 0x22aa4a9c1d903a6) (w 0xcdc16a48ab890a 0x121c2f243038606 0xf560e483d492b3 0x14ca0a7c035029d)) (q (w 0x96436b495b84e6 0x257e0ad81988daf 0x2476144891d0519 0x19661f884010cb1) (w 0x1cd6223848d0e69 0x20f24b2c1bb0331 0x4fc3bd483d82ae 0xac43714975888e))) (q (q (w 0xf5440f42b5856a 0x25de16c82fc87ab 0xaba4bec1db02d5 0xb341958013002e) (w 0x40437b498185a6 0x7740f0858a8def 0x1c460638710930f 0x4a0f9c79303e5)) (q (w 0x10f219bc33706b2 0x9c422c4793821e 0x262605583b288b3 0xec24c5c0a10ca1) (w 0x13cc1dc865d067e 0x121433c465d89fa 0x263e19582b2931b 0xff427980ef0db9)))))) (q (q (q (q (q (w 0x1f5e20f87d681df 0x1eba4bec05112f9 0x77c26c47af84c2 0x26560ae821c9323) (w 0x13521f6c56d07d9 0x2dc1d8456d8fe2 0x117c22384968fe3 0xadc254812d08c6)) (q (w 0x1443ef84d902d6 0x1ada3efc2f903be 0x624cbc3870702 0x4409281271042) (w 0x2622410c0150016 0x12143114989872e 0xf5629383d49333 0x19743bc80ef0889))) (q (q (w 0xff427984fd0a76 0x1976275887a81df 0x5f20d4c51b0351 0x424438417d837e) (w 0x6fe1af84ce8213 0x233c1e581c508d6 0x21c629a853709ca 0x1ba2467c3d3081d)) (q (w 0x10741e1499b819e 0x19ec25a86ac933b 0x23ee47d848508f2 0x167a3a2c7450f29) (w 0x1d142fc81df1136 0x127c1b3881d05ca 0x18bc34c86c111f6 0xa8c11b88388e8b)))) (q (q (q (w 0x107429f811d0696 0xddc1bd86a50b3e 0x33c10b411d84e6 0x1ab422781310c2a) (w 0x1d14248848d0bf2 0x127c0e5811d0cf6 0x23ec139849d103a 0x18bc34c86c10d6a)) (q (w 0x113e38d817a823b 0x14ec3b485271025 0x113c30a88930d7a 0x175c24e8447091e) (w 0x17e2227c157083a 0x1fdc39b8647031a 0x191a38dc6c10d6a 0x11c20c6c11d031a))) (q (q (w 0x127a39bc2e50922 0x33c38d474586ee 0x72c22786a48e37 0x191c24f881d06ee) (w 0x17e425a811d0cf6 0x1ad435688fb031a 0x113e31786990d82 0xaf433d82e50d4d)) (q (w 0x1af41b387810d16 0x1ad424e8893093e 0x1b2225ac85d056e 0x19ec2cf82e500da) (w 0x127c1b3837706fa 0x47432384b50d4a 0x6342fc885d056e 0x1b635a844f0d32))))) (q (q (q (q (w 0x185208ec479089d 0x18bc08e806d0e36 0x251c111406d8d32 0x6360328992823b) (w 0x191a227c3930785 0xf0a23cc6151126 0x12242ad44b589be 0x191e06782248b3f)) (q (w 0x11bc236804b02bd 0x1a9629d88828cf7 0xbd2353c3f11219 0x137c2da46ad920e) (w 0xea62a983a88d6b 0x154e094812b09dd 0x18e2025c04b0449 0x105c35346bd857a))) (q (q (w 0x1092364c5410d4f 0x150427f869f0832 0xb7c1e144258d92 0x49c4af46c98836) (w 0x226238dc44708ea 0x1ca42e347818836 0xacc48981d48f2b 0xcac00b800d0562)) (q (w 0x25443d884050e92 0x207608d84250a82 0x92c3f980cf0851 0x1d24222838f0a42) (w 0x9d42128541087e 0x1e542ba881d0236 0x13a423a424b880a 0x14841c744258786)))) (q (q (q (w 0x21e42a0874904b6 0x1a6a214c5410236 0x1d2420b84290712 0x46c1258879087e) (w 0x23da125c4050a82 0x1a9c41644298836 0x150412587b10f02 0xacc2c4899d0236)) (q (w 0x3400980170656 0x92c3c086a70f62 0x11b2125c5410236 0xac2290c4cb05d6) (w 0x23a445a88670166 0x33c11081fd0e4a 0x22bc32045418e52 0x107414685758c76))) (q (q (w 0x1eac080841104fe 0x5dc0e5826701c6 0x1ca411181bb0bf6 0x1504067822103f6) (w 0x7ec25385c502ef 0x6ee06782230442 0xac40bb80631299 0x7f4394835d05ea)) (q (w 0x8840fd8223094e 0x5de0dd8541019e 0x151a017c41d005d 0x6ee291852509fa) (w 0x9fe2c6806b0c11 0x27a097c245025d 0x27e1cd81fd01a2 0x12e2122c37b0fbd)))))))) (q (q (q (q (q (q (q (w 0x3ea25cc5650afa 0x18c15a45418946 0x1c440ab817f0b8a 0x49c0958470856b) (w 0x108c21086648a8f 0x17161f9832a8afb 0x17ee095812708e9 0x1c460e581e11041)) (q (w 0x154a143c241050d 0x1e922a9c39309e6 0x4ac2378471031e 0x1a40bf4729824e) (w 0x24a400c8127024a 0x440058015090a 0x107429d84428f03 0x167c1b381010b96))) (q (q (w 0x15e40ee892f051a 0x5400585bf0f02 0x17aa3c0c4850022 0x1e043d8c2670c8e) (w 0x16fc23784c70e52 0x4ac09381290bba 0x54008800b0b0a 0x171620185c48e53)) (q (w 0x1dac262845f0b9d 0x10f41b383890606 0x62420e81190b8a 0xbac16c8509024a) (w 0x64238818f0f4a 0x11bc26385c31252 0x2c00a81270256 0x1fd42e747818022)))) (q (q (q (w 0xddc4b384d305f6 0xb643c085cb024a 0x11bc26385c308e2 0x170e24281270256) (w 0x4400584850b09 0x223c2d44781802a 0x156c49782ff0396 0x1e96093812506ee)) (q (w 0x172c20e891b0bd5 0x4400585850f4a 0x170c3c085bb002a 0x11c423782d9098e) (w 0x2c2c2812b024e 0x174c39480150022 0x4400585950b8e 0x13ec10a45c3802a))) (q (q (w 0x8dc12085ad0e16 0x2c2c381250252 0x25e2394c011002a 0x16a42478581033a) (w 0x440058015039a 0x16e62eb85b90ae2 0x23f22a9c4fd0aa5 0x140c19585d7816e)) (q (w 0x22223c0c39309b6 0x24f42e5841d1236 0x154c2ee87290f02 0x16540ca818f0b76) (w 0x4400a800b0b0e 0x5409381290f62 0x1ec22a9c0110016 0x2c2e381270252))))) (q (q (q (q (w 0x8222c3c0150022 0x5cc2e54729883a 0x16b23d2c7290f03 0x12a4143846309f2) (w 0x123c2bc845303ba 0xd9c181876b0b9e 0x107408785c5087a 0x1e942ee89370b96)) (q (w 0x494008800b002a 0xbac16c84770256 0x9ea181c3a10bf6 0x62427e85390b82) (w 0x6260ca818f0252 0xa3421b83310b71 0x41c2098415109e 0x1dac2c045b987ce))) (q (q (w 0x2d41b3821509f2 0x43c2e285ad087a 0x5414482370482 0x494008800b0252) (w 0x14e4067827a8b03 0xe241958503127e 0x40c00c85c5087a 0x16e42e585810202)) (q (w 0xc0c20881890bba 0xbac2a985870b76 0x63c2e385fb05b2 0x16142e98595032a) (w 0x170c00a80110016 0x17141c4843c8313 0xcac4948019021e 0x542658891083a)))) (q (q (q (w 0x63e26380110016 0x16a4255848f0b9d 0x172c1bb892f09a6 0x2c00a85bb031e) (w 0x63e26384770022 0x656208841d0f01 0x110c21f83390655 0xc0e29d81190d4e)) (q (w 0x156c49787110b51 0x65418185cb06ee 0x178426589290032 0x16142ca818f0bba) (w 0x131c23b80150016 0x170c0c4801108ce 0xf2200cc5c70ba6 0x17ac32380cf0a5e))) (q (q (w 0x542df81270252 0xb942f080110016 0x4400580150b7e 0x17ea093c0190ba6) (w 0x6409385c705ca 0x22ec1e340198ba6 0x49e1c980cf1236 0x17aa094c41d0d49)) (q (w 0x54008800b0f2a 0x76051801c8023 0x3fe21880ff086d 0x10c20c4c35505e9) (w 0x1074221418f882a 0x4943c741958a7e 0x12c4285412b8256 0xacc158891285eb)))))) (q (q (q (q (q (w 0xbd2181c5eb0022 0x13dc1da42f587d6 0xed64c585ae8657 0x11d423681570931) (w 0x119e18181d487d7 0x4419383210636 0x12c608d86de864f 0x154e18588510935)) (q (w 0xcec0a48021061d 0xc3e24d845b035a 0x160605480b90b7d 0x16fa2c3c0cb0df9) (w 0x230a2dcc0c70196 0x15c2df40bd817a 0x76c4a245c180be 0xe0c1c4882c8b87))) (q (q (w 0x173e1f386c48b8b 0x17861b883e9086d 0x17ee046835b0109 0x79425146a58222) (w 0x1bf649a83c88dbf 0x1c461af83630791 0x323c0c89710f5 0x1a9620483f70d4a)) (q (w 0x1e3e20483f70019 0xa3a3cac2eb0f2d 0x11c20cfc1a1033e 0xf4c07641a1888e) (w 0x3cc11580fa87a7 0x8ae20b893e81e7 0xc223cbc3f70765 0x24c1584309816e)))) (q (q (q (w 0xb7c006402b8056 0x1cf432440938b12 0x5643b487370c0e 0x184c278844711be) (w 0x56623b875b118a 0xf3c1ab83390cc9 0xd5e166890485bf 0x16261c483830cc9)) (q (w 0x1ee18e840300f5 0x1cde06680c90c0d 0x1941c088150469 0x203c02782dc846b) (w 0x12261bb84890ed6 0x1cf606980d10c0d 0x10fc22284170b11 0x10a42018664882f))) (q (q (w 0x105e089841707e6 0x1aba04ec09d0465 0x1b7c1484233821a 0x12143044291894a) (w 0xb9416f830a8853 0xb1c14f86131092 0xa7e3ad84770852 0xf12252c737078d)) (q (w 0x41c21b45898afa 0x1b6c29e86030d5f 0x183c1ee83670c36 0x1b7e16f8359080a) (w 0x1b7c19c83f90cc9 0x1e9617286128dbf 0x103c191838d1122 0x183430d86df0672))))) (q (q (q (q (w 0x1f7e1f986648f63 0x1ec419c842906fe 0xdfc3ec86648f63 0x13dc223849a8fe7) (w 0xce423b875b058e 0x184c3d884290dbe 0xb7c424860c8853 0x103c1e883c28937)) (q (w 0x126c30687f305ca 0xf4636f833905be 0x184224dc3390fbd 0x13640a6844b0fa6) (w 0x1440b4816b0f7e 0x18023adc5e303be 0xd643be8611103e 0xd541c1858d0eb6))) (q (q (w 0xf741b3849b06b2 0x182436f86190852 0x113c306442987a2 0xe344378323081e) (w 0x1b7c19c82df0852 0xae41d542df87a2 0x1b4436743ab8142 0xb7e16f861287a3)) (q (w 0xf461ac835507a1 0x103e309899b0c01 0x14ca0acc1590c19 0x14f442241218242) (w 0x126e125860e8853 0x14ce301824b0c19 0xc9a090c53d0241 0x26410c865d11be)))) (q (q (q (w 0xe641ec84ef008e 0x11c426587390cca 0xb943d38447091a 0x26627e860d09e2) (w 0x197627682190795 0x178a04cc0990c25 0x17418646cf930a 0x26604c861a8da3)) (q (w 0x105a36fc2e50791 0x40c307858d0a76 0x180220bc60d020e 0x1ec6306875b819e) (w 0x18341c986eb0b11 0xdb41ef82a48b13 0x181420884350866 0x1c72152c8110c2a))) (q (q (w 0x137c1dd830d067e 0x103e207860c8e3b 0x22e23bcc2df0ef1 0x1de438e47bf80ca) (w 0x13f404c860d0a52 0x1e941e4471d89be 0xe6433287bf0e3a 0x16b4388840f0736)) (q (w 0x103e30d87b10c1a 0xdf40f0828b0df1 0xa2c14b858c8517 0xe6c13382e70f7e) (w 0xf1429c83c909be 0x183427e81590b5a 0xa2e207861b0f62 0xa3c13581d90549))))))) (q (q (q (q (q (q (w 0xcf40dd82370512 0x10ac140830d067e 0x15f43d885890c16 0xa2c1dd84df0c36) (w 0x16b4306839b0f7e 0x6ec0f0880a854b 0xb7c1c3833b0b1a 0x10ac14084df054a)) (q (w 0x186c306828b0afa 0x163413f829683c3 0xf1c173843506fa 0x16b4145841103c2) (w 0x78630687b105f2 0x1fbc3f381c90d69 0x1ca4017853b0daa 0x18342d681e10c1e))) (q (q (w 0x105c3d8861b09fa 0x1efc07141e18c36 0x404306839b0b5a 0x8d446e877284ff) (w 0x1cdc03086650f5e 0x9fc1df81050b1a 0x182c1cc81e10202 0xb5a11ac60d0726)) (q (w 0x4341c0830d0f6a 0x2642e6868c84ff 0x1bf2145c4df09ca 0xa2c05982d70e6e) (w 0x24c13f858d06fa 0xe4c1cc80990cca 0x18341cd87bf046a 0x180c086825b0b5a)))) (q (q (q (w 0x2234186423583c2 0x16ac19f833b0166 0x43411a840d0a4a 0x784301809904b6) (w 0xe6c3df84df09ca 0x183424d85ad0c1a 0x14ca11ac1e10c06 0x20a430d427f83c2)) (q (w 0xa2e11a860d0cca 0x4342d780b30949 0x180c30687af07f2 0x186c2be8880854b) (w 0x78430682a505ca 0xa2c27f8323046a 0x1e94306428b8132 0xc340378494854b))) (q (q (w 0x16cc291833b0616 0xa940f087af081a 0x163204cc28b0132 0x13541be81cb1066) (w 0x9bc45684c709a6 0x103429184a90982 0x2641e1842704b2 0x78430181590b5a)) (q (w 0x183418e8319046a 0xa2c152827f0c1e 0x26429e861a8133 0x1dda04cc1e10c06) (w 0xdc16e41598572 0x920f0c2fb0602 0xbc41e34235819a 0x7f4068822084ff))))) (q (q (q (q (w 0xe4c43386008517 0x2ec40042a58c12 0x1cdc01183088573 0x1cdc06c898285af) (w 0x186c16b87ee81b3 0x196c30442d78726 0x17c03283dd0b1a 0x1ea206cc73701b2)) (q (w 0x1ba4303860103fa 0x1824152806f00ca 0x240430142a58726 0x10441e784270526) (w 0x246c0fe879b05d6 0x10ac1ee8601024e 0xf1a16ec2a505f2 0xb741d882b712ee))) (q (q (w 0x1341c986070156 0x228a14fc2a5053e 0x15c3e2858d0822 0x41438742dd854a) (w 0xa7c02f858d06f2 0xa7e1c982a505ba 0xa7c152c2d70c1d 0xa7c06c82a4853f)) (q (w 0xa7e20986fa81b3 0x1c8a152c3a10e15 0x1c2c07042d7816e 0x3663ad80d90742) (w 0x2461d7809107b5 0x1b6a16ec5031101 0x13f429a85b50392 0x7260e484d085bf)))) (q (q (q (w 0x43c00480b300f5 0x2a40a182ac80f7 0x123c3b4414b8296 0xd0416a42ad888e) (w 0x6944b242d58052 0xd7443643198452 0xba414a42f385e6 0x11740d7875c8683)) (q (w 0x123427c84470286 0xe1e1ce850686f3 0x111c0a183790ee9 0x8a4425437989f2) (w 0x8a404d82168453 0x85a04dc4f9012a 0x8b4118884b011e 0x7d4223809b09de))) (q (q (w 0x2c41bc409b89f2 0x50c22e81af042a 0x7d4223815b0332 0x26c00a800909f2) (w 0x13bc29681c88163 0x7d40478095044a 0x11bc238835f09f2 0x85204ac4470162)) (q (w 0x13e40a1845d035e 0x8a43f481988453 0x26c058846f012a 0x2560fa8447002a) (w 0xb438f8341055d 0x111c0a1822908c2 0x26e04a84f903ea 0x111c0ae87a108e1)))))) (q (q (q (q (q (w 0x175404a85bf03ea 0x11843bd82ae8163 0x50c25b87d08287 0x13e422380b1012a) (w 0xbc414a41438022 0x117412784c48453 0xb425b82d1042a 0xb627c8447055e)) (q (w 0xb423081470605 0x151c0ad809b0332 0x25427c81f508e2 0x111c05882290286) (w 0x13bc28b84c4805b 0xb4410a800d0732 0x51c230845d0e3e 0x13e40fa809b0562))) (q (q (w 0x111c1148143012a 0x2c401682eb05ca 0x494095890a812b 0xb417280950016) (w 0x111c05882290286 0x20bc404402d89f2 0x4423481f50baa 0x1fa438d402d805a)) (q (w 0x1dbc12384a1012b 0x4427c81f51096 0x101c292409b805a 0x9c425087628163) (w 0x32c3f0412b89f2 0xc9a0a3c1f50287 0x4aa0a3c1470baa 0x440fa89950fd2)))) (q (q (q (w 0xb4223815d08ea 0x85c3f5812a842b 0x94c04a412b8022 0xc9c40682470942) (w 0x26c10a812b011e 0xb400884f903ea 0x31c0a587e4805b 0xb60a3802d09f2)) (q (w 0x7d43b785510fc9 0xb40548146812b 0x2b405f8326805b 0x11d429782248137) (w 0x4ae139829c815b 0x23aa0a3c1030b39 0xc820a5c15d05de 0x129a10ac0ab0176))) (q (q (w 0x88c0c0822d83f6 0x124415a806f1292 0x44137423182ae 0x10d41f087da848f) (w 0x256a127c32f0866 0xff432c42538a7a 0xabe2478974852b 0xaa168c0cf0b71)) (q (w 0x62c08f402b824a 0x4960858772823f 0x652177c4f10e71 0xe4c19541958236) (w 0xc8621183d08607 0x2462058c4f30161 0x441ea432b881a 0xe7623f889e86f3))))) (q (q (q (q (w 0xafa1ddc49d0971 0xe143f942bf8196 0x6a628c81a8879f 0x228204ac6c30129) (w 0x58c12243d191f2 0x21c0de8080848b 0x1b340794087811a 0xf5624e8478837b)) (q (w 0xf6e12380190a4d 0x17aa207c00d064d 0x105e15882b31226 0x25ca234c3cd0a1d) (w 0x33c2a8437186e2 0x111c24686e688f3 0x125605c820c88ff 0x10f224dc41d120d))) (q (q (w 0x1aea1c1c3830836 0x10144868697083a 0x127429d86ba893b 0x12861908442893b) (w 0xc0a252c6ad0969 0x33c319430385a6 0x2a42db44a78d3a 0x12e62c384b78172)) (q (w 0x111c39a82c7061d 0x82c2d1430f89ee 0x2e405488088417 0x41c3a644c183ea) (w 0x82a268c64b098b 0x97401385fd0216 0xf7405a824d0e06 0x99c3f585dd08f2)))) (q (q (q (w 0x1a740fa80cf043e 0x41c3a785fc804f 0x33c25c88e88417 0x134433f820b0d3a) (w 0x7d410f8267004e 0x9e34e864b019e 0x25fa105c0cd129d 0x18ca12ec69d019a)) (q (w 0x1a7412e84b7113a 0x33c3fb802684bb 0x1fba013c69d0c66 0x1b1223cc0c90736) (w 0x130404a4027804e 0x1fbc3ee84df0c66 0x9c35486c5094e 0x974086869d0bba))) (q (q (w 0x9760168696804f 0x135a253c37d12dd 0x1cc225bc4310ece 0x9d430d44b9822e) (w 0x1222268c619022e 0x20941a9856f0ad6 0x36430582bd0ed6 0xddc229892f095a)) (q (w 0x182423e86050c2a 0xd4e30c860d0132 0x11f630684510c35 0x13406e80a10751) (w 0x46423e82d9073a 0x2643048449019e 0xd4c30786190c1a 0x182a1a9c4d10c06)))))))))) (q (q (q (q (w 0x18341a9839d81b2 0x36606c860c86a7 0x163406c86bd0c15 0x186404c860906a6) (w 0x36430543538c02 0x107439b865e81b3 0xf9c2c6860f024a 0x1d5c11b863907ba)) (q (w 0x18342d687b7057a 0xf3c3c943a986a6 0xf741f3860f083a 0xea4304877d0c1a) (w 0x186c1a9861301b2 0xb3e16783b081b3 0x117a1a9c4df0949 0x1ac14b43a98676))) (q (q (w 0x235a14bc3c905ce 0x181a1e7c2eb0836 0x13c4460445f82ba 0x123c09c82b488fb) (w 0xfac29783ca8913 0x181c30682f1094b 0x1224118861b026e 0x5dc3d544d18b5a)) (q (w 0xbc4303806302f2 0x13442448231094a 0x1c9411084eb03fa 0x16b400081570446) (w 0x1832000c60d0c36 0x1562000c001019e 0x154a0bbc1990a9a 0xb9406786e909be)))) (q (q (q (w 0x1844165848d088e 0x178c304809901b2 0x11ac29c42318002 0x12fc2be44898796) (w 0x139c27081450912 0xa4c48b892d08b2 0x1844223861b0b5a 0x33c00085e301b2)) (q (w 0x10444a140d98c1a 0x134627e8548897f 0x131c25f88710a72 0x122c2158377125e) (w 0x1834067861b0462 0x42f180d90c06 0x14e4235864681b3 0x11443f784e509da))) (q (q (w 0x33c06c860f083a 0x183a06cc60d0c36 0x8c6208841d126e 0x36439e85ad0cbd) (w 0x8c430c44bf8c1a 0x41c45786090132 0x12fc208841d0c1e 0x266306861b0c06)) (w 0xa4c49681fd08bd 0x183406c873d0c36 0x266306839d0132 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1040432131317506100),(1,6752310054179102392352),(2,1769950938648330244),(6,119860593524869),(8,163),(9,119860593524871),(11,119860593524883),(12,1573027),(14,14647097636781151133702),(15,8117526773515532419205),(18,14295769238),(19,16912916604),(21,896314743211597958),(22,127008962437301),(23,1148557008301646014),(33,13825794191),(34,1035941177416278159),(37,7342659925882862485639),(42,2656412220204165152772),(48,923348437818286213),(51,9298190447976543060101),(54,107),(61,15101173893),(63,9335043392732199649428),(67,62871743399174749788635270),(69,67707446857794294348103816),(72,340322912878049595222002457726033773895814),(73,8043748802220925706402),(74,9002875899716178198676),(75,68725584339004),(76,1040435979809620020),(77,12147925126),(78,9003029039148019703963),(79,968374535534575763),(86,5172586445541862751690318784282774),(88,9335178530960543686844),(94,117110606307506),(106,117659959222405),(115,5152252032179510946872818144542867),(116,1126021967399051411),(119,1148557008503054549),(121,623988277804270929959900577932),(122,486445939729899537),(127,53332488618047),(132,436900845800923153),(142,69520835587228885514117270),(143,869289845570257029),(144,9408979014205570556066),(145,122602056654880),(146,120958896709765),(147,8486470664937690030214),(148,9408979014756534509774),(149,9408708775686329204896),(151,68723033874473),(153,55528894136325),(160,12148121733),(161,127005875388551),(163,1008885487811174433),(164,810742502202318980),(165,9408879933364500881543),(167,161631296610313),(172,53332018831433),(175,819750800968704134),(176,1035923583082487942),(179,11208491143),(182,17047724084),(185,53332622778433),(186,1071984270166999175),(187,631423172849414610433667858594),(190,72241877799447149084442760),(194,1783483730917580844),(196,1035942826683719814),(198,117111478468741),(199,53332488618063),(201,105561438289972),(202,1148541614467711169),(203,3910970977696532979718),(204,102266259734690),(206,68726255132717),(207,59927746158624),(208,1044962122512515238),(211,67),(212,636377653311096785366848798888),(220,9335097462316812542088),(221,76473561164705937688625340),(222,5111711973284187490642955926143120),(223,131407076188334),(227,7047444454062500708488),(228,139654017433791),(230,14905446628855839596585),(232,4362461201),(234,119861130412236),(240,12027745554405574385732),(247,9482761484702832058560),(248,118211795378312),(249,1144019871287615632),(257,118209782218888),(260,1148557009174143198),(261,118210990178439),(262,103366241058964),(263,869299194305052817),(266,959380530956247174),(267,104465887043734),(276,8560329705974398378119),(277,123709756727446),(278,860288146155643045),(281,1153061705292841122),(282,118211795755143),(290,9003042489464432959505),(291,140200686117036),(292,1153061705292783778),(293,139103322169537),(294,103915996954786),(295,20771337609746077662833545067477958688),(296,139100905914530),(297,1148557007093506231),(300,9408979015304142626978),(302,125908444176565),(303,1139514621721690274),(305,77380661434351571055337634),(306,1135012671898681519),(311,1148524020670759074),(312,869299743725289634),(314,1148557006153900192),(318,9371810785588281720979),(319,1040449725516660871),(323,562985691710398512),(325,118209782268051),(328,9445602261083559821457),(329,1148524020133937302),(330,1139534415615606868),(331,8191322753158717030545),(333,1139544861982810300),(335,2150175607069564678944540112306220),(338,14295408692),(339,123155302629472),(340,9372044968370992496788),(341,100617462005910),(342,1139537714687090857),(343,1040457422299537541),(344,896305396087570564),(345,950348591616016516),(346,8560329682331811217570),(348,1098995421160743045),(349,3837377684225433083936),(351,118209782218887),(354,999917328266616967),(359,990909029768396933),(360,12282159236),(362,116561655931021),(363,123709353541768),(366,9445881510103007060174),(367,77380661434358720095813794),(368,8781695141206782714022),(374,122060220784775),(375,9335097462319832735945),(377,77078245336349749439611014),(378,8389304397),(379,1035945575865442438),(385,1031442526463230085),(386,59380607868999),(387,8707894637619850805385),(388,15101239492),(391,5111741694122365014190089169174696),(395,15053020595190753755202),(396,105016045478050),(397,923326993851793540),(399,77380586962747860722294825),(400,1153061706769506511),(402,77075773310498890396647488),(403,9798992004),(404,68723436593188),(405,9445872489157440684194),(407,53332622811168),(408,68725181653069),(409,2109620689871418301580163410149412),(410,1013431976714641553),(411,1076480171736342663),(416,8560329705973458854023),(417,77380661434362020106969276),(419,8707854109071897624645),(421,1148557008100139191),(423,59380607868976),(424,468426593351049284),(425,9039940546092196282568),(427,1031448024021835924),(439,17614238560735380151424584671998345233),(440,436895898267099168),(444,8523427191384123474089),(449,8302025743298712567953),(451,9003029041895120978067),(463,10000318548),(468,8560320689428623818916),(469,671086927717965897),(472,120960574849172),(474,5192923325111595163140588101345321),(475,1022438075987951764),(476,9445881522748330311893),(477,37480722248663321169739820),(478,67708074096648892068585638),(487,1040455223410811063),(488,69521167673658756302028948),(489,121508518387858),(490,105565196886123),(492,1148538315932745878),(493,140200551833772),(497,141304223498304),(501,71939609689777462985670839),(502,307041169708493863709275947074),(519,981897982155833478),(523,968362990125498500),(530,8781690632659889864870),(532,77078356178959722744389794),(551,122060220833990),(552,1148541614467629239),(553,486445939729899561),(554,10738630791),(555,53330676514857),(556,8523265057398753345686),(562,631419546256333135290557579426),(563,8043708269820587851908),(564,68725852823612),(572,140202833797267),(574,9335178527112722612397),(575,1040457422434017446),(577,454910296507981865),(580,5172633488774476053746941877870742),(586,103366241058949),(589,1148541614467727495),(590,16980426977),(591,7181500496),(592,77380661308245835431665824),(593,106115557081250),(594,347126400342684525696321383179562964672662),(595,6510313489),(599,32946955232168386186657838),(600,1148541614937571521),(601,37782953658532082238308398),(602,134705074331846),(603,631424984909501030225337253936),(604,110513871831185),(608,896316943308701845),(609,5132068673496403010081378203238545),(610,53332488560705),(612,201218077605934),(615,131407076245678),(616,1157565308812918976),(646,68726724976693),(649,563009333223759925),(650,77682819061743790233108658),(655,307042076661112988414421516332),(656,9408884439714182652111),(657,1153060608667254972),(659,1148522920622260386),(672,66498041305732462838710412),(677,9408663735841026490518),(678,1148555905367113890),(679,14499618272979467206722),(680,9408663734191759048854),(682,1823994134176776196),(683,1842008532686258180),(684,9224471039422762541239),(685,495453140125556784),(687,3252519),(688,1148555359906676799),(689,14905446628856040955950),(690,1842030525603495980),(691,9408884439714383716527),(693,3252551),(694,77078245372373042792824880),(695,14610298737421724516418),(696,14942340130748496445506),(697,869296994543485073),(698,8265042170506778247200),(699,1144037465621504206),(700,756685010740740136),(701,1148541612991111330),(703,13540387581146570522690),(704,117659892097158),(706,900800198816596040),(713,110512261300374),(714,864771401797632064),(715,896271856888840265),(719,495449290224042025),(720,1031448024156020871),(723,123314344747336099095494722),(725,8744783632612264771732),(727,77380587534779238151618708),(733,139647775719556),(734,9408979022453182972082),(735,117657543164036),(736,117657543254153),(737,35738154770449),(738,1144038015041675409),(740,139652406370436),(743,1144052850327527509),(744,7859209291242790887558),(746,125906363785349),(747,134154714497229),(748,9445881522747927412910),(749,99516540919941),(751,118209648001171),(752,563003284903239712),(757,100065357119620),(765,7637744768020833730696),(779,77078245444448234050519202),(784,9445881521098123239623),(792,10805297216),(795,562985691710398505),(803,968378385771675814),(804,1040433780048076967),(807,1013427027099844741),(808,55528894308372),(810,55529364168745),(814,8191322751510859112615),(815,8523395679379461947524),(816,13503503107895121788969),(817,16980025491),(818,981897982156111924),(819,77380661434346623454363830),(820,1040457421494231175),(821,1144039663100141637),(822,139654017433777),(823,10067542049),(829,71939646596776408078729384),(830,6678387956154165403740),(845,119860593524918),(850,547233879785268486219259510917),(851,1153060607929049303),(855,53332488618049),(859,981897982156013608),(863,9003051565391419875492),(867,779213455983067284),(868,1013428127752904905),(869,9408852908468268966048),(871,6641584524603513356340),(872,936859236700815495),(873,8117549265121833009292),(874,1013428127551529110),(875,77078356151939224357576866),(876,123709488275637),(877,1153061709319880926),(878,9408979022453115945148),(879,1040453574143320214),(880,73753182891143743537709225),(881,8560329705973257527465),(882,631419243840446821342454792354),(885,1139528917520589001),(886,9445881522748867313852),(887,1040457421158785193),(888,9408852905719019782279),(889,6752265023685957550120),(890,990909029768831124),(891,105014165512240),(893,262470492037476332793191841836),(895,815232904803950684),(896,7933005284632488460420),(898,55531042054164),(899,1076417490445672465),(900,1153060609606820021),(902,1044947826982305928),(904,131406069620886),(905,117111747322003),(906,118210252169382),(907,8781695141206178586793),(908,9335092936726147293346),(911,604184865318429938479321612437),(912,1153060607593250925),(914,116010759012502),(915,12953493640),(916,1148557009174143191),(917,117111747322004),(918,905311496099233937),(919,9371990951566763212966),(921,10738532485),(925,9335097462319832735908),(927,9003074085041039228997),(928,3837377660034230853670),(929,87970997665925),(930,58830852202569),(931,11073396756),(932,1153045214430617760),(933,125356540403821),(936,13221199957),(937,8389140525),(938,5192928284428645734132113135296674),(939,55531511914569),(940,68725651284021),(943,623991905946860888497117528197),(944,436889300727308296),(946,468427692459999300),(948,9335097462319832473769),(949,454910296977907782),(950,454899300049428518),(952,109960827248721),(957,8560320698775009263749),(958,8389435484),(959,7674638263316085088398),(960,70126220951332925597876375),(961,7674566190327676371077),(962,16980287698),(963,1139534415213011077),(964,16980025508),(965,77077802650513628523192454),(966,76473782561597640269111313),(967,121510330744965),(968,105014636109975),(970,1040455223410835663),(971,1098998719897550996),(972,123709756727494),(973,118210789040275),(974,9408965501208202059959),(975,99517480599714),(977,123709890871443),(979,1071983720276877513),(980,8486470663287281696936),(981,999917327058518166),(982,1098977826827403397),(985,68726255165481),(986,13490192517),(987,8389435452),(988,563007134804508708),(989,10738647173),(990,1139542110183596194),(991,950370033166598281),(992,15302312041),(993,2515291169097210980392989583048770),(995,1148524020133937318),(996,103366240837765),(997,103366240018453),(998,15302459497),(999,1044962122310688903),(1000,118211795779765),(1001,1071983720276738214),(1002,71939683467732264783511718),(1003,1148557008704381135),(1004,1040455223679312073),(1006,1148541614467629206),(1008,1040432131183132807),(1009,139647640805417),(1013,100617462079638),(1014,8560329696077853819015),(1015,1148541614467727510),(1016,14765695172),(1019,1148524020133961878),(1020,6494006103054195196039),(1021,563003286044188745),(1022,1139534415078768788),(1023,125358553505876),(1025,117661166739537),(1026,5192923331761572835450359744471250),(1027,77077839584549018143350918),(1031,468427692459982856),(1032,53332018831392),(1033,1153061709319749822),(1035,15053020599039849799746),(1036,53332488708128),(1037,35738154770464),(1041,53332421550112),(1042,53332421550148),(1043,1008926177124515936),(1044,1148536116574019785),(1045,981897982156210240),(1048,486445940870750225),(1050,66498963705999737238995084),(1051,9408979022453115568290),(1053,563007134804385833),(1054,574474002033391393988452622470),(1055,53331683303456),(1056,123314344747334449425301536),(1057,3837359656632179826705),(1059,68725986992195),(1060,1040453574143418569),(1062,122060220588179),(1063,68725651284027),(1065,9003002018100078477460),(1066,436889300727308305),(1067,68723839295520),(1068,77078319285468826546208958),(1069,1040449725718405270),(1071,1076464776828543126),(1072,851279296895164548),(1073,5172633490890096238072543470485671),(1074,563003286044188704),(1075,968389382095954055),(1076,117110941868213),(1077,563007134804607024),(1080,77380661294731186580938902),(1081,8117549285463603429509),(1082,1135007168165814357),(1083,68725986992196),(1085,70126220951332925597876358),(1086,1044949476249747589),(1087,76473782561661418051313829),(1089,9445881522747927675086),(1090,110511657238661),(1091,8117490733720645304465),(1093,53331616145440),(1096,140202431144134),(1097,68726725025845),(1098,15089914069593136472110),(1102,118209782218900),(1105,53332622778385),(1106,15302197353),(1107,68726255263797),(1108,122060220809399),(1109,13423149161),(1110,1148557009173881022),(1111,53332622778400),(1112,631419546256495266526410383522),(1113,10738606213),(1114,118210789040294),(1115,8744603462786767601812),(1118,6198763614035793461288),(1119,68726725238869),(1123,87970997739653),(1124,118211795796118),(1125,869287097864093712),(1126,468429892288585764),(1127,9298167940976408625307),(1128,1098999269653364869),(1129,6510329873),(1130,120960574890117),(1131,122060220711095),(1132,1013431976714698897),(1133,9408884439714182586569),(1135,9003051565391755419781),(1136,999917325514866823),(1137,70126147096801536703266948),(1138,1153060608667254977),(1139,12953223304),(1142,1031441426750709908),(1143,9445872506202152755387),(1144,118209782030471),(1145,9999712309),(1146,990895282853167237),(1148,118211594543254),(1150,1098995421161300116),(1151,1148544913002610895),(1152,53332622934081),(1153,292768063391268881),(1155,122060220809351),(1156,53330676531248),(1159,8560329707621518287023),(1160,16980304085),(1162,118211795402887),(1163,118211661512887),(1165,122060220833975),(1166,14905446628856108064800),(1167,125908377215123),(1168,122608030015634),(1169,495453137709432877),(1170,1148557009173881015),(1171,936859236700815493),(1172,495453138514878481),(1173,138554371571901),(1174,1148524020133838998),(1175,495453138984640553),(1176,127008023060627),(1177,1013429776953188485),(1180,1153060608667295932),(1181,69521425950599287018160262),(1182,53330676531260),(1183,122060489285782),(1184,53330676531217),(1186,35738154827793),(1187,1035941177416278183),(1189,68725986992148),(1193,1842030526073356337),(1194,122602056810569),(1195,117110136520868),(1196,12215189609),(1198,963883583378350217),(1200,3837377660034230853640),(1201,73753182900152593737392292),(1203,563005485268770889),(1204,118209782366374),(1205,10738622600),(1206,35738289143849),(1208,1103503968926482582),(1212,2150158270771006118245676664365100),(1213,2150158270771006118245676865724465),(1214,3837251565841264443409),(1216,1031444175731146949),(1219,92368640942129),(1220,134155184283795),(1222,15436677225),(1223,65894242622850078675615876),(1224,486445939729702929),(1225,117108055801989),(1227,8043721778971679006760),(1228,13423263849),(1229,1040449725517078711),(1230,1148541614467727558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99c13986cf0c05 0x630d80010132 0x197c115807b0cc9 0x10742d680cf079e) (w 0x4307861b0c1a 0x26606782968003 0x184a06cc0cf0f75 0x245c45440018002)) (q (w 0x180214bc2730463 0x123418740018002 0xb7619182dc861f 0x189a022c3610089) (w 0x107c0ea425d84ba 0xbc437241d58832 0xe76281853486c3 0x1fea20cc4df0129))) (q (q (w 0x57c3ea445f8822 0x12fe13f832682bf 0x1e1c283c0ab064d 0x9fa28bc3930ffa) (w 0x108416e427f819a 0x108407487008a33 0x1b4419340e98a06 0xc9a296c93105ca)) (q (w 0x14be44280dd00ba 0xc9a299c421127d 0xfec37a4535814e 0x154e10583268a8f) (w 0x1ea22bec455064d 0xc9c0fe89310736 0x33c10585930f76 0x34c06883268b0f)))) (q (q (q (w 0xfc01e82228b13 0x1e6c11580928b1b 0x21a4000459381a2 0x16ce27b88528b5b) (w 0x1b1c22e81af116d 0xe1e1c38016835f 0x11121dfc3bf0449 0x1f8419344458712)) (q (w 0x7d405c80a905a2 0x16d612185648173 0xc9a25fc589097d 0x39422a80c700be) (w 0xa42a045b781be 0x100c1f9800c8a83 0x30e06180948b73 0x3c2198c3310df5))) (q (q (w 0x15c15945cd919e 0x5ea2eec0dd118e 0xb3a2f1c15303c6 0xc4a167c00d0f1e) (w 0xc4e1888473066e 0x19240cc817d08dd 0x1806066832682fb 0x34009801708cd)) (q (w 0x197a200c401002f 0x32432f44678c02 0x1f242be446788ce 0x1c9c05a82550bbe) (w 0xe543cb4255821a 0x18063e787ec8afb 0x1b4a301c3e70cf9 0xaf42f74605881a))))) (q (q (q (q (w 0x24cc43e46078bda 0xba43e783108c13 0x182e006898e85d3 0x11e01e80470625) (w 0x1e8c1f98013081d 0x44c22243138806 0xe261c488d88227 0x1c143dc82370f95)) (q (w 0xaf623d82bd0f6e 0x103e26584230db5 0x5a009c0130c15 0x5a222c3f9081a) (w 0xe1a305c3f5080e 0xe1400b41ff83fe 0x12d43108352870f 0xffc4c4435389b6))) (q (q (w 0x136e2018112896b 0xfd427980910765 0xc84189409189fe 0x18361ee88e487eb) (w 0x115406482b90af1 0x43405b802501ca 0xce446a42b98726 0xdf446582a28c1f)) (q (w 0xa8e26a84d30396 0x2352308c0b70e55 0xa5c2f846138f1e 0x16da30ac5e50822) (w 0x17f41f385ef016e 0x22bc2f2810104ea 0x17b430a88a30b16 0x96c45282a28b6f)))) (q (q (q (w 0x1adc30684a90976 0x131c2f8853d0842 0x9cc129834b115a 0x235405b86f28547) (w 0xf9c2f785e5021a 0x17942db82a30bfa 0x9cc48b42a387ba 0x7f414945b790ce)) (q (w 0x16de2db85790c1b 0x16dc06980d10af1 0x179408680d88b6f 0xa5a06cc5e50b6e) (w 0x17b42f282a312aa 0x3662ff85f101b2 0x4542ff853f0885 0x1b2a14bc0d90be6))) (q (q (w 0x17fc14b841f0626 0xa5e06c85f3022a 0x17cc2ff841d0be1 0xfd421f42a381b2) (w 0x14fc14b82a30be2 0x3642f981150bfe 0x45648885f081b3 0x1dfc04280410311)) (q (w 0x2020c04500ee 0x32445e40458db2 0x62606f80e508aa 0x205ac0b50001) (w 0xf8421941f983f2 0x67e0cf8892852f 0xa8e0ca853f0641 0x2190c0cd10b5)))))) (q (q (q (q (q (w 0x84c0004135826a 0x5060a080008427 0x210bc2170001 0x83400042118422) (w 0x2fe05f8000841b 0x2054c0a90001 0x13d400040c5818a 0x107e27d800087eb)) (q (w 0x221fc4f90001 0x7d4000413b8276 0x7de0fb800083eb 0x52209ec13d0001) (w 0x98400041498402 0x936126800084c3 0x222ac7f70001 0x97c00044f58fa2))) (q (q (w 0x13e62a5800084bf 0x227dc7ad0001 0x255c000454b8e12 0x99610082648b6f) (w 0x230ac20111c5 0x176c00045df8bbe 0x17462e880008bb7 0x230cc7eb0001)) (q (w 0xaac00045d58baa 0x186e37f80008557 0x2154c2a90001 0x1fc00046218dde) (w 0x18e63cf800080ff 0x2324c7890001 0x198c00041b98372 0x2f605e80008cb3)))) (q (q (q (w 0x3ca0d4c2010351 0x80443040f38402 0xf5610083d48cb7 0x6f204ac0950001) (w 0x26c00041bd8402 0xb601680008137 0xc3a013c0270001 0x125400042018402)) (q (w 0x12562608000861f 0x205cc0b90001 0x1604000425d84ba 0x30e06180008983) (w 0x220cc4190001 0x180c000425584aa 0x615e80008b03 0x15ea150c2470541))) (q (q (w 0xaf634f86270b8e 0x15ee1fb8409002d 0x14da2e3c2bd0d25 0x11ca268c53909a2) (w 0x1c5c27184e910c6 0xbac21185210996 0x138e263861688e7 0x8321c3c37f070d)) (q (w 0x1f6416e4537825a 0xb7620e8443070e 0x14b211dc23b0b69 0x14e2221c2e5124e) (w 0x132c24884250f22 0x13a427283c911b6 0x1e02212c2e50786 0xe4c414452d888e))))) (q (q (q (q (w 0x2ec32d84628b6b 0xebe1d783b109d2 0x2be46a80af0635 0xe4c43388d5064d) (w 0x7c3cc83868c07 0x164c0558546803f 0x6420b4015802a 0x5600a86028033)) (q (w 0x5600a87d90c59 0x2ba055c3930d91 0xe4c2a386bb0936 0x5400b40af8ba6) (w 0x2ae05780158156 0x23c186803d064d 0x2ac42d82e5003e 0x541c282c10a8e))) (q (q (w 0xe4c3648016802b 0x5600a83fb07de 0x7e223843f12c5 0xf645480cf0831) (w 0x1282047c1190bb5 0xce425840ab883a 0x372057c41d032a 0xfee02e8385819a)) (q (w 0xc6e05980a70635 0x171a20bc7b505a1 0xb4422a44a187ce 0x90449c869c88ab) (w 0xe3404344b1846e 0x1cc3698323063a 0x42c00480070166 0x151e1f38758871b)))) (q (q (q (w 0x174e13080b50421 0x3922edc803086d 0x2dc4764603816a 0x35606a80e08cb7) (w 0x51423181b10061 0x1a7c30b80d48063 0xac427b84e90062 0xd7c171835d042a)) (q (w 0x247c3df82c7061a 0xc600884e50726 0xbdc02483ad01c1 0xc3418a848d0726) (w 0xc400887bf058e 0xc616387f1123e 0x191206ac3550019 0x1a74287824111ce))) (q (q (w 0x441d683dd0f7e 0xce400983550402 0xe4c018891f072a 0x4a0a2c2c70fe2) (w 0x1b84188833b06aa 0x13a416384f70926 0x247c00887bf072a 0xbbc06a41b18062)) (q (w 0x35627483110c2a 0x182c19d83af0161 0xe5427284f70026 0x13dc1d785248163) (w 0x166a100c4e50816 0x80425485f11322 0x35423b80b10702 0x1efc1c982c7028a))))))) (q (q (q (q (q (q (w 0xe54008803106ce 0xe4c12e81b1123e 0xe5400940318cb6 0x12402540b1872e) (w 0x356246852c8097 0x51627e852b0ea9 0x179448d841d0bfd 0xdc2ab41b18be2)) (q (w 0x17d40ce824e8403 0x23f439584f70bda 0x104421184210d6e 0xa240da85e51152) (w 0x2dc0838857051e 0x6c42f985e90bf2 0x179c12085f10726 0x30a0cec5ff01b2))) (q (q (w 0x17c42f2841f019e 0x107c2f882b9033a 0x4542fe40c3833a 0x107416f40c38186) (w 0x16a42f884f10a76 0x44c0f78388822b 0x1424067822b0d6e 0x1794089c1190706)) (q (w 0x17bc2f687fb0be6 0x67614080c30be2 0x179401682411289 0x17dc0ce858b130e) (w 0x6c606c85e6833b 0x4542ff419d833a 0x17ca0cec19d0bfa 0x17b42f3819d02e6)))) (q (q (q (w 0xb0c2c9419d81b2 0x1804185857910f6 0x16a43ec83870c12 0x7be172848d088e) (w 0xac6007879b10f5 0xd6401083a90721 0xb2c43e8311132e 0xba419b86008043)) (q (w 0x111c15880210af2 0x7bc17287a7091a 0x17dc0ce85f10043 0x13bc27888588563) (w 0xf6406a82190f22 0xe642ff84210a06 0x11fc17281ef0562 0x111c0ce80d90be2))) (q (q (w 0xe641e140d58bee 0x35401082e50822 0x12a439f88768043 0x10fc455837709a6) (w 0x17f42f684470a8e 0x67626380c30bde 0x116c15b88ab0ec9 0x151c21f850b0952)) (q (w 0x179c0ce846d05b2 0xf9c01085ed088e 0x36406185ef0bfa 0x6ec0d4825e833b) (w 0x22ac1bb84d30952 0x3642ff84cd05be 0x35420885a9098e 0x10ac01085ed088e))))) (q (q (q (q (w 0x6ea0f7c19d09e2 0x66401684bd0352 0x1e2c26881c10cf6 0x16a42ff80d905be) (w 0x5d427880d50822 0x6740f7844708de 0x6241c7419d8856 0x119c21e807b0166)) (q (w 0x16a42ff8521021e 0x8422380d50822 0x1aba0c4c19d0be6 0x99c268419d87ce) (w 0xe120d4c42b1282 0x25ec14641c180ae 0x1054083893d06e2 0x44c2fe41ef8826))) (q (q (w 0x179406c85ff022a 0x1f0c26384d08227 0x41c0f7837104ce 0x17a42fc8413082a) (w 0xb406a84110892 0xddc06185ef0bce 0x17cc1bb819d0be6 0x3642f385e50226)) (q (w 0x17b40c484770bfe 0x44e06185ef0042 0x119c299807b0025 0x17cc23c88a9079e) (w 0x24a426380cf0352 0x179c2f281130b16 0x10442d485ff01b2 0x17b40c4847701aa)))) (q (q (q (w 0x4e2f885f70042 0x11d40af81c306c9 0xbac29084cb079e 0x2ac21c85f7088e) (w 0x17c420d82ed0bfe 0x100c1f986b7021e 0x3441e540218026 0xcf42e640ab8736)) (q (w 0xf7435740d185aa 0xddc00980d90bce 0x862f680210be6 0x240206ac01d074d) (w 0x44e00983dd0822 0x16a41be80990b15 0x4c1ee84370bca 0x17c40898021020e))) (q (q (w 0xfcc35b40998362 0x2642f980130806 0x15e416589268227 0x24c1bf86d50192) (w 0x168420183f30226 0x8404c85f30be2 0x15e2009c5a90026 0x8608780c90f6a)) (q (w 0x22142bc89310bed 0x17fa010c10f0042 0x8601080cd0de2 0x24c43da820b0af1) (w 0x105425740998bee 0x744469883104d2 0xdf421b83df1282 0x4c2fa85e9114a)))))) (q (q (q (q (q (w 0x179c2c580c30bde 0x264080810d0216 0x1d5a010c0210be6 0x9841fa852507ba) (w 0x17d42f680c30bde 0x42402940998026 0x142b7855d06a2 0x209438280a3003a)) (q (w 0x148a002c4ad08f6 0x14ec394802f0f7a 0xdc0024053880a 0x1623d837705f6) (w 0x1401bc0a50265 0x26402985f3101e 0x12a425585fd09fa 0x181c2f485a90bf2))) (q (q (w 0x17b423d80c30bde 0x17fc00985f50042 0x181c22680d90bce 0x842f6847b0186) (w 0x162f880130bea 0x5a009c3f10801 0xa5436e40218976 0x222c14f40538fae)) (q (w 0x6c1004099849e 0x12da00dc30105f6 0x21d431240a58a9a 0x178c2a0875e8187) (w 0x4fc005848f021a 0x30a066c0b300c6 0x4fc005848f056a 0x123c0dc40d9855e)))) (q (q (q (w 0x4fc27886bf0046 0x123c38c817e8213 0x13c435f80230016 0x5a089c0d9027e) (w 0x3e4075809d0a42 0x20f40fd83be813b 0x1b8c0ab855906f2 0x18d2075c48f088e)) (q (w 0x5f428080eb013a 0x1da41ee80070016 0x237c247871f0e76 0xa401182af088e) (w 0x36409f84f10d7e 0x201c23840298226 0xe94312409d88de 0x8c0be850101d6))) (q (q (w 0x1da446f86bf056e 0x2c247844709e2 0xa409f82af000e 0x36601483a48047) (w 0x2c24782b50c69 0x123c15a40eb827e 0x34207cc13f0016 0x60c033875f0532)) (q (w 0x2cc12480cd021a 0x4fc005848f00c6 0x8c15780eb0856 0x18942a380f90c3a) (w 0x8c07c8633055e 0x144411b830e8017 0xabc08480290d1e 0x2c09f801f0952))))) (q (q (q (q (w 0x188415b80d8803f 0x2672005c01f0016 0x133413d401f85ca 0xa61bd80f48047) (w 0x19e27e853b0a39 0x33608682750c4d 0x1a0a068c10d0c7d 0x2fc30d84a10b5a)) (q (w 0x189c13a84550d3a 0x34431f825d0d2a 0x366140869f01a3 0x842075c1830009) (w 0x1207ac4dd09d6 0x95406c40f9827a 0x2a40fc821281b3 0x1fe05a807e8213))) (q (q (w 0x163a089c0cf0c31 0x1208ac629094e 0xd6c040405b80b6 0x61c0f5811f011a) (w 0x1472099c05f022e 0x5fc002413d900a 0x5f6498832682bf 0x24a0bfc0cf09f1)) (q (w 0xb9c1c986eb0122 0x1d040a7816a8123 0x3ea0a7c55f0262 0x41c0a3409b8136) (w 0x60e081859a828f 0x60a0c4c0b50cdd 0x62406782d100be 0x60e05a810101ca)))) (q (q (q (w 0x236c45881ff0bd5 0x111c156866905de 0x18b43e0895909e2 0xd0a0c4c5b108ee) (w 0x110c316419d89fa 0xbc31488af0c46 0x15b20d4c33b067e 0x12ec3e081a90822)) (q (w 0xa0c14284fd0952 0x6220d4c63504ce 0x1f044ac89990016 0x131c491400b8c5a) (w 0x104420985390df6 0x10dc1b683750866 0x13f4317861f0313 0x14ec314800b07ba))) (q (q (w 0x8dc27e86ed0a4a 0x108421180168363 0x135426385390373 0x2c31384fd0352) (w 0x12a413386350506 0x225442086fa8353 0x6c20e1c107047e 0xf7c0e183f50352)) (q (w 0x187c141818907ca 0x13f4317826904d6 0xbc314800b020e 0x2e31a82670c4e) (w 0xdd413488230df5 0x41c21b828906da 0x1fa0c4c1d903a6 0x20c4002858f0216)))))))) (q (q (q (q (q (q (q (w 0x18740dd84a908a6 0x10ac06c83f504c2 0x6a618e860480ff 0x6c620683f90d35) (w 0x7520ecc469052d 0x3640c941d5883a 0x7be08588c68327 0xb3a0fcc0d90831)) (q (w 0x108c21240c18182 0x8061fa85d283ff 0x10a2088c1110521 0x44233420b89fa) (w 0xf606c803c8433 0x1a92099c0070265 0x9bc1ce424980e6 0x260048872849f))) (q (q (w 0x39a12ac10b0bb9 0x13cc09e40e784fa 0x79e0f38004827b 0x120f4c1e90009) (w 0x4d40024137826e 0x78e0f18004826b 0x120f6c1ed0009 0x1244002425f891e)) (q (w 0x5c60b8800484df 0x12034c0690009 0x18c002406f80de 0x16602c800480c7) (w 0x1209dc13b0009 0x54c002415182a2 0x55e0ab800482a7 0x1209cc1390009)))) (q (q (q (w 0x5bc002413f827e 0x5560aa800482df 0x120bdc17b0009 0x604002417982f2) (w 0x5860b18160800b 0x12620a4c1630291 0x58c24b418182c6 0x3e007883482c7)) (q (w 0x11c213dc3e11031 0x1bc188427d82ae 0x2f60fa80bc8507 0xc9a148c4f708c5) (w 0x57a14ac0630516 0x554193429780de 0xa4c27384888533 0x235a14fc917125a))) (q (q (w 0x22d2156c53908d6 0x55c3e342af82aa 0x23401d80888563 0x226031864e8077) (w 0x25ac07180cb064d 0x2342c68326811b 0xa461db8290856b 0x236046805b064d)) (q (w 0x14d20bdc13f02f5 0x43444e87bb057e 0x4dc0bc42b9819e 0xb1e1f780168587) (w 0xb2e0aa80d30445 0xe4c46488f90239 0xb3e03480e2823b 0x38c06f88f10a69))))) (q (q (q (q (w 0xfdc07442d5819e 0x3a62da86131122 0x172c07485b5104d 0xb8e05b872b0d26) (w 0x582173c2410ca9 0x7f4145821f04f2 0x1bc02e83271262 0x17606780e100ca)) (q (w 0x13b427480ad0791 0x196067899b05ca 0x582056c15712d1 0xb341d842e9858a) (w 0x33c08e42cd8812 0xbb60318992823b 0xbbe06581551259 0x97c223813f0ef5))) (q (q (w 0x266c0ab8724827f 0x1c0415742f7819e 0xbee1b983ba855f 0xc0605f813b0419) (w 0xaa214ac1570529 0x8b400242a9883e 0x662116c2230442 0x149c0fd822302a2)) (q (w 0x1d409941518aa2 0x79c03182c280eb 0x13b40fe8177064e 0xbbc0ab84e109d6) (w 0x9bc17941338562 0x139c27586e508de 0x55c0c38191099a 0x9cc09982b105de)))) (q (q (q (w 0x646063860c8267 0xac60ab825f0341 0xb2a0afc22d02bd 0x841dc422d84e6) (w 0x484105860b0842 0xf624a803c8043 0x34333833b11dd 0x86445486a70876)) (q (w 0xb7c26f802f0496 0x1074008840f0026 0x107424d893a801b 0xe3c03a824e8243) (w 0x6540578219002e 0x2be20e80110546 0x46c04481910569 0x23f4163408984e6))) (q (q (w 0x14920cac5d10766 0x2472105c3dd04a2 0x22bc2b884110ac2 0x41c1b888231116) (w 0x12f409c845c8497 0x18c193424f89e2 0x21202dc05b0547 0x140d585fb0086)) (q (w 0x21603481e901d6 0xcca075c7070495 0x9ac13481e10896 0x15a426984d70f86) (w 0x15c42a784c7123a 0xf341f284150496 0xddc0838437115e 0x1a8c32286790d12)))))) (q (q (q (q (q (w 0x152427e8509131a 0xc9a0d5c06d034e 0x32c063805b0e66 0x37c053805a8497) (w 0x1a0a125c24b01c6 0x1dc424f867301d6 0x69c08584fd0b36 0x189c12586930c7e)) (q (w 0x92e3ab862a81d7 0x192403f80f907ba 0x18a4311862506ee 0x2a404a407f931a) (w 0x13ec04640a9818e 0x2fc14c408d83ea 0x31e05480950556 0xc9c14cc13b0425))) (q (q (w 0x23406380cb01ae 0xfd403f81f50152 0x2362a481ab00ff 0x1660aa805902f1) (w 0x2a60aa80d30555 0x15c440982671239 0x22bc1b888230822 0x188c31281071116)) (q (w 0x1b40d3808d0c3a 0xb7c1af8970818f 0x10441ee86db1106 0xddc0088575086e) (w 0x17ec41540d38c76 0xcac03481e900ee 0x34c08081050b22 0x62c0c385190022)))) (q (q (q (w 0x74c41181c281a7 0xa2414682391022 0x61c2ec8267034e 0x42c03b85fa81af) (w 0xcac2cc801700d2 0xa3406b81cb1282 0x176413380d3020e 0x33c0a881870316)) (q (w 0x23428c8011018e 0x1c4436d40c780da 0x62c19588270846 0x18a40678151030e) (w 0x2340088519018e 0x18ca063c98d01d6 0x34e30e86250a8e 0x99c44585711239))) (q (q (w 0x10dc20883cd10e2 0x35e1b88377115e 0x9041f38189051d 0x69c08380d70cfe) (w 0x17844bc40d7819e 0x222c14781d910ae 0x19c43478241020e 0x5440cd81a701ae)) (q (w 0x165206bc011019e 0x7bc02080ab00b2 0x1fec2c8841103d2 0x10dc09c8101020a) (w 0xf9c4b383770c86 0x35c325863d0c76 0x4406980cf02a2 0x1a8c03680c7011a))))) (q (q (q (q (w 0x1a742a386828083 0x31c02086930c7e 0x131203fc07f0083 0x1fc30e86230186) (w 0x44c09a8638811b 0x18a2063c01102fe 0x23602080c7011a 0x1a4c34183e70bb5)) (q (w 0x23431f86270306 0x106020807f004e 0x6a03fc953062d 0x63a00dc0a30746) (w 0x127435c408d86d2 0x43c101862c818f 0x10434b847900b6 0x10141ac84408083))) (q (q (w 0x107429d81290e52 0x238415180e481a7 0x35e23c80b5021e 0x35a075c25d0d29) (w 0x4c16f40d7883a 0x4340f382a08253 0x4e629e823304b6 0x9cc26781c50e29)) (q (w 0x1d0a0bfc253124a 0x644067832700b6 0x626316810d045a 0x72c0f381e30149) (w 0x62402040a5853a 0xc9c08687328313 0x644177818f80b6 0x1060c486270082)))) (q (q (q (w 0x6263da896b0aa5 0xc9a005c00b0519 0x17405380b3055e 0x20fa020c0110082) (w 0x1fc14741ab86da 0x247413582690386 0x69c40881ab0ae2 0x70e08381ab9046)) (q (w 0x11420ecc6930d32 0xf6008841d007a 0x22fc1a7833109b1 0x1bc087860283c7) (w 0x8ce27e854a845b 0x5e2129c0c9064d 0x62210dc21b0632 0x83a0c4c06f021a))) (q (q (w 0x104316420f83da 0x12843be40418d2e 0xa8e46985988543 0x33c11884b90822) (w 0x18740e186288463 0x56428f42af8c5e 0x33c14a815e856b 0x97c223822902ae)) (q (w 0xb1e03681c28587 0xc9c1bd838d0b39 0xbac178876b088a 0x55c145867505b2) (w 0x16c45386a9094a 0xa2c11184eb0d42 0x33c4b482c30e4a 0xb2e0208157058e))))))) (q (q (q (q (q (q (w 0x13ac32185970949 0x25a416182230e4a 0x18ec3208377019e 0x10415781570596) (w 0x5dc27683be8597 0x111c278824f07b6 0x55c12f81a10ace 0x1f3c024815e82ef)) (q (w 0x111c12f81a1013a 0x76431f404982ae 0x14ec006409d8596 0x16c0878732801b) (w 0x10420e821908f2 0x93e31381a1813a 0xb2e20e80cf0f55 0xb4216fc0490081))) (q (q (w 0x43c11085ab0166 0x98c36e852309c2 0x1a7429d87d70026 0x18fc16f8695114e) (w 0x27412781570342 0x5a04ec0410022 0x1bc44881ff0e1a 0x2740d0c2e504de)) (q (w 0x7660ec824f8082 0x140d183db08c9 0x55c137806f052e 0x93c0ec863e8347) (w 0xe6c02382b283b3 0xb9400f87dd0c12 0x68c313401f8fb2 0x9bc0ec801f008f)))) (q (q (q (w 0x2760088041013a 0x27400881390c65 0x9cc0ab87148273 0x274020813903b3) (w 0x188c1f3824a8273 0x14e41e080e28497 0xa740f381710a9a 0x91c042811481c7)) (q (w 0x10412f810d07ce 0x54c25180e2810b 0x38e086846f08da 0x38c26684a30149) (w 0x92c223825f010a 0x188c4cc8377021a 0xf9c04e80410022 0x27402081d90272))) (q (q (w 0x2140ec8628810b 0x1b5a042c09d0082 0x103c00884f1088a 0x68404240a58a7a) (w 0x4cc31340858082 0x21404e80410022 0x14fc0d080ae810b 0x27404282bd01c7)) (q (w 0xd8419340858082 0x3d40fb813502de 0x80432c86490602 0x440208261016a) (w 0x13340ba409d810a 0x7dc09a83270332 0x1964324830101ea 0x3d613080b50402))))) (q (q (q (q (w 0x1040088027013a 0x92c314409d810a 0x2b60fa80ac826b 0x1c7c19f892b0419) (w 0x3e421f845d08c2 0x2b409a844704be 0x259c32140ad8a12 0x2b402041358c76)) (q (w 0x118204ec09d010a 0x111c07c843f0ea2 0x1040d0809c815b 0x74c2bf84c8813b) (w 0x12a426c84d3060a 0x4e61ee83e50376 0x4e2056c25f0159 0x1d5c3b583df04c2))) (q (q (w 0x18fc1fa86990cae 0x19cc075848506ee 0x9bc07a40eb8d3a 0x104008869d01d6) (w 0x1a52075c09d010a 0xf9c05686730eae 0x10400880eb008e 0x274349809d010a)) (q (w 0x4a2023c08501b2 0x4a204ec41d0a76 0x107429d83f50fae 0x11c04280d6815b) (w 0x21429d823281af 0x21412e40eb808e 0x4116867281eb 0x1a7407a8695010a)))) (q (q (q (w 0x602380d701d6 0x10400881770c49 0x22a023c0010d1e 0xbac17881e90102) (w 0x1e3425282790b32 0x13b4111815100b6 0x33c14584e109d6 0x13f4342801112d2)) (q (w 0x1040ab80010ffe 0x11c31280010d1e 0x1040d080010c7a 0x10541f4807e808f) (w 0x10dc1478269079a 0x41c1bb893d115e 0x2160d0867080ff 0x904329868b00fd))) (q (q (w 0x434280470c7a 0x1a0c0008041010a 0x1c5409940478002 0x189403fc27302ae) (w 0x11c00080410022 0x13840a1839e808f 0x43c13180530b5e 0x13c402940858a76)) (q (w 0x4c29d8263010a 0x11c02080110fae 0x229c34340538002 0xb2c029868f0092) (w 0x4403f81a30c7a 0x1040ab8001008e 0x1622023c0010c4a 0x87411085270282)))))) (q (q (q (q (q (w 0x10400881f502ae 0xaec1f64041808e 0x40208624808f 0x10400086828083) (w 0x9e442f86168003 0x6fc32e4041830e 0x14e111821f0a72 0x131c49782fb09a9)) (q (w 0x8e4133826b0a72 0x142440d828d047e 0x1a8a042c1dd09fa 0x14a045c06d0386) (w 0x138c26940418082 0x14e27e84a9097a 0x22c316817f0c89 0x3ae066863e81af))) (q (q (w 0x191206bc08b01ae 0x8dc095408b8116 0x37c0fd88f30ae6 0x3d608680110526) (w 0x139c33c845f0081 0x33c08682930b0e 0x18b434b86b904e6 0x1a8c06b80110116)) (q (w 0x8940e281608117 0x31a025c04b0a72 0x12c32282670c6e 0x33c27284ed0f3a) (w 0x18b420e84511152 0x12c2045c08b0002 0x99c26a896d0952 0x7741048813098e)))) (q (q (q (w 0x22c34b40c78a76 0x144c1a484b28117 0x166c19a83dd0626 0x90413582690b86) (w 0x6c41da40d78c6e 0x14f4315840f021a 0x441578259014a 0x89a052c0010116)) (q (w 0x5a40e784b3047a 0x198402787610072 0x15c42b7858301aa 0x23407f841301fa) (w 0x10dc3fd82f5034e 0x188c07ec48706ee 0x18cc31480c300da 0x45207fc001014a))) (q (q (w 0x7fc10c801700c2 0x30c07f82e51122 0x3fe04580a50c52 0xd9c22182b710ed) (w 0x10443fd84310c46 0x29431980c301fe 0x892052c08b0c52 0x6ec26f84e10912)) (q (w 0x111412880c38952 0x131c26584cd09aa 0x444b6826709a2 0x7741a584fd090e) (w 0x53c04240ff8002 0x121c1358285030a 0x21611f81dd00da 0x134426380c309a9))))) (q (q (q (q (w 0xf62061c34b09fa 0xa9c05380ed05e2 0x149c03b80fb01ee 0x45606780c304ee) (w 0xf4c0a582a701e1 0x2ac13b8077088e 0xbac26886170302 0x45422284cb08e6)) (q (w 0x2141468101028e 0x440e180ff046e 0x33c03684870116 0x774052834b09fa) (w 0x70c33a40858002 0x190a042c06d010a 0x104c15a40ff8caa 0x13c41058431011a))) (q (q (w 0x12a41bb81a70892 0x190c09888cc822b 0x9e40cd81150253 0x136426384d10c2e) (w 0x19041bb84fd0b3e 0x45426941338696 0xddc27e84c7099a 0x104c0ac857e8273)) (q (w 0x134c218808d0992 0x134413c81150416 0x69c27880530272 0xd2c320837709fa) (w 0x4cc0e781d70252 0x4243808b0022 0x2941a5863b00da 0x132c2224053810a)))) (q (q (q (w 0x2161a584d10186 0x29406786df00a5 0x94439040538116 0x131c266852909aa) (w 0x81c05081a88187 0xa9c07d411583fa 0x8940ad815d04a2 0x99c03c8445022a)) (q (w 0x206c4b68101028e 0x5743e986a08253 0x4ce153848305e2 0xeea09cc10b110d) (w 0x25f401481d10262 0xcb409981390b3a 0x1940ae82a68053 0x30c014867500ba))) (q (q (w 0x8dc11f8239088a 0x22c00881c30252 0x294067806d090e 0x14c2118421002e) (w 0xef2014c00103ba 0x16f40a2820b02b6 0x111c27884bb0862 0x13f431d80ff06ee)) (q (w 0x57418d40c38822 0x454061872d00ca 0x111413a859100f2 0x5c20880cf0c62) (w 0xc92061c4230842 0x574490818b03f6 0x1e4053831b01ee 0x9d411b85910272))))))))) (q (q (q (q (q (q (q (q (w 0x234c31884450186 0x33c000808b0022 0x108c21080170822 0xa4c270819c8187) (w 0x30c1f1864104b2 0x108c21080170052 0x33c045801100a6 0x9cc14f4029814a)) (q (w 0x33c0e1864b00a7 0x7bc0ae83268187 0x168c0c8892d01ef 0x10440e188d30c96) (w 0x22c01486a90186 0xa605280cf00da 0x18dc2a4826710e1 0x3f2061c5090502))) (q (q (w 0x33c02940fd87ce 0x18ec07e864080a7 0x33c36f80c300a6 0x7600e82068187) (w 0xdac02782db05fd 0xa9c3968675009f 0x61437d801d0066 0x51c163826b04d2)) (q (w 0x18dc40d80970202 0x121c0d382410ea6 0x57404340ff80da 0x164403c806b00ca) (w 0x47c2c241158c76 0x161c0ae80430ee2 0x4540c8892d08b2 0x10cc1b3837d0202)))) (q (q (q (w 0x33c1f387fb0862 0xa9c49080f08087 0x5740fd825700fa 0x644496829308b2) (w 0x3fc0218641021a 0x108c2108017065a 0x33c01480c30822 0x22c008806d014a)) (q (w 0x1ec00b40298002 0x10e1e780cf0a66 0x14fc08d82dd015d 0x2be0218632814b) (w 0x191a061c8b30b1d 0x139427680ff855a 0x99c08080c31152 0x107431b881b0b86))) (q (q (w 0x7a057c0af0482 0x7e3158623091a 0x1872057c0af0001 0x86405280af0086) (w 0xa420e808b001a 0x1a640e180ea801b 0x12da014c00d0d26 0x1e0c2a681cb06ce)) (q (w 0x20403980750256 0x236c1a082d10946 0x166c24680f50ace 0x9cc07e84a70ce6) (w 0x4341f386990022 0x18fc1508695088e 0x424386930a8e 0x22c014869d0c4e))))) (q (q (q (q (w 0x12ec0334029801a 0x158c2e1404389e2 0x28c02a855503a2 0xc7c328816b006a) (w 0x1a5409880370eda 0x121c06381d50086 0x14ec0ee86990cae 0x415e863f0026)) (q (w 0x1e404340138fae 0xe2c06b806b03aa 0xd24019804f0ce6 0x166c0f184b3003a) (w 0x25c1358269030a 0x1d4c08782870b86 0x77434c8657090e 0x22c009869d0482))) (q (q (w 0x401482bd0c7e 0x2c40d400d801a 0x2e31481dd020e 0x7d40c180cf0005) (w 0x40ee800b0007 0x64c0068027001a 0x18400b400b801a 0xb9410c81ff1122)) (q (w 0x208c13584b28027 0x10cc21b834d0a16 0x213c42381dd051a 0x4083801d87ce) (w 0x2fc15940298016 0x22a402e884d058a 0x3406c8644806b 0xd409a40298052)))) (q (q (q (w 0x164201ac0d9005a 0xddc1be863b0026 0x3406c801d086e 0xa400583e70002) (w 0x41c01a861c8027 0x2c00680d90022 0x5f2009c0130052 0x164417283fb00c2)) (q (w 0x252c05081070c76 0x4043fd843106fa 0x10441f380d910ca 0x3401480130372) (w 0x8c298400b8016 0x4e27381f710b2 0x19040ee80030c51 0x4006800b01b2))) (q (q (w 0xbc37b80d28017 0x36430e8027015a 0xf4316401d807a 0x14e2011c00d0016) (w 0xf4c2658505045e 0x107404d80f10b72 0x5a003c073000e 0x9e27285030f2a)) (q (w 0x93426681c70a71 0x107402f8073000e 0x1ec01380bf08f2 0x7c21f8244800f) (w 0x90c0f184ab0e96 0x121c0e885c310ae 0x77400e806d034e 0x40c01180110002)))))) (q (q (q (q (q (w 0x2c01e80d90c3a 0x44003858f001a 0x8c10c800d007a 0x2c087800b083a) (w 0x1f74272804a800f 0x1a72005c41d0fde 0x2e42c0821107ea 0xa3c01682370d2a)) (q (w 0x3440ee81830d2e 0x121c006862703ea 0x7600080070d26 0x534260853702c9) (w 0x7d410b821d0196 0x206c146823704ce 0x189c0c181dd090e 0x3400082bd0c7e))) (q (q (w 0x1a12003c007003a 0x36000800708ae 0x19200ec0070d11 0x19c42cc893101ee) (w 0x21420888af11a6 0x7743428267050a 0x8dc0008007090e 0x7448480cf001a)) (q (w 0x1c34781dd0d0a 0x3600386250002 0xa00ec5e10131 0x40ee881b0482) (w 0x1a14312800d020e 0x14c0204003800e 0x33c14984e704e6 0x15cc3fc8326801b)))) (q (q (q (w 0x404151807903de 0x3420881b9115e 0xa4c0fd82310ce2 0x440c88715019e) (w 0x1c342800704e6 0x1c31280030c7a 0x1ca4388809c8007 0x99c07f800a803f)) (q (w 0x13b400f868f0c6e 0x22a431e84e509be 0x4401e80cf001a 0x40038625083a) (w 0x600386830006 0x192a001c0cf042d 0x143a003c63304e6 0x6d400e400b847a))) (q (q (w 0x24f4134828f033e 0x94a006c241020e 0x761e2890711a2 0x22bc21b841107ba) (w 0x1874311810706ee 0x152427983930c52 0xd4c00e401f8002 0x10dc45783dd0822)) (q (w 0x41c1bb80010726 0x7c314861d0c46 0x6e4048844e803b 0x1c0200fc0110dd6) (w 0x184400b402383e2 0x16d400f85490a32 0x245200ec001003a 0x740008127019e))))) (q (q (q (q (w 0x9e48d8000803f 0x1bc0c68023078d 0x7400f8393019e 0x18aa00ec0010022) (w 0x11e410a83270606 0x441c9849b0f6e 0x82431980010482 0x246c000844f06be)) (q (w 0xe4c09086450002 0x114000401f8002 0x16240fa82988047 0x7400f80228053) (w 0xf14064818e803f 0x8e0008393046a 0x62400e401f803e 0x5600f8001002a))) (q (q (w 0x86447f860b11a1 0x5400fc4f30726 0x3430e402d8002 0x187c0368633005f) (w 0x5442486290c46 0x8e011802d0002 0x18cc30e874b1125 0x38c28b8219027e)) (q (w 0x8c00a83930936 0x8e000891b0002 0x864009813b0b6d 0x8c00a801f0a92) (w 0x4e01180d90002 0xaac19380c50051 0x107c0ab80a90516 0x113c3ca81948053)))) (q (q (q (w 0x4420f83930936 0x5401180290026 0x1c4c04940138002 0x16d430980e90e02) (w 0xbc31140158022 0xf0a011c61f00da 0x20ec3154015802a 0x7c3198029890e)) (q (w 0x4c10c80bb0606 0x246c00fc0010c5a 0xadc3b2402d8002 0x422784f505b2) (w 0x188c01680130916 0xe4c00a40139236 0xa34135823a802b 0xc5c2b881cd051e))) (q (q (w 0x178413d88571116 0x400a8012805b 0x112009c0270c52 0x246c0008013003e) (w 0x8409e40138002 0x18a40b9861c802b 0x7e009841d0822 0x52010c0b70271)) (q (w 0xe4c27e84070a7a 0x2ec19340158022 0x1a408b81f101ca 0x1aa411a88a30b46) (w 0x1044000801f002a 0x108c2108017083a 0x55c111401f8026 0x514013c0cf023a))))))) (q (q (q (q (q (q (w 0x5c00084f3080e 0xbe400984230842 0x10440b9402f8022 0xbc009841d0d52) (w 0x26042d94035803e 0xd40038026806f 0xbe4000801f005e 0x1c0118628800f)) (q (w 0x1e009841d05f2 0x8d401280c104a5 0x108c2108001003f 0x1e00380238026) (w 0x55c176828b097d 0x41c9801d019e 0x9a012c013083a 0xbe4000802504e6))) (q (q (w 0xa9447e4007800e 0x1c012c41f0726 0x4c2118421002e 0x48c00940078002) (w 0x41c488864a804f 0x190a013c001004e 0x41c41d80b7059a 0x10440008027115e)) (q (w 0x4c2118421002e 0x401280070916 0x4c2118421002e 0x8dc32a86b0804f) (w 0x15ec05b8021006e 0x104400a88a30b46 0x42118421002e 0x8600380270026)))) (q (q (q (w 0x15ec05b80370051 0x4c21084230572 0x40108007004e 0x108c2108017004a) (w 0x1aa2010c0010026 0x175a013c2411222 0x20ec350802989ee 0x941c980150d52)) (q (w 0x42118421002e 0x107401080070916 0xdc350402f8026 0x9c2bd80b70caa) (w 0x4012802f0c82 0x1c2118421002e 0x1e009841d0042 0x13cc47e88d10a0d))) (q (q (w 0xe4c0d0827f0cfe 0x9ac2b288168043 0x90442b819f0512 0x184431d402784f6) (w 0xf7401083d5004e 0x400e8433086a 0x108400b841d0822 0x69c00380130846)) (q (w 0x2444308867e803b 0x108c21080170002 0x72010c0070026 0xb9c33b401d8046) (w 0x108400b80b7059a 0x400380130846 0x184401080070c76 0x4c2118421002e))))) (q (q (q (q (w 0x183c19340218002 0xe4c13f89310886 0x8400e40238582 0x19fc01186b88043) (w 0x5c0108015000e 0x400984230842 0x1ecc0148676802b 0x108c21080170726)) (q (w 0x184400380010026 0x4c2118421002e 0x5600e80150002 0x7c30881070c75) (w 0x108400b8001002a 0x9400380130846 0x108c21080170002 0xb8c33a40158026))) (q (q (w 0x4c20e8001000e 0x6ac3484007802a 0x1d14003864d000e 0x1acc23e82708027) (w 0x6c4a387050e2a 0x222c06785a70796 0xe6419186910c6a 0x13fc1bb843707ba)) (q (w 0x1b14208825b0022 0x1d140098007115e 0x10dc1f38690802b 0x1c00a8377003b) (w 0x16c43f8178802b 0x25a414581e709c2 0x18d4067815708b2 0x1b1427f844504b6)))) (q (q (q (w 0x4c0088323000e 0x1c00e4013802a 0x4e0d3801306ee 0x5605380b30b75) (w 0x16c17f82d90155 0x1c35d401d809a 0x19ac1618634803f 0xf942b7856b03c2)) (q (w 0xddc4578437079a 0x11d2010c0070d82 0x1c9427583cb06c6 0xbac067815712d2) (w 0x1c01086908047 0x5c1a481a7003e 0x1c34040138026 0x25a2009c0130043))) (q (q (w 0x12ec0aa852509ce 0x36c359831b09e2 0x18d4067801d0e0a 0x193400d810d04b6) (w 0x1b0444581c30b4e 0x10dc1f386c507ba 0x1044008800706ee 0x4c0038691115e)) (q (w 0x4e0038681034e 0x354019801501b5 0x6e36084130ade 0x6a012c0cf01b5) (w 0x33c00e80250756 0x69c20880070c6a 0x10bc2168101011a 0x3c270829a8037)))))) (q (q (q (q (q (w 0x16403b81ad12d2 0x7b4138826d02aa 0x18d4008825b041e 0x4942e480db002a) (w 0x40408285a500d2 0xf9c362825b07ba 0xddc21880070c9a 0x1a04009801b020e)) (q (w 0x3e0038691000e 0x26644c682c30f99 0x70c326400f801e 0x1d1c0d94013800e) (w 0x11640f584bd00ee 0x1694067801304b6 0x1c34084f1048a 0x7f428a40158022))) (q (q (w 0x1dc2dd80fb0736 0x116408881ef0382 0x54050801304b6 0x169422380cf0216) (w 0x1c34084f1048a 0x1c31a806d0022 0x3c07e86c48027 0x56003868100da)) (q (w 0x5400984830d65 0x7c00780070d02 0x56085872c8027 0x1a4200dc119059d) (w 0x19b40bd401d8b9e 0xa2c23782eb064e 0x111c0ab827d0452 0x8ac00b402584be)))) (q (q (q (w 0x442a640278daa 0xbe00880928053 0x1162019c011106d 0x4408840358022) (w 0xf60088254806f 0x86a020c0110e01 0x4403f40438022 0x38401581788023)) (q (w 0xae02d81f305e2 0x1161e8839b0079 0x111c0ab825f08dd 0x13e26582e08097) (w 0x1dc3bf803b0101 0x3ec0798265034a 0x4e00986908077 0x189c029c0070c69))) (q (q (w 0x1aec003869680ab 0x1b14003869c80b3 0x1934003863e80bb 0x1a4c00386aa80bf) (w 0x1acc003869480c3 0x19e000869e80cb 0x1a42010c0210ce5 0x12a414840698002)) (q (w 0xca428683dd025a 0xa54101400b8016 0x3bc34e406b857e 0x1a7c0008695114e) (w 0x22431340738d26 0x1a7c00080730c7e 0xac11140738d26 0xa2c00d8969116a))))) (q (q (q (q (w 0x6e0038157019e 0x18d400d811b00d5 0x1cc00dc00700b2 0xbc409b83268057) (w 0x16c0f383eb02f2 0xa2c01a84eb0392 0xbdc01189690e2a 0x8e0038157019e)) (q (w 0x189a015c02b00c1 0x1a7c00080310092 0x18400d802b0d2e 0x257448780048037) (w 0x12c158872f06be 0x124223825f02ae 0xae4538064800b 0xc8414182c902f9))) (q (q (w 0x235201ac26f05ca 0x57c02782d10c16 0x189c34e81570d3e 0x1bc137802b006a) (w 0x360d3800c8057 0x10d421b8413008d 0x69c00681071116 0x1f341d0837700ca)) (q (w 0x36036802b0042 0xc402a82c30009 0x8a002c01b001a 0x17c008869f004a) (w 0x19c002c00500aa 0x3c17b8054801b 0x1600d8005001a 0x1a5a006c2490719)))) (q (q (q (w 0x16002801f000a 0xf5c46a809f0081 0x3e48d84270aee 0x174007802d0041) (w 0xe4c464878511f2 0x1b40678005034e 0x3e00386ab020e 0x69c21a832f06dd)) (q (w 0xcb40174011820e 0x10541e4893f0ae2 0x158c41180110822 0xa3c1358269047e) (w 0x542d281db051a 0x69c00780130d22 0x41c03680cf000a 0x1a42007c0070d56))) (q (q (w 0x1aac03680b70386 0x14c02f800f000e 0xe0c09c8016801f 0x25840324011821e) (w 0xd143cd8149060e 0x14013852f00fa 0x43c06780dd009a 0x841bd80828027)) (q (w 0x1c42d281030026 0x23d407d80110fc6 0x8dc120805d080a 0x1341158007000a) (w 0x4e08780cf01ba 0x1400a85c30b49 0x1540678013000e 0x146c1a34015801e)))))))) (q (q (q (q (q (w 0xb64008803b05fa 0x1e6c3d1807909b6 0x15c1e78019002e 0x16942e281ef008a) (w 0x4c00a80210b86 0x1341158007000a 0x43c02a80cf01ba 0xb5402a4011801e)) (q (w 0x44059800f021e 0x12007c0070c9a 0x14c15c800f090e 0x115a008c627001f) (w 0x114c25481bb046e 0x334018867306ee 0x1a7c07584f30816 0x3c34980050d3a))) (q (q (w 0x4c411b82048027 0x42c00986950986 0x2dc205878d0b36 0x3ac27e869309e6) (w 0x3c34e86830d3e 0x9e40194013800a 0xb5c01f82250d3e 0x2427682d1064e)) (q (w 0xc2425a87850afa 0x13cc008810f016e 0x3c341869d07fa 0xe8403340098026) (w 0x19ca004c00f0012 0x1a6400281a7005a 0x37a009c107001e 0x5605b810d082e)))) (q (q (q (w 0x229c34a80310025 0x4e00786930012 0x7941ee8029096d 0x1d4006838d0396) (w 0x9cc2e080db05a2 0x142401b85430322 0xddc08680b70012 0x1a4c00880150ce6)) (q (w 0x2c0cb400d801e 0xadc34a81b70072 0x2154435855b02d2 0x166c0ef80511086) (w 0x19cc1bb812f001a 0x2dc009863f002a 0x2434c8011000a 0x3c033800f0d26))) (q (q (w 0x3b40b181ae8017 0x6f42a2818b0296 0x2c42df803d0e92 0x12d42be82d109d2) (w 0x13dc1ab82d30766 0xffc45386950062 0x142400280b70612 0x171c31f810f0012)) (q (w 0x3c008800b0856 0x14243800f00ce 0x2606782a8800b 0x362005c00504b9) (w 0xa94004400d800a 0x2c0038055000a 0x1406c805e8013 0x460028212801f))))) (q (q (q (q (w 0x312009c0050549 0x1420f4015800a 0x66002843e802f 0x177a00dc00503e9) (w 0x142ea401f800a 0x8e002816c8043 0xaaa012c0050129 0x140fc4027800a)) (q (w 0xae00280b48053 0x3e2016c005011d 0x1409d402f800a 0xce00281828063) (w 0x42201ac0050225 0x1405e4037800a 0xee00283008073 0xa01ec0050151))) (q (q (w 0x431a4003800a 0xdc19340058012 0x1401780190042 0x260058005007a) (w 0xcc14682670005 0x2c00481dd000a 0xc40084005801e 0x9a004c017002a)) (q (w 0x2e01a86df05d2 0xa40e080e7064d 0x33c015810b03de 0xc9a008c0350006) (w 0xc4021401582ce 0x4c16880248033 0x400d80170012 0x6401d40098d76)))) (q (q (q (w 0x88410e82d100c6 0xa0400d800902ae 0x34326400980aa 0x2431f40138012) (w 0x1e0068013000e 0x77414782370071 0x1a402a80070066 0x3e1d08009801e)) (q (w 0x104421980230039 0x15401980cf0016 0x152005c007001e 0x19ac42185a50022) (w 0x1934030800b0d02 0x24359848100ce 0x160028007001e 0x464016801f0029))) (q (w 0x9c13389030b4a 0x15401980cf0006 0x1c00280670c9a 0x340078001001e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h56 h59 h60 h64 h76 h78 h92 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1288,Z2369,(R Z4034 u27 27)⟩,⟨(R (R Z352 u69 69) u79 79),Z1606,(R u60 Z2662 60),(R Z4113 u63 63)⟩,⟨Z777,(R (R Z1844 u44 44) u164 164),(R u121 Z3138 121),Z777⟩,⟨(R Z1040 u92 92),Z2044,Z3823,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1391 u92 92) u123 123),Z2420,(R Z4052 u27 27)⟩,⟨Z459,(R Z1655 u92 92),(R u101 (R u85 Z2736 85) 101),Z4133⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),Z3207,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1085 21),Z2117,Z3913,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1513,Z2485,Z4070⟩,⟨(R u78 Z503 78),Z1749,Z2799,(R Z4160 u63 63)⟩,⟨Z926,(R u101 Z1938 101),Z3306,Z926⟩,⟨(R u85 Z1166 85),Z2214,Z3995,(R u85 Z1166 85)⟩⟩,⟨⟨Z180,(R u78 Z1545 78),Z2591,Z4088⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1797,(R u121 Z2934 121),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z985,(R u101 Z1997 101),Z3521,Z985⟩,⟨(R u56 Z1202 56),Z2332,(R Z4016 u63 63),(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R u78 Z2373 78),Z4038⟩,⟨Z403,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u56 Z2666 56),(R Z4117 u51 51)⟩,⟨Z797,Z1854,Z3158,Z797⟩,⟨(R u85 Z1061 85),Z2052,Z3899,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1475 85),(R Z2434 u79 79),(R Z4056 u27 27)⟩,⟨(R u76 Z488 76),Z1659,Z2753,Z4139⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1901 101),Z3245,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1107 85),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3982,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u78 Z1529 78),Z2541,Z4074⟩,⟨(R u76 Z542 76),Z1753,(R (R Z2832 u51 51) u63 63),(R u76 Z542 76)⟩,⟨Z930,Z1958,(R (R Z3316 u120 120) u124 124),Z930⟩,⟨(R u85 Z1170 85),(R (R Z2221 u108 108) u123 123),Z3999,(R u85 Z1170 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u15 Z1556 15),Z2630,Z4099⟩,⟨(R u78 Z651 78),Z1801,(R u121 Z2942 121),(R u78 Z651 78)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2016,Z3644,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1220,Z2343,Z4020,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1337 u92 92),Z2382,Z4042⟩,⟨(R u65 Z437 65),Z1634,Z2683,(R Z4123 u63 63)⟩,⟨(R u78 Z817 78),(R Z1868 u108 108),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u78 Z817 78)⟩,⟨(R u85 Z1066 85),(R Z2061 u120 120),Z3903,(R u85 Z1066 85)⟩⟩,⟨⟨Z87,(R u85 Z1488 85),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4060 u27 27)⟩,⟨Z495,(R u101 (R u65 Z1698 65) 101),(R u56 Z2767 56),Z4146⟩,⟨Z898,(R u37 Z1908 37),(R Z3258 u123 123),Z898⟩,⟨(R u85 Z1112 85),(R Z2165 u108 108),(R Z3986 u27 27),(R u85 Z1112 85)⟩⟩,⟨⟨Z160,(R u78 Z1536 78),(R (R (R Z2565 u49 49) u58 58) u178 178),Z4080⟩,⟨Z554,Z1757,(R Z2856 u120 120),Z554⟩,⟨Z967,(R u37 Z1969 37),Z3321,Z967⟩,⟨Z1190,(R u101 Z2307 101),(R Z4003 u51 51),Z1190⟩⟩,⟨⟨Z247,Z1584,(R Z2644 u123 123),Z4103⟩,⟨(R u78 Z718 78),Z1811,(R u121 Z2977 121),(R u78 Z718 78)⟩,⟨Z1021,Z2022,Z3666,Z1021⟩,⟨(R Z1231 u120 120),Z2358,(R Z4024 u43 43),(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1381,Z2411,Z4048⟩,⟨(R u65 Z446 65),Z1647,(R (R Z2699 u120 120) u124 124),(R Z4127 u43 43)⟩,⟨(R u76 Z821 76),(R u101 Z1889 101),Z3197,(R u76 Z821 76)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2102 121),Z3907,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1501,Z2475,Z4066⟩,⟨(R u76 Z499 76),Z1723,Z2778,(R Z4152 u51 51)⟩,⟨Z922,(R u101 Z1933 101),(R Z3263 u123 123),Z922⟩,⟨(R u85 Z1156 85),(R Z2169 u108 108),Z3991,(R u85 Z1156 85)⟩⟩,⟨⟨Z173,Z1541,Z2587,(R Z4084 u43 43)⟩,⟨(R u76 Z593 76),Z1765,(R (R (R u56 Z2885 56) u64 64) u184 184),(R u76 Z593 76)⟩,⟨Z972,(R u101 Z1987 101),Z3328,Z972⟩,⟨(R u56 Z1197 56),(R u101 Z2320 101),Z4008,(R u56 Z1197 56)⟩⟩,⟨⟨(R u78 Z288 78),Z1597,(R u60 (R u56 Z2658 56) 60),(R Z4107 u51 51)⟩,⟨(R u78 Z722 78),Z1818,(R u121 Z2981 121),(R u78 Z722 78)⟩,⟨(R Z1036 u92 92),Z2029,Z3756,(R Z1036 u92 92)⟩,⟨(R u121 Z1271 121),(R u78 Z2365 78),Z4028,(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1305,(R u78 Z2370 78),Z4035⟩,⟨(R Z379 u136 136),Z1608,Z2663,(R Z4114 u43 43)⟩,⟨(R u15 Z785 15),Z1845,(R u121 Z3143 121),(R u15 Z785 15)⟩,⟨(R Z1041 u92 92),Z2046,Z3824,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1392 u92 92) u123 123),Z2425,(R Z4053 u27 27)⟩,⟨Z469,Z1656,(R u101 (R u85 Z2742 85) 101),(R Z4134 u51 51)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1895 101),Z3208,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1103 85),Z2135,Z3916,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1515,(R Z2486 u108 108),Z4071⟩,⟨(R u78 Z504 78),Z1750,(R Z2802 u120 120),(R Z4161 u63 63)⟩,⟨Z927,(R u101 Z1939 101),(R (R Z3311 u120 120) u124 124),Z927⟩,⟨(R u85 Z1167 85),(R (R Z2217 u108 108) u123 123),Z3996,(R u85 Z1167 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u78 Z1546 78),Z2592,(R Z4089 u51 51)⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1798,(R u121 Z2939 121),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨Z989,(R u101 Z1998 101),Z3524,Z989⟩,⟨Z1213,Z2335,Z4017,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1313 u25 25) u58 58) u154 154),(R u78 Z2374 78),Z4039⟩,⟨Z404,(R (R Z1630 u64 64) u160 160),(R u60 Z2667 60),Z4118⟩,⟨(R u78 (R u76 Z814 76) 78),(R Z1865 u108 108),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u78 (R u76 Z814 76) 78)⟩,⟨(R u85 Z1062 85),Z2055,Z3900,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1481 85),Z2435,(R Z4057 u27 27)⟩,⟨(R u76 Z489 76),(R u37 (R u1 Z1666 1) 37),(R u56 Z2764 56),(R Z4140 u63 63)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R Z1904 u69 69) 101),Z3247,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1108 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3983,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1530,Z2560,Z4077⟩,⟨(R u76 Z546 76),Z1754,Z2849,(R u76 Z546 76)⟩,⟨Z932,(R u37 Z1959 37),Z3317,Z932⟩,⟨Z1182,(R Z2222 u123 123),Z4000,Z1182⟩⟩,⟨⟨(R u76 Z185 76),(R u15 Z1561 15),Z2639,Z4100⟩,⟨(R u78 Z654 78),Z1808,(R u121 Z2943 121),(R u78 Z654 78)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u56 Z2017 56),Z3645,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1222,Z2346,Z4021,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1338 u92 92),(R u15 Z2386 15),(R Z4043 u51 51)⟩,⟨(R u65 Z440 65),Z1636,Z2689,(R Z4124 u43 43)⟩,⟨(R u78 Z818 78),(R Z1869 u108 108),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u78 Z818 78)⟩,⟨(R u85 Z1068 85),(R u121 Z2093 121),Z3904,(R u85 Z1068 85)⟩⟩,⟨⟨Z88,(R u85 Z1490 85),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4063 u27 27)⟩,⟨(R u78 (R u76 Z496 76) 78),(R u101 (R u65 Z1703 65) 101),(R u56 Z2768 56),(R Z4147 u63 63)⟩,⟨Z903,(R u37 Z1911 37),(R Z3259 u123 123),Z903⟩,⟨Z1128,(R Z2166 u108 108),Z3987,Z1128⟩⟩,⟨⟨(R Z162 u12 12),Z1537,(R (R Z2567 u58 58) u178 178),Z4081⟩,⟨Z558,Z1758,(R (R (R u56 Z2880 56) u64 64) u184 184),Z558⟩,⟨Z969,(R u37 Z1970 37),Z3322,Z969⟩,⟨(R u56 Z1191 56),(R u101 Z2311 101),(R Z4004 u51 51),(R u56 Z1191 56)⟩⟩,⟨⟨(R u78 Z284 78),Z1586,(R Z2645 u123 123),(R Z4104 u43 43)⟩,⟨(R u78 Z719 78),Z1813,(R u121 Z2978 121),(R u78 Z719 78)⟩,⟨Z1022,(R u56 Z2023 56),Z3668,Z1022⟩,⟨(R Z1232 u120 120),(R u78 Z2359 78),Z4025,(R Z1232 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1384,Z2413,(R Z4049 u63 63)⟩,⟨(R u65 Z447 65),Z1652,Z2700,(R Z4128 u43 43)⟩,⟨(R u76 Z822 76),(R u101 Z1890 101),Z3199,(R u76 Z822 76)⟩,⟨Z1076,(R u121 Z2106 121),(R Z3908 u43 43),Z1076⟩⟩,⟨⟨(R u65 Z115 65),Z1504,(R Z2482 u108 108),Z4067⟩,⟨(R u76 Z500 76),Z1724,Z2796,(R (R Z4153 u51 51) u63 63)⟩,⟨Z923,(R u101 Z1934 101),Z3293,Z923⟩,⟨(R u85 Z1157 85),Z2207,Z3992,(R u85 Z1157 85)⟩⟩,⟨⟨(R u76 Z175 76),(R u78 Z1542 78),Z2588,Z4085⟩,⟨(R (R u76 Z612 76) u92 92),Z1772,(R u121 Z2931 121),(R (R u76 Z612 76) u92 92)⟩,⟨Z980,(R u101 Z1988 101),Z3351,Z980⟩,⟨Z1199,Z2325,Z4013,Z1199⟩⟩,⟨⟨(R u78 Z291 78),(R Z1600 u79 79),(R u56 Z2659 56),Z4108⟩,⟨(R u78 Z723 78),(R (R Z1839 u44 44) u164 164),(R u121 Z2982 121),(R u78 Z723 78)⟩,⟨(R Z1037 u92 92),(R u56 Z2030 56),Z3816,(R Z1037 u92 92)⟩,⟨(R u121 Z1274 121),Z2366,Z4029,(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R u78 Z2371 78),Z4036⟩,⟨Z400,Z1609,(R u60 (R u56 Z2664 56) 60),Z4115⟩,⟨(R u15 Z786 15),Z1847,(R u121 Z3144 121),(R u15 Z786 15)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2048,Z3854,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1393 u123 123),(R Z2430 u79 79),(R Z4054 u27 27)⟩,⟨Z479,(R Z1657 u92 92),(R u101 (R u85 Z2745 85) 101),Z4135⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1896 101),Z3209,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1104 85),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R Z3917 u63 63),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1518,(R Z2487 u108 108),(R Z4072 u51 51)⟩,⟨Z505,Z1751,(R Z2803 u120 120),(R Z4167 u63 63)⟩,⟨Z928,(R u101 Z1941 101),(R (R Z3312 u120 120) u124 124),Z928⟩,⟨(R u85 Z1168 85),(R (R Z2219 u108 108) u123 123),(R Z3997 u43 43),(R u85 Z1168 85)⟩⟩,⟨⟨(R u76 Z182 76),Z1548,Z2593,Z4092⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1799,(R u121 Z2940 121),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2009,Z3525,(R (R Z1011 u28 28) u148 148)⟩,⟨Z1216,Z2340,(R Z4018 u27 27),Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1335 u92 92),(R u78 Z2375 78),(R Z4040 u43 43)⟩,⟨Z405,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2676,Z4119⟩,⟨(R u78 (R u76 Z815 76) 78),(R Z1866 u108 108),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u78 (R u76 Z815 76) 78)⟩,⟨(R u85 Z1064 85),(R Z2058 u120 120),Z3901,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1482 85),Z2439,(R (R Z4058 u27 27) u51 51)⟩,⟨(R u78 Z491 78),(R u37 (R u1 Z1672 1) 37),(R u56 Z2765 56),Z4142⟩,⟨Z883,Z1905,Z3252,Z883⟩,⟨(R u85 Z1109 85),Z2150,Z3984,(R u85 Z1109 85)⟩⟩,⟨⟨Z141,(R u78 Z1532 78),(R (R (R Z2562 u49 49) u58 58) u178 178),(R Z4078 u63 63)⟩,⟨(R u76 Z547 76),Z1755,Z2850,(R u76 Z547 76)⟩,⟨Z936,(R u37 Z1960 37),Z3318,Z936⟩,⟨Z1187,(R u37 Z2278 37),Z4001,Z1187⟩⟩,⟨⟨Z186,Z1580,(R Z2641 u123 123),(R Z4101 u63 63)⟩,⟨(R (R Z670 u69 69) u79 79),Z1809,(R u121 Z2944 121),(R (R Z670 u69 69) u79 79)⟩,⟨Z1016,(R u56 Z2019 56),Z3663,Z1016⟩,⟨Z1225,(R Z2354 u14 14),Z4022,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1339,(R u15 Z2391 15),Z4044⟩,⟨(R u65 Z441 65),Z1642,(R (R Z2695 u120 120) u124 124),(R Z4125 u43 43)⟩,⟨(R u78 Z819 78),(R Z1870 u108 108),Z3187,(R u78 Z819 78)⟩,⟨(R u85 Z1069 85),(R u121 Z2096 121),Z3905,(R u85 Z1069 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1493 85),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z4064 u27 27) u63 63)⟩,⟨(R u78 (R u76 Z497 76) 78),(R u101 (R u65 Z1704 65) 101),Z2770,(R Z4148 u51 51)⟩,⟨Z920,(R u37 Z1913 37),(R Z3260 u123 123),Z920⟩,⟨(R u21 Z1131 21),(R Z2167 u108 108),Z3988,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z163 u12 12),(R u78 Z1538 78),Z2583,Z4082⟩,⟨(R Z564 u79 79),Z1760,(R (R (R u56 Z2881 56) u64 64) u184 184),(R Z564 u79 79)⟩,⟨Z970,(R u101 Z1985 101),Z3325,Z970⟩,⟨Z1193,(R u101 Z2313 101),Z4006,Z1193⟩⟩,⟨⟨Z285,Z1588,(R Z2646 u123 123),Z4105⟩,⟨(R u78 Z720 78),Z1814,(R u121 Z2979 121),(R u78 Z720 78)⟩,⟨Z1028,(R u56 Z2025 56),Z3670,Z1028⟩,⟨(R u121 Z1265 121),Z2361,Z4026,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1389 u92 92) u123 123),Z2414,(R Z4050 u27 27)⟩,⟨(R u65 Z450 65),(R Z1653 u92 92),(R u37 (R u21 Z2710 21) 37),(R Z4131 u43 43)⟩,⟨Z823,(R u101 Z1891 101),Z3205,Z823⟩,⟨(R u21 Z1078 21),(R u121 Z2109 121),Z3909,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1507,(R Z2483 u108 108),Z4068⟩,⟨(R u76 Z501 76),Z1726,Z2797,Z4158⟩,⟨Z924,(R u101 Z1936 101),Z3294,Z924⟩,⟨(R u85 Z1158 85),Z2209,Z3993,(R u85 Z1158 85)⟩⟩,⟨⟨(R u76 Z176 76),(R u78 Z1543 78),Z2589,Z4086⟩,⟨(R (R u76 Z613 76) u108 108),(R (R Z1791 u43 43) u51 51),(R u121 Z2932 121),(R (R u76 Z613 76) u108 108)⟩,⟨Z982,(R u101 Z1995 101),Z3352,Z982⟩,⟨(R u56 Z1200 56),Z2329,Z4014,(R u56 Z1200 56)⟩⟩,⟨⟨(R u78 Z293 78),Z1601,(R u56 Z2660 56),Z4109⟩,⟨(R u15 Z728 15),(R (R Z1842 u44 44) u164 164),(R u121 Z3132 121),(R u15 Z728 15)⟩,⟨Z1038,(R u56 Z2031 56),Z3817,Z1038⟩,⟨(R u121 Z1277 121),Z2367,Z4032,(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z2372,Z4037⟩,⟨Z401,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u60 (R u56 Z2665 56) 60),Z4116⟩,⟨(R u15 Z787 15),Z1848,(R u121 Z3150 121),(R u15 Z787 15)⟩,⟨(R u85 Z1060 85),Z2050,Z3868,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1470 u25 25) u61 61) u157 157),(R Z2432 u79 79),(R (R Z4055 u27 27) u43 43)⟩,⟨(R u78 (R u76 Z486 76) 78),(R Z1658 u92 92),(R u101 (R u85 Z2746 85) 101),Z4136⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1898 101),Z3210,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1106 85),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3981,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1527,(R u121 Z2516 121),Z4073⟩,⟨(R u76 Z541 76),Z1752,Z2806,(R u76 Z541 76)⟩,⟨Z929,Z1957,(R (R Z3315 u120 120) u124 124),Z929⟩,⟨(R u85 Z1169 85),(R (R Z2220 u108 108) u123 123),(R Z3998 u43 43),(R u85 Z1169 85)⟩⟩,⟨⟨Z183,Z1553,Z2626,Z4094⟩,⟨(R u78 Z650 78),Z1800,(R u121 Z2941 121),(R u78 Z650 78)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2011,Z3633,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1219,Z2341,Z4019,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1336 u92 92),Z2376,Z4041⟩,⟨(R u65 Z434 65),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2677,Z4122⟩,⟨(R u78 (R u76 Z816 76) 78),Z1867,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u78 (R u76 Z816 76) 78)⟩,⟨(R u85 Z1065 85),(R Z2060 u120 120),(R Z3902 u27 27),(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1487 85),Z2444,(R Z4059 u27 27)⟩,⟨(R u78 Z492 78),(R u101 (R u65 Z1692 65) 101),(R u56 Z2766 56),Z4143⟩,⟨Z894,(R u37 Z1907 37),Z3257,Z894⟩,⟨(R u85 Z1111 85),(R Z2164 u108 108),(R Z3985 u27 27),(R u85 Z1111 85)⟩⟩,⟨⟨Z151,Z1533,(R (R (R Z2563 u49 49) u58 58) u178 178),Z4079⟩,⟨(R u76 Z548 76),Z1756,(R Z2855 u120 120),(R u76 Z548 76)⟩,⟨(R (R Z962 u27 27) u51 51),(R u37 Z1961 37),Z3319,(R (R Z962 u27 27) u51 51)⟩,⟨(R u56 Z1189 56),(R u101 Z2304 101),Z4002,(R u56 Z1189 56)⟩⟩,⟨⟨(R u76 Z187 76),Z1583,(R Z2642 u123 123),(R Z4102 u63 63)⟩,⟨(R u78 Z709 78),Z1810,(R (R u121 Z2945 121) u123 123),(R u78 Z709 78)⟩,⟨Z1019,Z2020,Z3665,Z1019⟩,⟨(R Z1230 u120 120),Z2356,Z4023,(R Z1230 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1340 u92 92),Z2409,Z4045⟩,⟨(R u65 Z443 65),Z1646,(R (R Z2698 u120 120) u124 124),(R (R Z4126 u43 43) u51 51)⟩,⟨(R u76 Z820 76),(R u37 (R Z1888 u5 5) 37),Z3193,(R u76 Z820 76)⟩,⟨(R u85 Z1073 85),(R u121 Z2100 121),Z3906,(R u85 Z1073 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1500,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4065⟩,⟨(R u78 (R u76 Z498 76) 78),Z1712,Z2771,(R Z4149 u51 51)⟩,⟨Z921,(R u101 Z1932 101),(R Z3262 u123 123),Z921⟩,⟨(R u21 Z1142 21),Z2168,Z3990,(R u21 Z1142 21)⟩⟩,⟨⟨(R u76 Z172 76),(R u78 Z1540 78),Z2586,(R Z4083 u43 43)⟩,⟨(R u76 Z592 76),Z1763,(R (R (R u56 Z2884 56) u64 64) u184 184),(R u76 Z592 76)⟩,⟨Z971,(R u101 Z1986 101),Z3327,Z971⟩,⟨(R u56 Z1195 56),(R u101 Z2317 101),Z4007,(R u56 Z1195 56)⟩⟩,⟨⟨(R u78 Z287 78),Z1592,Z2647,Z4106⟩,⟨(R u78 Z721 78),Z1817,(R u121 Z2980 121),(R u78 Z721 78)⟩,⟨Z1034,(R u56 Z2028 56),Z3746,Z1034⟩,⟨(R u121 Z1268 121),(R u78 Z2362 78),(R Z4027 u51 51),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1390 u92 92) u123 123),Z2416,(R Z4051 u27 27)⟩,⟨Z455,(R Z1654 u92 92),(R u37 (R u21 Z2716 21) 37),(R (R Z4132 u43 43) u63 63)⟩,⟨Z830,(R u101 Z1892 101),Z3206,Z830⟩,⟨(R u21 Z1080 21),Z2112,Z3912,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1511,(R Z2484 u108 108),(R Z4069 u43 43)⟩,⟨(R u78 Z502 78),Z1734,Z2798,Z4159⟩,⟨Z925,(R u101 Z1937 101),Z3300,Z925⟩,⟨(R u85 Z1159 85),Z2211,Z3994,(R u85 Z1159 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1544,Z2590,Z4087⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z1796,(R u121 Z2933 121),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z983,(R u101 Z1996 101),Z3501,Z983⟩,⟨(R u56 Z1201 56),Z2330,(R Z4015 u63 63),(R u56 Z1201 56)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1603 u79 79),(R u60 Z2661 60),Z4112⟩,⟨(R u15 Z734 15),(R (R Z1843 u44 44) u164 164),(R u121 Z3137 121),(R u15 Z734 15)⟩,⟨(R Z1039 u92 92),Z2042,Z3820,(R Z1039 u92 92)⟩,⟨(R u121 Z1280 121),(R u78 Z2368 78),(R Z4033 u63 63),(R u121 Z1280 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
