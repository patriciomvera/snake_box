import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s1885733 : Store4 := (node (node (node (node (node (lf 155653) (lf 531472590289027094) (lf 105565330604086) (lf 155653)) (node (lf 794657) (lf 1013431976446263456) (lf 794657) (lf 794657)) (node (lf 106115288719529) (lf 7852433461) (lf 106115288719529) (lf 106115288719529)) (node (lf 126457663258823) (lf 3227975) (lf 126457663258823) (lf 126457663258823))) (node (node (lf 4899282953) (lf 1810525) (lf 126457259802696) (lf 4899282953)) (node (lf 22542605918217) (lf 16510673094) (lf 22542605918217) (lf 22542605918217)) (node (lf 139101174472885) (lf 17114783927) (lf 139101174472885) (lf 139101174472885)) (node (lf 5436448837) (lf 3285391) (lf 5436448837) (lf 5436448837))) (node (node (lf 5704687637) (lf 123709890928797) (lf 5704687637) (lf 5704687637)) (node (lf 7449600047) (lf 138554371768524) (lf 7449600047) (lf 7449600047)) (node (lf 35738289045536) (lf 563017031416119356) (lf 35738289045536) (lf 35738289045536)) (node (lf 16040714439) (lf 1277980) (lf 16040714439) (lf 16040714439))) (node (node (lf 1491095) (lf 8523604055) (lf 1491095) (lf 1491095)) (node (lf 134153036562613) (lf 1007667) (lf 134153036562613) (lf 134153036562613)) (node (lf 125908377247941) (lf 3187075) (lf 125908377247941) (lf 125908377247941)) (node (lf 5839151123) (lf 1884262) (lf 5839151123) (lf 5839151123)))) (node (node (node (lf 4630683653) (lf 9076798002144061571222) (lf 138550679928886) (lf 4630683653)) (node (lf 6510092321) (lf 7315693637) (lf 6510092321) (lf 6510092321)) (node (lf 4228358203) (lf 16443547861) (lf 4228358203) (lf 4228358203)) (node (lf 40136939708425) (lf 3244363) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 13691388045) (lf 68725987057749) (lf 139652204838996) (lf 13691388045)) (node (lf 11812544648) (lf 843849) (lf 11812544648) (lf 11812544648)) (node (lf 1564735) (lf 2056315) (lf 1564735) (lf 1564735)) (node (lf 7315497029) (lf 3187075) (lf 7315497029) (lf 7315497029))) (node (node (lf 14228357269) (lf 139103053717661) (lf 14228357269) (lf 14228357269)) (node (lf 12953460881) (lf 17114718439) (lf 12953460881) (lf 12953460881)) (node (lf 106115288670369) (lf 1139548161054572732) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101206735) (lf 116558702215196) (lf 15101206735) (lf 15101206735))) (node (node (lf 1476558856) (lf 123710025162959) (lf 1476558856) (lf 1476558856)) (node (lf 1499191) (lf 2056437) (lf 1499191) (lf 1499191)) (node (lf 125358554316997) (lf 3350935) (lf 125358554316997) (lf 125358554316997)) (node (lf 522468140014780484) (lf 109962437656616) (lf 522468140014780484) (lf 522468140014780484)))) (node (node (node (lf 4764917767) (lf 119311441764553) (lf 125357211287616) (lf 4764917767)) (node (lf 105563922071696) (lf 15839568068) (lf 105563922071696) (lf 105563922071696)) (node (lf 68723839311931) (lf 974951) (lf 68723839311931) (lf 68723839311931)) (node (lf 972891882211819656) (lf 3277149) (lf 972891882211819656) (lf 972891882211819656))) (node (node (lf 1220629) (lf 68725718556701) (lf 125359358771296) (lf 1220629)) (node (lf 4094009381) (lf 598057) (lf 4094009381) (lf 4094009381)) (node (lf 69823216672815) (lf 8523833435) (lf 69823216672815) (lf 69823216672815)) (node (lf 13758931085) (lf 98965710602256) (lf 13758931085) (lf 13758931085))) (node (node (lf 3691175955) (lf 69825498701911) (lf 3691175955) (lf 3691175955)) (node (lf 3691405331) (lf 15973843152) (lf 3691405331) (lf 3691405331)) (node (lf 55531042054213) (lf 572024230805094494) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101206733) (lf 1474612) (lf 15101206733) (lf 15101206733))) (node (node (lf 88521223397525) (lf 1144036915530088654) (lf 88521223397525) (lf 88521223397525)) (node (lf 531454995955236886) (lf 2056403) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 47833655336967) (lf 3244331) (lf 47833655336967) (lf 47833655336967)) (node (lf 9003002018649834406084) (lf 138549740404776) (lf 9003002018649834406084) (lf 9003002018649834406084)))) (node (node (node (lf 1140924421) (lf 6376104027) (lf 116561655005256) (lf 1140924421)) (node (lf 30239321546759) (lf 6912794663) (lf 30239321546759) (lf 30239321546759)) (node (lf 68723839311901) (lf 8523800631) (lf 68723839311901) (lf 68723839311901)) (node (lf 1794253) (lf 3228009) (lf 1794253) (lf 1794253))) (node (node (lf 3557007381) (lf 123709890977949) (lf 138553901154406) (lf 3557007381)) (node (lf 4228259887) (lf 1639370194458083372) (lf 4228259887) (lf 4228259887)) (node (lf 17047224511) (lf 17114816731) (lf 17047224511) (lf 17047224511)) (node (lf 7449731143) (lf 116557896908816) (lf 7449731143) (lf 7449731143))) (node (node (lf 5838659591) (lf 69825364451415) (lf 5838659591) (lf 5838659591)) (node (lf 522450545680990244) (lf 958515) (lf 522450545680990244) (lf 522450545680990244)) (node (lf 11953940561512800755716) (lf 1148555360443547838) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 5839167571) (lf 1736788) (lf 5839167571) (lf 5839167571))) (node (node (lf 1318945) (lf 53332488618016) (lf 1318945) (lf 1318945)) (node (lf 135252279746710) (lf 958517) (lf 135252279746710) (lf 135252279746710)) (node (lf 118211393167559) (lf 3350935) (lf 118211393167559) (lf 118211393167559)) (node (lf 1761367) (lf 117659824472116) (lf 1761367) (lf 1761367))))) (node (node (node (node (lf 141838207991812) (lf 531476438915268630) (lf 109963377180726) (lf 141838207991812)) (node (lf 6510092321) (lf 1013430876934635680) (lf 6510092321) (lf 6510092321)) (node (lf 106115288703145) (lf 16980549861) (lf 106115288703145) (lf 106115288703145)) (node (lf 126458200129735) (lf 3342663) (lf 126458200129735) (lf 126458200129735))) (node (node (lf 79791760605864921497911300) (lf 53332555817045) (lf 138551887888456) (lf 79791760605864921497911300)) (node (lf 2751766537) (lf 135255904018630) (lf 2751766537) (lf 2751766537)) (node (lf 139101174472861) (lf 16577781975) (lf 139101174472861) (lf 139101174472861)) (node (lf 6241787981) (lf 3309935) (lf 6241787981) (lf 6241787981))) (node (node (lf 46732801187861) (lf 139103322218701) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751733905) (lf 1957999) (lf 106114751733905) (lf 106114751733905)) (node (lf 35738154827808) (lf 563017031415988284) (lf 35738154827808) (lf 35738154827808)) (node (lf 16040845519) (lf 92369446043676) (lf 16040845519) (lf 16040845519))) (node (node (lf 1753239) (lf 8523604047) (lf 1753239) (lf 1753239)) (node (lf 1098981675520925844) (lf 679987) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 116561924391109) (lf 3227907) (lf 116561924391109) (lf 116561924391109)) (node (lf 14430150867) (lf 2064508) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 1543577607) (lf 9076798002144061472918) (lf 139650191573046) (lf 1543577607)) (node (lf 123705863938193) (lf 6778560549) (lf 123705863938193) (lf 123705863938193)) (node (lf 4094124083) (lf 16443547829) (lf 4094124083) (lf 4094124083)) (node (lf 360328107062231048) (lf 3260747) (lf 360328107062231048) (lf 360328107062231048))) (node (node (lf 3422724115) (lf 68725987057741) (lf 125358687682646) (lf 3422724115)) (node (lf 163831125229612) (lf 843817) (lf 163831125229612) (lf 163831125229612)) (node (lf 4362592311) (lf 8523849851) (lf 4362592311) (lf 4362592311)) (node (lf 14027432133) (lf 3219847) (lf 14027432133) (lf 14027432133))) (node (node (lf 14228553877) (lf 1826911) (lf 14228553877) (lf 14228553877)) (node (lf 3691421747) (lf 17114718415) (lf 3691421747) (lf 3691421747)) (node (lf 869298094524989600) (lf 1139548160517701820) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 123709085573265) (lf 126454307012636) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 2147663880) (lf 140202833862871) (lf 2147663880) (lf 2147663880)) (node (lf 279253416822489110) (lf 2007251) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 1630279) (lf 3326217) (lf 1630279) (lf 1630279)) (node (lf 522468140014780436) (lf 116559507521576) (lf 522468140014780436) (lf 522468140014780436)))) (node (node (node (lf 4765048839) (lf 123709622509769) (lf 126456722931776) (lf 4765048839)) (node (lf 29140078370853) (lf 16376438980) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570860085) (lf 974935) (lf 68723570860085) (lf 68723570860085)) (node (lf 745549) (lf 3318163) (lf 745549) (lf 745549))) (node (node (lf 1946329107) (lf 105181121517887267174711324) (lf 126459138850916) (lf 1946329107)) (node (lf 7315234853) (lf 1621351947657871400) (lf 7315234853) (lf 7315234853)) (node (lf 8523341879) (lf 8523833403) (lf 8523341879) (lf 8523341879)) (node (lf 5436465223) (lf 100065222246416) (lf 5436465223) (lf 5436465223))) (node (node (lf 5838659603) (lf 6510338135) (lf 5838659603) (lf 5838659603)) (node (lf 11289668611578937106450) (lf 130857723101360) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 46734143692805) (lf 572024230805094462) (lf 46734143692805) (lf 46734143692805)) (node (lf 15101206729) (lf 1490998) (lf 15101206729) (lf 15101206729))) (node (node (lf 103914654638235) (lf 53332690051153) (lf 103914654638235) (lf 103914654638235)) (node (lf 531458844581478422) (lf 137455464251602) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 56630687948871) (lf 3309867) (lf 56630687948871) (lf 56630687948871)) (node (lf 8117540287063797563540) (lf 139649252048936) (lf 8117540287063797563540) (lf 8117540287063797563540)))) (node (node (node (lf 2751537157) (lf 6376087635) (lf 117661166649416) (lf 2751537157)) (node (lf 56628540153895) (lf 135255904018630) (lf 56628540153895) (lf 56628540153895)) (node (lf 68723570810925) (lf 7986667575) (lf 68723570810925) (lf 68723570810925)) (node (lf 1794255) (lf 3178861) (lf 1794255) (lf 1794255))) (node (node (lf 5704491029) (lf 139103053766869) (lf 139653412798566) (lf 5704491029)) (node (lf 7449485359) (lf 16980484325) (lf 7449485359) (lf 7449485359)) (node (lf 1581121) (lf 2072701) (lf 1581121) (lf 1581121)) (node (lf 14027448519) (lf 117657408552976) (lf 14027448519) (lf 14027448519))) (node (node (lf 5838921751) (lf 6376087639) (lf 5838921751) (lf 5838921751)) (node (lf 522450545680990228) (lf 974931) (lf 522450545680990228) (lf 522450545680990228)) (node (lf 117111747322053) (lf 1148555359906676926) (lf 117111747322053) (lf 117111747322053)) (node (lf 6107603027) (lf 1753174) (lf 6107603027) (lf 6107603027))) (node (node (lf 270365) (lf 1013431976714764496) (lf 270365) (lf 270365)) (node (lf 135252682399894) (lf 8389566565) (lf 135252682399894) (lf 135252682399894)) (node (lf 127008023060679) (lf 3178821) (lf 127008023060679) (lf 127008023060679)) (node (lf 531476438915366982) (lf 123157382692916) (lf 531476438915366982) (lf 531476438915366982))))) (node (node (node (node (lf 1409359877) (lf 9076798002144061571270) (lf 116560447045686) (lf 1409359877)) (node (lf 2214830097) (lf 194620404039779) (lf 2214830097) (lf 2214830097)) (node (lf 105565532897448) (lf 16980549845) (lf 105565532897448) (lf 105565532897448)) (node (lf 1646665) (lf 3162443) (lf 1646665) (lf 1646665))) (node (node (lf 11275468937) (lf 68725987057755) (lf 139651399532616) (lf 11275468937)) (node (lf 101166882300040) (lf 843877) (lf 101166882300040) (lf 101166882300040)) (node (lf 139100905971869) (lf 16577781943) (lf 139100905971869) (lf 139100905971869)) (node (lf 7315529805) (lf 3342703) (lf 7315529805) (lf 7315529805))) (node (node (lf 117110136348821) (lf 123709890863261) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460905) (lf 69826438291535) (lf 12953460905) (lf 12953460905)) (node (lf 106115557171377) (lf 563013732344234044) (lf 106115557171377) (lf 106115557171377)) (node (lf 53331750412361) (lf 98966515908636) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 2214780949) (lf 123710025195735) (lf 2214780949) (lf 2214780949)) (node (lf 134152768102548) (lf 4501537042519412064306) (lf 134152768102548) (lf 134152768102548)) (node (lf 125358017413317) (lf 3252619) (lf 125358017413317) (lf 125358017413317)) (node (lf 14698586323) (lf 2080894) (lf 14698586323) (lf 14698586323)))) (node (node (node (lf 2617319431) (lf 9076798001593970114710) (lf 116561118134336) (lf 2617319431)) (node (lf 123708011454621) (lf 134156258156740) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228341811) (lf 16443416757) (lf 4228341811) (lf 4228341811)) (node (lf 972891882211819716) (lf 3293515) (lf 972891882211819716) (lf 972891882211819716))) (node (node (lf 5570207763) (lf 68725987057693) (lf 138552827412566) (lf 5570207763)) (node (lf 4094042157) (lf 827465) (lf 4094042157) (lf 4094042157)) (node (lf 69823350956087) (lf 8389615707) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832738501) (lf 85771570872336) (lf 14832738501) (lf 14832738501))) (node (node (lf 1237015) (lf 53332690034775) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 139654017630414) (lf 3557187603) (lf 3557187603)) (node (lf 1613893) (lf 1139544861982818492) (lf 1613893) (lf 1613893)) (node (lf 123709085556937) (lf 139648446742556) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 2147647496) (lf 140202833862863) (lf 2147647496) (lf 2147647496)) (node (lf 531458844581576742) (lf 2056439) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 47834058006599) (lf 3211559) (lf 47834058006599) (lf 47834058006599)) (node (lf 522464291522641940) (lf 123156577386536) (lf 522464291522641940) (lf 522464291522641940)))) (node (node (node (lf 1122313) (lf 123709622493385) (lf 138551351017536) (lf 1122313)) (node (lf 55528894308389) (lf 1892455) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723839311925) (lf 974903) (lf 68723839311925) (lf 68723839311925)) (node (lf 181425459019852) (lf 3228003) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 3556941843) (lf 123709890978005) (lf 138553766936676) (lf 3556941843)) (node (lf 7315365933) (lf 1941613) (lf 7315365933) (lf 7315365933)) (node (lf 8523341871) (lf 17114833147) (lf 8523341871) (lf 8523341871)) (node (lf 6376005711) (lf 105562780467216) (lf 6376005711) (lf 6376005711))) (node (node (lf 450583) (lf 6510338127) (lf 450583) (lf 450583)) (node (lf 1482805) (lf 15973613744) (lf 1482805) (lf 1482805)) (node (lf 55531042086981) (lf 572024230804963390) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709085524113) (lf 1572928) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 8117414157133615890572) (lf 53332622934048) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 135252682408119) (lf 1024117) (lf 135252682408119) (lf 135252682408119)) (node (lf 56630687883271) (lf 3326251) (lf 56630687883271) (lf 56630687883271)) (node (lf 9003002018649834406036) (lf 109963242962996) (lf 9003002018649834406036) (lf 9003002018649834406036)))) (node (node (node (lf 2751602697) (lf 14967087323) (lf 123158724870216) (lf 2751602697)) (node (lf 10847144907794660253702) (lf 16510730471) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 68723570810909) (lf 17114783975) (lf 68723570810909) (lf 68723570810909)) (node (lf 14631420108) (lf 3309933) (lf 14631420108) (lf 14631420108))) (node (node (lf 3556941829) (lf 123709890928845) (lf 139654889193596) (lf 3556941829)) (node (lf 4228243495) (lf 15906676941) (lf 4228243495) (lf 4228243495)) (node (lf 35738289143856) (lf 68726792364093) (lf 35738289143856) (lf 35738289143856)) (node (lf 14966989007) (lf 125353990062096) (lf 14966989007) (lf 14966989007))) (node (node (lf 47832446984211) (lf 8523604059) (lf 47832446984211) (lf 47832446984211)) (node (lf 522446697188851732) (lf 974899) (lf 522446697188851732) (lf 522446697188851732)) (node (lf 125907840344261) (lf 1148553160883421374) (lf 125907840344261) (lf 125907840344261)) (node (lf 5704933395) (lf 1835104) (lf 5704933395) (lf 5704933395))) (node (node (lf 270353) (lf 1013431976714764448) (lf 270353) (lf 270353)) (node (lf 106115288719541) (lf 8389566549) (lf 106115288719541) (lf 106115288719541)) (node (lf 127008023109831) (lf 3227973) (lf 127008023109831) (lf 127008023109831)) (node (lf 423386199232135190) (lf 126455917625396) (lf 423386199232135190) (lf 423386199232135190))))) (node (node (node (node (lf 4630585349) (lf 8191327264458147414166) (lf 126456051843126) (lf 4630585349)) (node (lf 4362346513) (lf 1876069) (lf 4362346513) (lf 4362346513)) (node (lf 105565532881064) (lf 16980549813) (lf 105565532881064) (lf 105565532881064)) (node (lf 4899528773) (lf 3195211) (lf 4899528773) (lf 4899528773))) (node (node (lf 13422952585) (lf 68725718605909) (lf 117661971955796) (lf 13422952585)) (node (lf 12349472937) (lf 6913040457) (lf 12349472937) (lf 12349472937)) (node (lf 138551351550108) (lf 16577650871) (lf 138551351550108) (lf 138551351550108)) (node (lf 6241755205) (lf 3252619) (lf 6241755205) (lf 6241755205))) (node (node (lf 12080873621) (lf 139103053717709) (lf 12080873621) (lf 12080873621)) (node (lf 11879653521) (lf 1648378493358686254) (lf 11879653521) (lf 11879653521)) (node (lf 106115557171361) (lf 1139548161054703836) (lf 106115557171361) (lf 106115557171361)) (node (lf 14027448521) (lf 100066027552796) (lf 14027448521) (lf 14027448521))) (node (node (lf 2147663892) (lf 140202833862875) (lf 2147663892) (lf 2147663892)) (node (lf 134153036538004) (lf 2023669) (lf 134153036538004) (lf 134153036538004)) (node (lf 125358554284229) (lf 3326211) (lf 125358554284229) (lf 125358554284229)) (node (lf 14698602707) (lf 100066832859176) (lf 14698602707) (lf 14698602707)))) (node (node (node (lf 4764803079) (lf 123709622509781) (lf 117660629778496) (lf 4764803079)) (node (lf 123708011454609) (lf 16376496357) (lf 123708011454609) (lf 123708011454609)) (node (lf 1548349) (lf 1040503) (lf 1548349) (lf 1548349)) (node (lf 936859236700815496) (lf 3342667) (lf 936859236700815496) (lf 936859236700815496))) (node (node (lf 3422740499) (lf 68725718556749) (lf 139652339056726) (lf 3422740499)) (node (lf 7315267629) (lf 827433) (lf 7315267629) (lf 7315267629)) (node (lf 8523358271) (lf 8389615675) (lf 8523358271) (lf 8523358271)) (node (lf 15906480325) (lf 1179664) (lf 15906480325) (lf 15906480325))) (node (node (lf 188435) (lf 69825498701915) (lf 188435) (lf 188435)) (node (lf 3959873587) (lf 16040960209) (lf 3959873587) (lf 3959873587)) (node (lf 46734412161093) (lf 2089087) (lf 46734412161093) (lf 46734412161093)) (node (lf 14027432137) (lf 1376296) (lf 14027432137) (lf 14027432137))) (node (node (lf 1278107) (lf 140202699579599) (lf 1278107) (lf 1278107)) (node (lf 531458844581576726) (lf 2023635) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 56630687899719) (lf 3195179) (lf 56630687899719) (lf 56630687899719)) (node (lf 522468140014665748) (lf 126455112319016) (lf 522468140014665748) (lf 522468140014665748)))) (node (node (node (lf 2751537159) (lf 1794139) (lf 139650862661696) (lf 2751537159)) (node (lf 30239724216359) (lf 7449927751) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723839311917) (lf 8523800663) (lf 68723839311917) (lf 68723839311917)) (node (lf 1695949) (lf 3309923) (lf 1695949) (lf 1695949))) (node (node (lf 5704425491) (lf 139103322218715) (lf 139653278580836) (lf 5704425491)) (node (lf 3288719399) (lf 68726792429645) (lf 3288719399) (lf 3288719399)) (node (lf 140200686117047) (lf 16980599003) (lf 140200686117047) (lf 140200686117047)) (node (lf 6375989319) (lf 109960827043856) (lf 6375989319) (lf 6375989319))) (node (node (lf 712727) (lf 8523620447) (lf 712727) (lf 712727)) (node (lf 270245118056103956) (lf 15839396016) (lf 270245118056103956) (lf 270245118056103956)) (node (lf 55531042021381) (lf 1148555360443678942) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101206673) (lf 1638472) (lf 15101206673) (lf 15101206673))) (node (node (lf 6375612439) (lf 53332622835744) (lf 6375612439) (lf 6375612439)) (node (lf 1107989974287310998) (lf 958549) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 12027736546106405347334) (lf 3309875) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9003002018649834291348) (lf 116560312827956) (lf 9003002018649834291348) (lf 9003002018649834291348)))) (node (node (node (lf 4899086345) (lf 9224371956933029675162) (lf 125357748158536) (lf 4899086345)) (node (lf 1384489) (lf 15973802182) (lf 1384489) (lf 1384489)) (node (lf 106115557138589) (lf 17114783959) (lf 106115557138589) (lf 106115557138589)) (node (lf 1679437) (lf 3211631) (lf 1679437) (lf 1679437))) (node (node (lf 5704425477) (lf 139103322218709) (lf 5704425477) (lf 5704425477)) (node (lf 7449468967) (lf 16980484301) (lf 7449468967) (lf 7449468967)) (node (lf 35738289143840) (lf 563017031416119388) (lf 35738289143840) (lf 35738289143840)) (node (lf 14966972615) (lf 126453501706256) (lf 14966972615) (lf 14966972615))) (node (node (lf 5838921751) (lf 69825364418639) (lf 5838921751) (lf 5838921751)) (node (lf 522450545680875540) (lf 1007699) (lf 522450545680875540) (lf 522450545680875540)) (node (lf 125908377215173) (lf 3162371) (lf 125908377215173) (lf 125908377215173)) (node (lf 6107619411) (lf 1867876) (lf 6107619411) (lf 6107619411))) (node (node (lf 532513) (lf 1013431976714698912) (lf 532513) (lf 532513)) (node (lf 101717107974313) (lf 8389566517) (lf 101717107974313) (lf 101717107974313)) (node (lf 117661570236615) (lf 3293509) (lf 117661570236615) (lf 117661570236615)) (node (lf 531476438915366934) (lf 139650057355316) (lf 531476438915366934) (lf 531476438915366934))))))
set_option maxRecDepth 65536 in
private def p1885733 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5221fc04100cd 0xc6409984418656 0x11160ec81fe8887 0x111e19f82df03d1) (w 0x112616d82df06a9 0x7f610182db03f9 0x80e185830d02d1 0xb6e1a682e90695)) (q (w 0x812174c25303f9 0x19a1a5c31f04de 0xbc41ab434d80b6 0xaec0b2444b85de) (w 0xc1419b834703e2 0x1c4037444d83ca 0xb7417181fe80e3 0x7dc17581f2889f))) (q (q (w 0x7de06580ee83e7 0xcd41a3445180be 0x7640f54453860a 0xc6c02f820088ab) (w 0x81c177820a88af 0xba2103c26902f2 0xcd41a4420b80ae 0xbbe1d5838685d3)) (q (w 0xa82146c2bb0519 0xd421c3c17b0646 0x32c06e44598656 0x117616f835088b7) (w 0x7c20f7c2f703dd 0xc3c1a9445f82b6 0x116e17c845a88c3 0x52a231c15b03e5)))) (q (q (q (w 0xb6406b414b818a 0xc141fb40d781be 0xc3c1aa40df860e 0xdcc1c9838c85b3) (w 0xd221b9c0ab032a 0xdd2232c3070242 0x7b21bac0ab06d2 0xc1c1a4446783b2)) (q (w 0xbdc2334469824a 0x11ae19b821e88cf 0x7b2236c24304f5 0x704166446f85c6) (w 0x11ce0d782d088e3 0x3e223ac44903fd 0xa4a23bc3d3064e 0xbbc1cf447982be))) (q (q (w 0x502177c2c7032a 0xcd41ab439f825e 0x11f61d3836288f7 0xe2223fc00306e2) (w 0x11f60ca800308fa 0xe22240c0cb01b1 0x9440fd4483874e 0x32c0764485862e)) (q (w 0xd9e1b4836681db 0x11421b4c32b067d 0xb0416844518636 0x122602d81fc890f) (w 0xa1e2c03b0789 0xe921b1c36506c6 0x6a419f436586ea 0x11fe23f80aa8353))))) (q (q (q (q (w 0xcfa1b8c3710155 0x652245c1eb05be 0x1041e243898712 0x12360a681ec878b) (w 0xd7e1b0835f0005 0x3aa1b0c04d03f9 0x3c2075c0f305ba 0xd0a079c20105c6)) (q (w 0x82216ec0db05c2 0x6bc147448f83c6 0x4bc1aa44918526 0x9840fe449384c2) (w 0x8c40f5416f82de 0x125e1348204892b 0x12660f382650409 0xeda24dc08d00e9))) (q (q (w 0x110a1dbc021003a 0x734141449d84c2 0x98421e42438486 0xb0c1a8442d885a) (w 0x12861878440893f 0x4dc07a44a384c2 0x83c24744a58642 0x76417a81ea891f)) (q (w 0xaac21044a78462 0xc4c22244a98562 0xb52256c2610957 0xd9c00144af83a6) (w 0xd9e0b581fa8007 0x124e18b832b0925 0x3de09b832101ed 0xdf20fac23f03e9)))) (q (q (q (w 0xdf60ac81950906 0xbb61ad82ed06b9 0x3da103c213040d 0xc2423c40f781fa) (w 0x5be02b816e86b7 0x34a055c36f0155 0xe140ca40d386ee 0xdbe1c5819486bb)) (q (w 0x6521bbc38d0329 0xe541424195871e 0xa161cb8284870b 0x2aa1aec3a906b9) (w 0xe9c1c040ab8756 0xe2e1d383988703 0xdba1c2c3a70709 0xe4c1bf436f8742))) (q (q (w 0xdde1c9837686ff 0x11321b5c37906d5 0xc9415043798332 0xe3e06580da871b) (w 0xd8a1c9c12f027d 0x7fc0fe81e102e2 0x4bc095840a872b 0x10941568436872f)) (q (w 0x9b40e4827a8733 0x10d415684228743 0xea6164829c874f 0x7760ee81db08f9) (w 0xd621d5c46f01b5 0x154077444d866a 0x34606880ee88df 0x13c033405180a2)))))) (q (q (q (q (q (w 0x93c13a404f806e 0xb8c07742238446 0x11e602a806a849f 0x117a241c1790695) (w 0x8a413c4247848e 0x95612a82768963 0x38a259c32f0685 0x2dc07540e381fa)) (q (w 0x2b41a240b78172 0x2e608884b2815b 0x3821a2c08104e9 0x12ce07e83070242) (w 0xe4401b80330465 0xce1c4836f06c6 0x8ce183812101cd 0x1b21b7c30701cd))) (q (q (w 0x2bc05643918042 0x28605080f0815b 0x3c225ac12906a9 0xb2c23d405580aa) (w 0x6840d28446896f 0x69611482748343 0x7a225cc32d0685 0x11407141db83b6)) (q (w 0xcfa071c30d023e 0x82225dc1e90512 0x4941b744bd80c2 0xdbe02283c0824b) (w 0x4ac05bc0b70281 0x12fe0d781648283 0xe7212ac1c504a9 0x2415c815906fe)))) (q (q (q (w 0x111a004c1eb016a 0x55617d82b702aa 0x9d215bc1150681 0xaec1a342fb84a6) (w 0xdfe15e82d6868f 0xfba1cec05f0955 0x12ea1f4c3e90552 0xc4c0ff44bb8656)) (q (w 0xd7c1bd81588983 0xd7e18b844082b3 0xdee02980590005 0xe561c48195072a) (w 0x7c2220c1e303e1 0x12b2261c21502be 0x8fc16d44c580ae 0xb5e0e982d6898f))) (q (q (w 0x936112824d04e9 0x2b608b80ad0285 0xa020a1c32b08c1 0x7aa230c21303a6) (w 0x52a10cc2190436 0xe4033414b8206 0x74c109827a8437 0x132e0eb827e8993)) (q (w 0xd5e18e82c906ad 0x1336165826d05d9 0x29a174c2e705d1 0x36a267c0c50206) (w 0x7d2268c039023a 0x72c14041f5860a 0x4cc065846e8397 0x23413f446f8632))))) (q (q (q (q (w 0xaee15d828e89a7 0x91a26ac01f00d5 0x91e0f18211060a 0xd1a26bc2cb05d9) (w 0x1ec03343478606 0x136e135846089b3 0x1376095807f027d 0x9ea26fc01d00d9)) (q (w 0x99423544e184d6 0x71e0e382d488d7 0x1102041c083027d 0x79c104444182be) (w 0xa36181828c8413 0x138e11f830503e1 0x392229c23f08a5 0x9b425b44e58616))) (q (q (w 0x12de07f84e484db 0x802272c115027d 0xc7414d44e783b2 0xa7c191817e8537) (w 0xb2414d44e9853a 0x8dc0f3846a89d7 0x1106184844088d7 0x764189805703fd)) (q (w 0x117e11e845e89db 0x984187812f08e9 0xec25344ef80ae 0x13c603f8392894f) (w 0x19a279c2f708a9 0x11740ff44f58102 0x1156114845488bb 0x6ee14f81bb09d1)))) (q (q (q (w 0x5fa042c08500d9 0x13a61c6829d0382 0x71a17dc08105f5 0x6f414141c78596) (w 0x74c10a8282837b 0x13e60eb828089ef 0xea2220c2110881 0xc2426143a9863a)) (q (w 0x8ee11d83788987 0xeaa0aac22f02a9 0xc4c27343798602 0x68617e81a08757) (w 0xe3a22ec31708b9 0x8bc0d0438f85f2 0xfa625483e88343 0xb6a254c2f901b5))) (q (q (w 0x75414144e7835e 0x13ee02d806883ab 0x13f60e9821504f5 0xa0a029c05303fd) (w 0x74c10a8241011a 0x8bc0d481e889ff 0x95c129842e8353 0x9840998474885f)) (q (w 0x6f413e447580be 0x140610784e2837b 0xcc6198825906a1 0x140e02b826108b9) (w 0x96e02b825b03fd 0x9d21c1c38302ed 0x139a0d1c2770346 0x15c0334275835a))))))) (q (q (q (q (q (q (w 0x382282c07f09cf 0x10c16e450781fe 0x53c23e40438462 0x8c619280f8829f) (w 0x5da16ec04109e5 0xe720bbc3890702 0x1f403643818496 0x1f403544f3803e)) (q (w 0x142e02080688a13 0x11d2286c08f0505 0xc1c144758626 0x3ec0b583608707) (w 0xd8619282a38546 0x115a221c24b0885 0x1402127c05b049e 0x1041bc450183c6))) (q (q (w 0x1446184828e8a1f 0x144e094804d01f5 0xcb61968227067d 0xd0219fc24b09d9) (w 0x94424445158656 0x13c608a84f08913 0xdf228bc04101ad 0x14660f481eb007e)) (q (w 0x2661b8809906c5 0xcbe19781130681 0x3ca1a0c08909c9 0x3ce02d800f001a) (w 0x6541b5807d0045 0x2ae055836c8047 0x139a1b5c129027d 0x2ac04e436d8062)))) (q (q (q (w 0xbd40ec81a8813b 0x13960eb82d28157 0x5e00b805900d1 0x34c086810b0279) (w 0x7ec0dc84588217 0x89c25c410d84be 0x3cc011413d85ee 0x8640d3815102ae)) (q (w 0x7ac0f6834d09f6 0x76422b81b705ee 0x8e189805b088a 0x5620abc3130661) (w 0xdf20acc0070312 0x1a40db80070312 0x69c22282190402 0x6260ec81eb03da))) (q (q (w 0x63203bc07700d1 0x4241aa418d83a6 0xddc14242198666 0xcc619080fa850b) (w 0xe22199c13707a9 0xcc21a6c22f044e 0x4dc22643318666 0x4dc1ac43338642)) (q (w 0x17406843898642 0xf941d483e080bb 0x47c046814a81a3 0x52e04784f8823f) (w 0x3e225cc0310a09 0x1e427340f980c6 0x8c02d818889cf 0x1362011c31305ee))))) (q (q (q (q (w 0xc2c28344d980ae 0xffc020850489f3 0x7a61a681e88a0f 0x68c1bd81b30329) (w 0x19401f82770446 0x12cc1f1406584a2 0x17e02f84ac8447 0x53a052c0150149)) (q (w 0x1e41c9414f82a6 0xdc01f800282a7 0x7b40a881888007 0xdee01d83cc82a3) (w 0x764222806503f5 0x4c1c14065862e 0x88e11183d48027 0x111615e815d0521))) (q (q (w 0xa0a14fc2c3053d 0x5cc23e41d183a2 0x5ac14f447d82ea 0xaee18182ba853f) (w 0xf7a181c05709e9 0xf3c256c2af0576 0x1236018848c89eb 0xd62081c10301c1)) (q (w 0xb74094822105d2 0xccc1e9833508a2 0x13b412583e507a2 0x40c1e742dd898a) (w 0xb7625682dd060e 0x48c1e284d90781 0x40425242e98242 0xba416e433387a6)))) (q (q (q (w 0x24c06c42dd87aa 0x36607f82308127 0xda2118c30f08b1 0xc6c02e42e985ea) (w 0x77e0ef825a80bb 0x6a212dc2ff056d 0xbfc02141a985fa 0x93e18d824e8087)) (q (w 0x3ca15bc2f50685 0x3c0ac40f38636 0x10e08e804282b3 0x3aa01dc03b0781) (w 0xfc02d84570026 0xb72009c05d03b2 0x944032405d89de 0xfcc155843a80cb))) (q (q (w 0x92c1b3829a8687 0x62412f80128537 0xbdc189839d00b6 0xb2414d83568027) (w 0x141c16e4189866a 0x62618981d90312 0x97e1ef82a507c1 0x5ac15041898312)) (q (w 0x62214dc325090a 0xa5c0fd405d80ba 0x17615d805c8313 0x1341d5816b0719) (w 0x97c27a805d01b2 0xab4152842081b3 0x107c1548432852f 0xea41f24297852e)))))) (q (q (q (q (q (w 0x27c01183d28543 0xea06cc0d909ea 0x17406c8031024a 0x8540ea405d8576) (w 0x8040db838281b3 0x33617180cd089e 0x6c06680a301b9 0x5c02b80690042)) (q (w 0xc4c1fb83eb05f2 0x10c2051c05d052a 0x107406e809506b6 0x1a4010801b019a) (w 0xbe402b8017052a 0x28c18983ed07f6 0x3641eb41258606 0xd6c1de41d5847e))) (q (q (w 0x37404a81d5076e 0x8400e801b019a 0xa5417c805700d2 0xec200bc0170626) (w 0x8400e83f501b2 0x8fc00b805700d2 0x28c09284e7079e 0x6e19284e8802f)) (q (w 0xd4409482c30545 0x94414d82df0892 0x14141ea40a3864a 0x2960528068819b) (w 0x3e206cc1ab02c9 0x7e419280cd0202 0x27200bc3d3002e 0x2f407980b10212)))) (q (q (q (w 0x114407884fb071e 0x16c18d80cb08b6 0x122414f845c813b 0x116c050809c8163) (w 0xf4402d831b0196 0x5e00b829509f6 0x276128805b0161 0xc5c194849f06c1)) (q (w 0x2861948317096a 0x672058c08b0995 0x13bc1ea40bd82c2 0xf4c18b80a2819b) (w 0xd2413080a08147 0xc141e081230492 0xf4c00b8039019a 0x11d41e8805d07b2))) (q (q (w 0x33603f836a8143 0xafc06ec2670339 0xc74229835704da 0x2841ee83e5066a) (w 0xca050c05d07b2 0x9dc0d1800f0366 0x82c0ef82fb00d6 0x7e421780570102)) (q (w 0x5c01e833b0752 0x5e1e883130142 0x152019c16509c5 0xaec12f40558136) (w 0x28602b821a8137 0xbca079c0e707a1 0x29a084c19d03ca 0x40a053c0c50202))))) (q (q (q (q (w 0x73413d41038242 0xbc40194125842a 0xce2638349057e 0xf420e6c3210809) (w 0x30416340e181c2 0x440bb41d586a2 0x1092008c1fb03fe 0xfd20bbc43b0552)) (q (w 0x26a0ffc3fd0552 0x7840294017802e 0x40e08183d480a7 0x7861ef82ad07ad) (w 0xc1408184ef0541 0x5e04d801709ea 0x40e0f1820f0409 0x262100c2eb0409))) (q (q (w 0xad412d4097812e 0x5460ec81508133 0x9ea10dc1d30475 0x1b211dc23703a6) (w 0x106c1fc801f0082 0x6ec0c042498776 0xb6c17382cf040a 0x79c23580730692)) (q (w 0xcdc13d827d0336 0x1741244073846e 0x1e4048846900e6 0x75c19b823b04fa) (w 0x11aa0ddc23704f6 0x9f40f3c08d00de 0xab420d4249846e 0xd1c0dd82490856)))) (q (q (q (w 0x8ec02e8237066e 0x75c12480908377 0x1cc11b827b04fa 0x106402b84d480e7) (w 0x24610d83b9084e 0x86e2068017081d 0x7940fa8071043d 0x1132038c237066e)) (q (w 0x10a4094812b039a 0x1c421384ef027e 0xcdc06f8349021e 0x1e4048808f0436) (w 0x1cc11b827d04f6 0x2841e440718376 0x11c0fa40df884e 0x35406f81e5039b))) (q (q (w 0x9ec048808b00e2 0x6ec11b827d00f2 0x8dc13d81d300e6 0x1fc03e83b480e3) (w 0x1d4058802880e7 0x664025806f0246 0x11ac19b823708ca 0x79c1328071041e)) (q (w 0x1be13383888053 0x1d600b805d07b1 0xa6014808b87b6 0x812048c01707b1) (w 0x83c0e640df82f2 0x6f40ce41bb83c6 0x8fc091808d04ea 0xf6410785010376)))))))) (q (q (q (q (q (q (q (w 0x24401484b307b6 0xebc03e80668053 0x10402680a50186 0xcec11183d108ee) (w 0x40401480e90276 0xa6014805d07b6 0x1f6134821301bd 0x1422014c02909e9)) (q (w 0xc7c23d4091803a 0x30e13481ca814b 0x802038c26500e1 0x4cc0fb40df85ce) (w 0x18603082068247 0x84c0388029033a 0x8cc23783d08267 0x23402483d307ca))) (q (q (w 0xa409982470486 0x1403340498426 0x2e41b8400580d6 0x46c04940ad815a) (w 0x2c00381dc8127 0x19c03681ef03d6 0x33c006847e800f 0x3bc075800500d6)) (q (w 0x2e18a8051016e 0x36c17080990521 0xe1c1ed400d822a 0x1b611c819c80a3) (w 0x2660f1830505e5 0x262036c24500d9 0xce40844099866a 0x26618f8098816f)))) (q (q (q (w 0xaa405cc35b07ad 0x97c22283d6819f 0x97a06dc2950552 0x382067c295019e) (w 0x3be1e88121060e 0x4261e8836f01cd 0x2de0cd8199016d 0x48613c81b5000d)) (q (w 0x49a099c2f50915 0xf4407080e5008a 0x45408c8108808b 0x8d40ce40e1821e) (w 0x4dc1764109847a 0xc7c0c084bd0382 0x8403b412784d6 0x40409483cf0942))) (q (q (w 0xf4c193847701f6 0x86010850a80ef 0xada07dc30d03e1 0x1432080c4a905c2) (w 0x5f424b41bb83ae 0x8f40e8417d8646 0xf40898096837b 0x116c2408093006a)) (q (w 0xd606582f501e2 0x82201ec2150319 0xa2c21b409384ca 0x119c0a680d7001a) (w 0x25e08a80410602 0x9e206bc17b0319 0xb42089c2290342 0xb0c22c417b859a))))) (q (q (q (q (w 0x6860e7837e831b 0xd2a0e0c3090525 0x95c1a241cb8896 0xb2c13780a4839b) (w 0x73e0ea8354814b 0x1452064c0c909c9 0x6c40b141d185ea 0x86406083648363)) (q (w 0x9640ab835f039e 0x10520abc3170656 0xb3c13d41d589de 0x50c28983aa83bb) (w 0x7c615883ce83cf 0xac41eb41f587ae 0x30e04780c283ef 0xf3a042c0390109))) (q (q (w 0x9ea100c3d1099e 0x120c13581d30212 0xf42102c21103c6 0xd040708209861a) (w 0xf8c10283dd0106 0x3341ea40838132 0x38408a82088133 0x1d41f1809901c3)) (q (w 0xf54094808307b6 0xb2c0bc81ca8107 0x9ac109827b00da 0x1234149406d83a6) (w 0x76412f830b01ce 0xc2c12f409985ee 0x6d4003803101ce 0x8a40d284b10226)))) (q (q (q (w 0xf6c03683dd0112 0x4641e883c10132 0xd3c150810f022a 0xf641ea80cd05ee) (w 0x26c1f140838106 0x20e1a782a10106 0x2261eb82a901a1 0x3aa041c34f0106)) (q (w 0x26602d824f0532 0x117a04dc23d0249 0xce403740cd842a 0x39e17f832e80df) (w 0xcb206bc21301ad 0x49c0c140eb85fa 0x108c15484388233 0x100c1548406824b))) (q (q (w 0x1a40ac83aa824f 0xbdc0ec81eb034e 0x6dc1be406988ce 0xeac03484ab0002) (w 0x7ec0f3842c80d3 0x76402e831303f2 0xb0c1c6816b069e 0x10220acc325053a)) (q (w 0x5660ac805d00be 0x4015837d08cd 0xae13080108003 0xcac0558295030a) (w 0x60e18981d9021a 0x4f407580b502ad 0xc4c0ac810d0306 0x76a05ac29503b2)))))) (q (q (q (q (q (w 0x89c09e80eb0012 0x2617b81d90326 0x2a05ac0b50541 0xe5c04c400b822e) (w 0x8e41c084d2827b 0xdec24a415783a6 0x4f420b8157079a 0x17421e81d905ee)) (q (w 0x2d4262843b0816 0x8c0ba8002827b 0x4a0abc413032a 0x6a2009c12d0132) (w 0x55c078812d85c2 0x76420982ab0532 0xe7402d83ab036e 0x4ac04c41578626))) (q (q (w 0x1374095800a8133 0xf2c11c827f00f2 0x99c05a81d30132 0x2e253805b027a) (w 0xf04095c23909a5 0x74c253800b02ae 0x4f41338217016a 0x7a2005c05d07c6)) (q (w 0x13c0a6815986c6 0x1ac00a8019031e 0x134c05883b300e6 0xbdc25383c70472) (w 0x17420481d303b2 0x5d413383ab02d6 0x101c09e83ab02e6 0x2e02b800b016a)))) (q (q (q (w 0xcac055810d0055 0x764189843b0033 0x13e10b80b5030a 0x1ce25b848d0521) (w 0x43c09ec2b503a1 0x1162039c4f900e6 0x5ce130816b8312 0x13e02781d90626)) (q (w 0x7ac0f6822f00d1 0x25c1ff84b70062 0x12ac12584d3082e 0x129c1e6823900ae) (w 0x74c0c281d905ee 0xd0c0058217050e 0xf8a027c04f016a 0x13e027806980ba))) (q (q (w 0xce4133808306b1 0x2c027832100de 0x105c08f83fe8017 0xf3401180990082) (w 0x129c05a840b0876 0x71c0ce404f80d2 0x13e0d0800b009e 0x2b204bc1570801)) (q (w 0x21c1c58141069a 0x2640db83bf0566 0x76402d839d08ae 0x2d404b83d305ee) (w 0x61414380690012 0x13e02780c5018e 0xdc078812d08f9 0xeac0118299007e))))) (q (q (q (q (w 0x16c0ec83130012 0x13c043c3e707de 0x1a405a8287030a 0x9840c684ae809f) (w 0x13bc04b4099818a 0x2405a80870132 0xc4c0348185050e 0xaac1f0404f809e)) (q (w 0x13e05a804f010f 0x135a04bc0b507c1 0x36c199819d0106 0xcfc15580e9079e) (w 0x25c027800b07ca 0x9840b580108017 0xcac00480ab021a 0x6140ec83130016))) (q (q (w 0x97c005c069050e 0x2414481da8023 0x13e17b822701d6 0x6204bc4bb0a31) (w 0xabc1f84099809e 0x11cc24340ad886a 0x12bc1618502816b 0x26405640c7818a)) (q (w 0x6140ec805d018e 0xc4c00882950016 0x96c08880d28133 0x42a056c32b03a2) (w 0xae405780b30a2e 0xb9400080ad067a 0xd741bb83850736 0x25c2088013069a)))) (q (q (q (w 0x13c086832b0156 0x617b81d90626 0x13c08681550055 0x4414a818503b2) (w 0x26402e81d50626 0x4c00084348027 0x2c0c2805d0132 0x441508011052a)) (q (w 0x41a780888003 0xf8415483d68017 0x4e14282e48023 0xe940e782590329) (w 0xa54027802a812f 0xe64086832b0156 0x402e83a70016 0x53a015c31303b2))) (q (q (w 0x89c1d58013005e 0xc4c23381eb030e 0xab405581d905ee 0xe04b80030027) (w 0x2ac0ec810d0056 0xe6402e83a70656 0xc4c000800b052a 0x5c402c83aa805f)) (q (w 0xae015802f009f 0x2621280090031 0x2c0ec8313009e 0xac14382950002) (w 0x2c0ec80088033 0x40158287052a 0xcac00940098626 0x4e18981d9021a))))))) (q (q (q (q (q (q (w 0x76408682950005 0x64189832b0156 0xdc0ac40038012 0x8c0b68187007e) (w 0xc00d840b08ae 0xbdc0fc80090562 0x64005800103b2 0x2c02f843c8007)) (q (w 0x40fc801b0812 0x492001c05d0006 0xc0bb805d093a 0x4a004c0010016) (w 0x7fc020815100b2 0xaa4004812700e6 0xfa40ec82f70626 0x5dc02e8125052e))) (q (q (w 0x2600580010006 0x49400481730841 0x4005800302ee 0xe189805d03b2) (w 0x8c2004c2ff09a1 0x130a005c1b70372 0x7f2009c1e5046a 0xe8c0e7401980ae)) (q (w 0x1423e401b86ee 0x204105805700a6 0x5c1f1402384a6 0xc0402084548057) (w 0xc5404a8034805f 0xde11e8462806b 0xe0a01fc04d087d 0x68c0d9800f0046)))) (q (q (q (w 0x94c126820b04ee 0x204002806b0626 0x6940898120801f 0x20417c80410452) (w 0x13e07e83d08047 0x14e140821d0505 0x61ec800107b5 0x67202cc00307b1)) (q (w 0x17609b806f099a 0x6fc01e815f0169 0x74c01482810386 0x2441e1403d842a) (w 0x39202fc3ad00ae 0xf42039c0fd061a 0x17c1b680730142 0x29c27f808f00f2))) (q (q (w 0xf6000819d007a 0x17e06282c105ad 0x1ce00980290581 0x1cc16b814901f1) (w 0x74c10a8053064a 0x74c0148487059a 0xf4009819b00ba 0x92009c3db0002)) (q (w 0x12640c8819d0186 0xec03340258426 0x4ac01ec079009a 0x67413280530126) (w 0x29c1ec802502f2 0x96193821303a6 0x1322029c0930339 0x1f40ce810904ca))))) (q (q (q (q (w 0xc9c012805d83c6 0x137c1d740138026 0x1e4046808f0076 0x1ec1628006804b) (w 0xf941e0803b0462 0x92c1358221048a 0x67c01284610506 0xf3c17a81d30426)) (q (w 0x7cc07d8046800f 0x78c27f823d02b6 0xf84053800707b2 0x84c01483e300a2) (w 0x85401b400783f2 0x9c407b8046804b 0x427f809b004a 0x65c0cc800700c6))) (q (q (w 0x4e1eb80078026 0x1302012c06508a9 0x2040078067005a 0x38c1ec400f80ae) (w 0x734114822d0782 0x4c1ee83e307a2 0xb425283e4805b 0x3f407783d101fa)) (q (w 0x45c1ba402d87a2 0xee0a6800c806f 0x6e0e282730035 0xf42007c253001d) (w 0x354023406581ca 0x12e06a804a808f 0xf42033c20307a1 0x3fc1e840738616)))) (q (q (q (w 0x23e06a810680f7 0xf42048c0fb07a1 0xbe40064093899e 0xde0888036801b) (w 0x25613382390161 0xf7a04bc26b09f9 0x91c1f140998882 0x56c27880908137)) (q (w 0xf5404b809b07ca 0x1e10981e3000e 0x26e03f80e10725 0x1e003832700b9) (w 0xf8202ec26509f9 0x2860f1821302fa 0x123a055c3150245 0x101c055804d0886))) (q (q (w 0x2441238439000e 0x334173821302b6 0x25c21d400783c6 0x1740ce4007800e) (w 0x35c003805d8142 0x262003c05d02b6 0xb5a003c007054a 0x51c032405d818a)) (q (w 0xc9c03040918502 0x8f40ce81e300fa 0x3b2003c007046a 0x18618a80bf0182) (w 0x4d400c816d05dd 0x77c0b7850304c2 0xd4a00cc3130946 0xec287406180c2)))))) (q (q (q (q (q (w 0xee08a82fd0082 0xdc12e82630329 0x2ec0aa813f05b2 0x1fc195839f0286) (w 0x11b40ce4037825e 0x74c1f2826b014a 0x1c6045821300e2 0x126038834f0091)) (q (w 0x1c403ec47507b5 0xaec0f040498092 0x8fc01940498092 0xc640304033860a) (w 0xac410040618262 0x3d4041813880e3 0x994134819c80ff 0x7e40288086812f))) (q (q (w 0x70c0844087879e 0x24427b82d30133 0x1940798105028a 0x1ac27d80790062) (w 0x8540e9805b01d2 0x52c04c81ba80cb 0x414022406b8192 0x19400e83af00d6)) (q (w 0xf7c160803500ce 0x41ad815b042a 0x16c19d80e9079e 0x14a000c3db03ea) (w 0x5ea00ec213040e 0xd60cb846d04d6 0x1324135803707c9 0x1741ea803507c6)))) (q (q (q (w 0x6b41ef81d30426 0x1c1ec8169035e 0xd604381f900a2 0x136c036803d0039) (w 0x11c406f401d863e 0xba415a828f05a2 0xa3a01bc27b0442 0xdc1f2403d80ce)) (q (w 0x5741f18097003a 0x74c1ec80350576 0x7e402880070426 0xfa008c011000f) (w 0xbac039820d00f2 0x12440c0827f07b2 0x65c0d681ab02c2 0x76135831f000e))) (q (q (w 0x46401ac0830999 0xc2405b8103017a 0x740b181e3041e 0x76003831f04d6) (w 0xc8c14e822103b9 0xf8c1f2801105d2 0x25c14782b50576 0x1c2488163041e)) (q (w 0x761d4801c8023 0x43c1e0849b07a9 0xde408e803b035a 0x6c40b180410096) (w 0x44184807307b2 0xf8c003814d003a 0x1241e940118576 0xc9c07a401d8052))))) (q (q (q (q (w 0x2141e98129009e 0x7c1f284790942 0xebc125826b0782 0x1ac13d8079011a) (w 0x7e11e820f037a 0xf5c00f809b07a9 0x8f427083e5097e 0x3640b3820f02ca)) (q (w 0xf5200fc0070022 0x740de810f02a6 0xf9400f83e30066 0x364107823d09c2) (w 0x1c008816702ca 0x4624e83d2800f 0x5c1f1819f0031 0x1c1ed815b07ae))) (q (q (w 0x13ac15383e0802f 0x56c1eb819702fe 0xf940b083df000e 0x2541e04017802e) (w 0xb2c01380bd0012 0x24c16a80a90196 0x31400b818502ca 0x18c19883d30002)) (q (w 0x741f180070276 0xf5c1ad805e8013 0xcc41e980010012 0x4ec00b800700c6) (w 0x2a2004c01d07c6 0xf4c0008027018a 0x74c0eb819d00de 0x5c00380090392)))) (q (q (q (w 0x42004c01d07c6 0xf8c1eb81f1014e 0xd6c00383db003a 0xf4a004c00907ca) (w 0x61402e80130002 0xf8c00481650582 0x600b8007003a 0xf54003849307b5)) (q (w 0xd408440098002 0xe8406e40118002 0x85400b801109fa 0xf94004802a8023) (w 0x1c1ed81650022 0x4f42884009802e 0xf5403a83e301c2 0x24000800707b6))) (q (q (w 0x164004835b0112 0x97a000c00707b6 0xe52003c1e100a2 0x15c12981df000a) (w 0xa8412f40058102 0x97c04e80a28013 0x41ee80070012 0x62c00583728013)) (q (w 0x2a41e9801500c2 0x31405380e70236 0x6c07083d500e2 0xba4115822503a2) (w 0x33c18782b1079e 0xcac00083dd029a 0xd6c1eb82bb07c6 0x2e0048511056a))))))))) (q (q (q (q (q (w 0xa3c0f7804100e5 0xf6411482e9056a 0x41ee814d0016 0x2e00482bb07c6) (w 0x7bc15a80410079 0x36c1ec8229088e 0xf740a680cf05ea 0x34415d83e30002)) (q (w 0x1a000c00b0012 0xf8c0fc8001051a 0x112004c3e30116 0xbc034400b8412) (w 0x5601280688023 0xf3a00bc0c5079d 0x2a41e7401980f6 0x7604f808e8037))) (q (q (w 0xf7a00fc0730525 0x9615782b10172 0x13403b833107c9 0xf7400983910042) (w 0x10400483d30046 0x32c02a401387aa 0x2408a83110026 0x4ec00e807e8043)) (q (w 0x32c1e98013064e 0x4e02080210952 0x4c1f0805103ed 0x2c4013401383f2) (w 0x5c1ee801b012e 0x4cc1ea82210452 0xf0415e8041001a 0x414882b50086)))) (q (q (q (w 0x88426480090026 0x4cc11483dd012e 0xaf40048041056a 0x1a006c0010522) (w 0x36006801383f2 0x7e41eb835b000d 0x1e156800d07b2 0x400381c107bd)) (q (w 0x13ca003c00d07b2 0x7cc1eb83af0062 0x412084ff0376 0x1c26c83da801b) (w 0x3600683c10072 0xe411081150201 0x2402383c103e6 0x5e00683d50002))) (q (q (w 0x5c12084b903e5 0xf6c000800d07aa 0x8540f0400d800e 0x3600081c1001a) (w 0xf7400382fb07b5 0x20412a4017801a 0x8ac189800f000a 0x1c1ed8009002e)) (q (w 0xf72002c00d07ba 0x1c1ed80030022 0x4a002c00507b2 0x1e0008005003e) (w 0x360028001003d 0xa941f080150541 0xc1ee800d07be 0x1c1ed800905ea))))) (q (w 0x1e003807c8007 0xf4c01680190015 0xa941f082a1000e 0x2419d8025055a) (w 0xf7c00183d9000a 0x8005003e 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1885733 : (runProg 5 (evenMask 217) (s1885733,get4 s1885733 0) p1885733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h33 h44 h52 h53 h60 h64 h76 h81 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u79 := (R u15 Z724 15)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u81 Z3992 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1885733 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2194 u44 44) u171 171),Z4050,(R u1 Z5 1)⟩,⟨(R u15 (R u12 Z784 12) 15),(R Z2486 u128 128),(R u15 (R u12 Z784 12) 15),(R u15 (R u12 Z784 12) 15)⟩,⟨Z1425,(R u57 Z2956 57),Z1425,Z1425⟩,⟨(R (R Z1814 u67 67) u97 97),Z3645,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩⟩,⟨⟨(R u12 Z161 12),Z2329,Z4107,(R u12 Z161 12)⟩,⟨Z992,(R (R (R Z2644 u83 83) u113 113) u116 116),Z992,Z992⟩,⟨Z1539,(R u121 Z3038 121),Z1539,Z1539⟩,⟨(R u37 Z1906 37),Z3823,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R u12 Z475 12),Z2368,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u21 Z1144 21),(R (R Z2804 u86 86) u117 117),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z3180 u64 64) u190 190),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨(R u101 Z1996 101),(R u81 Z3942 81),(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R (R (R (R Z559 u67 67) u73 73) u76 76) u79 79),(R u15 Z2401 15),(R (R (R (R Z559 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z559 u67 67) u73 73) u76 76) u79 79)⟩,⟨(R (R Z1336 u82 82) u89 89),(R u57 Z2925 57),(R (R Z1336 u82 82) u89 89),(R (R Z1336 u82 82) u89 89)⟩,⟨Z1755,Z3318,Z1755,Z1755⟩,⟨(R u57 Z2080 57),(R u81 Z4004 81),(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2219,Z4063,(R u1 Z44 1)⟩,⟨(R u12 Z796 12),(R u52 Z2553 52),(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R u21 Z1449 21),(R u121 Z2980 121),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z1822,Z3665,Z1822,Z1822⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z2341,Z4123,(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R u60 (R u52 Z2655 52) 60),(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨Z1553,Z3105,Z1553,Z1553⟩,⟨(R u37 Z1911 37),Z3866,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u76 76),Z2374,(R (R (R Z507 u66 66) u73 73) u76 76),(R (R (R Z507 u66 66) u73 73) u76 76)⟩,⟨(R u120 Z1228 120),(R u120 Z2837 120),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1649,(R Z3207 u128 128),Z1649,Z1649⟩,⟨(R u120 Z2045 120),Z3950,(R u120 Z2045 120),(R u120 Z2045 120)⟩⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2413,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z1341,(R u121 Z2931 121),Z1341,Z1341⟩,⟨(R (R Z1763 u66 66) u97 97),Z3328,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R (R Z2138 u44 44) u170 170),Z4022,(R (R Z2138 u44 44) u170 170),(R (R Z2138 u44 44) u170 170)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2251,Z4071,(R u1 Z103 1)⟩,⟨(R (R Z824 u76 76) u79 79),(R (R (R Z2590 u82 82) u113 113) u116 116),(R (R Z824 u76 76) u79 79),(R (R Z824 u76 76) u79 79)⟩,⟨Z1504,(R u60 (R u57 Z3001 57) 60),Z1504,Z1504⟩,⟨(R Z1869 u116 116),Z3746,(R Z1869 u116 116),(R Z1869 u116 116)⟩⟩,⟨⟨Z459,Z2348,Z4133,Z459⟩,⟨(R u21 Z1081 21),(R u60 (R u52 Z2667 52) 60),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1571,(R u57 Z3117 57),Z1571,Z1571⟩,⟨(R u101 Z1938 101),Z3901,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R u12 Z515 12),Z2388,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u57 Z1251 57),(R (R u120 (R Z2906 u116 116) 120) u128 128),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1726,(R (R Z3232 u64 64) u191 191),Z1726,Z1726⟩,⟨(R u120 Z2051 120),(R u81 Z3984 81),(R u120 Z2051 120),(R u120 Z2051 120)⟩⟩,⟨⟨Z698,(R Z2434 u79 79),Z698,Z698⟩,⟨(R (R Z1365 u28 28) u155 155),(R u121 Z2940 121),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z1774,Z3521,Z1774,Z1774⟩,⟨Z2164,Z4032,Z2164,Z2164⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R u37 Z2278 37),Z4103,(R u12 Z152 12)⟩,⟨Z944,(R u52 Z2604 52),Z944,Z944⟩,⟨Z1516,(R u57 Z3012 57),Z1516,Z1516⟩,⟨(R u101 Z1891 101),Z3795,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u12 Z471 12),Z2359,Z4152,(R u12 Z471 12)⟩,⟨(R u21 Z1131 21),(R (R Z2776 u53 53) u56 56),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u93 93),(R u121 Z3143 121),(R (R (R Z1603 u79 79) u87 87) u93 93),(R (R (R Z1603 u79 79) u87 87) u93 93)⟩,⟨(R u37 Z1970 37),Z3907,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R u12 Z521 12),Z2394,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R (R Z1310 u28 28) u154 154),(R u57 Z2918 57),(R (R Z1310 u28 28) u154 154),(R (R Z1310 u28 28) u154 154)⟩,⟨(R Z1735 u33 33),(R Z3260 u128 128),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u57 Z2067 57),(R u81 Z3996 81),(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨Z777,(R (R (R Z2461 u44 44) u64 64) u176 176),Z777,Z777⟩,⟨(R (R Z1391 u83 83) u89 89),(R u60 (R u57 Z2950 57) 60),(R (R Z1391 u83 83) u89 89),(R (R Z1391 u83 83) u89 89)⟩,⟨Z1796,Z3613,Z1796,Z1796⟩,⟨Z2170,Z4040,Z2170,Z2170⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z2195 u44 44) u171 171),Z4053,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u15 Z787 15),(R Z2487 u128 128),(R u15 Z787 15),(R u15 Z787 15)⟩,⟨Z1431,(R u121 Z2977 121),Z1431,Z1431⟩,⟨(R (R Z1815 u67 67) u97 97),Z3651,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩⟩,⟨⟨Z164,Z2330,Z4112,Z164⟩,⟨(R u52 Z1005 52),(R (R Z2646 u83 83) u113 113),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1542,(R u121 Z3039 121),Z1542,Z1542⟩,⟨(R u37 Z1907 37),Z3824,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z478,Z2369,Z478,Z478⟩,⟨Z1225,Z2806,Z1225,Z1225⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z3181 u64 64) u190 190),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩,⟨(R u101 Z1998 101),Z3943,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R (R (R (R Z560 u67 67) u73 73) u76 76) u79 79),(R u15 Z2402 15),(R (R (R (R Z560 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z560 u67 67) u73 73) u76 76) u79 79)⟩,⟨(R Z1337 u89 89),(R u57 Z2928 57),(R Z1337 u89 89),(R Z1337 u89 89)⟩,⟨(R (R Z1760 u66 66) u97 97),Z3321,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u121 Z2093 121),(R u81 Z4014 81),(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2221,Z4064,(R u1 Z90 1)⟩,⟨Z818,(R u52 Z2557 52),Z818,Z818⟩,⟨(R u21 Z1452 21),(R u121 Z2981 121),(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R (R Z1840 u44 44) u164 164),Z3666,(R (R Z1840 u44 44) u164 164),(R (R Z1840 u44 44) u164 164)⟩⟩,⟨⟨(R u1 Z414 1),Z2343,Z4125,(R u1 Z414 1)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u60 (R u52 Z2656 52) 60),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u15 Z1559 15),(R u57 Z3106 57),(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨(R u101 Z1932 101),Z3868,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z2382,(R (R (R Z509 u66 66) u73 73) u76 76),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,⟨(R u57 Z1239 57),(R u120 Z2840 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1658 u128 128),(R Z3208 u128 128),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2046,Z3954,Z2046,Z2046⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2414,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R (R Z1362 u28 28) u155 155),(R u121 Z2933 121),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨Z1765,Z3359,Z1765,Z1765⟩,⟨(R (R Z2140 u44 44) u170 170),Z4023,(R (R Z2140 u44 44) u170 170),(R (R Z2140 u44 44) u170 170)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2254,Z4072,(R u1 Z104 1)⟩,⟨Z894,(R (R (R Z2591 u82 82) u113 113) u116 116),Z894,Z894⟩,⟨Z1507,(R u60 (R u57 Z3002 57) 60),Z1507,Z1507⟩,⟨(R u37 Z1875 37),Z3756,(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩,⟨⟨(R u12 Z460 12),Z2354,Z4141,(R u12 Z460 12)⟩,⟨(R u21 Z1083 21),(R (R u52 Z2670 52) u56 56),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u15 Z1572 15),(R u57 Z3118 57),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u37 Z1959 37),Z3902,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨(R u12 Z516 12),(R u15 Z2389 15),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R Z1256 u17 17),(R (R u120 Z2909 120) u128 128),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z1727,(R (R Z3233 u64 64) u191 191),Z1727,Z1727⟩,⟨(R u120 Z2054 120),(R u81 Z3986 81),(R u120 Z2054 120),(R u120 Z2054 120)⟩⟩,⟨⟨Z700,Z2437,Z700,Z700⟩,⟨(R (R Z1366 u28 28) u155 155),(R u121 (R (R Z2945 u89 89) u113 113) 121),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨Z1782,Z3524,Z1782,Z1782⟩,⟨Z2165,Z4033,Z2165,Z2165⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R u37 Z2287 37),Z4104,(R u12 Z155 12)⟩,⟨Z945,(R (R Z2641 u113 113) u116 116),Z945,Z945⟩,⟨Z1518,(R u57 Z3015 57),Z1518,Z1518⟩,⟨(R u101 Z1895 101),Z3810,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R u12 Z472 12),Z2361,Z4153,(R u12 Z472 12)⟩,⟨(R u21 Z1133 21),(R u120 Z2790 120),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1606,Z3158,Z1606,Z1606⟩,⟨(R u101 Z1985 101),Z3908,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨(R u12 Z522 12),(R u15 Z2395 15),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1311 u28 28) u154 154),(R u57 Z2921 57),(R (R Z1311 u28 28) u154 154),(R (R Z1311 u28 28) u154 154)⟩,⟨Z1749,(R Z3261 u128 128),Z1749,Z1749⟩,⟨(R u57 Z2070 57),(R u81 Z3998 81),(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨(R u15 (R u12 Z778 12) 15),(R Z2482 u128 128),(R u15 (R u12 Z778 12) 15),(R u15 (R u12 Z778 12) 15)⟩,⟨(R (R Z1393 u83 83) u89 89),(R u57 Z2951 57),(R (R Z1393 u83 83) u89 89),(R (R Z1393 u83 83) u89 89)⟩,⟨Z1799,Z3632,Z1799,Z1799⟩,⟨(R (R Z2191 u44 44) u171 171),Z4041,(R (R Z2191 u44 44) u171 171),(R (R Z2191 u44 44) u171 171)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2217,Z4054,(R u1 Z37 1)⟩,⟨(R u12 Z788 12),(R (R (R Z2511 u17 17) u33 33) u53 53),(R u12 Z788 12),(R u12 Z788 12)⟩,⟨(R (R Z1445 u76 76) u124 124),(R u121 Z2978 121),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z1818,Z3661,Z1818,Z1818⟩⟩,⟨⟨(R (R (R Z188 u66 66) u67 67) u76 76),Z2332,Z4113,(R (R (R Z188 u66 66) u67 67) u76 76)⟩,⟨(R (R Z1036 u82 82) u83 83),(R u60 (R u52 Z2649 52) 60),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1545,(R u121 Z3040 121),Z1545,Z1545⟩,⟨(R u37 Z1908 37),Z3825,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨Z504,Z2370,Z504,Z504⟩,⟨(R u120 Z1226 120),Z2823,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1643,(R (R Z3184 u64 64) u190 190),Z1643,Z1643⟩,⟨Z2016,Z3944,Z2016,Z2016⟩⟩,⟨⟨(R u12 Z566 12),Z2409,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R (R Z1338 u82 82) u89 89),(R (R u57 Z2929 57) u185 185),(R (R Z1338 u82 82) u89 89),(R (R Z1338 u82 82) u89 89)⟩,⟨(R (R Z1761 u66 66) u97 97),Z3322,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u121 Z2096 121),(R u81 Z4016 81),(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2222,Z4068,(R u1 Z91 1)⟩,⟨Z819,(R (R Z2588 u113 113) u116 116),Z819,Z819⟩,⟨(R u21 Z1458 21),(R u121 Z2982 121),(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R Z1865 u116 116),Z3668,(R Z1865 u116 116),(R Z1865 u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z2345,Z4131,(R u1 Z415 1)⟩,⟨(R u21 Z1078 21),(R u60 (R u52 Z2661 52) 60),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1560,(R u57 Z3111 57),Z1560,Z1560⟩,⟨(R u101 Z1936 101),Z3896,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z512,Z2383,Z512,Z512⟩,⟨(R u57 Z1245 57),(R (R Z2858 u87 87) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1712,(R Z3210 u128 128),Z1712,Z1712⟩,⟨Z2048,Z3960,Z2048,Z2048⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z2416,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R (R Z1363 u28 28) u155 155),(R u121 Z2935 121),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z1770,Z3500,Z1770,Z1770⟩,⟨(R (R Z2141 u44 44) u170 170),Z4025,(R (R Z2141 u44 44) u170 170),(R (R Z2141 u44 44) u170 170)⟩⟩⟩,⟨⟨⟨Z141,Z2260,Z4077,Z141⟩,⟨Z898,Z2594,Z898,Z898⟩,⟨Z1513,(R u60 (R u57 Z3003 57) 60),Z1513,Z1513⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3769,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨(R u12 Z462 12),Z2356,Z4146,(R u12 Z462 12)⟩,⟨(R u21 Z1085 21),Z2753,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u15 Z1573 15),(R u121 Z3132 121),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u37 Z1960 37),Z3903,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R u15 Z2391 15),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1288,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z1288,Z1288⟩,⟨Z1729,(R (R Z3234 u64 64) u191 191),Z1729,Z1729⟩,⟨Z2055,(R u81 Z3988 81),Z2055,Z2055⟩⟩,⟨⟨Z723,(R (R (R Z2458 u44 44) u64 64) u176 176),Z723,Z723⟩,⟨(R (R Z1389 u83 83) u89 89),(R u60 (R u57 Z2947 57) 60),(R (R Z1389 u83 83) u89 89),(R (R Z1389 u83 83) u89 89)⟩,⟨Z1785,Z3525,Z1785,Z1785⟩,⟨Z2166,Z4038,Z2166,Z2166⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R u101 Z2304 101),Z4105,(R u12 Z158 12)⟩,⟨(R Z959 u17 17),(R (R (R Z2642 u83 83) u113 113) u116 116),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1519,(R u121 Z3036 121),Z1519,Z1519⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3816,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨(R u12 Z473 12),Z2366,Z4167,(R u12 Z473 12)⟩,⟨(R u21 Z1140 21),(R u120 Z2791 120),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z3178,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩,⟨(R u101 Z1986 101),Z3910,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨Z528,(R u15 Z2398 15),Z528,Z528⟩,⟨(R (R Z1312 u28 28) u154 154),(R u57 Z2922 57),(R (R Z1312 u28 28) u154 154),(R (R Z1312 u28 28) u154 154)⟩,⟨Z1750,(R Z3262 u128 128),Z1750,Z1750⟩,⟨(R u57 Z2074 57),(R u81 Z4000 81),(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨(R u15 (R u12 Z782 12) 15),(R Z2484 u128 128),(R u15 (R u12 Z782 12) 15),(R u15 (R u12 Z782 12) 15)⟩,⟨Z1421,(R u57 Z2952 57),Z1421,Z1421⟩,⟨Z1808,Z3635,Z1808,Z1808⟩,⟨(R (R Z2192 u44 44) u171 171),Z4043,(R (R Z2192 u44 44) u171 171),(R (R Z2192 u44 44) u171 171)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2218,Z4058,(R u1 Z39 1)⟩,⟨(R u12 Z794 12),Z2541,(R u12 Z794 12),(R u12 Z794 12)⟩,⟨(R (R Z1446 u76 76) u124 124),(R u121 Z2979 121),(R (R Z1446 u76 76) u124 124),(R (R Z1446 u76 76) u124 124)⟩,⟨(R u52 Z1821 52),Z3663,(R u52 Z1821 52),(R u52 Z1821 52)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z2335,Z4114,(R (R (R Z189 u66 66) u67 67) u76 76)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R u52 Z2650 52),(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨(R (R Z1550 u86 86) u93 93),(R u121 Z3041 121),(R (R Z1550 u86 86) u93 93),(R (R Z1550 u86 86) u93 93)⟩,⟨(R u37 Z1910 37),Z3854,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u76 76),Z2372,(R (R (R Z506 u66 66) u73 73) u76 76),(R (R (R Z506 u66 66) u73 73) u76 76)⟩,⟨(R u120 Z1227 120),(R (R Z2829 u53 53) u56 56),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨Z1644,(R Z3205 u128 128),Z1644,Z1644⟩,⟨(R u120 Z2043 120),Z3945,(R u120 Z2043 120),(R u120 Z2043 120)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z2411,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R (R Z1339 u82 82) u89 89),(R u121 Z2930 121),(R (R Z1339 u82 82) u89 89),(R (R Z1339 u82 82) u89 89)⟩,⟨(R (R Z1762 u66 66) u97 97),Z3327,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u121 Z2102 121),Z4018,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2250,Z4069,(R u1 Z92 1)⟩,⟨Z823,(R (R (R Z2589 u82 82) u113 113) u116 116),Z823,Z823⟩,⟨Z1500,(R u60 (R u57 Z3000 57) 60),Z1500,Z1500⟩,⟨(R Z1867 u116 116),Z3670,(R Z1867 u116 116),(R Z1867 u116 116)⟩⟩,⟨⟨(R u1 Z420 1),Z2346,Z4132,(R u1 Z420 1)⟩,⟨(R u21 Z1080 21),(R u60 (R u52 Z2662 52) 60),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u15 Z1563 15),(R u57 Z3112 57),(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨(R u101 Z1937 101),(R u81 Z3899 81),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z2385,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u57 Z1248 57),(R u120 Z2888 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1723,Z3211,Z1723,Z1723⟩,⟨(R u120 Z2049 120),(R u81 Z3982 81),(R u120 Z2049 120),(R u120 Z2049 120)⟩⟩,⟨⟨(R (R (R (R Z665 u69 69) u73 73) u79 79) u93 93),Z2425,(R (R (R (R Z665 u69 69) u73 73) u79 79) u93 93),(R (R (R (R Z665 u69 69) u73 73) u79 79) u93 93)⟩,⟨(R (R Z1364 u28 28) u155 155),(R u121 Z2937 121),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z1773,Z3519,Z1773,Z1773⟩,⟨(R (R Z2143 u44 44) u170 170),Z4027,(R (R Z2143 u44 44) u170 170),(R (R Z2143 u44 44) u170 170)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z2276,Z4078,(R u12 Z149 12)⟩,⟨Z941,(R u52 Z2600 52),Z941,Z941⟩,⟨Z1515,(R u57 Z3011 57),Z1515,Z1515⟩,⟨(R u101 Z1889 101),Z3773,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u12 Z463 12),Z2358,Z4147,(R u12 Z463 12)⟩,⟨(R u21 Z1130 21),Z2770,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1586,(R u121 Z3137 121),Z1586,Z1586⟩,⟨(R u37 Z1969 37),Z3906,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R u15 Z2392 15),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1309 u28 28) u154 154),(R (R u120 (R Z2911 u116 116) 120) u128 128),(R (R Z1309 u28 28) u154 154),(R (R Z1309 u28 28) u154 154)⟩,⟨Z1732,(R Z3258 u128 128),Z1732,Z1732⟩,⟨(R u120 Z2057 120),(R u81 Z3994 81),(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1390 u89 89),(R u60 (R u57 Z2949 57) 60),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R Z1788 u33 33),Z3560,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2169,Z4039,Z2169,Z2169⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z2325,Z4106,(R u12 Z159 12)⟩,⟨Z989,(R (R (R Z2643 u83 83) u113 113) u116 116),Z989,Z989⟩,⟨Z1538,(R u121 Z3037 121),Z1538,Z1538⟩,⟨Z1905,Z3820,Z1905,Z1905⟩⟩,⟨⟨(R u12 Z474 12),Z2367,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u21 Z1142 21),(R u120 Z2793 120),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z3179 u64 64) u190 190),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩,⟨(R u101 Z1995 101),Z3911,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R u15 Z531 15),Z2399,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1314 u28 28) u154 154),(R u57 Z2924 57),(R (R Z1314 u28 28) u154 154),(R (R Z1314 u28 28) u154 154)⟩,⟨Z1752,Z3317,Z1752,Z1752⟩,⟨(R u57 Z2076 57),(R u81 Z4002 81),(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨(R u15 (R u12 Z783 12) 15),(R Z2485 u128 128),(R u15 (R u12 Z783 12) 15),(R u15 (R u12 Z783 12) 15)⟩,⟨Z1422,(R u57 Z2953 57),Z1422,Z1422⟩,⟨(R (R Z1813 u67 67) u97 97),Z3639,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R (R Z2193 u44 44) u171 171),Z4049,(R (R Z2193 u44 44) u171 171),(R (R Z2193 u44 44) u171 171)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1885733 ok1885733)
