import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2608124 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 136351657132200) (lf 193520556818524) (lf 139648580960286)) (node (lf 99516339626131) (lf 140200551768223) (lf 2056371) (lf 99516339626131)) (node (lf 8191210140627843072142) (lf 14966989007) (lf 3227907) (lf 8191210140627843072142)) (node (lf 3288719399) (lf 14698569883) (lf 3359063) (lf 3288719399))) (node (node (lf 11208302727) (lf 68723839311931) (lf 15637979301) (lf 1474612)) (node (lf 5838921751) (lf 1459212463857246212) (lf 17114833147) (lf 5838921751)) (node (lf 11611218085) (lf 14430150867) (lf 3473689) (lf 11611218085)) (node (lf 35737416572945) (lf 123709890977949) (lf 3457383) (lf 35737416572945))) (node (node (lf 112710479126669) (lf 139100905971885) (lf 1071984270166999206) (lf 138551351017536)) (node (lf 10404369013426366930962) (lf 126457663250566) (lf 1153060609606779068) (lf 10404369013426366930962)) (node (lf 127005875364007) (lf 1761367) (lf 3244331) (lf 127005875364007)) (node (lf 33538661720085) (lf 53332690034775) (lf 3391869) (lf 33538661720085))) (node (node (lf 10403111059) (lf 69823216607263) (lf 16980484301) (lf 138553498501216)) (node (lf 103914654638229) (lf 14027432133) (lf 1153061708313116862) (lf 103914654638229)) (node (lf 8560081976655523119240) (lf 999917328870719638) (lf 3522881) (lf 8560081976655523119240)) (node (lf 12282388631) (lf 140202833862871) (lf 105563585773596) (lf 12282388631)))) (node (node (node (lf 9798992004) (lf 4228358203) (lf 141302345474257) (lf 116559507521576)) (node (lf 117110136348821) (lf 9371810785588483047582) (lf 137454121795762) (lf 117110136348821)) (node (lf 123705863954589) (lf 16040714439) (lf 3326211) (lf 123705863954589)) (node (lf 7449600047) (lf 53332555817045) (lf 3539287) (lf 7449600047))) (node (node (lf 13355901063) (lf 35738221912093) (lf 127558517031076) (lf 105565330604086)) (node (lf 118209782145171) (lf 116561924366468) (lf 17114816699) (lf 118209782145171)) (node (lf 12148056197) (lf 14430134419) (lf 3490079) (lf 12148056197)) (node (lf 106114751766673) (lf 123709890928845) (lf 3285391) (lf 106114751766673))) (node (node (lf 96217938927759) (lf 9298023808194401632412) (lf 1908841) (lf 1736788)) (node (lf 102815008776339) (lf 1477237857751449608) (lf 210015244632158) (lf 102815008776339)) (node (lf 1035927981128999046) (lf 188022327394326) (lf 3211569) (lf 1035927981128999046)) (node (lf 12148170901) (lf 53332690001951) (lf 3441023) (lf 12148170901))) (node (node (lf 7748434236364146507923) (lf 106115691372719) (lf 1957999) (lf 138553901154406)) (node (lf 8117414155484147122316) (lf 15906480325) (lf 141304359002305) (lf 8117414155484147122316)) (node (lf 1532077) (lf 136904298930389) (lf 3342663) (lf 1532077)) (node (lf 12953510069) (lf 140202833862815) (lf 1277980) (lf 12953510069)))) (node (node (node (lf 11074084997) (lf 12819325083) (lf 9445746397716005191840) (lf 138549740404776)) (node (lf 2080563219) (lf 175926223011888) (lf 1024085) (lf 2080563219)) (node (lf 123705863938193) (lf 16040714383) (lf 3482023) (lf 123705863938193)) (node (lf 12819226791) (lf 68725987057749) (lf 3318163) (lf 12819226791))) (node (node (lf 2751537157) (lf 139101174472891) (lf 1612349146718330950) (lf 1490998)) (node (lf 118209782145159) (lf 5839052807) (lf 1711436585126035516) (lf 118209782145159)) (node (lf 56628540153895) (lf 121510599237843) (lf 3227943) (lf 56628540153895)) (node (lf 12282405043) (lf 123709890863261) (lf 3252619) (lf 12282405043))) (node (node (lf 7674638256168252850312) (lf 35738356211759) (lf 8121032745) (lf 123159664394326)) (node (lf 837756402579759250) (lf 1695949) (lf 141304358985967) (lf 837756402579759250)) (node (lf 10920940888539839889416) (lf 122610110881991) (lf 3473719) (lf 10920940888539839889416)) (node (lf 846776247694688404) (lf 52232909938719) (lf 92368640737296) (lf 846776247694688404))) (node (node (lf 5704425491) (lf 140200686117039) (lf 140203773452495) (lf 2080894)) (node (lf 10551960982613777367054) (lf 8707854109071898083468) (lf 141304224751809) (lf 10551960982613777367054)) (node (lf 3288703013) (lf 6376104027) (lf 3195211) (lf 3288703013)) (node (lf 16711688375) (lf 140202699579599) (lf 100066161770526) (lf 16711688375)))) (node (node (node (lf 13221666949) (lf 9224227824150620029082) (lf 1892579) (lf 116560312827956)) (node (lf 3691241495) (lf 106115557105825) (lf 25233924200) (lf 3691241495)) (node (lf 29140078370853) (lf 6510223377) (lf 3277077) (lf 29140078370853)) (node (lf 16040452239) (lf 68725987057693) (lf 3490145) (lf 16040452239))) (node (node (lf 92918464454791) (lf 139101174472885) (lf 128108608413863) (lf 117660629778496)) (node (lf 18790662164) (lf 118211393151111) (lf 139105067180221) (lf 18790662164)) (node (lf 10847144912193109417990) (lf 990910679573217428) (lf 3457321) (lf 10847144912193109417990)) (node (lf 12282388627) (lf 139103053717661) (lf 3506553) (lf 12282388627))) (node (node (lf 10134659219) (lf 69823350956063) (lf 16712016041) (lf 139652339056726)) (node (lf 33537050976269) (lf 5436448837) (lf 140204578824383) (lf 33537050976269)) (node (lf 11879653543) (lf 999917878962176198) (lf 3350935) (lf 11879653543)) (node (lf 170428463505430) (lf 123710025195735) (lf 139647641436176) (lf 170428463505430))) (node (node (lf 3556941829) (lf 140200551866527) (lf 131407076245678) (lf 3556941829)) (node (lf 7010483411371519295630) (lf 6375989319) (lf 1157563659344150720) (lf 7010483411371519295630)) (node (lf 11611185293) (lf 16846135515) (lf 3342667) (lf 11611185293)) (node (lf 16711590057) (lf 9371954918371161194702) (lf 123155906297886) (lf 16711590057))))) (node (node (node (node (lf 1106053) (lf 136352328237224) (lf 193520556818512) (lf 98967321215016)) (node (lf 117108525670547) (lf 7084410014100092207262) (lf 1859795) (lf 117108525670547)) (node (lf 8191210140077751713934) (lf 16040730831) (lf 3252619) (lf 8191210140077751713934)) (node (lf 4228259887) (lf 16846119067) (lf 3424599) (lf 4228259887))) (node (node (lf 13355786375) (lf 35738221977645) (lf 15906414757) (lf 136351522422836)) (node (lf 47832447049751) (lf 14295867589) (lf 16980599003) (lf 47832447049751)) (node (lf 12148088997) (lf 14698586323) (lf 3490073) (lf 12148088997)) (node (lf 11215841098488869093392) (lf 139103053766869) (lf 3539303) (lf 11215841098488869093392))) (node (node (lf 112711552966797) (lf 139100905971869) (lf 1044962122311188646) (lf 139650862661696)) (node (lf 87421711769747) (lf 5436399625) (lf 1139548160517701820) (lf 87421711769747)) (node (lf 127005338427527) (lf 52232641372183) (lf 3260715) (lf 127005338427527)) (node (lf 1387141674136010772) (lf 69825498701915) (lf 3416479) (lf 1387141674136010772))) (node (node (lf 12013723795) (lf 106115691405495) (lf 16980484269) (lf 139653010145376)) (node (lf 121506840682637) (lf 14832771277) (lf 1148555359906676926) (lf 121506840682637)) (node (lf 385069) (lf 123709622509781) (lf 3547567) (lf 385069)) (node (lf 12819292327) (lf 123710025162911) (lf 117658213859356) (lf 12819292327)))) (node (node (node (lf 1409359877) (lf 12819341499) (lf 141302345474209) (lf 117659019165736)) (node (lf 117110136283269) (lf 1581121) (lf 1024121) (lf 117110136283269)) (node (lf 123705863954577) (lf 13893165199) (lf 3350935) (lf 123705863954577)) (node (lf 11879702695) (lf 68725987057755) (lf 3277149) (lf 11879702695))) (node (node (lf 13356032135) (lf 68723839311917) (lf 129757540286628) (lf 117659958689846)) (node (lf 100615985488007) (lf 1630279) (lf 16846119099) (lf 100615985488007)) (node (lf 810742502202318980) (lf 981902380739747986) (lf 3522847) (lf 810742502202318980)) (node (lf 106114751733905) (lf 139103322218709) (lf 3309935) (lf 106114751733905))) (node (node (lf 113811198828687) (lf 1564735) (lf 8121032807) (lf 136353669906516)) (node (lf 120407194820755) (lf 1477237857751433224) (lf 210015244632126) (lf 120407194820755)) (node (lf 1384489) (lf 1540282755446259734) (lf 3391797) (lf 1384489)) (node (lf 12685058213) (lf 69825498701903) (lf 3506559) (lf 12685058213))) (node (node (lf 1220629) (lf 106115691372703) (lf 69826438291535) (lf 139653412798566)) (node (lf 8117414157133615890572) (lf 13758931085) (lf 141304358969569) (lf 8117414157133615890572)) (node (lf 1532079) (lf 123159866687700) (lf 3424585) (lf 1532079)) (node (lf 12282405033) (lf 140202699612375) (lf 139648446742556) (lf 12282405033)))) (node (node (node (lf 13221568645) (lf 16845889723) (lf 9445746397716005126304) (lf 139649252048936)) (node (lf 3691175955) (lf 106115691421857) (lf 1024053) (lf 3691175955)) (node (lf 123708011454621) (lf 1712209) (lf 3514795) (lf 123708011454621)) (node (lf 11745419407) (lf 53332555767837) (lf 3375457) (lf 11745419407))) (node (node (lf 73733) (lf 103916399665309) (lf 1612349146718330918) (lf 138550679928886)) (node (lf 819742003734659206) (lf 6912794631) (lf 141304224768237) (lf 819742003734659206)) (node (lf 56628540203047) (lf 121510330785989) (lf 3309863) (lf 56628540203047)) (node (lf 12550840499) (lf 139103322218653) (lf 3375481) (lf 12550840499))) (node (node (lf 7674638256168252833928) (lf 35738356211743) (lf 16712016103) (lf 1753174)) (node (lf 981886983952629915) (lf 1794253) (lf 141304358985951) (lf 981886983952629915)) (node (lf 10920940892388331929608) (lf 119311441649815) (lf 3506487) (lf 10920940892388331929608)) (node (lf 1499191) (lf 69825364418639) (lf 98965710602256) (lf 1499191))) (node (node (lf 1946329093) (lf 140200686117023) (lf 140203773452463) (lf 138555109113976)) (node (lf 88521357615255) (lf 1695823) (lf 141304224555201) (lf 88521357615255)) (node (lf 4094042157) (lf 6241869851) (lf 3244363) (lf 4094042157)) (node (lf 16711606441) (lf 122609976598687) (lf 105563719991326) (lf 16711606441)))) (node (node (node (lf 13221798021) (lf 1548349) (lf 15906660549) (lf 117659824472116)) (node (lf 5838725143) (lf 9445602264933595480224) (lf 17249018073) (lf 5838725143)) (node (lf 29139809902597) (lf 12396644407632502292496) (lf 3375385) (lf 29139809902597)) (node (lf 8781505959783715618958) (lf 105181121517887267174711324) (lf 3514795) (lf 8781505959783715618958))) (node (node (lf 92918464454789) (lf 139101174472877) (lf 127008828350631) (lf 123158187999296)) (node (lf 153933104447496) (lf 127007486173319) (lf 141304224653533) (lf 153933104447496)) (node (lf 127005338443943) (lf 972894631594852500) (lf 3506473) (lf 127005338443943)) (node (lf 12550824083) (lf 139103053652125) (lf 3539321) (lf 12550824083))) (node (node (lf 10403094675) (lf 69823216705591) (lf 136355080093864) (lf 126458870415456)) (node (lf 88521223397525) (lf 6241787981) (lf 1153061709118554334) (lf 88521223397525)) (node (lf 11342766217) (lf 999917878962176150) (lf 3375425) (lf 11342766217)) (node (lf 170427993604118) (lf 140202833862875) (lf 92369446043676) (lf 170427993604118))) (node (node (lf 5704425477) (lf 105015642808479) (lf 139654017433774) (lf 5704425477)) (node (lf 8191075032088930599054) (lf 7449731143) (lf 3162371) (lf 8191075032088930599054)) (node (lf 15906218149) (lf 14967070931) (lf 3391821) (lf 15906218149)) (node (lf 16711688361) (lf 8265145767599913156766) (lf 126454441230366) (lf 16711688361))))) (node (node (node (node (lf 1204357) (lf 136352328220840) (lf 193520556802128) (lf 100066832859176)) (node (lf 117110136283283) (lf 9371810785588751548590) (lf 1859763) (lf 117110136283283)) (node (lf 88521357631633) (lf 14027448463) (lf 3260675) (lf 88521357631633)) (node (lf 3288719375) (lf 9224371956933029675162) (lf 3473751) (lf 3288719375))) (node (node (lf 13355835527) (lf 35738221977629) (lf 129757943185604) (lf 138550545711156)) (node (lf 100615985488019) (lf 13758931077) (lf 16980598971) (lf 100615985488019)) (node (lf 11342749829) (lf 14295916691) (lf 3522841) (lf 11342749829)) (node (lf 106114751783081) (lf 121510733455517) (lf 3178861) (lf 106114751783081))) (node (node (lf 918828892453707908) (lf 139100905906333) (lf 1071984270166769830) (lf 117661971955796)) (node (lf 102815008792731) (lf 1477224662940811272) (lf 1153060608667254972) (lf 102815008792731)) (node (lf 127005875298439) (lf 188022797295686) (lf 3309867) (lf 127005875298439)) (node (lf 12685058227) (lf 53332690001999) (lf 3359103) (lf 12685058227))) (node (node (lf 12013756563) (lf 106115691405471) (lf 15906480301) (lf 1884262)) (node (lf 121508719763613) (lf 15906513101) (lf 141304359002361) (lf 121508719763613)) (node (lf 163831125229612) (lf 136903762043093) (lf 3227973) (lf 163831125229612)) (node (lf 12282290327) (lf 140202833862863) (lf 123155772080156) (lf 12282290327)))) (node (node (node (lf 2483200005) (lf 12685107355) (lf 9445746397716005191888) (lf 126455112319016)) (node (lf 810733704834072708) (lf 175926223028284) (lf 991317) (lf 810733704834072708)) (node (lf 123708011454623) (lf 16040845519) (lf 3416479) (lf 123708011454623)) (node (lf 11879702671) (lf 53332555816989) (lf 3293533) (lf 11879702671))) (node (node (lf 2751537159) (lf 68723839311901) (lf 1892455) (lf 123157516910646)) (node (lf 118208171532423) (lf 5839118407) (lf 1144052860663316666) (lf 118208171532423)) (node (lf 1368103) (lf 1744981) (lf 3178789) (lf 1368103)) (node (lf 864788446912544936) (lf 123709890928797) (lf 3342703) (lf 864788446912544936))) (node (node (lf 7674566190327676371080) (lf 35738356244535) (lf 66527500754985) (lf 138552693194836)) (node (lf 120409073901723) (lf 647245) (lf 210015244501054) (lf 120409073901723)) (node (lf 26940786663433) (lf 122610110882003) (lf 3359031) (lf 26940786663433)) (node (lf 12685058197) (lf 69825498701855) (lf 3539327) (lf 12685058197))) (node (node (lf 1946329107) (lf 140200686117047) (lf 69826438291503) (lf 2031736)) (node (lf 10551960982613777399830) (lf 15906611405) (lf 141304358969537) (lf 10551960982613777399830)) (node (lf 12483674284) (lf 136354476007638) (lf 3457353) (lf 12483674284)) (node (lf 16711606453) (lf 122610245099679) (lf 92369580261406) (lf 16711606453)))) (node (node (node (lf 11074117765) (lf 12550824091) (lf 9445746397715736690848) (lf 100067638165556)) (node (lf 5838659603) (lf 12953559217) (lf 696373) (lf 5838659603)) (node (lf 123708011454609) (lf 6510223439) (lf 3547567) (lf 123708011454609)) (node (lf 16040452263) (lf 68725987057741) (lf 3408225) (lf 16040452263))) (node (node (lf 139273) (lf 139100906021045) (lf 1612345848116068390) (lf 139650191573046)) (node (lf 1543675913) (lf 12027736550504854511622) (lf 141304224768221) (lf 1543675913)) (node (lf 56628540137479) (lf 117112149942421) (lf 3375401) (lf 56628540137479)) (node (lf 12148170899) (lf 139103053717709) (lf 3424633) (lf 12148170899))) (node (node (lf 1812111379) (lf 69823350956087) (lf 15638257833) (lf 136353804124246)) (node (lf 981886983818403986) (lf 1794255) (lf 141304358887647) (lf 981886983818403986)) (node (lf 10920940892388331913224) (lf 122609976631495) (lf 3522871) (lf 10920940892388331913224)) (node (lf 1396149973036613654) (lf 69825364418591) (lf 1179664) (lf 1396149973036613654))) (node (node (lf 3557007381) (lf 105015911309471) (lf 131407143362735) (lf 139654620758136)) (node (lf 105014166282395) (lf 5436465223) (lf 1157564759124213952) (lf 105014166282395)) (node (lf 15906250925) (lf 14967087323) (lf 3260747) (lf 15906250925)) (node (lf 12953493673) (lf 140202699579551) (lf 116558836432926) (lf 12953493673)))) (node (node (node (lf 1006706695) (lf 35738222026805) (lf 15906709701) (lf 123157382692916)) (node (lf 3691175943) (lf 1613893) (lf 16712016089) (lf 3691175943)) (node (lf 1315079681447600132) (lf 123159329751244) (lf 3408153) (lf 1315079681447600132)) (node (lf 35737416622121) (lf 123709890978005) (lf 3539297) (lf 35737416622121))) (node (node (lf 92368171745412) (lf 139101174472861) (lf 131407143297191) (lf 1572928)) (node (lf 18790662152) (lf 127008023044231) (lf 1153060609606910172) (lf 18790662152)) (node (lf 127005875314855) (lf 990909030104334484) (lf 3522857) (lf 127005875314855)) (node (lf 837769598330101906) (lf 9298167940976811278492) (lf 3187075) (lf 837769598330101906))) (node (node (lf 12013707411) (lf 69823216672815) (lf 1941613) (lf 1835104)) (node (lf 103914654638235) (lf 6241755205) (lf 1153061709118554302) (lf 103914654638235)) (node (lf 11342749833) (lf 972895731106496662) (lf 3440961) (lf 11342749833)) (node (lf 1396149973036613654) (lf 123710025195679) (lf 98966515908636) (lf 1396149973036613654))) (node (node (lf 5704687637) (lf 140200551833775) (lf 2056419) (lf 5704687637)) (node (lf 8191210140627843104918) (lf 7449862223) (lf 3187075) (lf 8191210140627843104918)) (node (lf 15906349229) (lf 16846151899) (lf 3211601) (lf 15906349229)) (node (lf 105565331554472) (lf 1843297) (lf 1294366) (lf 105565331554472))))) (node (node (node (node (lf 1204359) (lf 1531963) (lf 141302345490649) (lf 105564391079976)) (node (lf 117108525670533) (lf 9371810785588751548574) (lf 1728691) (lf 117108525670533)) (node (lf 106113677910173) (lf 14966972615) (lf 3293443) (lf 106113677910173)) (node (lf 7449485359) (lf 1810525) (lf 3490135) (lf 7449485359))) (node (node (lf 11208417415) (lf 68723839311925) (lf 129757943185572) (lf 139650057355316)) (node (lf 118208171532435) (lf 14295801989) (lf 17114816731) (lf 118208171532435)) (node (lf 12148121765) (lf 14698602707) (lf 3326235) (lf 12148121765)) (node (lf 106114751783057) (lf 139103053766813) (lf 3244399) (lf 106114751783057))) (node (node (lf 113809185431687) (lf 7084401006900703232156) (lf 1071983720075411622) (lf 123159530176596)) (node (lf 120407194837147) (lf 1477237857080344584) (lf 2089087) (lf 120407194837147)) (node (lf 819750800968704134) (lf 188022797295638) (lf 3326251) (lf 819750800968704134)) (node (lf 12148170917) (lf 69825498701911) (lf 3383707) (lf 12148170917))) (node (node (lf 14161240211) (lf 140200686117051) (lf 138554371571884) (lf 136354877866086)) (node (lf 8117414157133615939732) (lf 14832738501) (lf 141304359002337) (lf 8117414157133615939732)) (node (lf 1433773) (lf 136904298930391) (lf 3342661) (lf 1433773)) (node (lf 855784546461073558) (lf 123710025097375) (lf 126454307012636) (lf 855784546461073558)))) (node (node (node (lf 4630683653) (lf 12819325107) (lf 8302034753247350751392) (lf 1376296)) (node (lf 1237015) (lf 175926223028272) (lf 991285) (lf 1237015)) (node (lf 106113677893777) (lf 14966972559) (lf 3449251) (lf 106113677893777)) (node (lf 16040468655) (lf 53332555767885) (lf 3211615) (lf 16040468655))) (node (node (lf 73735) (lf 95509714816837451367415836) (lf 61029808136231) (lf 126456051843126)) (node (lf 118209782210711) (lf 6912925767) (lf 2072701) (lf 118209782210711)) (node (lf 56628003282983) (lf 1531274456545656852) (lf 3211559) (lf 56628003282983)) (node (lf 797232803100295312) (lf 139103322218701) (lf 3482023) (lf 797232803100295312))) (node (node (lf 7674638247921714299016) (lf 69823350956091) (lf 7047274537) (lf 139652204838996)) (node (lf 120409073868947) (lf 181425459019852) (lf 1720444884026638398) (lf 120409073868947)) (node (lf 10920688686960707141640) (lf 119311441748167) (lf 3424567) (lf 10920688686960707141640)) (node (lf 12148056213) (lf 69825364451415) (lf 86871082516496) (lf 12148056213))) (node (node (lf 3556941843) (lf 106115691307167) (lf 1648378493358686254) (lf 2064508)) (node (lf 10551960982613777399822) (lf 15906480269) (lf 141304224751841) (lf 10551960982613777399822)) (node (lf 1417261) (lf 1794139) (lf 3490121) (lf 1417261)) (node (lf 12953510057) (lf 140202699612319) (lf 98966650126366) (lf 12953510057)))) (node (node (node (lf 11074183301) (lf 16845856923) (lf 9445746396616225063072) (lf 105565196386356)) (node (lf 2080563207) (lf 12953559201) (lf 2039929) (lf 2080563207)) (node (lf 1351717) (lf 6510223437) (lf 3383707) (lf 1351717)) (node (lf 16040583343) (lf 53332555702301) (lf 3440993) (lf 16040583343))) (node (node (lf 335881) (lf 139100906021021) (lf 13208364209916567142438) (lf 116561118134336)) (node (lf 153933104447496) (lf 127008023109831) (lf 139105067180253) (lf 153933104447496)) (node (lf 10847144907794660253702) (lf 990910679573217476) (lf 3424553) (lf 10847144907794660253702)) (node (lf 12550856883) (lf 121510330736797) (lf 3449251) (lf 12550856883))) (node (node (lf 1812127763) (lf 69823350956079) (lf 136904835915945) (lf 138552827412566)) (node (lf 1286173) (lf 14631420108) (lf 140204578824415) (lf 1286173)) (node (lf 11342766245) (lf 118211661586583) (lf 3277117) (lf 11342766245)) (node (lf 170428463505446) (lf 105785658223678075989245982) (lf 136349106503696) (lf 170428463505446))) (node (node (lf 5704491029) (lf 140200551866551) (lf 140203773255855) (lf 139654889193596)) (node (lf 88521357582479) (lf 7449747535) (lf 1157564758855778496) (lf 88521357582479)) (node (lf 12684992677) (lf 14832853203) (lf 3293515) (lf 12684992677)) (node (lf 16711688373) (lf 140202699514015) (lf 117658348077086) (lf 16711688373)))) (node (node (node (lf 2617319431) (lf 35738222026781) (lf 15906709669) (lf 126455917625396)) (node (lf 5838659591) (lf 5704884293) (lf 140754200363224) (lf 5838659591)) (node (lf 99517413531813) (lf 114912791199888) (lf 3424537) (lf 99517413531813)) (node (lf 35737416605737) (lf 139103322218715) (lf 3359079) (lf 35737416605737))) (node (node (lf 95118293082253) (lf 103915996946589) (lf 1071984270166999238) (lf 136352327729216)) (node (lf 18790645768) (lf 117661570228358) (lf 1153060609606910140) (lf 18790645768)) (node (lf 127004935774343) (lf 990910679573102740) (lf 3162411) (lf 127004935774343)) (node (lf 1482805) (lf 1826911) (lf 3219847) (lf 1482805))) (node (node (lf 14161191059) (lf 69823216672799) (lf 200119438647340) (lf 136354475212896)) (node (lf 121508719730843) (lf 100344827939109294114897932) (lf 1153061709118423230) (lf 121508719730843)) (node (lf 15637749897) (lf 999917878962077846) (lf 3506497) (lf 15637749897)) (node (lf 12282388647) (lf 123710025162959) (lf 100066027552796) (lf 12282388647))) (node (node (lf 83418980840616371454885892) (lf 140200551833759) (lf 2056403) (lf 83418980840616371454885892)) (node (lf 8191210140627843104910) (lf 14027448519) (lf 3195139) (lf 8191210140627843104910)) (node (lf 15906218125) (lf 14967070875) (lf 3391829) (lf 15906218125)) (node (lf 136352328237236) (lf 1585320401457348688) (lf 136350046027806) (lf 136352328237236))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1233cc2530519 0x16dc2cb467b855e 0x100433fc51f0cfb 0x1a0e12f84cc8d03) (w 0x99e133827102d9 0x146c28b85810695 0x1a1e1e48685817a 0xd62344c3c90695)) (q (w 0x171c2c0468b87e2 0x14442d084348d1b 0x171c2a645118b0a 0x764347c51b0b0b) (w 0x1f4349c0b90d23 0x1a5e1e686828d2b 0x11022e0c5c30b81 0x28405c4699890a))) (q (q (w 0xcd409181d08d37 0x11c027469d890e 0x136a022c2d7008a 0x16c068404788fe) (w 0x1a3428d405b81b6 0x1a7e05e834701b7 0x172426646a1806a 0x22287c5830a1e)) (q (w 0xce400c86a38106 0x11fc19c46a5866e 0x28c0ec46a7897a 0x1aae25084bc8d53) (w 0xd1a356c5c70b89 0x1abe05183d50a1e 0x5b2344c09b0d11 0x1302132c26504de)))) (q (q (q (w 0x18fa137c4a109d2 0x1ac632f85ff021a 0x13b627684e50c81 0x13b433b84f10c85) (w 0x190e2df857089db 0x9ba359c4a10981 0x171c2c946b58472 0x100c35cc5c50d6f)) (q (w 0x128412084c08d77 0x139424f46bd89ce 0x19d4274863e8d7f 0x15fa339c4ed0ce6) (w 0x1adc2c046c18b86 0x16662cd85988d6f 0x1b1620186c38abe 0x156a363c4a1097d))) (q (q (w 0x139c35946c98b8e 0x1b362c2855a8d97 0x15da367c28f03ae 0x59416785450b22) (w 0x1b4e04280088da3 0x151a36ac2390981 0xce22a3c1650a16 0x90c26046d78642)) (q (w 0x1b6e252816c8db3 0xb5a36ec3b90671 0x152a36fc3a5076e 0x9dc0b646e18b86) (w 0x1b2636485c484ef 0x16d62ae85b70b69 0xe122cfc5c70b3d 0xe9c16b46e38946))))) (q (q (q (q (w 0x15162a281648dcb 0x1b62373c3ab0d95 0xb9c16b46e98766 0x16041a346eb86ea) (w 0x5ac0de46ed8a2e 0x1bbe0fd81f7028e 0x22378c6cd0519 0x1b7c35246f3854e)) (q (w 0x1b4e04586d28deb 0xce237bc2a70675 0x12b2375c33b0dd6 0x134e0b5837d09a6) (w 0x29c004808b0ded 0x1b340ea46f98642 0xb84172842483ab 0x954367431d863a))) (q (q (w 0xb5c15183368d9f 0x75a37ec4b50df7 0x1bc40eb46ff84aa 0x16dc2ae470184aa) (w 0xdfc1fc47038a6e 0x3e608080f9060e 0x221bfc4ab0911 0x5ac25643f980b2)) (q (w 0x144c2c383448957 0x9541e381d70aa6 0x17242db85828e0b 0x1c1e12c828e8b07) (w 0x1c2628b85810689 0x165c2b5c5b70ad5 0x1c3620182c90e17 0x153a387c4a109b5)))) (q (q (q (w 0x75c2a7c5c90b6e 0x16c428045c9899a 0x10a40bd84668e23 0x9040b64713884a) (w 0x1c442b94715846a 0x76a388c2cf0002 0x1c4a38bc5170a9a 0xf1c1a24719854e)) (q (w 0x31c1d383848e37 0x1c7e23084268e3b 0x8de11b824502d9 0xa12372c3bb0dc9) (w 0x1c8608080fb0422 0x1a2284c50b0a11 0x6dc244450b836a 0x71c0ef81fc8e47))) (q (q (w 0x1c9e25184888e4b 0xa32394c46105ad 0x1002361c4010d86 0x1a2634486b78d6e) (w 0x1384395c351093d 0x1cae39584da8e5b 0x1862397c365093d 0x7e439787318926)) (q (w 0x1cb40c881e3028e 0x124c30d47338056 0x6440f1814703f2 0x1ccc15f830709c2) (w 0xfc02747338056 0xd411685d30bba 0x146c2ad80bd051a 0x2840ee854d0a2e)))))) (q (q (q (q (q (w 0x185a2e9c4930c2a 0x5640ad85d30926 0x9cc0b6814703f2 0x12a4125819103c6) (w 0xbfc18384db09c2 0xac09682bf0616 0x142139c7330682 0x154c0ed45d3820a)) (q (w 0xd2c39ac5870a26 0x10e421e82728e6f 0xc1c25383fa84e7 0xfea39cc4e109ba) (w 0x136c244830706f6 0x7ec1418213041e 0x1ce40c881e3028e 0xff4399834104e6))) (q (q (w 0x10ec21e84390056 0x62c0ac8146841f 0x83e248820e84e7 0x1cda1bdc4a902d9) (w 0x18c41e387338142 0x4b415581f10ce2 0x18c4382863c8e6f 0x1cee09687398556)) (q (w 0x1752343c09b0d0d 0xe6439ec5e9020a 0x164c20184010632 0xff407c82ab0e12) (w 0x17bc01b86868e13 0x1c222f7c4930c06 0x7b415f85ef0616 0xf1c39d81e303ca)))) (q (q (q (w 0x194c39b802b0556 0x17062e0851c8bdf 0x19c22b7c59b0add 0x1ce433845ef8bde) (w 0x1c1424986148e13 0x1ce639986288e6f 0x17aa39bc3c70e6e 0xd403a85d90ba6)) (q (w 0x145c28d80bd0172 0xc2c17f854d0c02 0x1ccc15f81db0792 0x1cdc31a86270142) (w 0x7e40fd815902b6 0xaac32985ef027a 0x14920acc02b025a 0x149605f815b8a2a))) (q (q (w 0x5642ecc72f0c91 0x2f20acc20f0872 0x1404000420f811e 0x62c14d45018a06) (w 0x1a0405f45038322 0x3f606280fc8bd7 0xdfa2f7c49102b1 0x151c2d6437f864e)) (q (w 0x101433e85368b5b 0x14f628a853c8a6f 0x5b228ac5150aa9 0x14dc0a7413b8276) (w 0xdc2ea81a10632 0x14de2a08164829f 0xb3a2a0c037058d 0x8cc0b645558ae6))))) (q (q (q (q (w 0xdc3074233847e 0x19c4272866e847f 0x1806250872a8ae7 0x90c36c848103a1) (w 0xfbc06383848cfb 0x119421340c7894e 0x12a40ab82d702da 0x78c26d8147094e)) (q (w 0x127c39683510322 0x19dc2b983518056 0xadc21d843d0872 0x152c2e1851c8953) (w 0x15cc30086708a97 0x12a621e84390952 0x72c300c1770255 0x6c15482e7098a))) (q (q (w 0x55c3924677884a 0x55c19686768d03 0x4ac00286ee8cef 0x12240ef81c70d02) (w 0x5ec23082d70946 0xd3c0ab802b0cee 0xadc21d8439093e 0x19de24a8620869f)) (q (w 0xf402746ef83da 0x109400d82e105d6 0x18c436781a10baa 0x64c0c5860f0c7a) (w 0x128c16b86ef028e 0x10ec21c802b0912 0x1a0424884a9056e 0x4b41a784f102ae)))) (q (q (q (w 0x2400d842482af 0x10e401581570652 0xc9c39441578876 0x1a040ab84b30912) (w 0xd3c27882b70876 0x46008803c82af 0xf604c825f0d29 0x145c1a7c54d0dfd)) (q (w 0x19da34ac51b0d03 0x16bc2b646cf83f2 0x185a392c5210adb 0x1c7c16b472b892a) (w 0x100c34085928e6f 0x14342bf832e8d03 0x15fe19387368a1b 0x1cee01b80350ba1))) (q (q (w 0x109a39bc4a30e6d 0x2640ee473f88c6 0x77c39b84888e83 0x15fc15b843b0872) (w 0x1cde15b843b0872 0x1dc2f486e50cf9 0x1a5405f467d80d6 0x18c40fe863d0cfa)) (q (w 0x19da33ec60f006e 0x126c33e869583ee 0x1b3c39b82b7025a 0x19f624884a902ae) (w 0x1ec04e83890e21 0x2fc05e840100e2 0xd3c28b851b0b26 0x1a063408317062a))))))) (q (q (q (q (q (q (w 0x774372c68f0179 0xefc1ad808f0e23 0x183c12a80370d02 0x127c278863d0c62) (w 0x1cdc21c812d0cfa 0x55c36784910952 0x10ec21c81570afe 0x1b0428e4157856e)) (q (w 0x13f427d80008953 0x13f624a862489f7 0x55e24881570cdd 0x2842bfc7350691) (w 0x4b415586330c4b 0x19f60ab865703da 0xd2229cc5af0a71 0x1a06050869b01b6))) (q (q (w 0x1a2227ec67d09f9 0x27405e467d8792 0x13f624884fc8d13 0x13b41e3812d0e71) (w 0x13c40ab8639095e 0x1caa276c2ab09fa 0x13f427884ed03da 0x147e2db851e89db)) (q (w 0x1c1431845b78aba 0x18d2367c2ab0d83 0x1b3e15586cf0c4a 0x1b3a395c25303b9) (w 0x1254310812d03da 0x13b627e84e509da 0x13f61e386b70e35 0x13b60ab84ed0ca5)))) (q (q (q (w 0x18c235bc4a109b9 0xdac24f46cf8142 0xcb40ab843909da 0xe1c27e415787fa) (w 0x13f604d85f089db 0x1cd631c83c70e71 0xafa39bc2b70ca5 0x55c01587370bb2)) (q (w 0x50435b87090872 0x176621e812d0322 0x8dc106817d048d 0x122419884c1097a) (w 0x11bc12785ac8e13 0x62626484cd0312 0x100c03a83190e79 0x145c28d8593017e))) (q (q (w 0x5b40b781890b8a 0x4040818709094a 0xf1c01b86870bfa 0xc1c33886210c1e) (w 0xdac15f82f30616 0x10ec1fe842d0556 0x7940f68341093e 0x51c0f186b703be)) (q (w 0x10f421c802b0bb2 0x62601980be82df 0x17a20b7c16f0c79 0xf1c33842f380ea) (w 0xafc18387330e1e 0x16b61a082ab0c62 0xac096816f027a 0xd94329416f887a))))) (q (q (q (q (w 0x127c0ab816f0c92 0x16b4329416f8872 0x7c4324849f06ca 0x10e4015812d02de) (w 0x1c6a0b7c157087a 0x19222d6c5170b02 0xf1c32945c582ae 0x1c261d182d68bb3)) (q (w 0x1cce19d833905ce 0xcdc384c3b50e11 0x1ccc02c80090032 0xadc1b2832106b6) (w 0x17661df85d90056 0x194c39bc32106b5 0x414075473d83ca 0x17a42ea8237007e))) (q (q (w 0x1ac03a8319070e 0x164c05f84030802 0x5ba2d6c5ad0a36 0x16b42fe47438936) (w 0x14942c445ad8d0e 0x3142f4871b00ea 0x17f408185ad02da 0x183c31080370d0e)) (q (w 0xd0415f830b060e 0x128c37e41038556 0x194c18383550912 0x10ec01581030e7a) (w 0x4f40b785c50bb2 0x77c0f181e50282 0x89431041038e86 0xd3c28b855b051a)))) (q (q (q (w 0x4b42f4863104aa 0x194a09ec4f10c7a 0x4f41dc86a50642 0x1b0439c413d8056) (w 0x176409682ab027a 0x5bc27881030b8a 0x18c43828652827b 0x4f41b287350556)) (q (w 0x13c409682ab0206 0x1962081c5c502de 0x40c2b9413d8c4a 0x15ca081c16f095e) (w 0xc84399434f895e 0x194a1aac2bf06ca 0x1bca276c2ab09da 0x13b419c833f064a))) (q (q (w 0xadc24d802b0da6 0xd3c01586d306aa 0x40e0b785c50206 0x17420b7c1ed028d) (w 0x1cac01a85ed0ba6 0x144c28d8553017a 0x2842c085870a2e 0x7441de80110692)) (q (w 0x138c23f84810672 0xb5417f83070c26 0xafc050870505a2 0xd3e1fe82ab0c16) (w 0xde427187010c25 0x176c173822d05ae 0x1bd437583390676 0xac09682b70642)))))) (q (q (q (q (q (w 0x3fc2f64355887a 0xe1c07280df0cfa 0x184c271847f0672 0xd3c38283070492) (w 0x6441aa860b057e 0x181c0b3816b0326 0x7dc0a382730c0a 0x18442f7849b03da)) (q (w 0x1b4c21e812d0556 0x9ce08181f90056 0x37c33e80ff0bf9 0x194c19c838701ca) (w 0x11fc25684e10936 0xb54081843d0556 0x37e01582bf060e 0x24072c2a70851))) (q (q (w 0x37c2448325069f 0x7dc0e281cb0492 0x40c369843b0872 0x6440c9816b02ce) (w 0x6d41a740df8056 0x1bd40fb8248838b 0x37c15b83650642 0x5ac0b381030056)) (q (w 0x6d437c80b281bf 0xb9c16b83790912 0x1bac19c833b06b6 0x10ec15b83650642) (w 0xd560a0802b0da6 0x55c24d81590cdd 0x6c00441578206 0x121c19281d102b3)))) (q (q (q (w 0x55c3698339067e 0x7120abc0df0056 0x38c02741c5838e 0x4431e814f00a2) (w 0xef40e281d1022e 0x10e40968157070e 0x40c0fc86d30876 0x62c0c9827307fa)) (q (w 0xbfc16a82d101be 0x7dc0158355057e 0x171401581f902de 0x14603c80be8023) (w 0x40c06fc4930cdd 0x40e06180e681c7 0x1a120a7c6250cad 0x1c9405e4157806e))) (q (q (w 0x62e153833e82df 0x64e19281b90911 0x4600880e30c41 0x38e2a685c70a69) (w 0x193a0e2c25f0d5d 0x12543224273892a 0x85c10a848886ab 0xb3c321858e842b)) (q (w 0xc1c15f421787ae 0x13b639684e107af 0x64601581470322 0x1cc2289c4930c39) (w 0x127c28983690922 0x144c0a786328a27 0x53e155812d0942 0x136a0eac1d5051d))))) (q (q (q (q (w 0x6440fc814f07ae 0xac21e84390022 0x53c15b8350829f 0x53e21e843b0872) (w 0xac0a781e309d9 0x4f20a7c43d0872 0x18d4155849f06ce 0x440a7812d0cc6)) (q (w 0xda4139413d8872 0x4f40f68627093e 0x4421c814f0cc6 0x53e1748426827b) (w 0xcea0c8c4930cc1 0x13ac32e42738642 0x4f6008813d0ce2 0xd461ea82590999))) (q (q (w 0xf5e04c86e50e81 0x1064221443b84aa 0xfc075443d88a6 0x144e1ef835889db) (w 0x145e19383d906b1 0x1496054832906b9 0x137a29ac0a90011 0xc2423d454d87d2)) (q (w 0x11ac23686d08b03 0x163e20c84408b0f 0x16822d6c3d50d05 0xf8c20a45a18b5e) (w 0x1716210833a8b5f 0x8622e3c68d0b65 0x160c1a345d1818a 0x174e1b187368b07)))) (q (q (q (w 0x1766245848d0c99 0x110a2edc2af0ca5 0x11f426e40238046 0xb9617284168bdf) (w 0xd7a284c5090001 0x124080460787c2 0x9de13e82768c4b 0x175213ec6c9099d)) (q (w 0x158c2b046438342 0xf542c183508ac3 0x19161d583388b07 0x193611d823102d9) (w 0x12f2295c5630a55 0x8b42ef4563883a 0x8b42f346338c66 0x11f421546578cd2))) (q (q (w 0x9e426f4661897a 0x1caa33ec37b02da 0x141c00046838146 0x13fe27f80008a0f) (w 0x592000c5050001 0x150c0b245058a7e 0x14fe2b882ce82cb 0xb3a2a1c575059d)) (q (w 0x15e416745718aee 0x170c2bd82de859f 0x148e2cd852285bf 0x1412294c59b0a51) (w 0x16fc27f45058b7a 0x14fe2df853e89ff 0x1592298c5b10a61 0x16a400045658b62)))))))) (q (q (q (q (q (q (q (w 0x5962d481648003 0x16322a1c5a90a85 0x164428345758b22 0x15c62c885708a0f) (w 0x112293c5590a4d 0x94c35440458006 0x15de28a81d88ab3 0xf9416b45798b9a)) (q (w 0x5f4260457b87b6 0x16462da828c8b1b 0xa0a2cdc2af0c3d 0x128438784df032e) (w 0x2fc254832e8b53 0x1b6a197c39300ee 0x12a626284c102ea 0x5b22d8c4a109bd))) (q (q (w 0x14020d4c1a9034e 0xf0c26645bd8126 0x170e23f835c8b7f 0x1742343c073017d) (w 0xc9c38e46a58366 0x1a2354c4a307da 0x6d4034c329014e 0x1002040c0810186)) (q (w 0xf0c2df80c38d72 0x24c0ec46af8712 0x1b261e184008d83 0xfd42d846db8712) (w 0x1bae25284c08dcb 0x59611781650aad 0x1b22000c0010a31 0x22419c422f871a)))) (q (q (q (w 0x13022abc3b90a33 0x1b428346c985da 0x1be627485b08deb 0x2f22dec09d0b79) (w 0x41c2e746fd806e 0x2640ec4107821e 0x5360a680bc821f 0x14d22e7c06b0671)) (q (w 0x61c26545358162 0x13a436341838306 0x7440d882028e0b 0x1c9613f85b08e3b) (w 0x1c72000c00100fd 0xbf4218407f822e 0x56c2dd42f985f2 0x1cb618a855485fb))) (q (q (w 0x744398c4810981 0x18f239ac2390e67 0x19bc39bc67109d2 0xbf617e84988e73) (w 0xb2239ec3210679 0xbdc2644741806e 0x79a3a1c3cb0806 0xb434447458282)) (q (w 0x360068150805b 0xcf2344c14503cd 0x12623a3c3210112 0xef22dac2910b6a) (w 0x15123a4c33b05ce 0xb2a3a5c19d033e 0x54a385c4030e16 0xd6a381c28f0e06))))) (q (q (q (q (w 0x1584146474d8a6a 0x1d4619083608e9f 0x133a3a9c5b7017d 0x9f414747558d5a) (w 0x1d5e25284c284fb 0x5423acc58503b1 0x11a4264475b8262 0x14c07b804e8ebb)) (q (w 0x14e2a78696809f 0xb1a061c0c30999 0xf0c2b840f7853a 0xf0c2aa454f8796) (w 0x1d542c946978796 0xc841b283388eab 0xf5e12983d68ebf 0x2de2a98523016d))) (q (q (w 0x10023b0c4e50d8d 0xaac1b043918722 0x19fc2014763811e 0x156a3b2c0bf0cff) (w 0x6540a347598eb2 0x11e23b3c443087e 0x1b243b04769832e 0x1d861bc84ac8d93)) (q (w 0x12223b5c3290011 0x2642fb437786ee 0x1dbe07181508edb 0x76215ac5690569) (w 0xd622b4c09904a6 0xbe420147718556 0x26412980f085f3 0xbdc17a84308ee7)))) (q (q (q (w 0xfac1ac42f785f2 0x1cae04c872a85f3 0x4f621f813d0881 0xc241604775898e) (w 0x1de62cc85b88eef 0xa223bdc3190805 0xcfa143c28702d6 0x8401142898756)) (q (w 0x8e27486b68043 0xb023bec68d0cf5 0x180a3bfc35b060e 0x108c19e4781891e) (w 0x10fc00884408f07 0x114c20c84248023 0x1e1e155843c8f0b 0x2943c4c0ab0011))) (q (q (w 0x1e36190835c8f17 0x1e3e11e83b904dd 0x1e4622984190021 0x1e4e04a809f0a11) (w 0x1b5a3cac2cf068e 0xeac26246d786c6 0x1e661df83468f2f 0xd223cdc0b10f19)) (q (w 0x1064244479d8142 0x1e8601b832e8f3f 0x1e8e19b80190671 0x143e1e382550a1d) (w 0x12622bbc5770b11 0x138a2e3c79d0b8e 0x172c26647a58942 0xf961f284e08b97)))))) (q (q (q (q (q (w 0x13023d3c23d0989 0x1e0c3cb47a9847a 0xee426147ab8756 0x16cc346879c8f5b) (w 0x128411d84be8f5f 0x128437444bf88c6 0x1ba627786e88f63 0xd723d9c0db0171)) (q (w 0xd6a3dac35b060e 0x13942d847b786ca 0xce4173833a8f73 0x1d263a483388f77) (w 0x127a3acc7590519 0x114c24f47bd89d6 0x43e12f810e8f7f 0x1f061ac802906b5))) (q (q (w 0x1f0e05682b906bd 0x1f1619083650f81 0x3b43e3c5290aa5 0x1f2604c856904a6) (w 0x10fc0a1830d08f5 0x2b41b047cb8886 0x181c3e5835e8f9b 0xaf4221802706ce)) (q (w 0x1f3e08484108c0f 0x1a9c144841d093d 0x136c3b484de8d4f 0x3b429485ca8ed3) (w 0xae615c836081db 0x1302294c20d0981 0x14a406845cb8476 0x1f4623f87c08a53)))) (q (q (q (w 0x119a172c2e50989 0x106421447d382fe 0x1b8e1ec86e28fab 0x12f23ebc4f30da9) (w 0x9540ec47d988fe 0x1f760be84668fb7 0x132a3efc3270f81 0x1aec26747e184aa)) (q (w 0x1f8e18484da8d77 0xd623f2c3c90801 0xc9c1ad47e78582 0x1fae1d583368fd3) (w 0x1fb61d584e70d55 0x1daa352c2790d49 0x1dae1af835b057a 0x4aa3f7c369093d))) (q (q (w 0x90c2f0401b8036 0x5b411b87568fe3 0xc94042850a8eaf 0xe7c19386e28fe7) (w 0x1fd622586648dc7 0x7623fbc2770d6d 0x1fee2c287f98142 0x12f40be820b02d9)) (q (w 0xbcc31047fd8982 0x19223ffc715046e 0x1d403e85e90772 0xbe619382f89003) (w 0xd42401c3c7068d 0xf3426643518d5a 0x160e04d8582899b 0x1bfa2c7c1410b1d))))) (q (q (q (q (w 0x168421940e381c6 0x4a415445518aa2 0x2016093873e8b43 0xafa403c2e90551) (w 0x13bc3f748098612 0x202e28788028fdf 0xc0420b480d8142 0x203e16d839a8603)) (q (w 0x10fa2e8c1b70ba1 0xb92408c2b708ea 0xd8c32242e5875e 0xbbc3e948138642) (w 0x1ede19087b68fa7 0x1b2225fc4e9097d 0x13bc24f46c98942 0x1b2627286c8902b))) (q (q (w 0xe261c4838f059d 0x1e0a37ac0730de9 0x1304262873308fe 0x1e0e04482430772) (w 0xd1a40bc4e70e1d 0xe9c36c47b38f66 0xba426246d98946 0x2ec06d879c9033)) (q (w 0x36e0508037055e 0x10ca104c20903ad 0x28405d4433830e 0x207625084889037) (w 0x47240fc2af0691 0x1344244411d82e2 0x208e18c85d49043 0x28e05183d5068d)))) (q (q (q (w 0x1faa180c3010821 0xf3c264482586c6 0x26c1e88346904f 0x20a6273872487a3) (w 0x2f2415c4630979 0xb6c200482d8136 0x964266482f8806 0x150e2a1858a899b)) (q (w 0x14042d3458b901e 0x1c6c17d82b108de 0x1d3c2e642fb8cf6 0x133612c84cd0b4f) (w 0x1d2a3a7c0a10f65 0x203e1468291049a 0xd7a173c2e71031 0x1eca40cc76b0582))) (q (q (w 0x5ac12348318136 0xaf4221483382ce 0x155241bc13f106b 0x11ba41cc3c50782) (w 0x1b3433c446f830e 0x1b3612981d90cf3 0x20ee220802b087d 0x75a3e6c2bd0f99)) (q (w 0x56c05d483d8262 0x1f1419087e68177 0x109c00d8424907f 0xf1c287834a8037) (w 0x209619088248a1f 0x21061d583210f45 0x210e10e82230a8d 0x16ec28a81310dfd))))))) (q (q (q (q (q (q (w 0x88411586d08dff 0x211e08d8154908b 0x1fe2424c03702a9 0x15e426746f18de2) (w 0x15e61e380a104aa 0x1722425c68d103d 0x15e41e3850f085e 0xa42287c0a104aa)) (q (w 0x9416045798ea6 0x3e0078000804b 0x2e2095c0170255 0x11ac26445c98126) (w 0xb7420244c98796 0x1522165c3170596 0x68c019802f09fe 0xbd617a83448347))) (q (q (w 0x76a1a2c38f0809 0x15122a4c0a1003e 0x12623a9c257049e 0xfa441445918b22) (w 0x19a43d8866a9053 0x1fc2334c65b0bce 0x60409c47b18472 0x54a09cc15102aa)) (q (w 0x77208ec151023a 0x79a0aac4cb085e 0x13cc14d84a90a06 0x140e0a28442885f) (w 0x70a006c00b0019 0x10ba3f8c1190446 0x9dc2d8442f8e62 0x128425e863108c6)))) (q (q (q (w 0x213639285fc8e63 0x137a427c26d0df1 0x185430b84a104da 0x189c30b84e90c4e) (w 0x189e239881684db 0x5b240bc2510a89 0x118c36348518502 0x1f5622a87d48d8f)) (q (w 0x214e10e82230a89 0x5b23eac1230fa9 0x3ac073803f018a 0x44c2f9403f846e) (w 0x9d40b640c58212 0xc341fd40e784f6 0x13121fdc5b10d6e 0xfdc16b417782ee))) (q (q (w 0x98c0b6485587de 0x215e10c816c84c7 0x1422131c26904c5 0x5b2038c07100f6) (w 0x2203dc0e701fa 0x160422040a5814a 0x9a627286b281fb 0x1a92090c1210e7d)) (q (w 0x1e72352c16d06f6 0x118c0b645118a22 0x1a0615786808d67 0x1e762148807084d) (w 0x201a05dc0bb0b11 0x201e21484270032 0xe861d083b105ad 0xec62ee823d0c2d))))) (q (q (q (q (w 0x19b22eec4450ccd 0x148c34d4859891a 0xd1a2a9c1d90aa6 0x11dc27145778aee) (w 0x21760fc885890b7 0x188242fc2a90e25 0x12842a6485d90ba 0x1f3e1d987ce8a9b)) (q (w 0x5b2425c84b0a35 0x125442e48618366 0x2196195879e90c7 0x79a433c77d0b25) (w 0x7142ff427b84f6 0x205e126881690d3 0x21ae23982810d6d 0x19d2436c1a50951))) (q (q (w 0x213e1df83d5109e 0x1302437c09b0171 0x1d740084871846e 0x4b4155857e8ebb) (w 0x1c822bfc441087e 0x1c8623a830d0622 0x137c133c4bf04cd 0x137418685b0897f)) (q (w 0x20243b344dd8942 0x2ee05d834690e7 0xb5a43ac1f70c41 0xdd416b487789ba) (w 0x1a5634a863c90f3 0xa0438a86c70cf9 0x66407c467d8b62 0x66624a862281f3)))) (q (q (q (w 0xa6a013c0270885 0x11cc01146c78c9a 0x1102011c2670c9a 0x3f4221487b88e6) (w 0x1d3e1e3874e81fb 0x1a640b680f90885 0x76a07cc1b703be 0x21b414d45518aa2)) (q (w 0x152e2a581c290db 0x1a5624686950cd9 0x21ee0b6813b10f5 0x1c922e8c5d102d9) (w 0xe9c261472590aa 0x9e442843a78946 0x1d7623e875c90a3 0x1ada3fbc4730fed))) (q (q (w 0x121407c447988f2 0xf2442640f981ce 0x129435946b7877e 0x118c07385d08d67) (w 0xeec25e45d18986 0x15c43a943bb88c2 0x12f423e801a909b 0x1d9601b876490ab)) (q (w 0x131243ec00310e5 0x1ace11b84c10d66 0x9ea23cc4dd08f1 0xdc2bc427b8282) (w 0x118c0bb873e8af3 0x1cfe3fd851a82ef 0x163a43fc3b30d65 0xe04195488188e6)))))) (q (q (q (q (q (w 0x1c8c10c806780ce 0xd8c42041b7836e 0xe061b2883e8433 0x1c82352c2330d49) (w 0x4cc219472188e2 0x8de11b85d08267 0x10ce2d886270ff9 0x13040d9837705ad)) (q (w 0x128438a816d0d92 0x92c0ec437789ca 0xefc28d85b10b0a 0x189e01b881a8ba3) (w 0x1dd4238847306ed 0x19c42298419100a 0x1c5c28d43778cee 0x184c06d86349037))) (q (q (w 0x19f42d440db8cd6 0x189c2e880ba8b53 0x18c427280370142 0x1a0430240bb81b6) (w 0xddc37780bb0c1a 0x36e0f686308177 0x95405086910c4d 0x19921bbc69501b6)) (q (w 0xddc30745d1889e 0x2ee43186770176 0x1ea1bbc48103cd 0x19b203dc0e70c4a) (w 0x9542a940bb8176 0x1af43fb87148c1b 0x4c438046258d96 0x1af609687108d03)))) (q (q (q (w 0x18c4050880b0ce1 0x19dc32e81ed0d2a 0x36c33b46ef8cda 0xf2433e85fc8e03) (w 0x13741258577077e 0x12841dd86d905ae 0x17a22bbc0a109ca 0x1c042bb807780ee)) (q (w 0x15de37786770176 0x19b22d4c4e50b51 0xa0442d45778aee 0x11c43ba43f787ee) (w 0x1972377c41908a6 0x11d409e45778aee 0x1af4220413d85ae 0x95401b82d708ea))) (q (q (w 0x4f60508695027a 0x1af609882af0a21 0x772334c6690ba2 0x4c433241dd8ede) (w 0x95401b85d103ba 0x12bc050813d0cd2 0x1b6406b869507fa 0x183c27786e908fa)) (q (w 0x45c230841f10fe 0xecc1218733098a 0x1ac06d807709de 0x19b433b85770176) (w 0x4f6230857a81b7 0x2ec06d807d10b9 0x2ee23a82be80fb 0x183a06dc19f02c9))))) (q (q (q (q (w 0x114430741dd889a 0x1f6246807c883f 0x11a40f3824b099d 0x23c2218445090a) (w 0x1ab438d83470556 0x5b2226c3c70d1a 0x1302242c7150dd6 0x1d4c146457788fa)) (q (w 0x19243f7865c8af7 0xc5442646698cda 0x209c3b284cf105e 0x167428d86ad078e) (w 0x1a5601b80bf02b6 0x15e4103819d0da1 0x17a410d816d071a 0xe1c35984c102ee))) (q (q (w 0x1d94200882f062a 0x19c425088810d6e 0x16743f886950ae6 0x2fc28e815b0dc2) (w 0x10642578631006e 0x19a43c8846908a6 0xa2c102845300fa 0x185a102c6210c1e)) (q (w 0x18c2103c61503e2 0x81431e857983e2 0x1a561dc87a6840b 0x19b2011c02304dd) (w 0x5c19f4205840a 0x12a200bc2a701ca 0x19c20d3c29b034e 0xbf405f426f8d6e)))) (q (q (q (w 0x12a601b845105fb 0x1636250858d0d55 0x8143c084a90409 0x1ace2478618840b) (w 0x5b235bc4510931 0x118c3cb46e98282 0x8140f9866c8dd7 0x115c3f742058c62)) (q (w 0x1c6e24786208e03 0x1cce20c812501c9 0x1512102c71b0409 0x10ca3b2c21f0452) (w 0xfa625084e707d2 0x812041c0830205 0x1c0431b41038d36 0x16143ed84338c7e))) (q (q (w 0x28403e81030a36 0x1bb2081c71b040a 0x200c31d463f8142 0x146c2c2868d0fb6) (w 0x81405081030d36 0x17fc1f486748207 0x1532376c3ab0e02 0x192c32785f509de)) (q (w 0x1fe42ac824b0dda 0x10cc05c851b0b0a 0x7fa219c07d0142 0x1ee20ffc20503a6) (w 0xb122a6c6630f32 0x4dc20282b105ba 0x14dc3688531062e 0xa422fac3c1078a))))))))) (q (q (q (q (q (q (q (q (w 0x5c611181c302e2 0x4dc2a485f5068d 0x5c405085370a62 0x93405081db085a) (w 0x2842a687f904a2 0x16740ff87f90496 0x1614346856d0abe 0x1484291815b0dc2)) (q (w 0x52c34d851d0a36 0x81438d81030866 0xf1c31f41038c7a 0x45c22a8160826f) (w 0x8ec11881c30276 0x32c07f41718436 0xefc20c871f05ae 0x66c004834708ea))) (q (q (w 0x57c0ae80390076 0x69c32681710092 0x7ec32583ab0356 0xc7a01cc07d09e6) (w 0x1c7c20984450606 0xd241df82ab0832 0x5c40af815d0d42 0xe42eb886d052a)) (q (w 0x92c09685ff0d62 0x1a343fc81db0146 0x147428d86e10b0a 0xff414580a10d36) (w 0x13cc0fd864b0756 0x1d3c32f403980fa 0x92c2a940398072 0x19d4011870909ba)))) (q (q (q (w 0x7ec32580390ce6 0x28425781030516 0xe6102807d0e36 0x188201dc2530de1) (w 0x74c10040398072 0x1efa051c2050072 0x114c33440cb86d2 0xefc3c3834a8207)) (q (w 0x40c40186710f72 0x1fe40ed824b025a 0x189c28d85850d1a 0x1f438d80a10c1e) (w 0xe605182050072 0x32a051c68d1005 0x5dc42a40cb89de 0x5761dc88708207))) (q (q (w 0xb5a062c0c50bc1 0xa8c22184410612 0x1294251833d0276 0x57e22a841908fe) (w 0x19b20b8c2a305ad 0xac43424177891e 0x2ec22141ab805e 0x16fc12b82fa8177)) (q (w 0xf1c18a8795104e 0x6ae04f81aa8387 0x7cc0ffc1770c41 0x32c32e42018c62) (w 0x100a126c1ff040b 0x15bc2cc82cb0386 0x4642bd41c3878e 0x157c29d81390382))))) (q (q (q (q (w 0x13fc29785070386 0x8da08cc07900de 0x1124226875d0282 0x17a440085fd0232) (w 0x1a341e38075085a 0x2d404f809b0d5a 0x28e051860f0c7a 0x46628d823f0179)) (q (w 0x127436e41c18146 0x59c13d848701f2 0x17f42ea8105007e 0x100c1c383190bd2) (w 0x704047809b0802 0x1ac1a080a30b26 0xf1c1fe8075098e 0x8040ff803903fa))) (q (q (w 0xfe0ff8579049a 0xfc051c07d0c91 0x284405863c807f 0xdc34f40f983f6) (w 0x3e41e380a10c1e 0x28c01f81ff049a 0x93c3a5403f8c42 0x706148828d01f3)) (q (w 0x70e250886b02b9 0xee42c687f702b9 0x28427e41ff8942 0xfe01f86708403) (w 0x7fe27281ff05e5 0xbca11fc67f0179 0x18ea0e1c4e50386 0xee2fc862d0076)))) (q (q (q (w 0x13943c8847302b9 0x130410d803b0942 0x70c2f483b90f1e 0xfc25084e503fe) (w 0x5dc01c80750196 0xeac1f440398146 0xfe01c86208077 0x20bc201822f0e59)) (q (w 0x32e321860e8147 0x5761d18323066d 0x21da0e1c0751061 0x15620ffc3a3076a) (w 0xc8c244424d8b0a 0x15602a87c8852b 0xac60b381690505 0xb22179c54b017d))) (q (q (w 0xf540e1416f82de 0x10ac095833c8387 0xbee01b882c8257 0x14421a4c27107c9) (w 0x8c30f859b0262 0x131c247860304da 0x1ca420f83db0516 0x8e1d586b50fda)) (q (w 0xeac25187d70e35 0x11f423f812a84db 0x1e5c25e823b0472 0x9b416b817108c2) (w 0x11dc1a4412b8756 0x9b61d586cb0c9a 0x40407f806101a9 0xf9c132804b01ab)))))) (q (q (q (q (q (w 0x18840e185fd021a 0x8e4118864d0bd2 0x12e16a823b047a 0x130423f87ab0e69) (w 0xaec22340ff8756 0x18c20e1c4750286 0x70c33286bd03d2 0x3fc04580850012)) (q (w 0x12940b6841f0e36 0x1e5c260857708c6 0xeac30786710096 0x3fe02c808c8097) (w 0x2122118c47f0fd5 0xeac353423b8c86 0x158c0ae423d86d2 0x1074118415d8946))) (q (q (w 0x8c61d587970982 0x5c439487d90fd5 0x8c43f743498756 0x1cfc43743d586d2) (w 0x113c35e43e584a6 0x10ce3b2880e87d3 0xe5e18b83970809 0x944222c19d051d)) (q (w 0xa541fd42518866 0x1112219c4a10362 0x1e0c2f4444584ae 0x1ec41d8444d8c42) (w 0xdb42e784a88763 0x1b3c05e44fd892e 0xdc2dd815b03d2 0x1884288c41f0932)))) (q (q (q (w 0x147631e860f091e 0x1b0c16b824b09b9 0x14c61c383a3076a 0x56c38b814d0521) (w 0x2842dd85b30ac2 0x1064239857e829b 0x126422481dd0cca 0xcf20a6c0a1029a)) (q (w 0x73421983230836 0x18c413b872507f6 0x118438d8715029a 0x183c1a0858d0d56) (w 0x14c428e821b0ce2 0x53628e821b0ce2 0x11a40ee81310aa1 0xa0443584e10cca))) (q (q (w 0x18c4050871b0e2a 0xefc1e4826f0bfa 0x5363078671029a 0x20bc11787430ae1) (w 0x16cc2dc86ad0b32 0x164424c819f0ea6 0x17a422883c70b6a 0x86c24786210f06)) (q (w 0x53628e814d0c1e 0x17f41df867d0e35 0x16e42cc87e50802 0x128426083870932) (w 0x13f20e6c41f0ce2 0x10041c384c108fe 0x7341e3860f0682 0x12642dc8599029a))))) (q (q (q (q (w 0xe6a0a6c65d083e 0xc434341cd8a86 0x146018805083bb 0x8a6114819f0521) (w 0x1ce2137c1e9007d 0x144401f43fb878e 0x131c27b867b0cca 0x5343078737092e)) (q (w 0x12642d9868d07fa 0xff40a684af07f6 0x187a1fdc60f08a2 0x74c101441b891e) (w 0xf041c684008867 0xc540ee8794871b 0x1a342dd815b0c1e 0x20bc201838d0b66))) (q (q (w 0x13f624c85b90b32 0x77416787930179 0x56c3078397006e 0x16e42cc838d0b76) (w 0xe3624c84fd078a 0x10410d86430521 0x5c423082f10f5a 0x18c411b83f705ae)) (q (w 0xf441a385fd0142 0x128417a858b06de 0x12bc30784f70bd2 0xff40a6849700fa) (w 0xe342dd85610516 0xe1c2d9868d105e 0x100c18983fb0802 0x10624c85b90b32)))) (q (q (q (w 0x1ac1a180f7067d 0xdb401b84a9017a 0x56c1fe84970682 0x12642dc856f0b76) (w 0x10430785e90772 0x133a020c41f071a 0x7ac30b40f784c2 0x7ac310414d8c52)) (q (w 0x1262130c631046f 0x28440f42f18ef2 0x1e4037850885eb 0x100c161834a80df) (w 0x1b428083971072 0x1a7419f43138016 0xdb404483b90aae 0x1a3418943438486))) (q (q (w 0x2f42dc85990b66 0xc4e24c85bb02b6 0xc4c31083430bd1 0x15241fe84970682) (w 0x56c05c80bd0a2a 0x123c05084990b76 0x1c6c0f586310082 0x106c22583138082)) (q (w 0x7d431e4343807e 0xdb61a180410697 0x12221b7c7f50625 0x21ec11a81b30d3a) (w 0x2034338838d8942 0xdbc3ea8419100a 0x18c418984490082 0xfa189c34306da))))))) (q (q (q (q (q (q (w 0x104189836f03d6 0xc4e15785408083 0xc6c15081a1108d 0x14fc2aa857d0aca) (w 0xf3c16382c905b2 0x1bd407c41a187a6 0x158405f85910522 0x3e624c85bb02b6)) (q (w 0x19720d0c1a10cf5 0x9b4011431b8082 0x8c025812a8047 0x18f2011c31b0c7a) (w 0x8e18d802309e6 0x17f441481a10ce1 0xabc03e86210c62 0x1af401b882d0097))) (q (q (w 0x14f40ad80410c1e 0x15bc2d9868d0b76 0xc6c01184990b72 0x1e4c2b3412b883e) (w 0x6860ee80bd0542 0xc4c3a082d90bd2 0x56c2b7860f006e 0xabc24c85bb0b72)) (q (w 0x107c095878300fa 0x8ec055807a8257 0x5408b84070012 0x3ac38e828902f2) (w 0x90c04481090106 0xb6402581a10bd2 0xdc1898741053a 0x125c03e85fd0c62)))) (q (q (q (w 0xabc14583ab0082 0x1a342dd853d02b6 0x1bfc1a885b90ade 0x139c2d9860f0ce2) (w 0xc6c095841f0932 0x1bd43b240158046 0x5600a86648097 0x1eba03dc323018d)) (q (w 0x1454050825502aa 0x2ae2d986ad0b76 0x7ac31682af0b8d 0x112c020848f0c3a) (w 0x7d40f786148083 0x123c15785c7029a 0x1cc2063c7f5002a 0x19c43f684e7027a))) (q (q (w 0x1a3417a412b8756 0x13fc37a8188827b 0x4aa0a6c52f0a66 0x12642d98041027a) (w 0x10405582608083 0x31c00a8499091e 0x1fea00ac6650fea 0x27c05e404184aa)) (q (w 0x1e2c13d40ab81f2 0x139c31240c78bda 0x1ffa07cc6050c26 0x2f404785fd04f6) (w 0x4ae17d80370952 0x4f637a81890a0d 0x12642dd815b0155 0x55621181d08157))))) (q (q (q (q (w 0x125c21941898986 0x1c5403f41a18516 0x27c0a6827b0272 0x12a405e806d011e) (w 0x56c145842d092e 0x114424c85bb0a7a 0x52036c1b1006e 0xa9c215407f807e)) (q (w 0x4e60d08022813f 0x177c01d80ab0c69 0x90c10d80150be2 0x6c4095403b80fe) (w 0x183c01b82fb0076 0x107c24c85bb02b6 0x8c03f8139002a 0x4a404f403b8636))) (q (q (w 0x160c0d880c6813f 0x22055c0f90c0a 0x9d43c581930d12 0x6c40b685ed094a) (w 0x3e430280ab0b06 0x2ae1d580150832 0x17a40f380830f11 0x6c403680e70216)) (q (w 0x54409686310bfa 0x2ac11d8037105a 0x12642dd815b0a7a 0x107c08b81270252) (w 0x125c09c803b0e3a 0x8c145807f0756 0x183a011c0150636 0x8e011806b0952)))) (q (q (q (w 0x8434c818f02c1 0x1fa01dc13b02da 0xa32036c0230696 0x19c412a80410ab6) (w 0x22020c6310436 0xee0da81b30076 0x7ac0af80410311 0xc6c1c6806d0756)) (q (w 0x1fc09187d50076 0x8c22a87330242 0x19c201dc0150832 0x18c403580a10c1a) (w 0x4841c6803b03d6 0x1fc22a84190faa 0x5603680150046 0xd62011c24f0da1))) (q (q (w 0x10fa01dc32106c6 0xc8437d404188a6 0x10fc015814680db 0x374068407f8882) (w 0x13040798061041a 0x104425186e30fd2 0xb5418f4083873e 0x1044085840d05a6)) (q (w 0x79422040ab873e 0x1f40418652818f 0xe14106805a8107 0xe7c25183230c8a) (w 0x104425184c10c92 0x16e04180ab073e 0x15bc05e87630591 0x20e2dd85b902b6)))))) (q (q (q (q (q (w 0xa12055c48f0c35 0x128c29440dd832e 0x98c3a2816c81e7 0xd8416085cb01f3) (w 0x1c03080cf00ca 0xb54086811301e6 0xc9c25186e3073e 0xb02030c4f307b2)) (q (w 0x1c067806501f2 0x834217406585aa 0x20ac131806501a2 0x1b8c02d84a306a6) (w 0x1961ec839f09e6 0x1941b080a90a51 0xe7c19386e30946 0x1b1a032c4f307b2))) (q (q (w 0x40418f80490352 0xb54066826b015e 0x1ea4032404985a6 0x104c37184a30092) (w 0x1841ec839f09e6 0x186403e861a8093 0x186c247865480c3 0x123c03040658daa)) (q (w 0xa5c2604061802a 0xe7c0f88064815f 0x19602484f30946 0x19403081f10cd9) (w 0x128c024839f0daa 0x54311404989e6 0x192a030c619040e 0x336247806583e2)))) (q (q (q (w 0x33e14581d300c2 0xc04068c3690cd9 0x541d584bd0e52 0x13cc02481e9019e) (w 0x40c0f8845a81e7 0x7a423e81ef0972 0x19b207cc3ab09e6 0xfc00a80f907aa)) (q (w 0x18406684f303d2 0x3cc0e9828b03d2 0xabc137866680c3 0x4542eb80350d0a) (w 0xa2c358884f0136 0x1840f8801507fa 0x1312030c1e9019e 0x192066c461052e))) (q (q (w 0xd22032c1e90d66 0xd8c10c874d07be 0x2ac32a80cf8642 0x13cc02480cf03e2) (w 0x12603081e900ca 0x1240f881e90331 0x1064374844680c3 0x124246806080cb)) (q (w 0x18617f82d68093 0x12f2055c3d900b5 0xc05940cf8b86 0x1ee1d2807a81e7) (w 0x3e623882b7087d 0x2e05e800b0171 0x1a0a080c2550eb1 0x7400f87730f8e))))) (q (q (q (q (w 0x2c05e83910002 0xf9428d859300aa 0x605083c9049a 0x131426184a109ed) (w 0x7620c80408017 0x7e0b4816b035d 0x1b5a020c38b059d 0x6040eb40558112)) (q (w 0x42e22984288207 0x2e208ac3cf0cf5 0xb5a095c0751096 0x11e209cc3f107d6) (w 0xacc21b413b89ca 0xefc3b84135826a 0x13843d284f8828f 0x54612d84ca829b))) (q (q (w 0x16020afc3e10ba5 0x114c21e84410f7a 0x606171841082c3 0x10420c4c4a70ed1) (w 0xeb402a418f873a 0x666272872e80ab 0x110c21f819508f5 0x6861ef87c0832b)) (q (w 0xb5a0d4c3d90f81 0x106415b84890706 0x1fcc192821483bb 0x7be253829483d7) (w 0x82c0b382710491 0xf141568684840f 0xc5c1ca84048417 0x8ee01b823e841b)))) (q (q (q (w 0x5c211fc3ed0fd1 0xea4030424d87e6 0x96e2088415073a 0xd741ba830702e1) (w 0xd62130c3210ed6 0xd7a131c43f061a 0x1d6a135c309061a 0xdc041426d806e)) (q (w 0x9e013876684df 0xa82138c2b70a25 0xc041a4427585b2 0xa161ec87e884f7) (w 0x5c2085c4190215 0x21419c428987da 0x153c2a24295864a 0xb541de42a1888a))) (q (q (w 0xb540c442b385a2 0x236001808c8313 0xb66397841d0d29 0xa22171c5ef0021) (w 0xdf4244428987e6 0x17602c805d06b6 0xde413080630911 0xc8402e83390676)) (q (w 0x1f7c160405d8832 0xbc280406385f2 0xbc420242618066 0xbfc023868a85e3) (w 0xc841ac42f58606 0x13a425f42f986ca 0xf2c18a83fe85f7 0x106422a88368627)))))))) (q (q (q (q (q (q (q (w 0xaac1df870c8637 0x1bda18fc35d06b6 0x21c351433b8642 0x1f141fc87b68687) (w 0x30e1e680c28697 0x1002034c0c900d1 0x1c04640c9879a 0x5ce0b9828e811b)) (q (w 0xb1a1a8c6970145 0x1cf213ac2c904ea 0x65c38742c9854e 0xd4e25084df0ffa) (w 0xd943d1834b0ebd 0x65c23d435d8642 0xdbe12a828e86db 0x48620c84550241))) (q (q (w 0xdd628285a508bd 0x1e721bec1e50a15 0x79a1c2c419024e 0xe360a0858f032e) (w 0x1c20c88090885 0x72c3ce43918652 0x11fc0028419036e 0x11020dbc329064a)) (q (w 0x10640db81e30722 0x78e05482be836f 0x110c22081e70612 0x6dc2448213000e) (w 0x201a1c8c4190362 0xe441be8085039e 0x6de20c81b7042a 0x5f40e880850709)))) (q (q (q (w 0x5040b68127084e 0x6dc00281b10832 0x122426c836c842b 0x6c402c805f03ce) (w 0x85422084430612 0x5f40e840598832 0xe3202fc127084e 0x16402f816d03c6)) (q (w 0x85422184410612 0x6c420c8007036e 0xaec1c6847a80b3 0x51422184410052) (w 0x16400484190362 0x50405d858e82fb 0x4a440381d10e2a 0x6c420c817d0006))) (q (q (w 0x119c11a816c8177 0x201c152805f03a2 0x240948429084e 0x1064220858f028a) (w 0x215a0bec0590362 0x11cc13b80670e2a 0x201405d881d0942 0x19e0be81b10832)) (q (w 0x119c38985a1084d 0xdec244832b05a6 0x19c02c81b10832 0x49c403805e8177) (w 0x110a0dbc1b10832 0x5f420c81450b02 0x6dc05d80590012 0x109c15284668177))))) (q (q (q (q (w 0x106405d81290852 0xafa033c1b700ce 0x11d41c684430052 0x6c420c80670282) (w 0x4a41a7406782fa 0x11040a280bb8012 0x5f603380590832 0x10a20f1c1290011)) (q (w 0x1224093805f066a 0x79c2c084d904ee 0x5142218029071a 0x1640d884190176) (w 0x2ea033c17d00ce 0x140a0bec41900b2 0x8d42334215857a 0x56415281d1084e))) (q (q (w 0x6620c80090032 0x5b400c81e30851 0x6c42218141036e 0x19c10a817d00b2) (w 0x12e423340198832 0x74416b83270912 0x10a42138807054a 0x6c40db80090252)) (q (w 0x106410a817d00b2 0x660338019056e 0x12b202cc48b0cdd 0x84c232846104ee) (w 0xc9c393406785a6 0x5f6229866c8283 0x6422988590c91 0x79c01480a4836f)))) (q (q (q (w 0x6c4094812701ce 0x29600a80588053 0x64229866d036e 0xbb416b40e78ca6) (w 0x78e164809f06f2 0x10ac1db802901a5 0xe0c1518067067a 0x1fcc0f581e703ba)) (q (w 0x12240f180090152 0xaf415b83210da6 0x106421c81b701ce 0x34a014c0190362) (w 0xed41db84ad07ea 0xe0c19082a3067a 0x7a41dc800a80cf 0x12b4069824508c6))) (q (q (w 0xc341f883f300ca 0xe0c1b1806705ae 0x1fcc0f5852506c2 0xa400c84530152) (w 0x10640d883210912 0x12dc17687dc8017 0xb24094809f03a2 0xc3426b836c80cb)) (q (w 0x5141b0844703ce 0x22c03240678162 0x24042800a80cb 0xc84244806700ca) (w 0x2e01481b10832 0xa6093824103a1 0x194a00cc17d0031 0x2e00c800b014a)))))) (q (q (q (q (q (w 0x6623881ef05ad 0x194a032c48d0c91 0x27e324806780fa 0x1092005c00b036d) (w 0x124433740a582e2 0x192a058c6490153 0xbac3c240d3892a 0x12ac2c040e785de)) (q (w 0x5f61d482d6828b 0x7c0d7818d01a9 0x35622a8732803f 0x8f2034c1bb00d1) (w 0x13bc1ea418d89de 0x6a619381a8835f 0x5720dbc3f105e9 0xadc131415d8746))) (q (q (w 0x58620c816083bb 0x162a0f1c44f04d9 0x97408141e785b6 0x2f404e80708207) (w 0xb3c13081eb817e 0xd120f7c3cb0d2e 0x1c42e44213862e 0x7ac019802f0a12)) (q (w 0x1c61f087c0805f 0x7ae12a85a70fc1 0x6061f181810b5d 0x11fc16887d10fcd) (w 0x63e1ee818e847b 0x1e12120c1b70829 0x1a4405e424585da 0x98e239837a84bb)))) (q (q (q (w 0x217a0f6c1ed0c41 0x6543b382d10006 0xfbc26f426d8832 0x7e431042db894e) (w 0xbbe0da879e85d7 0x1d1a17ac23f0e91 0xdc2f543278772 0x30e12c80c2868b)) (q (w 0x1c321a7c2550519 0x138a156c315055a 0xdec391437786ee 0xc54201437982da) (w 0x11a4096837686fb 0x921bbc431086a 0x99c37c40258616 0x7d60fa862084cf))) (q (q (w 0x188211cc2390c41 0x68416b430b8926 0xb2c1a841a18352 0x12642dc856f0b32) (w 0x56c2de86fc8597 0x1adc25485bb00e6 0x1882165c0370596 0x1f405443838016)) (q (w 0xe3632983858c92 0x182a1c8c4950c91 0x125432343a38e5e 0x14e029810e877b) (w 0x43e25083e105f5 0x18821e4c3eb0fd1 0xa8c23341e983d2 0x114c20c810b084e))))) (q (q (q (q (w 0x109c094801a879f 0xb4438984670552 0x10fc0b38143057e 0xb4620c807f0882) (w 0x70622288530381 0x912185c00b0615 0x106400b8719054e 0xc2c337424588a6)) (q (w 0xc2e233801a854f 0x9dc1a6849b09bd 0x1064440837906f6 0x2c33b434d88a6) (w 0xf460f2826a86f3 0xde631883790c91 0x12ec0c980170011 0x11ec0b3801b0966))) (q (q (w 0x1cbc10a832103ba 0x114c00581f306ca 0xfc32940178832 0x5a0c9c00b054e) (w 0x441bc81930332 0x18c415384530832 0x6e4194879e8023 0x114c20c821502b2)) (q (w 0x56606f8620802f 0x64e27783670155 0x1e1423082d70cba 0xd7a0ccc2a7056e) (w 0xd343df84d503ca 0x1064229843f0886 0xd361b3865c8373 0x10fc0dc819507a2)))) (q (q (q (w 0x42c0bd81990886 0x5ee22984190f0a 0x5042c081670615 0xadc1ab82d71042) (w 0x1efc0f081e5087a 0x31c00584530832 0x106429a82a5069a 0x13d2063c17b08a6)) (q (w 0xb5a0a0c141050a 0x13bc32e4199854a 0x6c0b484ad0373 0xaa419482e90912) (w 0x5040b881990012 0x7c410a87bf03be 0x1104063817b0016 0x114c21f82b70eea))) (q (q (w 0xef20a0c34d0832 0x16020efc36706ca 0x5c0b385c309a2 0x114c20c84270036) (w 0x160200bc7bf0016 0x1ef4185819502ce 0x5c174865d09de 0x5040ef87bf04d6)) (q (w 0x114c20c817b018e 0x18c4008800b0c42 0x6e2488608802f 0x562063c4910c6d) (w 0x5063df800b09de 0x504328803f09e9 0x50600581f10f7e 0x50435f84eb0321))))))) (q (q (q (q (q (q (w 0x1efc005862108a6 0x1e7c0b484ac8283 0x5a6153863082b3 0xfc328836906a9) (w 0x188400b814102d2 0x7cc31880110016 0x120c013400b8c62 0xadc1ef827106be)) (q (w 0x5e11585468023 0x23c11d814702dd 0x1c1a01fc037063e 0x7420a0c3cd0d8a) (w 0xd1a0a3c1b5010a 0xd9419b41698782 0x3d4074416f8642 0x10e1db804301d6))) (q (q (w 0x3d625281bb0f3d 0x5ee0b3847b00fd 0x20820c8c1bf03f9 0x42a0ddc47310c2) (w 0x13941a9414f829e 0x786050876c83bf 0x32e12a80cb03a9 0x62a0eac22d03d5)) (q (w 0x62e14a80090116 0x1e7c21384b309e9 0xce40e481cf1042 0x79620c81f7093e) (w 0x556243833502a9 0x7ae19f81cf0215 0x13d411a81550985 0xa8c02f801902da)))) (q (q (q (w 0x11fc24381eb066a 0x7421e814303ca 0x114c24f81f70832 0x5c40f541438316) (w 0x62c0a182bb0646 0x114c0f2844082ab 0x50c01581550832 0x73c1e741438316)) (q (w 0x58419181670672 0x2ec15d802b02e2 0x20540f582950832 0x5641e7402b88a6) (w 0x55619c81cf0392 0x5662f181d50c71 0x56405080cb0c79 0x7140624045808a))) (q (q (w 0x4440f080cb0c72 0x6b402280d70212 0x554243833500be 0xc0c234812d081e) (w 0x10f43e582d50386 0x19c40158195003a 0x20543de81f70cde 0x7ac15186070042)) (q (w 0x2c20c84530176 0x18840a181f9052a 0x1e7c0b58760803b 0x2443981b500fe) (w 0x114c20c800b03a6 0x2c0d680448057 0x106441d84690042 0x16b42f9404588a6))))) (q (q (q (q (w 0x76c28a80cb0b9a 0x5fc026815903c2 0x1c840228127084e 0x11a41888027025a) (w 0x20ec01082bb02c2 0x5c4138802b0386 0x114c12287130666 0x102420586710832)) (q (w 0x7e400581d309d6 0x19bc1d683a9073a 0x860fb87bf0756 0x71c3cf402b8cba) (w 0x12ec3c284270666 0x1162298419096a 0x6419182ed0149 0x106409381c70376))) (q (q (w 0x2f42e084b0809b 0x194c01b822d0142 0x18f4005866f0bd2 0xe1c026842708ba) (w 0x1e4402284530832 0xc841778008809b 0x1354268804d0f8a 0x13d4159802b0f22)) (q (w 0x114122802103ee 0x740fc860f0f7e 0x1bbc0b8402b8c42 0x114c3df871309ea) (w 0x17140e840458832 0x11e26d80470902 0xee41d283b70089 0x7401081f70056)))) (q (q (q (w 0x21f442f401d8c42 0xe32010c41905a2 0x9c1af402b803a 0x4a40cc810a808b) (w 0x1bbc1e4876b009b 0x15b441182c480bf 0x1cec32e80bd0a42 0x5d414e8013009e)) (q (w 0x42c00480b30fa6 0x208409381b5084e 0xaf404783570376 0x1354022805f0556) (w 0x13ac3778775063a 0x127c00581d303f2 0x51403f40138832 0x6d4194879f09a6))) (q (q (w 0xa1402680091032 0x2c0e98011093e 0x11620c860703f2 0x514256816b00fd) (w 0x217c0da82d30f3e 0x74c13684190012 0x5ec233404f8016 0x4a4026842705a6)) (q (w 0x181c0228357009e 0x4c27a826d0022 0x7e400581d30832 0x1884229801d093e) (w 0xc5435d40118056 0x1abc01781ef059e 0xa3c0cf82a08027 0x1ab42af8151099e)))))) (q (q (q (q (q (w 0xae12a851b0a46 0xac37e80930025 0x54406d401384aa 0x1ab4147828d088a) (w 0x16742c987a10ac2 0x19240098213053e 0x74257879108d2 0x1afc338800b04aa)) (q (w 0x13bc32e84530022 0x183c2298011093e 0x7dc31e862103f2 0x10640a740118c42) (w 0x514136401d88a6 0x49c0e3879f04c6 0x84169832b003a 0x10640fc8873000e))) (q (q (w 0x7600581d308a6 0x11841d781cb0989 0x128c16b40218e3e 0xae24284c108ea) (w 0xac1cf84b710c9 0x42c3c281c70396 0x7440280210552 0x74c43980070006)) (q (w 0x7e422984190016 0x7404f82d0803b 0x2c0e981f90936 0x441b584530c42) (w 0x197200ec011069a 0x76008801d06d2 0xefc1e384df0ce1 0x28400e847f068e)))) (q (q (q (w 0x28408c40218016 0xb6c0b8402b8016 0x1b7c000833d0bfa 0xb8c238863d0cde) (w 0x35c43a81370ce2 0xac34680210016 0xdac3c18089093a 0x741fe80110682)) (q (w 0x6008849b0c42 0x2010c49b0f05 0xad4162400185d6 0x56c2b5802f005a) (w 0xc5c14f859d0b2e 0x192400982cd0426 0x183c01b879108d2 0x18f400e800b085a))) (q (q (w 0x21d400886210042 0x18e41b280c68043 0xae43a80110c82 0x4c10986b90fc1) (w 0x1e441b284690c92 0xac00580110ca6 0xd9400d402b803a 0x84015860b0c22)) (q (w 0xb5a00dc0010022 0x2a427286d90d92 0x194c1b2802d8c92 0x1e4437784730466) (w 0x400e80110c42 0x6175801b0ce2 0xb5a00dc7910039 0x10e428807b0086))))) (q (q (q (w 0x6419880e701d1 0xa0c0d982110f3e 0x2c0e980890086 0x65c11988750022) (w 0x136423884190c42 0xb200cc01b0002 0x423881970466 0x6600c86210036)) (q (w 0xac13684f50745 0x1cec38880a10042 0x9c09680fb020a 0x3f41088311061a) (w 0xa1c06e836d0b02 0x65c20c80190ce2 0x92c00e83fd0036 0x74c43a82eb0002))) (w 0xc4530016 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136904701091892),(5,16711999542),(6,10920940888539839766533),(7,25389988096791959782440966),(8,136904701575220),(9,314470019017577190180465860649),(10,139102516093015),(11,15089999637986056552494),(14,136904700592180),(15,36890498918795727779632172291293675664),(17,314463973687462303789534789676),(18,15436669071),(20,1139510223473844372),(23,224868919058487),(28,1139537711398051893),(29,1013431976379195590),(30,572003885611655199),(31,65289927304954773403992105),(32,15053106167432971141196),(35,42540468468896125929040758836617978004),(36,139103321989303),(37,2398351474450225078278),(40,153935184994309),(41,69825498374175),(42,1013428127954018461),(44,2064505),(45,9445872500154973249752),(46,69823546729544850930294916),(48,119860794851527),(49,77077507502626044578029774),(50,1736825),(51,16980295765),(52,968376734893375635),(54,8117549295912655429838),(55,224853684822022),(56,9408852906269715611783),(59,10469679125),(61,1148538315798208669),(62,16979255381),(64,968373436358566035),(65,113949449821436902342524936),(70,98966516703367),(81,14611406643272297988125),(82,8707908162163903733966),(84,2064469),(85,9445872500154771898583),(87,9445872513898734166177),(88,2064596),(91,170975534678024),(93,8560307180827153940614),(97,572010485164548127),(100,1585336894333091871),(102,9445872497405053116577),(103,633901773380059439514267467926),(104,123709622493304),(105,136353669906485),(106,127007888580741),(111,2064437),(113,1337638912679927846),(114,1044959372659425413),(118,4685896367174139985942),(121,819742003734659205),(122,1139537713412137107),(123,14093884489946221633567),(124,9408884439714182652111),(126,9371990951566763212966),(127,810733704968315012),(128,571992890830938134),(129,1396185707164606511),(131,869283249304879120),(133,136904701411492),(135,1148557008301646017),(138,1540300898462031959),(142,732948758678933967724783665156),(144,139103724478633),(149,463918593931976726),(153,13208337187765825708079),(154,13208364209916567019527),(156,140202699579596),(157,9408979025202230313134),(158,1824111782659244038),(160,4685909887870908629023),(163,959370086870974611),(166,77078171657473041341350078),(168,1720444884026351671),(171,423386198426591254),(173,3547417),(174,9445872504552818409685),(175,1148541614467752086),(178,37478951172067865758367772),(180,1540284404982276118),(183,1121517267924459716),(184,119861063303365),(185,1441187619047710765),(187,2031669),(190,1013431426824708302),(192,77379554463065167250063519),(193,210015244132399),(196,1153061707776245979),(198,1139547610023633044),(199,77379554476576516424859807),(200,105565331456053),(201,1139547610023682263),(202,9371990951566763475142),(208,8302007728900404772999),(209,14811038588914363713847305),(211,633901772789642017670159401105),(212,1013430327178879111),(213,6308945927),(215,1139547610023633084),(219,9445881502405955821775),(220,141304224751712),(224,14906410433261427138601),(230,37480131907821365579317276),(238,70126220951342823417462991),(239,1148557009912316124),(240,117658347823127),(241,1333122118241820708),(243,37480131907821365780660252),(244,12953509940),(246,16711606324),(250,12953395252),(255,9445881522747323621566),(256,100066162040855),(258,1139547610426286176),(259,9408974489714014150812),(260,1396149423549374502),(261,436896997912526856),(262,193522435891277),(263,18791718920),(265,193520556744781),(267,38084668604606074516504606),(268,1139534415213011077),(276,1441187617906696221),(279,1585336894333083677),(280,77380587557299986947023036),(281,103915996954781),(283,12282306612),(284,139101174472756),(286,9261301474976778084557),(287,986407080079646870),(288,633902377437149884406499500192),(294,8228229759805022576799),(296,14906410399175895490589),(301,77379554490087315307290784),(302,34088551628808),(304,26642366473),(306,106115691282591),(307,140204712902849),(308,1148557009912299708),(311,113949449821436902342524969),(312,8523409190731657134287),(313,972895731307806868),(314,99143871166979901547937796),(315,140200551833772),(317,633901772974231070992236191904),(318,4685968442362645954608),(322,1013430327178879126),(324,1004420928699408543),(330,990910679572979859),(342,3837359668178327298056),(344,864796144030818462),(345,1135030266232430748),(348,8191322758109539254407),(356,990910129816895621),(357,38387859353258005260214301),(359,224306412503116),(364,633901773859652265782103515293),(365,1153061707037786271),(367,126034501605920164077404172),(370,77380587521266241387331744),(371,1153060606586691772),(373,16711491636),(376,544992736026787920),(377,270245117116448776),(378,41875225661831152563992270401342455956),(379,13209454081026391023695),(380,1121518367436087494),(381,1148557009979424961),(382,66527432966152),(384,9445746396616225054880),(393,1585336894333091919),(397,127008022798471),(403,9335020892328060952733),(407,436895897662758920),(413,972895731307413637),(417,117108525670534),(418,436900847075794964),(420,77380587521267341637361870),(421,9187478466036428349572),(423,1441221704109490231),(424,14611406643272297840669),(430,1121518367771648213),(439,1441221704109449264),(442,558506281070346284),(443,7261734054629727131314445500604486),(445,140204578291884),(446,193520556818511),(447,1017933926738911410),(448,9187514498681872752846),(449,15503646772),(450,1736791),(452,1837521980522930254),(456,1736757),(459,193520556679197),(464,123709890871453),(467,1139540462795194525),(472,1139514613868953628),(477,1153060609606656157),(491,292764214899236872),(500,56630687752233),(541,4685765758937125347336),(546,1441221704109383721),(550,1153060607122374684),(567,1648378493358686257),(572,9445881522747927412910),(596,8120508436),(612,1720444883556900943),(614,572010483352567839),(622,1153061709319626942),(630,66497856833787026402869393),(637,213856219611140),(643,222652312633348),(646,1878051627853185044),(647,4685936918815998222391),(650,3547447),(651,1013430327178879174),(652,8117540287063797440669),(655,3449113),(657,3514649),(659,3350811),(661,3547423),(666,118209782145156),(668,3481897),(670,3547433),(675,224854020571180),(679,1824027674583752780),(683,9335025395928627847325),(688,3547457),(692,170428664832031),(694,3481929),(695,3514697),(696,222657145061452),(697,141303955308668),(698,3318109),(700,16711688246),(706,3383607),(707,38387490413869084560539692),(712,544992733879058492),(716,3514721),(719,3383655),(724,631425893781113018884086481077),(728,1153061709319749822),(731,2629913),(734,218256749289476),(735,1720444883154198590),(744,15435898921),(745,1013431976379195542),(748,16913170553),(749,14362140743),(750,74962182511230070920511590),(768,851279296895164548),(793,9297978754048064987190),(802,9335065929974743187604),(806,139101174472878),(811,9298194926832661831741),(816,9445872506202152796324),(828,1400655222267109407),(832,4685936901222000156713),(834,423386198426435592),(837,9408812373322977894598),(838,3383639),(839,2547993),(840,154485544902678),(841,34088551628820),(843,1783495277937418316),(850,9408654724793481027741),(852,1139531116677685405),(854,3383679),(855,572010485097603134),(856,9150310206077084893214),(858,1148557007965921461),(859,25233924137),(861,4685968444013859700798),(864,170428463505427),(865,3579091739246523301948),(868,1148557009912176828),(870,292766964819157014),(872,3320765255823988736044),(873,117110136283270),(874,9445872513898734166197),(877,1585336894333083733),(879,121510330744989),(882,9445881522746920779935),(883,1148557008301629628),(885,9445872500154369015981),(887,140204444541135),(888,391848905870377015),(889,117111210000518),(893,8117549295912521187534),(894,18790817814),(897,31434469665959508711882760),(898,1148557009039663292),(900,139103053717710),(901,3837359668177857445896),(902,3837359668177857462280),(903,1153061709319880926),(904,279253416017051656),(906,139100905971886),(916,139104127500494),(917,1396151622304055327),(919,1153058409375523029),(926,990910129817288852),(929,1720568580225638479),(932,623989487689483388551901184148),(933,1819489987478298665),(936,999917329072046230),(937,1819524072808636460),(938,1589840494832894014),(939,9335115471767049961629),(940,292768064666525718),(943,1121517267924459668),(946,1819489987679600669),(948,9445881521098660233422),(955,131407076188294),(957,193520556818449),(958,227056064118871),(959,69521204589670402033369222),(961,1153060607123431581),(962,136905037242564),(966,972895731307823254),(968,136905171460193),(969,224855966539780),(971,9445872506202488479932),(973,7969961830873688367239),(975,137454457340082),(977,990910679573217413),(982,9335178530960543547549),(985,51682885156884),(986,972895731106570390),(988,1148557009912316094),(989,972894631594926228),(991,140754200355032),(993,8191327264457945768071),(994,1121518367436087431),(998,8523395679382683246727),(999,77380587521269540660175005),(1000,1130525566757953671),(1009,9445881521098123239623),(1011,69521425955105635693084806),(1015,1139547610493493461),(1018,15436030057),(1024,139103052406805),(1032,8560329705974398574767),(1033,1139534415213011092),(1034,1139547610493493464),(1035,1819489987813892140),(1037,154485075001366),(1042,1139534415213011140),(1049,864795044384989340),(1050,8560329705974398238855),(1054,1396172513494884393),(1057,1842007985816510510),(1058,37782252628212986168188974),(1068,2031701),(1075,194070715285591),(1076,9150296699128104280119),(1082,16711688244),(1084,122610379243724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2608124,get4 s2608124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2608124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x9441cb81690ae1 0x157c2ce863d0bd2 0x146c291815b0d1a 0x401b86fd0416) (w 0x2c050801d10ea 0xdfa00cc6530c1e 0x1bbc2d482d7038e 0x1e1400984610ce2)) (q (w 0xa7414f83bf0216 0x1dc1c9832f068a 0x74c05886490bd2 0x441b288750002) (w 0x1e442348419006e 0x7400586210032 0xbac30788750c7a 0x1d9404e813c8003))) (q (q (w 0x4e3aa84008023 0x139436488790981 0x128c3cf40198942 0x1ca4052401b8646) (w 0x3d200dc1bd0036 0xe4329401d864a 0x2010c001037e 0x8601083650722)) (q (w 0x74c24f845703f9 0x8400081bf0016 0x2402e8170804f 0x13c43df402b82de) (w 0x1c00d402d8042 0x65423d82bf02d6 0x7400440078832 0x11d407e816d027e)))) (q (q (q (w 0x6fc00581d3000e 0x48422984190002 0x1c24015400781aa 0x1c19081dd0636) (w 0x114c3c881fd01aa 0xb401384e50832 0x6fc00581d3040a 0x1e32480210002)) (q (w 0x1e00384950001 0x19ba005c10d0301 0x60008493000e 0x16a003c7e30ed1) (w 0x29c1ad401b89de 0x13bc3e7401d8652 0xd9c12d82f88043 0x41ed8188804f))) (q (q (w 0x1c240b8816e8057 0x1a2c184870e805b 0x154310403987e2 0x11604486208087) (w 0x13616a83eb00c5 0x1882027c0a70de5 0x47c3104055836a 0x176042862080b7)) (q (w 0x188202fc08b0c41 0x6fc12340638362 0x216091862080ff 0x1882044c2430c41) (w 0x1c54310408b8466 0x2962ab8620813f 0x1882040c0810c41 0x1b4c31040a78d6a))))) (q (q (q (q (w 0x31636a86208167 0x20ca063c7830c41 0x1a9431040cb837e 0x36e2d4862081ab) (w 0x188206ec1bf01fd 0x6fc30040e7852a 0x2ee05d862081d3 0x232014c0290c41)) (q (w 0xc9c310408d837e 0x3ee0a3862081eb 0x1882023c0470c41 0x2dc0ed40fd8a32) (w 0x22c27680d4816f 0x1b61b1806c8117 0x92410382990335 0x88400b40d582d6))) (q (q (w 0x3fe03e866e802f 0x20943da828502e1 0xb5a085c32106c6 0xf841204111873a) (w 0x47e2c2883c8233 0xa3422282290045 0x48622882ca8047 0x48e10081e10c55)) (q (w 0x49e09681310bb9 0x206a094c8690ce9 0x1bea09bc0b9025a 0xe401641438e12) (w 0x145c0d482c08073 0x5cc2c8414586ce 0x103411e8060828f 0x512030c47f06b2)))) (q (q (q (w 0x3ca0a2c00105aa 0x123c0934005800a 0x4b40cd81a50c1e 0x146c125858503b6) (w 0x12940b680b90d26 0x130411881af08c6 0x48c14b80f38f2e 0xf7c187830d060e)) (q (w 0xeac180810d03a6 0x13cc079412789e6 0x4dc0cd40f38756 0x3cc14982990c9a) (w 0x3ce08681d30246 0x3cc10c80dd06bd 0x1034182830305fe 0xeac1808113024e))) (q (q (w 0x2ba079c06b09e6 0xc04079833908fe 0x123c06884f30756 0x2ac1a440af8722) (w 0xda41a440ab86c6 0x123c05784f30cda 0x7843d940d185a6 0x1ac14b818f077e)) (q (w 0x5dc0c683690036 0x34416b84a30982 0xeac05784f30ca6 0x6e05784f30156) (w 0xf6325803d0ce9 0x2ae1d784f30199 0x128c17d803d0d61 0x2ac16b83d9028a)))))) (q (q (q (q (q (w 0x2ae057828b07fa 0x6c2ff810f0079 0x1416080ce807b 0xb8433080e90006) (w 0xebc1728461082e 0xd9c0c981fb05ae 0x13cc0e9803d0002 0xe00d80ab015e)) (q (w 0xd9c0c9800b05ad 0x2bc00d80d309e6 0x1922001c48f0006 0xc03340058036) (w 0x7d43074003800a 0xc11c86ea800b 0xf9c394400b89e6 0x99414d81a7003e))) (q (q (w 0x8e43cb80c70016 0x13cc1d580c50946 0x2e001810d03ea 0x97200dc00303e9) (w 0x17dc01b812304be 0x8e437381d30cb2 0x4a200fc00b0006 0x183c00f8015035e)) (q (w 0xc11c86e70036 0x22005c6490016 0xd8c17380e70342 0x11fc00588250432) (w 0x13cc32483ab018a 0x2162005c0030472 0xe005800310ea 0x128423c80cb0981)))) (q (q (q (w 0x26412f86928017 0x14428381c08037 0xf611b860e803f 0x146049809d09f5) (w 0xc603c803105e5 0xe5c01985bd06a1 0x148c2cc80bf0172 0x19e042860e8067)) (q (w 0x6416b83bb00fd 0x1ee416d816702d6 0x1284000813b09ba 0xbb4382401989ca) (w 0x183a03cc239014e 0x7ec307407f85d6 0x24e22c860e810b 0xa44127819f0a8d))) (q (q (w 0x29e2228843051a 0x1f0a015c4eb0055 0x41c040ab87e6 0x3160008768815f) (w 0x532065c3c50559 0x7b406d40cd8002 0x22e082808a819f 0x183a068c16701a9)) (q (w 0x1154307405b80b6 0x3560f9860e81a7 0x183a06dc13f0c1d 0x52c0a440e7824a) (w 0x3ce0a5820281d3 0x332082c14b0321 0xe2066c28108e6 0x1dfc3c640398642))))) (q (q (q (q (w 0x106407380e4821b 0xc8408640e581a6 0x67c40b81d681cf 0x95c23684ca821b) (w 0xf8403887e6821f 0xd8c01d84e10612 0x44201dc3e10642 0x44605983390f76)) (q (w 0xd62089c48f0079 0x138423f87d10eee 0x123c002412389be 0x2d4296811c824b) (w 0xae2006c00d00a2 0x11dc16b4051815a 0x22c03d87ad05d2 0x128407a80450112))) (q (q (w 0xe5c17b821680f7 0xd42ea807b0bd2 0xbc4041838706e2 0xc841a084c70806) (w 0x16642d9859f00ca 0x19943fa84990b72 0x83c3a8407b8bfa 0x10c4044c2ab0586)) (q (w 0x92c271846900f6 0x167c0ad80650942 0x14542b486650b66 0x1ee3fa84990b76) (w 0x3a045c0350345 0x22c17e82c70096 0x23c04e83610556 0xa3c0a3813303b2)))) (q (q (q (w 0x199403d86c10b22 0x123c0328321065a 0x158424b84f90c62 0x16cc2cf85bb0a2a) (w 0x1fd424c85b90ade 0x12e2b485fc801f 0x1454318800f07ea 0x19743fa84990b76)) (q (w 0x4cc3b2400f8c7a 0x16441478135027a 0x92c23485e90d82 0x1942d8870f018e) (w 0x16ec0ad85150ac2 0x16424c85b30b3e 0x18c402583f5091e 0x16ec28a800f0cca))) (q (q (w 0x44c31e87f50932 0x18c4027804a801f 0x12642dd85150c7a 0x123c0598273007a) (w 0x3c0af836300e2 0x4943fa80650642 0x14540258630801f 0x5b2025c4990b76)) (q (w 0x17403480fb00b6 0x13c0728008809f 0x12c06687cd013e 0x194247800f0642) (w 0x12e09280590c7a 0xd8c03882710221 0x36c41a404f8642 0x1e7c02a800900b3))))))) (q (q (q (q (q (q (w 0x3e42148171094e 0x112407280670832 0x123c01e804f0096 0x3e0328321001e) (w 0x3ca025c49701e6 0x9dc1bb404f892e 0x1ac044808f0052 0x1994254826f017a)) (q (w 0x16cc0ad859f0cde 0xdc1c186b70b76 0x114403180650642 0x3e247804b001e) (w 0x122c00782670cdd 0xa60b8873c801f 0x94c34880b900d6 0xfac16b83b50132))) (q (q (w 0x17f4032800f07e2 0x18c431e800f07ea 0xfc41f582d700f2 0xf4247866f001e) (w 0xa2025c48b091e 0x12a4200806b070e 0xfac1f883bf00ca 0x12642dc8599001e)) (q (w 0xf8432e804b08a2 0x15c060400f801e 0xb3a014c0f101de 0x12e1e18317014e) (w 0x15e2c380f70da1 0x16e25083bb0271 0xa202ec1df09ca 0x9f42e681850a56)))) (q (q (q (w 0xa60b1846d00ae 0xf2c18a846b0d75 0x16742d182f680af 0x164c35684c880c7) (w 0x19618a83cb0806 0x12bc338857300b5 0x1aa4126405b86ba 0x354318801b0bfa)) (q (w 0x1ac0b7835d00b6 0xe1c33683910ebe 0xd3c019855e80d3 0x1c604c86cc8067) (w 0x1e8c06e808d01cd 0x1e619083650ebe 0x19b403dc0010722 0x109a034c38700d2))) (q (q (w 0x1a406f408981a6 0x15d43a5814080d3 0x2360e6839b062a 0x2340f382dd0e15) (w 0x15840ad801e811b 0x173404b8091003f 0x2341b985bf01da 0x133412c821d00ae)) (q (w 0x2361e6844f006e 0x25e33680010cc9 0x16e02d805d0c9d 0x5bc04682890bf9) (w 0x19bc02d80d706ba 0x1e202dc649070e 0x19241c3805d8002 0x19b4249806900b6))))) (q (q (q (q (w 0x1e6a02dc495012e 0x574082802d060e 0xd0c0dc83650e5e 0x1924145835d0ebe) (w 0x24c40a865c805b 0x24c40a406986ca 0xb4034864706ce 0x312016c05b070e)) (q (w 0xf8420681b700c2 0x37a015c4eb0056 0xaa016c495005a 0x1ea015c3670002) (w 0x42a016c02d070e 0x19b202dc2190a6a 0x13c416c402d805a 0xe1c0b7805d0c7a))) (q (q (w 0xb606f8391005a 0x19b2028c0510011 0xf7c036402d805a 0x204416b405d87b2) (w 0x130c1d3875708fa 0x166418b840480c3 0x1b0c2de855f0d2e 0x1a612a8759051a)) (q (w 0x2fc0c380910115 0x15840ad828f0172 0x32411180130b3a 0x4e2668259079a) (w 0xc843da823f0285 0x19b41b2864880db 0x60c0a94079892a 0x16dc025407b825e)))) (q (q (q (w 0x12e1a280bf062a 0x127a045c0850cd9 0x24627a808d8126 0x23c31882550d25) (w 0x4c2fe806d01aa 0x1d7a009c66d005a 0x4c049c06b1002 0x19c431e83910cda)) (q (w 0x19b404880790116 0x4e04583fd00f2 0x1e433684e50119 0x21c19d408b8026) (w 0x1f1405780090566 0x17f41fa801d06ba 0x18f4318822700e2 0xff404280d50162))) (q (q (w 0x1e4009808b0cde 0x2ac00440138cda 0xe62728038810f 0x17f405b808f00d9) (w 0xfa00dc01b0262 0x18c40f8863d0096 0x433280370036 0x6e04986710642)) (q (w 0x6c01cc04d0071 0x37c1c880010ba2 0x1e4336802d0026 0xeac02e834a8027) (w 0x1974322801b8432 0x5f402e402d8642 0xb406f403f87be 0xe44336801300f2)))))) (q (q (q (q (q (w 0xb620c80888027 0x28a025c77d0a35 0x12c05f826110ce 0x4ac04a8075078e) (w 0xb3c03783448097 0x162202ec31703ce 0x25402e8115003e 0xf1c0d586850e1a)) (q (w 0x113c06582af01fe 0x284095401f806e 0x4025866480bb 0x17a433680130ca6) (w 0x18c2025c65d0ce2 0x194c000866500ba 0x2a02ec0130cda 0x26c2fe827f03fe))) (q (q (w 0x199432481f10256 0x12c272800100ba 0x4c336865300fa 0xc2005c0df0bd2) (w 0xc31e40318236 0x124c005866f0c62 0x19bc024863c8097 0x2e005804b0926)) (q (w 0x14842b3856d04e9 0xc424a80bf0f26 0x4ac06a85d1006e 0x17433286530bb6) (w 0x19b4000801300ea 0x2e2f4800b044a 0x18f404283e90af1 0x19b432980010cca)))) (q (q (q (w 0x92c00c40318026 0x6613f80188093 0x1c437880490bf9 0x143c33882690436) (w 0x19bc00086650516 0x12406a86308093 0x3fc324866f0772 0x194c018865d0016)) (q (w 0x7a025c66d0026 0x7e000866501ae 0x77c1df85db02ad 0x4332801f0ce2) (w 0x3fc324866f0772 0x4c33686530016 0x176025865d0062 0x17f400f80190ce1))) (q (q (w 0x18c4025805d0136 0x1974018828b0092 0x3fc324866f0772 0x2c009866d0ca6) (w 0x574070827a8033 0xda427783b3035e 0x64337818d0fde 0x3fc324866d0016)) (q (w 0x123c24980130ca6 0x1dec1df80828017 0x16e42cc80350632 0x153c1be85708027) (w 0x19c200cc397045e 0x1c2200fc653001e 0xa2402840318f6a 0xd619081710592))))) (q (q (q (q (w 0xfa020c3950081 0x1d940114049850a 0x1b0400840238032 0x56c1b7810303b2) (w 0x16442dd85610a2a 0x1e7a008c2550932 0x12e02a80fb0972 0xff4028c4f70899)) (q (w 0x156005828b092e 0x2c27b80c70bc9 0x17402185e880bb 0x3c24b801100aa) (w 0x12a008c00b0516 0x16405d404b8016 0x1fd420c802d0096 0x2c19080670892))) (q (q (w 0x54008801e805b 0x18f2008c66f005a 0x16008800b000a 0x14318800b0079) (w 0x19bc00a8652800b 0x3ca002c0050023 0xb60e984970516 0xee4022803501e9)) (q (w 0xd600580fb0d52 0x164201ec1d3009d 0x6411487650ea6 0x158422285b90b32) (w 0x12e22884990b76 0x2c1fe828b00a1 0xd601a85fc809f 0x14f40f181170bd2)))) (q (q (q (w 0x16ec02783b100a6 0x12640908497001e 0x18202ac00b08a2 0xa8c21081790846) (w 0x41c07a80eb006a 0x17a400583b9008a 0xec402a86650026 0x14c090804f007a)) (q (w 0x12640078321092e 0x142009c00b08a2 0x3c24b828b0096 0x18c2007c00b07fa) (w 0x4c007863d03d2 0x19bc00a801f0016 0xc32e400f800a 0x14337802d0c7a))) (q (q (w 0x16c32e4005801e 0x19bc00780050c62 0x2c03f40058022 0xcea008c66d001f) (w 0x14008401380be 0xb60008038802b 0x8a00dc01b1025 0x18c03d822f072e)) (q (w 0x1ab429c855f0b3a 0x146c290852302b6 0x143364023889e 0x23c018875e800b) (w 0x8c05f86fd00d6 0x17a433886650c7a 0xb419080a5006e 0xb6005800106ca)))))))) (q (q (q (q (q (w 0x14016801b0cb9 0x1200dc0150cde 0x6e005801b10ea 0x2c1f481ed0c61) (w 0x194c00a80010cca 0x33a002c0050036 0x2c43a401584f2 0xb611686808037)) (q (w 0x4a018c48b0009 0x83442240138016 0x167408785bf051a 0x148c0ad86ad0abe) (w 0x1a201ac0650a36 0x19e4395403980e6 0xc6018866c807b 0x1161b180490ba5))) (q (q (w 0x1c4405f80e30019 0xdc098844f006a 0x5a006c00b04aa 0x10411085270052) (w 0x30c26683950716 0x1b7a00bc3cd04b2 0xc8407e8081010e 0x30c2fd40298016)) (q (w 0xc8407e8029070e 0xe6401c40358016 0xd42f386570066 0x17e2006c4af001a) (w 0xb421d85e50052 0xdc006865b0262 0xa400b85f0801b 0x1ac17a401781ae)))) (q (q (q (w 0x17c437e80bf011e 0x18cc2ef84cd0046 0x18b40328037002e 0x4257800d0c5e) (w 0xd94009800f0642 0x17a2006c0050062 0x23c3188101045a 0x140068043008a)) (q (w 0xd2c3a4400d8016 0x1342fe83f50052 0xc84000867107ae 0x12bc01b813106ca) (w 0x5e00086650c62 0x17a42fe822d0079 0x8e00581310086 0xac402380d106f5))) (q (q (w 0xec24f8027000e 0x94021836509d6 0x2bc17c83090002 0x8c33540078016) (w 0x2400e80070c6a 0xfc3e2834b01d2 0x4c0068017028a 0x142578365001e)) (q (w 0x1614580310002 0x194a003c00f0061 0x21d431e4005800a 0x1400580310013) (w 0x141f48006800b 0x18c401880010cca 0x16005803103da 0x1432003c01904a1))))) (q (q (q (q (w 0x1c2b88595053e 0x954357839304a2 0xa7c18b82de801b 0x15c41ba859501b2) (w 0x1c222800d043e 0xe4c1a782510452 0x11ba003c2550d5e 0x4340a881310e86)) (q (w 0x362d5836f0e96 0x4e24680050c91 0x5e36d802f059d 0x1614356855f0019) (w 0x5c2a7851b0a46 0x3620083130426 0x43200cc0130cd9 0xe242b8802f0d1e))) (q (q (w 0x84c00b401d871e 0x15742af851f0b32 0x59428a8208802f 0x34003828d0b3a) (w 0x6740cf801d002e 0x95438186af00ae 0x1e0058131006e 0x19c437283f50029)) (q (w 0xf5c2fe80070ae6 0x3c2e880370262 0x19bc00086650516 0x1432480ff0ca6) (w 0x124400580090016 0x1432480190c62 0x2600581ec800f 0x146a003c0070cb9)))) (q (q (q (w 0x4c008400b823e 0x1dc00580be801b 0x2c01080a88017 0xf8c009866d06ce) (w 0x4c401b843b0bfa 0x143248007001a 0x400c400d84aa 0x19b2006c00d0cca)) (q (w 0x18f400d80030bb2 0xe0028007001a 0x46408483d70bf9 0x92c098800b0742) (w 0x48c332863d006e 0x41b3801b001e 0x19b401584eb07c2 0xd04001801f0ce2))) (w 0x60028649000e 0x432980050709 0x2400c40018c62 0x2)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h36 h44 h56 h58 h59 h64 h92 h100 h114 h120 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2608124 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u92 (R Z1444 u76 76) 92),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3980⟩,⟨Z491,Z1599,(R u121 Z2941 121),Z491⟩,⟨Z775,(R u101 Z1986 101),Z3321,Z775⟩,⟨(R u21 Z1130 21),(R u101 Z2320 101),Z3716,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1504,(R u114 Z2583 114),(R (R Z4046 u56 56) u120 120)⟩,⟨(R u12 Z522 12),(R (R Z1737 u33 33) u50 50),(R u121 Z3132 121),(R u12 Z522 12)⟩,⟨(R u114 Z922 114),(R u121 Z2093 121),Z3436,(R u114 Z922 114)⟩,⟨Z1199,Z2359,Z3789,Z1199⟩⟩,⟨⟨Z288,Z1544,(R Z2642 u123 123),Z4077⟩,⟨(R Z643 u5 5),(R (R Z1814 u97 97) u100 100),(R Z3207 u122 122),(R Z643 u5 5)⟩,⟨Z980,Z2170,Z3521,Z980⟩,⟨Z1305,Z2383,Z3874,Z1305⟩⟩,⟨⟨(R u65 Z443 65),Z1573,(R u114 Z2796 114),Z4139⟩,⟨Z709,(R u101 Z1932 101),(R Z3262 u123 123),Z709⟩,⟨Z1038,(R Z2222 u123 123),Z3619,Z1038⟩,⟨(R u92 Z1370 92),Z2414,Z3946,(R u92 Z1370 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1449 21),Z2475,Z4023⟩,⟨Z504,Z1604,(R (R (R u121 Z2945 121) u122 122) u123 123),Z504⟩,⟨Z807,(R u101 Z1996 101),Z3327,Z807⟩,⟨(R u21 Z1144 21),Z2330,Z3724,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1514,(R (R u114 Z2591 114) u122 122),Z4050⟩,⟨Z554,(R (R Z1760 u97 97) u100 100),(R u121 Z3144 121),Z554⟩,⟨(R u114 Z929 114),(R u121 Z2106 121),Z3465,(R u114 Z929 114)⟩,⟨Z1222,Z2366,Z3823,Z1222⟩⟩,⟨⟨Z334,Z1550,Z2647,(R (R Z4120 u56 56) u120 120)⟩,⟨Z656,(R (R u36 Z1843 36) u44 44),(R (R (R Z3232 u59 59) u61 61) u64 64),Z656⟩,⟨(R Z986 u81 81),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3546,(R Z986 u81 81)⟩,⟨(R u92 Z1317 92),Z2389,Z3883,(R u92 Z1317 92)⟩⟩,⟨⟨Z455,Z1584,Z2806,Z4152⟩,⟨Z722,(R u101 Z1937 101),Z3294,Z722⟩,⟨(R u85 Z1062 85),Z2261,Z3651,(R u85 Z1062 85)⟩,⟨(R u92 Z1421 92),Z2418,(R (R Z3957 u56 56) u120 120),(R u92 Z1421 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1487 85),Z2484,Z4032⟩,⟨(R u12 Z513 12),(R (R (R Z1632 u16 16) u28 28) u64 64),(R u58 (R u57 Z2952 57) 58),(R u12 Z513 12)⟩,⟨Z818,(R u101 Z2000 101),Z3335,Z818⟩,⟨(R u85 Z1166 85),Z2341,Z3756,(R u85 Z1166 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1530,(R (R Z2615 u49 49) u59 59),(R (R Z4061 u56 56) u120 120)⟩,⟨Z558,(R u36 Z1774 36),(R (R Z3182 u61 61) u64 64),Z558⟩,⟨Z945,Z2144,Z3501,Z945⟩,⟨(R u121 Z1265 121),Z2370,Z3854,(R u121 Z1265 121)⟩⟩,⟨⟨Z404,Z1558,(R u36 Z2667 36),Z4124⟩,⟨(R Z665 u69 69),(R u101 Z1889 101),Z3239,(R Z665 u69 69)⟩,⟨(R Z1013 u28 28),Z2201,Z3577,(R Z1013 u28 28)⟩,⟨(R Z1339 u122 122),Z2395,Z3900,(R Z1339 u122 122)⟩⟩,⟨⟨(R u12 Z463 12),Z1588,Z2849,(R (R Z4164 u56 56) u120 120)⟩,⟨(R Z749 u16 16),Z1957,Z3303,(R Z749 u16 16)⟩,⟨(R u21 Z1077 21),(R u37 Z2278 37),Z3663,(R u21 Z1077 21)⟩,⟨(R u92 Z1427 92),Z2425,Z3965,(R u92 Z1427 92)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1496,(R u121 (R u114 Z2516 114) 121),Z4039⟩,⟨(R u12 Z518 12),Z1646,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R u12 Z518 12)⟩,⟨Z894,(R u36 Z2029 36),Z3417,Z894⟩,⟨(R u85 Z1171 85),Z2345,Z3762,(R u85 Z1171 85)⟩⟩,⟨⟨Z173,Z1539,Z2630,Z4069⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1809,Z3193,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R Z962 u17 17),(R Z2166 u122 122),Z3512,(R Z962 u17 17)⟩,⟨(R u121 Z1277 121),Z2374,Z3863,(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z434 65),Z1563,(R u114 Z2688 114),Z4132⟩,⟨Z688,(R u37 Z1906 37),Z3252,Z688⟩,⟨(R u92 Z1020 92),(R Z2217 u123 123),Z3613,(R u92 Z1020 92)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z2409,Z3917,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u12 Z473 12),Z1595,(R (R Z2855 u117 117) u120 120),(R u12 Z473 12)⟩,⟨Z771,(R u37 Z1969 37),(R Z3316 u120 120),Z771⟩,⟨(R u85 Z1108 85),(R u101 Z2310 101),Z3670,(R u85 Z1108 85)⟩,⟨(R u92 Z1435 92),Z2429,Z3972,(R u92 Z1435 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u92 (R Z1445 u76 76) 92),(R (R (R Z2460 u16 16) u44 44) u64 64),Z4017⟩,⟨Z492,Z1600,(R u121 Z2942 121),Z492⟩,⟨Z776,(R u101 Z1987 101),Z3322,Z776⟩,⟨(R u21 Z1131 21),(R u101 Z2322 101),Z3719,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1511,(R u114 Z2586 114),Z4047⟩,⟨Z531,(R u114 Z1755 114),(R u121 Z3137 121),Z531⟩,⟨(R u114 Z924 114),(R u121 Z2096 121),Z3437,(R u114 Z924 114)⟩,⟨(R Z1205 u56 56),Z2361,Z3792,(R Z1205 u56 56)⟩⟩,⟨⟨Z293,Z1545,(R Z2644 u123 123),Z4078⟩,⟨Z645,(R u36 Z1825 36),(R Z3209 u122 122),Z645⟩,⟨Z981,Z2188,Z3522,Z981⟩,⟨(R (R Z1309 u25 25) u28 28),Z2385,Z3875,(R (R Z1309 u25 25) u28 28)⟩⟩,⟨⟨(R u65 Z446 65),Z1580,(R u114 Z2797 114),Z4140⟩,⟨Z712,(R u101 Z1933 101),(R Z3263 u123 123),Z712⟩,⟨(R u21 Z1044 21),Z2250,Z3620,(R u21 Z1044 21)⟩,⟨(R u92 Z1372 92),Z2415,Z3951,(R u92 Z1372 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1475 85),Z2477,Z4024⟩,⟨Z505,Z1606,(R u58 (R u57 Z2947 57) 58),Z505⟩,⟨Z812,(R u101 Z1997 101),Z3328,Z812⟩,⟨(R u85 Z1156 85),Z2332,Z3746,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1515,(R (R u114 Z2592 114) u122 122),Z4055⟩,⟨Z555,Z1765,(R u121 Z3150 121),Z555⟩,⟨(R Z930 u81 81),(R Z2112 u97 97),Z3467,(R Z930 u81 81)⟩,⟨Z1225,Z2367,Z3824,Z1225⟩⟩,⟨⟨Z346,Z1553,(R u36 Z2655 36),Z4121⟩,⟨Z657,(R (R u36 Z1844 36) u44 44),(R (R (R Z3233 u59 59) u61 61) u64 64),Z657⟩,⟨Z989,(R (R Z2195 u44 44) u59 59),Z3564,Z989⟩,⟨(R u92 Z1325 92),Z2390,Z3885,(R u92 Z1325 92)⟩⟩,⟨⟨Z459,Z1585,Z2823,Z4153⟩,⟨Z723,(R u101 Z1938 101),Z3296,Z723⟩,⟨(R u85 Z1066 85),(R (R Z2271 u76 76) u100 100),Z3654,(R u85 Z1066 85)⟩,⟨(R u92 Z1422 92),Z2420,Z3960,(R u92 Z1422 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1488 85),Z2485,Z4033⟩,⟨(R u12 Z515 12),Z1635,(R u58 (R u57 Z2953 57) 58),(R u12 Z515 12)⟩,⟨Z819,Z2011,Z3337,Z819⟩,⟨(R u85 Z1167 85),Z2342,Z3758,(R u85 Z1167 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1532,(R (R Z2616 u49 49) u59 59),Z4063⟩,⟨(R Z559 u76 76),(R u36 Z1775 36),Z3186,(R Z559 u76 76)⟩,⟨Z954,Z2148,Z3505,Z954⟩,⟨(R u121 Z1268 121),Z2371,Z3858,(R u121 Z1268 121)⟩⟩,⟨⟨Z405,Z1559,(R u114 Z2675 114),(R (R Z4129 u56 56) u120 120)⟩,⟨(R Z668 u69 69),(R u101 Z1891 101),Z3240,(R Z668 u69 69)⟩,⟨(R Z1014 u28 28),Z2205,Z3578,(R Z1014 u28 28)⟩,⟨Z1341,Z2399,Z3901,Z1341⟩⟩,⟨⟨(R u12 Z470 12),Z1589,Z2850,Z4165⟩,⟨Z751,Z1958,Z3306,Z751⟩,⟨(R u21 Z1078 21),(R u37 Z2285 37),Z3665,(R u21 Z1078 21)⟩,⟨(R u92 Z1429 92),Z2426,Z3966,(R u92 Z1429 92)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1500,(R u114 Z2573 114),Z4040⟩,⟨(R u12 Z519 12),Z1656,(R u92 Z3097 92),(R u12 Z519 12)⟩,⟨Z897,(R Z2035 u56 56),Z3432,Z897⟩,⟨Z1180,Z2354,Z3763,Z1180⟩⟩,⟨⟨Z179,Z1541,Z2636,Z4070⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1810,Z3198,(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨Z969,(R Z2167 u122 122),Z3514,Z969⟩,⟨(R u121 Z1280 121),Z2375,Z3864,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z437 65),Z1566,(R (R Z2698 u100 100) u120 120),Z4134⟩,⟨Z698,(R u37 Z1907 37),(R Z3258 u123 123),Z698⟩,⟨(R u92 Z1023 92),(R Z2219 u123 123),Z3614,(R u92 Z1023 92)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z2411,Z3943,(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u12 Z474 12),Z1596,(R (R Z2856 u117 117) u120 120),(R u12 Z474 12)⟩,⟨Z772,(R u37 Z1970 37),Z3317,Z772⟩,⟨(R u85 Z1109 85),(R u101 Z2313 101),Z3672,(R u85 Z1109 85)⟩,⟨(R u92 Z1438 92),Z2430,Z3974,(R u92 Z1438 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u92 (R Z1446 u76 76) 92),(R (R (R Z2461 u16 16) u44 44) u64 64),Z4018⟩,⟨Z495,Z1601,(R u121 Z2943 121),Z495⟩,⟨Z805,(R u101 Z1988 101),Z3323,Z805⟩,⟨(R u21 Z1132 21),Z2325,Z3721,(R u21 Z1132 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1512,(R (R u114 Z2588 114) u122 122),Z4048⟩,⟨Z550,(R u114 Z1757 114),(R u121 Z3138 121),Z550⟩,⟨(R u114 Z925 114),(R u121 Z2100 121),Z3439,(R u114 Z925 114)⟩,⟨Z1213,Z2362,Z3810,Z1213⟩⟩,⟨⟨(R Z298 u69 69),Z1546,(R Z2645 u123 123),Z4114⟩,⟨Z647,(R (R u36 Z1840 36) u44 44),(R Z3210 u122 122),Z647⟩,⟨Z982,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3524,Z982⟩,⟨(R u92 Z1315 92),Z2387,Z3880,(R u92 Z1315 92)⟩⟩,⟨⟨(R u65 Z449 65),Z1582,(R u114 Z2798 114),(R (R Z4150 u56 56) u120 120)⟩,⟨Z713,(R u101 Z1934 101),Z3291,Z713⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2252,Z3635,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u92 Z1375 92),Z2416,Z3952,(R u92 Z1375 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1481 85),Z2482,Z4027⟩,⟨(R Z506 u76 76),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u58 (R u57 Z2949 57) 58),(R Z506 u76 76)⟩,⟨Z813,(R u101 Z1998 101),Z3331,Z813⟩,⟨(R u85 Z1158 85),Z2333,Z3747,(R u85 Z1158 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1516,Z2594,Z4056⟩,⟨Z556,(R u36 Z1770 36),(R Z3155 u117 117),Z556⟩,⟨Z936,Z2117,Z3488,Z936⟩,⟨(R Z1230 u120 120),Z2368,Z3825,(R Z1230 u120 120)⟩⟩,⟨⟨Z401,Z1554,Z2656,Z4122⟩,⟨Z660,(R u37 Z1873 37),(R (R (R Z3234 u59 59) u61 61) u64 64),Z660⟩,⟨Z995,Z2197,Z3572,Z995⟩,⟨(R u92 Z1326 92),Z2392,Z3886,(R u92 Z1326 92)⟩⟩,⟨⟨(R u12 Z460 12),Z1586,Z2824,(R (R Z4162 u56 56) u120 120)⟩,⟨(R Z747 u16 16),(R u101 Z1939 101),Z3297,(R Z747 u16 16)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2274 u76 76) u100 100),Z3656,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u92 Z1424 92),Z2421,Z3963,(R u92 Z1424 92)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1490 85),Z2486,Z4034⟩,⟨(R u12 Z516 12),(R u92 Z1643 92),(R u58 (R u57 Z2956 57) 58),(R u12 Z516 12)⟩,⟨Z823,(R u36 Z2016 36),Z3339,Z823⟩,⟨(R u85 Z1168 85),Z2343,Z3759,(R u85 Z1168 85)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1533,(R (R Z2618 u49 49) u59 59),Z4064⟩,⟨(R u12 Z567 12),(R Z1791 u33 33),Z3187,(R u12 Z567 12)⟩,⟨Z956,Z2152,Z3508,Z956⟩,⟨(R u121 Z1271 121),Z2372,Z3860,(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z411 1),Z1560,(R u114 Z2677 114),Z4130⟩,⟨(R Z669 u69 69),(R u101 Z1895 101),Z3245,(R Z669 u69 69)⟩,⟨(R Z1015 u28 28),Z2207,Z3579,(R Z1015 u28 28)⟩,⟨(R (R Z1362 u25 25) u28 28),Z2401,(R (R Z3914 u56 56) u120 120),(R (R Z1362 u25 25) u28 28)⟩⟩,⟨⟨(R u12 Z471 12),Z1591,Z2851,Z4166⟩,⟨Z753,(R u37 Z1959 37),(R Z3314 u120 120),Z753⟩,⟨(R u85 Z1106 85),(R u101 Z2304 101),Z3666,(R u85 Z1106 85)⟩,⟨(R u92 Z1431 92),Z2427,Z3970,(R u92 Z1431 92)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1501,(R u114 Z2579 114),Z4041⟩,⟨(R u12 Z520 12),Z1712,(R u92 Z3098 92),(R u12 Z520 12)⟩,⟨(R (R Z908 u17 17) u50 50),(R (R Z2058 u100 100) u120 120),Z3433,(R (R Z908 u17 17) u50 50)⟩,⟨Z1187,Z2356,Z3764,Z1187⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1542,Z2639,(R (R Z4075 u56 56) u120 120)⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1811,(R Z3205 u122 122),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z971,(R Z2168 u122 122),Z3515,Z971⟩,⟨(R Z1282 u81 81),Z2379,Z3866,(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z440 65),Z1571,Z2753,(R (R Z4137 u56 56) u120 120)⟩,⟨Z700,(R u37 Z1910 37),(R Z3259 u123 123),Z700⟩,⟨(R u92 Z1029 92),(R Z2220 u123 123),Z3616,(R u92 Z1029 92)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2412,Z3944,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u12 Z475 12),Z1597,(R u121 Z2939 121),(R u12 Z475 12)⟩,⟨Z773,(R u37 Z1972 37),Z3318,Z773⟩,⟨(R u85 Z1111 85),(R u101 Z2316 101),Z3690,(R u85 Z1111 85)⟩,⟨(R u92 (R Z1441 u76 76) 92),Z2435,(R (R Z3977 u56 56) u120 120),(R u92 (R Z1441 u76 76) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1447,Z2467,Z4019⟩,⟨Z503,Z1602,(R u121 Z2944 121),Z503⟩,⟨Z806,(R u101 Z1995 101),Z3325,Z806⟩,⟨(R u21 Z1133 21),Z2329,Z3722,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1513,(R (R u114 Z2589 114) u122 122),Z4049⟩,⟨Z551,(R u114 Z1758 114),(R u121 Z3143 121),Z551⟩,⟨(R u114 Z927 114),(R u121 Z2102 121),Z3449,(R u114 Z927 114)⟩,⟨Z1216,Z2365,Z3821,Z1216⟩⟩,⟨⟨Z333,Z1547,(R Z2646 u123 123),Z4115⟩,⟨Z648,(R (R u36 Z1842 36) u44 44),Z3211,Z648⟩,⟨(R Z983 u81 81),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3525,(R Z983 u81 81)⟩,⟨(R u92 Z1316 92),Z2388,Z3881,(R u92 Z1316 92)⟩⟩,⟨⟨(R u65 Z450 65),Z1583,(R (R Z2803 u117 117) u120 120),Z4151⟩,⟨Z720,(R u101 Z1936 101),Z3293,Z720⟩,⟨(R u85 Z1060 85),Z2255,Z3641,(R u85 Z1060 85)⟩,⟨(R Z1393 u123 123),Z2417,Z3954,(R Z1393 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1484 85),Z2483,(R (R Z4030 u56 56) u120 120)⟩,⟨Z512,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u58 (R u57 Z2950 57) 58),Z512⟩,⟨Z817,(R u101 Z1999 101),Z3333,Z817⟩,⟨(R u85 Z1159 85),Z2340,Z3752,(R u85 Z1159 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1525,Z2613,Z4058⟩,⟨Z557,(R u36 Z1773 36),Z3158,Z557⟩,⟨Z943,(R (R Z2139 u41 41) u44 44),Z3500,Z943⟩,⟨(R Z1231 u120 120),Z2369,Z3830,(R Z1231 u120 120)⟩⟩,⟨⟨Z402,Z1557,(R u36 Z2657 36),Z4123⟩,⟨Z663,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3236 u59 59) u64 64),Z663⟩,⟨(R Z1010 u28 28),Z2198,Z3575,(R Z1010 u28 28)⟩,⟨(R u92 Z1328 92),Z2394,Z3897,(R u92 Z1328 92)⟩⟩,⟨⟨(R u12 Z462 12),Z1587,(R (R Z2829 u53 53) u56 56),(R (R Z4163 u56 56) u120 120)⟩,⟨(R Z748 u16 16),(R u101 Z1941 101),Z3302,(R Z748 u16 16)⟩,⟨Z1076,Z2276,Z3658,Z1076⟩,⟨(R u92 Z1425 92),Z2424,Z3964,(R u92 Z1425 92)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u85 Z1493 85),Z2487,Z4035⟩,⟨(R u12 Z517 12),(R u92 Z1644 92),Z3052,(R u12 Z517 12)⟩,⟨Z883,(R u36 Z2022 36),Z3341,Z883⟩,⟨(R u85 Z1170 85),Z2344,Z3760,(R u85 Z1170 85)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1536,(R Z2619 u59 59),Z4068⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z1808,Z3192,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R Z959 u17 17),(R Z2164 u122 122),Z3510,(R Z959 u17 17)⟩,⟨(R u121 Z1274 121),Z2373,Z3861,(R u121 Z1274 121)⟩⟩,⟨⟨(R u1 Z417 1),Z1562,Z2682,Z4131⟩,⟨Z671,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3251,Z671⟩,⟨(R u92 Z1017 92),Z2211,Z3602,(R u92 Z1017 92)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z2408,Z3915,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u12 Z472 12),Z1592,Z2852,Z4167⟩,⟨Z755,(R u37 Z1961 37),(R Z3315 u120 120),Z755⟩,⟨(R u85 Z1107 85),(R u101 Z2307 101),Z3668,(R u85 Z1107 85)⟩,⟨(R u92 Z1433 92),Z2428,Z3971,(R u92 Z1433 92)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1503,(R u114 Z2580 114),Z4043⟩,⟨(R u12 Z521 12),(R u36 Z1723 36),(R (R Z3099 u122 122) u123 123),(R u12 Z521 12)⟩,⟨Z920,(R (R Z2060 u100 100) u120 120),Z3434,Z920⟩,⟨Z1193,Z2358,Z3784,Z1193⟩⟩,⟨⟨Z287,Z1543,(R Z2641 u123 123),Z4076⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z1813 u97 97) u100 100),(R Z3206 u122 122),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z972,(R Z2169 u122 122),Z3517,Z972⟩,⟨Z1288,Z2382,Z3868,Z1288⟩⟩,⟨⟨(R u65 Z441 65),Z1572,(R (R (R Z2775 u50 50) u53 53) u56 56),Z4138⟩,⟨Z707,Z1931,(R Z3260 u123 123),Z707⟩,⟨(R u92 Z1035 92),(R Z2221 u123 123),Z3618,(R u92 Z1035 92)⟩,⟨(R u92 Z1369 92),Z2413,Z3945,(R u92 Z1369 92)⟩⟩,⟨⟨Z484,Z1598,(R u121 Z2940 121),Z484⟩,⟨Z774,(R u101 Z1985 101),Z3319,Z774⟩,⟨(R u85 Z1112 85),(R u101 Z2317 101),Z3708,(R u85 Z1112 85)⟩,⟨(R u92 (R Z1443 u76 76) 92),(R (R Z2456 u44 44) u64 64),Z3978,(R u92 (R Z1443 u76 76) 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
