import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2612836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 57349) (lf 57349)) (node (lf 303139) (lf 14362173526) (lf 303139) (lf 303139)) (lf 7084410014100092207262) (lf 122609976598687)) (node (node (lf 110511187370117) (lf 3318163) (lf 110511187370117) (lf 110511187370117)) (lf 483375) (lf 12101532526851584983048) (lf 1007723)) (node (node (lf 117108525670547) (lf 105563317338136) (lf 117108525670547) (lf 117108525670547)) (lf 11879653521) (lf 1513254010252525584) (lf 16577781943)) (node (node (lf 50029859676187) (lf 15771959336) (lf 50029859676187) (lf 50029859676187)) (lf 16845856923) (lf 14564368585) (lf 3244301))) (node (node (node (lf 2483200005) (lf 3408193) (lf 2483200005) (lf 2483200005)) (lf 11611185285) (lf 1728707) (lf 15906709701)) (node (node (lf 918828891648401540) (lf 3342701) (lf 918828891648401540) (lf 918828891648401540)) (lf 3020201997) (lf 745549) (lf 139104127393965)) (node (node (lf 17044108140563) (lf 105563585773596) (lf 17044108140563) (lf 17044108140563)) (lf 837769598330101906) (lf 6107619411) (lf 16980598971)) (node (node (lf 981886983952621714) (lf 13087719478) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570810909) (lf 6376087579) (lf 3375385))) (node (node (node (lf 4764803079) (lf 3408201) (lf 4764803079) (lf 4764803079)) (lf 96218610196615) (lf 14295801989) (lf 128108608413863)) (node (node (lf 1543675923) (lf 3277179) (lf 1543675923) (lf 1543675923)) (lf 3154436111) (lf 1679437) (lf 130857723298000)) (node (node (lf 100615582834835) (lf 13087522846) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 990910679573217476) (lf 139104999932092)) (node (node (lf 8117414155484147122316) (lf 15772155968) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905906333) (lf 12839492372788972978204) (lf 3195173))) (node (node (node (lf 40133315338247) (lf 3424597) (lf 40133315338247) (lf 40133315338247)) (lf 10920940892388331929608) (lf 127007083520135) (lf 16712016103)) (node (node (lf 29139004465171) (lf 105562780467216) (lf 29139004465171) (lf 29139004465171)) (lf 26941189333009) (lf 5436465223) (lf 2023603)) (node (node (lf 1253401) (lf 14227767331) (lf 1253401) (lf 1253401)) (lf 9076653868811560468630) (lf 135804116066455) (lf 3252619)) (node (node (lf 12953313437) (lf 16912449603) (lf 12953313437) (lf 12953313437)) (lf 11732417495893935505438) (lf 9298154428528259072156) (lf 3162411)))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 15435915366) (lf 1351717) (lf 1351717)) (lf 1441187619047702576) (lf 1827037)) (node (node (lf 6198790635083801870468) (lf 3195235) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433773) (lf 119310502125765) (lf 2056427)) (node (node (lf 99516071190661) (lf 116558433779736) (lf 99516071190661) (lf 99516071190661)) (lf 3691421747) (lf 14027432137) (lf 136905708339416)) (node (node (lf 87421711769747) (lf 105565196386356) (lf 87421711769747) (lf 87421711769747)) (lf 35738222026781) (lf 119311307448473) (lf 3522833))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 46734143692805) (lf 129757943185572)) (node (node (lf 25840603766799) (lf 3359091) (lf 25840603766799) (lf 25840603766799)) (lf 12685025453) (lf 876635) (lf 1958119)) (node (node (lf 47830836387863) (lf 116558702215196) (lf 47830836387863) (lf 47830836387863)) (lf 29140480991253) (lf 14295916691) (lf 2072701)) (node (node (lf 51131384569883) (lf 126456051843126) (lf 51131384569883) (lf 51131384569883)) (lf 139101174472891) (lf 14832853147) (lf 3522841))) (node (node (node (lf 4765048839) (lf 3539273) (lf 4765048839) (lf 4765048839)) (lf 127004935774343) (lf 56630151028807) (lf 9076843046387410583718)) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (lf 7449468943) (lf 7315497029) (lf 130857454665904)) (node (node (lf 100615582834823) (lf 126454441230366) (lf 100615582834823) (lf 100615582834823)) (lf 1396149973036711974) (lf 990910679573102740) (lf 137455464202430)) (node (node (lf 52228882915351) (lf 13423370312) (lf 52228882915351) (lf 52228882915351)) (lf 9298010295745849426076) (lf 139103053766869) (lf 3326245))) (node (node (node (lf 22541666164741) (lf 3359063) (lf 22541666164741) (lf 22541666164741)) (lf 128104984289447) (lf 7896134315035445444742) (lf 1908937)) (node (node (lf 29139004497941) (lf 116557896908816) (lf 29139004497941) (lf 29139004497941)) (lf 35737416605713) (lf 5302181903) (lf 1859795)) (node (node (lf 153933305790484) (lf 16643981347) (lf 153933305790484) (lf 153933305790484)) (lf 4228341787) (lf 9076770979996205891734) (lf 3326211)) (node (node (lf 1302673) (lf 126457259802696) (lf 1302673) (lf 1302673)) (lf 12953575611) (lf 1576312102422429726) (lf 3309867)))) (node (node (node (node (lf 1597587) (lf 3244349) (lf 1597587) (lf 1597587)) (node (lf 10773132750418740527108) (lf 16643981419) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 106115624304816) (lf 1810649)) (node (node (lf 42333143965709) (lf 3359079) (lf 42333143965709) (lf 42333143965709)) (lf 1925295) (lf 114912455598217) (lf 1941709)) (node (node (lf 117108525670533) (lf 15771828248) (lf 117108525670533) (lf 117108525670533)) (lf 3691405331) (lf 1712329) (lf 16712007896)) (node (node (lf 120409073885339) (lf 116560312827956) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860061) (lf 16711884953) (lf 3178773))) (node (node (node (lf 13221601413) (lf 3293509) (lf 13221601413) (lf 13221601413)) (lf 56628540153895) (lf 13758963909) (lf 1892455)) (node (node (lf 783713206245908614) (lf 3408249) (lf 783713206245908614) (lf 783713206245908614)) (lf 15906218149) (lf 1794253) (lf 1958063)) (node (node (lf 30238650327059) (lf 136349911810076) (lf 30238650327059) (lf 30238650327059)) (lf 1387137825643986964) (lf 8043744303020015894674) (lf 8389500989)) (node (node (lf 10478164998020038606868) (lf 138550679928886) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 106115557138605) (lf 9224371956933029675162) (lf 3391773))) (node (node (node (lf 13355786375) (lf 3260747) (lf 13355786375) (lf 13355786375)) (lf 1035923583082487942) (lf 56630687948871) (lf 66527500755017)) (node (node (lf 14161207443) (lf 3211649) (lf 14161207443) (lf 14161207443)) (lf 16040468655) (lf 14832771277) (lf 1007667)) (node (node (lf 118208171532435) (lf 138549069316126) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579116744491030) (lf 1540282755446358038) (lf 1126035162746568894)) (node (node (lf 52231030431767) (lf 14362894422) (lf 52231030431767) (lf 52231030431767)) (lf 35738356244511) (lf 16980353237) (lf 3260711))) (node (node (node (lf 40133852274697) (lf 3539287) (lf 40133852274697) (lf 40133852274697)) (lf 1044931881915957412) (lf 1646665) (lf 15638012073)) (node (node (lf 46732801155093) (lf 136349106503696) (lf 46732801155093) (lf 46732801155093)) (lf 11879702697) (lf 14966989007) (lf 2040055)) (node (node (lf 10268893333) (lf 105564391079976) (lf 10268893333) (lf 10268893333)) (lf 94905178124558541550665754) (lf 119311441764553) (lf 3514795)) (node (node (lf 12953297041) (lf 138551887888456) (lf 12953297041) (lf 12953297041)) (lf 12953575583) (lf 1827031) (lf 3522863)))) (node (node (node (node (lf 1409359877) (lf 3277119) (lf 1409359877) (lf 1409359877)) (node (lf 99517145063557) (lf 138555109113976) (lf 99517145063557) (lf 99517145063557)) (lf 680003) (lf 1859683)) (node (node (lf 112710479126669) (lf 3539303) (lf 112710479126669) (lf 112710479126669)) (lf 3288703013) (lf 8560262138234951729288) (lf 15906480301)) (node (node (lf 7822122132367603810436) (lf 10469269532) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148170899) (lf 1728595) (lf 8255135803)) (node (node (lf 837756402579759250) (lf 136351522422836) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738221912093) (lf 6376104027) (lf 3211543))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88858040197222780681601030) (lf 13490495621) (lf 13208364209916567371814)) (node (node (lf 10035389073414974177288) (lf 3539321) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1433647) (lf 1925327) (lf 16040960209)) (node (node (lf 47832447049751) (lf 98966650126366) (lf 47832447049751) (lf 47832447049751)) (lf 103366241173652) (lf 1531274456545771540) (lf 139105067049149)) (node (node (lf 12684861595) (lf 116561118134336) (lf 12684861595) (lf 12684861595)) (lf 139101174472861) (lf 68725718605853) (lf 3359007))) (node (node (node (lf 13356032135) (lf 3178833) (lf 13356032135) (lf 13356032135)) (lf 57727649128487) (lf 127007486189767) (lf 1908967)) (node (node (lf 1220629) (lf 9663963152) (lf 1220629) (lf 1220629)) (lf 12819226767) (lf 13758931085) (lf 1666398938913718322)) (node (node (lf 118209782210711) (lf 12885426211) (lf 118209782210711) (lf 118209782210711)) (lf 1107989974220161190) (lf 119311441748119) (lf 3162371)) (node (node (lf 10551960982613777399822) (lf 1925187) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 34638576148511) (lf 16980353181) (lf 3424553))) (node (node (node (lf 92919001325703) (lf 3277149) (lf 92919001325703) (lf 92919001325703)) (lf 1044931881915941000) (lf 57729259970569) (lf 136904835670185)) (node (node (lf 83417800140907063963435012) (lf 10200834072) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879686313) (lf 16040845519) (lf 2023655)) (node (node (lf 972861642219094152) (lf 116559507521576) (lf 972861642219094152) (lf 972861642219094152)) (lf 12819325107) (lf 16711885015) (lf 3178761)) (node (node (lf 1253521) (lf 15772319828) (lf 1253521) (lf 1253521)) (lf 105015642808479) (lf 14967070935) (lf 3375413))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (node (lf 319523) (lf 15772336214) (lf 319523) (lf 319523)) (lf 1581121) (lf 14967038111)) (node (node (lf 110512261111941) (lf 3342687) (lf 110512261111941) (lf 110512261111941)) (lf 876591) (lf 12101532530700077023240) (lf 1941739)) (node (node (lf 117110136283283) (lf 10201096216) (lf 117110136283283) (lf 117110136283283)) (lf 12953460881) (lf 14027448521) (lf 16577650871)) (node (node (lf 10404369013426501156891) (lf 136350717116456) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 9224227824150620029082) (lf 16711885013) (lf 3211535))) (node (node (node (lf 4630683653) (lf 3440961) (lf 4630683653) (lf 4630683653)) (lf 12148056197) (lf 1859779) (lf 15637979301)) (node (node (lf 918828892453732493) (lf 3285391) (lf 918828892453732493) (lf 918828892453732493)) (lf 7315234853) (lf 876621) (lf 1957999)) (node (node (lf 30238247673875) (lf 10469531676) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 5839151123) (lf 2056411)) (node (node (lf 1286173) (lf 109963377180726) (lf 1286173) (lf 1286173)) (lf 68723570745373) (lf 8255135771) (lf 3408153))) (node (node (node (lf 4764852231) (lf 3424585) (lf 4764852231) (lf 4764852231)) (lf 127005338443943) (lf 7822338331541218279556) (lf 131407143297191)) (node (node (lf 3422724115) (lf 3309947) (lf 3422724115) (lf 3422724115)) (lf 7449468967) (lf 5436448837) (lf 130857723297968)) (node (node (lf 118207768879251) (lf 109961766567966) (lf 118207768879251) (lf 118207768879251)) (lf 34638307680279) (lf 990910679573217428) (lf 139104060407996)) (node (node (lf 1302559) (lf 136352327729216) (lf 1302559) (lf 1302559)) (lf 7084401006900703232156) (lf 14832853205) (lf 3227941))) (node (node (node (lf 22541666164743) (lf 3473749) (lf 22541666164743) (lf 22541666164743)) (lf 10920940892388331913224) (lf 127008023109831) (lf 15638257865)) (node (node (lf 46731190509587) (lf 9664225296) (lf 46731190509587) (lf 46731190509587)) (lf 35737416622097) (lf 6376005711) (lf 2056419)) (node (node (lf 13745439023113) (lf 14362001443) (lf 13745439023113) (lf 13745439023113)) (lf 4228358203) (lf 9076798002144061571270) (lf 3260675)) (node (node (lf 1302685) (lf 16913031292) (lf 1302685) (lf 1302685)) (lf 11732417495893667069982) (lf 1826911) (lf 3195179)))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 15772467302) (lf 29140078370853) (lf 29140078370853)) (lf 12953575613) (lf 1827033)) (node (node (lf 7379382255801213173892) (lf 3228003) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1532077) (lf 110514274869385) (lf 1941613)) (node (node (lf 117108257235077) (lf 117657945423896) (lf 117108257235077) (lf 117108257235077)) (lf 3959857203) (lf 14027432137) (lf 16712122600)) (node (node (lf 102815008792731) (lf 12080144436) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311931) (lf 136903762026649) (lf 3358995))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (lf 25841275035655) (lf 11953832472922519257092) (lf 127558517031076)) (node (node (lf 43432789811215) (lf 3391859) (lf 43432789811215) (lf 43432789811215)) (lf 15906250925) (lf 12175328519692063703106) (lf 16040911055)) (node (node (lf 30238247673863) (lf 117658213859356) (lf 30238247673863) (lf 30238247673863)) (lf 33538661720085) (lf 14698602707) (lf 8389615709)) (node (node (lf 51129237020685) (lf 12214689846) (lf 51129237020685) (lf 51129237020685)) (lf 103916399665309) (lf 14967070875) (lf 3244315))) (node (node (node (lf 79187223900077411688054791) (lf 3162443) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 127005875364007) (lf 56630687899719) (lf 9076870068535266164902)) (node (node (lf 10403094675) (lf 3441021) (lf 10403094675) (lf 10403094675)) (lf 91277957943850287122137102) (lf 5167947789) (lf 129757943038128)) (node (node (lf 118207768879239) (lf 10604077086) (lf 118207768879239) (lf 118207768879239)) (lf 1396149973036711958) (lf 1761367) (lf 137455464071358)) (node (node (lf 52231030431771) (lf 14227767363) (lf 52231030431771) (lf 52231030431771)) (lf 9298023808193998979228) (lf 121510733455517) (lf 3162407))) (node (node (node (lf 40133852209157) (lf 3408215) (lf 40133852209157) (lf 40133852209157)) (lf 128104447402121) (lf 8486430125394151096454) (lf 1908905)) (node (node (lf 46731190542357) (lf 117657408552976) (lf 46731190542357) (lf 46731190542357)) (lf 35737416572945) (lf 7449862223) (lf 1859763)) (node (node (lf 1261021641035644936) (lf 16912449571) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 8254906427) (lf 9076798002144061472918) (lf 3350935)) (node (node (lf 1581215) (lf 13422649416) (lf 1581215) (lf 1581215)) (lf 106115691372719) (lf 14967070935) (lf 3326251)))) (node (node (node (node (lf 106662426886276) (lf 3162431) (lf 106662426886276) (lf 106662426886276)) (node (lf 99517413531813) (lf 16644923512) (lf 99517413531813) (lf 99517413531813)) (lf 1597507) (lf 1810641)) (node (node (lf 9887797121270329483268) (lf 3408231) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1925307) (lf 8560262142083443769540) (lf 1941677)) (node (node (lf 117110136348821) (lf 136349643374616) (lf 117110136348821) (lf 117110136348821)) (lf 92484965266054652776169490) (lf 14027399313) (lf 2056315)) (node (node (lf 102815008776339) (lf 117659824472116) (lf 102815008776339) (lf 102815008776339)) (lf 35738221977645) (lf 136903761928345) (lf 3227925))) (node (node (node (lf 11074183301) (lf 3342661) (lf 11074183301) (lf 11074183301)) (lf 56627600613383) (lf 112713432342661) (lf 57731273252903)) (node (node (lf 927837191354318991) (lf 3449251) (lf 927837191354318991) (lf 927837191354318991)) (lf 12684992653) (lf 1925325) (lf 16040714415)) (node (node (lf 47830836371475) (lf 138548935098396) (lf 47830836371475) (lf 47830836371475)) (lf 1387141674136010772) (lf 1744981) (lf 8389369917)) (node (node (lf 10478164998020038606860) (lf 12885450816) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 106115557138589) (lf 1810525) (lf 3440925))) (node (node (node (lf 11208351879) (lf 3293515) (lf 11208351879) (lf 11208351879)) (lf 1035927981531652230) (lf 56630687883271) (lf 66527500754985)) (node (node (lf 12013756563) (lf 3342721) (lf 12013756563) (lf 12013756563)) (lf 12819226791) (lf 15906513101) (lf 811091)) (node (node (lf 118209782145171) (lf 11274616867) (lf 118209782145171) (lf 118209782145171)) (lf 105015642841239) (lf 1540278906820018198) (lf 8389599297)) (node (node (lf 52231030431759) (lf 15435874371) (lf 52231030431759) (lf 52231030431759)) (lf 35738356211759) (lf 14832803997) (lf 3309863))) (node (node (node (lf 40134926016521) (lf 3178845) (lf 40134926016521) (lf 40134926016521)) (lf 8560081976655523119240) (lf 44535120453701) (lf 16712016073)) (node (node (lf 46731190509573) (lf 138548129792016) (lf 46731190509573) (lf 46731190509573)) (lf 12953460911) (lf 16040730831) (lf 16712130791)) (node (node (lf 10268893321) (lf 11274838056) (lf 10268893321) (lf 10268893321)) (lf 12819341499) (lf 136903762043093) (lf 3547567)) (node (node (lf 1286289) (lf 117661971955796) (lf 1286289) (lf 1286289)) (lf 105015911309471) (lf 14967038111) (lf 3178801)))) (node (node (node (node (lf 2483101701) (lf 3326271) (lf 2483101701) (lf 2483101701)) (lf 12148088997) (lf 811075) (lf 13060772241828601151522)) (node (node (lf 112711552868493) (lf 3178861) (lf 112711552868493) (lf 112711552868493)) (lf 4094042157) (lf 8560262142083443769480) (lf 16980484301)) (node (node (lf 7822230218758660702340) (lf 92369446043676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12550856883) (lf 5839167571) (lf 13946297033705294348346)) (node (node (lf 981871590655615122) (lf 138550545711156) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723839311901) (lf 8255152219) (lf 3227927))) (node (node (node (lf 1105927) (lf 3260743) (lf 1105927) (lf 1105927)) (lf 88859811084653856798556166) (lf 14295867589) (lf 13208337187768711561254)) (node (node (lf 10035389090457605750796) (lf 3162491) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 3288719399) (lf 1794243) (lf 16040960177)) (node (node (lf 47832446984199) (lf 100066161770526) (lf 47832446984199) (lf 47832446984199)) (lf 99517749035156) (lf 1531270608053633044) (lf 139104127525053)) (node (node (lf 12684861589) (lf 117660629778496) (lf 12684861589) (lf 12684861589)) (lf 103915996946589) (lf 68725718556749) (lf 3490079))) (node (node (node (lf 7305658333200028598407) (lf 3211601) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26940786647049) (lf 113812943986823) (lf 16712016103)) (node (node (lf 15944596496403) (lf 92368640737296) (lf 15944596496403) (lf 15944596496403)) (lf 16040583343) (lf 15906611405) (lf 2056439)) (node (node (lf 118209782145159) (lf 548899) (lf 118209782145159) (lf 118209782145159)) (lf 1107989974220161174) (lf 119311441649815) (lf 3187075)) (node (node (lf 10671579287) (lf 1597547) (lf 10671579287) (lf 10671579287)) (lf 34638307647519) (lf 139103053717709) (lf 3457321))) (node (node (node (lf 110511187370119) (lf 3342685) (lf 110511187370119) (lf 110511187370119)) (lf 385069) (lf 12101532530700077023300) (lf 893035)) (node (node (lf 99516071190675) (lf 92369177608216) (lf 99516071190675) (lf 99516071190675)) (lf 12953460909) (lf 8781650092566125265038) (lf 2023639)) (node (node (lf 1269787) (lf 117659019165736) (lf 1269787) (lf 1269787)) (lf 12819325083) (lf 14564384921) (lf 3211529)) (node (node (lf 1581209) (lf 136353669906516) (lf 1581209) (lf 1581209)) (lf 12819292335) (lf 122610245099679) (lf 3391797))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 155655) (lf 155655)) (node (lf 417827) (lf 136353804124246) (lf 417827) (lf 417827)) (lf 4362592317) (lf 14966972575)) (node (node (lf 92919001391241) (lf 3514795) (lf 92919001391241) (lf 92919001391241)) (lf 876603) (lf 12101532530700077006856) (lf 1958123)) (node (node (lf 99516339658901) (lf 13087473688) (lf 99516339658901) (lf 99516339658901)) (lf 7084346957107568115856) (lf 14027448521) (lf 2039929)) (node (node (lf 10404369013426366930962) (lf 138549740404776) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1548349) (lf 14564368537) (lf 3244303))) (node (node (node (lf 4630814725) (lf 3506497) (lf 4630814725) (lf 4630814725)) (lf 810742502202318980) (lf 1613893) (lf 15906414757)) (node (node (lf 1171471) (lf 3342703) (lf 1171471) (lf 1171471)) (lf 90673421238059478307602444) (lf 745551) (lf 1648378493627318350)) (node (node (lf 47830433718291) (lf 13087506460) (lf 47830433718291) (lf 47830433718291)) (lf 33538661834789) (lf 14430150867) (lf 2056379)) (node (node (lf 33537051025429) (lf 116560447045686) (lf 33537051025429) (lf 33537051025429)) (lf 95509714830349899919622172) (lf 14967087323) (lf 3473689))) (node (node (node (lf 2617434119) (lf 3457353) (lf 2617434119) (lf 2617434119)) (lf 100616656707719) (lf 1630279) (lf 9076870068535266394310)) (node (node (lf 3422740499) (lf 3342715) (lf 3422740499) (lf 3422740499)) (lf 4228243471) (lf 6241787981) (lf 1071986469257216176)) (node (node (lf 100615985504407) (lf 116558836432926) (lf 100615985504407) (lf 100615985504407)) (lf 30239992635415) (lf 972894631594852500) (lf 16577847487)) (node (node (lf 17044242358287) (lf 138551351017536) (lf 17044242358287) (lf 17044242358287)) (lf 9298023808194401697948) (lf 16980353243) (lf 3260709))) (node (node (node (lf 40133852209159) (lf 3490133) (lf 40133852209159) (lf 40133852209159)) (lf 97318121824421) (lf 118211393151111) (lf 15638257833)) (node (node (lf 46732801122323) (lf 13087408144) (lf 46732801122323) (lf 46732801122323)) (lf 35737416605737) (lf 7449747535) (lf 2056403)) (node (node (lf 1261021641035644936) (lf 15435874339) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4094124083) (lf 8191327264458147414166) (lf 3293443)) (node (node (lf 1302681) (lf 116561655005256) (lf 1302681) (lf 1302681)) (lf 11732412989545260630046) (lf 52232909938719) (lf 3244331)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 29139809902597) (lf 136354877866086) (lf 29139809902597) (lf 29139809902597)) (lf 12953575601) (lf 1827025)) (node (node (lf 1155085) (lf 3309923) (lf 1155085) (lf 1155085)) (lf 1925293) (lf 128106595147913) (lf 1639370194860736556)) (node (node (lf 117110136316053) (lf 126454038577176) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 1712333) (lf 16712122584)) (node (node (lf 120407194837147) (lf 13087703092) (lf 120407194837147) (lf 120407194837147)) (lf 33539064504349) (lf 16711885001) (lf 3490067))) (node (node (node (lf 10000375941) (lf 3227973) (lf 10000375941) (lf 10000375941)) (lf 56628003282983) (lf 11953868503918561476612) (lf 129757540286628)) (node (node (lf 9961593105863934074886) (lf 3252619) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12684992677) (lf 1695949) (lf 16040911023)) (node (node (lf 47830433718279) (lf 126454307012636) (lf 47830433718279) (lf 47830433718279)) (lf 1387141674136125476) (lf 14430134419) (lf 8389615677)) (node (node (lf 51131384569877) (lf 15772074038) (lf 51131384569877) (lf 51131384569877)) (lf 139100906021045) (lf 14698569883) (lf 3293467))) (node (node (node (lf 10134560903) (lf 3195211) (lf 10134560903) (lf 10134560903)) (lf 127005875298439) (lf 47833655336967) (lf 9076870067985174806694)) (node (node (lf 14161191059) (lf 3539325) (lf 14161191059) (lf 14161191059)) (lf 11879702695) (lf 100344827939109294114897932) (lf 1007715)) (node (node (lf 118209782161559) (lf 15771877406) (lf 118209782161559) (lf 118209782161559)) (lf 1396146124410372118) (lf 52232641372183) (lf 137454927200446)) (node (node (lf 34636696838159) (lf 14228676692) (lf 34636696838159) (lf 34636696838159)) (lf 1564735) (lf 139103053766813) (lf 3211559))) (node (node (node (lf 40134925950981) (lf 3473751) (lf 40134925950981) (lf 40134925950981)) (lf 97318121808009) (lf 8486466154191170060422) (lf 16712016073)) (node (node (lf 29138736029701) (lf 126453501706256) (lf 29138736029701) (lf 29138736029701)) (lf 11215908654132681342992) (lf 6375989263) (lf 1728691)) (node (node (lf 153933305790472) (lf 98967321215016) (lf 153933305790472) (lf 153933305790472)) (lf 3959840795) (lf 9076798001593970114710) (lf 3416479)) (node (node (lf 12953297049) (lf 15772221512) (lf 12953297049) (lf 12953297049)) (lf 12953575607) (lf 1827035) (lf 3391789)))) (node (node (node (node (lf 1089541) (lf 3211583) (lf 1089541) (lf 1089541)) (node (lf 95119098552453) (lf 16912449643) (lf 95119098552453) (lf 95119098552453)) (lf 565315) (lf 1777873)) (node (node (lf 9887797121271134789636) (lf 3457383) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 128655344124076) (lf 7969930299079227113608) (lf 16980484301)) (node (node (lf 117110136283269) (lf 138548666662936) (lf 117110136283269) (lf 117110136283269)) (lf 12282405043) (lf 14027399313) (lf 8389615707)) (node (node (lf 120409073901723) (lf 126455917625396) (lf 120409073901723) (lf 120409073901723)) (lf 35738221977629) (lf 9150562459341049888920) (lf 3277077))) (node (node (node (lf 13221666949) (lf 3162439) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 14295834821) (lf 56631493189671)) (node (node (lf 1187857) (lf 3473785) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 1695939) (lf 16040911055)) (node (node (lf 47832446984211) (lf 10603487262) (lf 47832446984211) (lf 47832446984211)) (lf 103915996881045) (lf 51132995510293) (lf 14020088513050138345532)) (node (node (lf 10478164998020038557708) (lf 13087801408) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 139101174472885) (lf 68725718605909) (lf 3490077))) (node (node (node (lf 11208417415) (lf 3342667) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 98531217785703672605851654) (lf 57731273269289)) (node (node (lf 14161240211) (lf 83572547584016) (lf 14161240211) (lf 14161240211)) (lf 11745419407) (lf 14832738501) (lf 811059)) (node (node (lf 100615985488007) (lf 12080021539) (lf 100615985488007) (lf 100615985488007)) (lf 105015642742935) (lf 1540282755446259734) (lf 25770819648)) (node (node (lf 10551816850382935736334) (lf 15436636262) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 35738356211743) (lf 16980353229) (lf 3326247))) (node (node (node (lf 40134926082057) (lf 3195229) (lf 40134926082057) (lf 40134926082057)) (lf 1044928033423917192) (lf 40136939708425) (lf 16712016041)) (node (node (lf 46732801187861) (lf 85772107743256) (lf 46732801187861) (lf 46732801187861)) (lf 11879702673) (lf 14966972615) (lf 16712130775)) (node (node (lf 10268876937) (lf 13087604776) (lf 10268876937) (lf 10268876937)) (lf 12685107355) (lf 119311441764505) (lf 3383707)) (node (node (lf 1581213) (lf 126458065109076) (lf 1581213) (lf 1581213)) (lf 12819325111) (lf 1827023) (lf 3277107)))) (node (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (lf 11342749829) (lf 1614019) (lf 1892579)) (node (node (lf 112711552966797) (lf 3195245) (lf 112711552966797) (lf 112711552966797)) (lf 7315267629) (lf 8560262142083443753096) (lf 16980484269)) (node (node (lf 7822230220957683957892) (lf 98966515908636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12282388627) (lf 6107603027) (lf 2072827)) (node (node (lf 981886983952629915) (lf 105565330604086) (lf 981886983952629915) (lf 981886983952629915)) (lf 33538661785629) (lf 6376087635) (lf 3277079))) (node (node (node (lf 1543577607) (lf 3342663) (lf 1543577607) (lf 1543577607)) (lf 88859811120685952352403462) (lf 117111747289221) (lf 13208364209916567142438)) (node (node (lf 11879456905) (lf 3187075) (lf 11879456905) (lf 11879456905)) (lf 4228259887) (lf 1925339) (lf 16040927441)) (node (node (lf 84022336846697872777953286) (lf 105563719991326) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 846776247694688404) (lf 12544200348022960848916) (lf 139105000063196)) (node (node (lf 14832345237) (lf 126456722931776) (lf 14832345237) (lf 14832345237)) (lf 139100905971885) (lf 51132995575837) (lf 3522847))) (node (node (node (lf 1122313) (lf 3375445) (lf 1122313) (lf 1122313)) (lf 10920940892388331929636) (lf 127008023060679) (lf 15638257865)) (node (node (lf 29138736029715) (lf 98965710602256) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 8707854109071898083468) (lf 2023651)) (node (node (lf 6715326495144419672198) (lf 1597475) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1107986125593821334) (lf 118211661586583) (lf 3195139)) (node (node (lf 12819095703) (lf 16643981379) (lf 12819095703) (lf 12819095703)) (lf 11732417495893935570990) (lf 139103053717661) (lf 3506473))) (node (node (node (lf 110512261111943) (lf 3211615) (lf 110512261111943) (lf 110512261111943)) (lf 483373) (lf 12101424440460528091144) (lf 909419)) (node (node (lf 117108257235091) (lf 98966247473176) (lf 117108257235091) (lf 117108257235091)) (lf 11879686289) (lf 1712209) (lf 2023607)) (node (node (lf 17044376608787) (lf 126455112319016) (lf 17044376608787) (lf 17044376608787)) (lf 16845889723) (lf 119311441666201) (lf 3326217)) (node (node (lf 1581201) (lf 138552693194836) (lf 1581201) (lf 1581201)) (lf 12819292319) (lf 14967070879) (lf 3424565))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473719) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 811043) (lf 138552827412566) (lf 811043) (lf 811043)) (lf 4362575921) (lf 14967087321)) (node (node (lf 110512261243017) (lf 3162467) (lf 110512261243017) (lf 110512261243017)) (lf 10994736881380318609442) (lf 114912455614661) (lf 1925347)) (node (node (lf 117108525703317) (lf 109961363914776) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 1712335) (lf 25233924200)) (node (node (lf 10404369013426501148690) (lf 100067638165556) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738222026805) (lf 136903762026697) (lf 3326223))) (node (node (node (lf 10000343173) (lf 3522881) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 46734412161093) (lf 129757943185604)) (node (node (lf 17043571204103) (lf 3482023) (lf 17043571204103) (lf 17043571204103)) (lf 11879686309) (lf 745539) (lf 1648378493627121710)) (node (node (lf 30238650343447) (lf 109961632350236) (lf 30238650343447) (lf 30238650343447)) (lf 33538661834773) (lf 14698586323) (lf 16846119099)) (node (node (lf 51129237069845) (lf 117659958689846) (lf 51129237069845) (lf 51129237069845)) (lf 106115557187765) (lf 16846135515) (lf 3490073))) (node (node (node (lf 4764917767) (lf 3490121) (lf 4764917767) (lf 4764917767)) (lf 127005875314855) (lf 47834058006599) (lf 9076870068535266394278)) (node (node (lf 82814444134824463330082835) (lf 3391869) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449600047) (lf 6241755205) (lf 130857723101360)) (node (node (lf 118208171548823) (lf 117658348077086) (lf 118208171548823) (lf 118208171548823)) (lf 34638307581975) (lf 990909030104334484) (lf 137455464202462)) (node (node (lf 34636696870935) (lf 13422362691) (lf 34636696870935) (lf 34636696870935)) (lf 9298023808194401632412) (lf 14832853149) (lf 3309861))) (node (node (node (lf 40134925950983) (lf 3539285) (lf 40134925950983) (lf 40134925950983)) (lf 128104447402149) (lf 127008023044231) (lf 2040041)) (node (node (lf 15944596496389) (lf 109960827043856) (lf 15944596496389) (lf 15944596496389)) (lf 26941055115281) (lf 6375989319) (lf 2056371)) (node (node (lf 1261021641035644936) (lf 1925155) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 8254890043) (lf 9076798002144061571222) (lf 3318163)) (node (node (lf 12953313425) (lf 117661166649416) (lf 12953313425) (lf 12953313425)) (lf 106115691405495) (lf 52232641437727) (lf 3260715)))) (node (node (node (node (lf 1597575) (lf 3178813) (lf 1597575) (lf 1597575)) (node (lf 10773096719422698307588) (lf 138553901154406) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 12953559217) (lf 14832836817)) (node (node (lf 15944059559941) (lf 3342691) (lf 15944059559941) (lf 15944059559941)) (lf 1532079) (lf 119311039013061) (lf 2072813)) (node (node (lf 99516339626117) (lf 10201423896) (lf 99516339626117) (lf 99516339626117)) (lf 3959873587) (lf 14027432081) (lf 136905708339416)) (node (node (lf 120407060603027) (lf 109963242962996) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860085) (lf 14564270233) (lf 3522835))) (node (node (node (lf 11074117765) (lf 3260741) (lf 11074117765) (lf 11074117765)) (lf 30239321546759) (lf 117111747322053) (lf 129757942939812)) (node (node (lf 9961593105864873598982) (lf 3375481) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11611185293) (lf 1679555) (lf 1958095)) (node (node (lf 47832447000599) (lf 10469859356) (lf 47832447000599) (lf 47832447000599)) (lf 1387141674136125460) (lf 14698569875) (lf 68727731888189)) (node (node (lf 10478020865789331144716) (lf 136351656640566) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 139100906021021) (lf 16846119067) (lf 3326235))) (node (node (node (lf 11208302727) (lf 3244363) (lf 11208302727) (lf 11208302727)) (lf 819750800968704134) (lf 56629748359175) (lf 1908841)) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 14027432133) (lf 1007699)) (node (node (lf 100615985488019) (lf 136350046027806) (lf 100615985488019) (lf 100615985488019)) (lf 1396149973036613654) (lf 1540282755446358086) (lf 135255903944894)) (node (node (lf 52228882882575) (lf 14362001475) (lf 52228882882575) (lf 52228882882575)) (lf 35738356244535) (lf 14832804045) (lf 3227943))) (node (node (node (lf 22541666230281) (lf 3490135) (lf 22541666230281) (lf 22541666230281)) (lf 792726454291169416) (lf 8486466157489704943750) (lf 16712016041)) (node (node (lf 46730922074117) (lf 15771762704) (lf 46730922074117) (lf 46730922074117)) (lf 106114751783081) (lf 14027448519) (lf 1126035161941164210)) (node (node (lf 153933305774088) (lf 100066832859176) (lf 153933305774088) (lf 153933305774088)) (lf 8254873627) (lf 14564384981) (lf 3482023)) (node (node (lf 1286297) (lf 136352864600136) (lf 1286297) (lf 1286297)) (lf 12953575599) (lf 14967038159) (lf 3522861)))) (node (node (node (node (lf 872488965) (lf 3244351) (lf 872488965) (lf 872488965)) (node (lf 11611218085) (lf 16913358972) (lf 11611218085) (lf 11611218085)) (lf 581699) (lf 122060556402896)) (node (node (lf 112709673787525) (lf 3506535) (lf 112709673787525) (lf 112709673787525)) (lf 1417261) (lf 8560226109437932765320) (lf 16980484269)) (node (node (lf 6641530511650192507012) (lf 86871887822876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12550840499) (lf 1712273) (lf 8389615675)) (node (node (lf 120409073868947) (lf 12080472116) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311925) (lf 1794139) (lf 3293461))) (node (node (node (lf 13221798021) (lf 3211591) (lf 13221798021) (lf 13221798021)) (lf 56628540137479) (lf 117111478853765) (lf 13208364209916567371846)) (node (node (lf 9346855575561) (lf 3506553) (lf 9346855575561) (lf 9346855575561)) (lf 8707709976289488437388) (lf 1794255) (lf 16040911023)) (node (node (lf 47830836371463) (lf 92369580261406) (lf 47830836371463) (lf 47830836371463)) (lf 103366241173668) (lf 1531274456545771588) (lf 139105067180221)) (node (node (lf 10537361557) (lf 109964048269376) (lf 10537361557) (lf 10537361557)) (lf 139101174472877) (lf 51133398294557) (lf 3522845))) (node (node (node (lf 13355901063) (lf 3539277) (lf 13355901063) (lf 13355901063)) (lf 22542605918217) (lf 118211393167559) (lf 66527500509225)) (node (node (lf 7748434236364146507923) (lf 86871082516496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452263) (lf 15906480325) (lf 679987)) (node (node (lf 118208171532423) (lf 12214255651) (lf 118208171532423) (lf 118208171532423)) (lf 855784546461073558) (lf 12617996332616565440534) (lf 25770786880)) (node (node (lf 10551960982613777399830) (lf 876611) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 35738356146207) (lf 14832738461) (lf 3375401))) (node (node (node (lf 79791760533807327459983364) (lf 3244381) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1044931881915957384) (lf 57729259986953) (lf 15638012073)) (node (node (lf 46732801122309) (lf 86871619387416) (lf 46732801122309) (lf 46732801122309)) (lf 106114751766697) (lf 16040714439) (lf 16712130743)) (node (node (lf 14563877013) (lf 109962437656616) (lf 14563877013) (lf 14563877013)) (lf 16845873339) (lf 14564384969) (lf 3457287)) (node (node (lf 12953264273) (lf 14227955796) (lf 12953264273) (lf 12953264273)) (lf 12819325087) (lf 1826975) (lf 3309875)))) (node (node (node (node (lf 4630618117) (lf 3375425) (lf 4630618117) (lf 4630618117)) (lf 12148121765) (lf 1630403) (lf 15906660549)) (node (node (lf 774704907479523460) (lf 3244397) (lf 774704907479523460) (lf 774704907479523460)) (lf 4094009381) (lf 647245) (lf 15906480301)) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (lf 12550824083) (lf 5704933395) (lf 16980599003)) (node (node (lf 981886983818403986) (lf 12214362166) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570810925) (lf 8255168603) (lf 3293463))) (node (node (node (lf 2617319431) (lf 3375433) (lf 2617319431) (lf 2617319431)) (lf 100617059377319) (lf 13758931077) (lf 13208364209366475784230)) (node (node (lf 7674638247921714299016) (lf 3219847) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228243495) (lf 1053962173398220994) (lf 16040730801)) (node (node (lf 84023517438318590189256710) (lf 10603749406) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366241058964) (lf 1531274456545656852) (lf 139105000063164)) (node (node (lf 12684861581) (lf 12885778496) (lf 12684861581) (lf 12684861581)) (lf 139100905971869) (lf 68725718556701) (lf 3178789))) (node (node (node (lf 13745036271623) (lf 3391829) (lf 13745036271623) (lf 13745036271623)) (lf 10920940888539839889416) (lf 118210990497927) (lf 15638257833)) (node (node (lf 46730922074131) (lf 100065222246416) (lf 46730922074131) (lf 46730922074131)) (lf 35737416622121) (lf 1695823) (lf 2023635)) (node (node (lf 7895918115861830975622) (lf 13422362659) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1107989974220062870) (lf 122609976533143) (lf 3227907)) (node (node (lf 10671595673) (lf 16644595832) (lf 10671595673) (lf 10671595673)) (lf 11732417495893935570974) (lf 139103053652125) (lf 3522857))) (node (node (node (lf 92919001325701) (lf 3277151) (lf 92919001325701) (lf 92919001325701)) (lf 876589) (lf 99135754491495030974873608) (lf 876643)) (node (node (lf 99516339626131) (lf 100065759117336) (lf 99516339626131) (lf 99516339626131)) (lf 12953460905) (lf 44535388905489) (lf 16577781975)) (node (node (lf 32437673631771) (lf 11275165736) (lf 32437673631771) (lf 32437673631771)) (lf 12550824091) (lf 136903762043033) (lf 3178765)) (node (node (lf 864778000343957648) (lf 126458199326806) (lf 864778000343957648) (lf 864778000343957648)) (lf 12819226783) (lf 14967038159) (lf 3506485))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd7a38dc6810e35 0xd6a1abc3570dc2 0x86419f435f862a 0x146c2a84a1b821e) (w 0xfa41f78294943b 0x1dd44348554943f 0xcba510c16d0f42 0x28961848a2381e2)) (q (w 0x158a513c3b30671 0x28ae37d8a298bfe 0xd32516c8cf10d1 0x2024517c63b0daa) (w 0x21bc3b78771112a 0x1954118855510da 0x233c401476f8896 0xd2c519c7a11463))) (q (q (w 0x28d6078830902d2 0x191a463c8c9118d 0x5a251bc6e10dd6 0x86c19e4a39825e) (w 0x1b7c37287469477 0x28fe347873c947b 0x6de0db80cb0331 0x1544520ca2d0f41)) (q (w 0x291636b85509487 0x291e39e86e50a85 0x4e4524c3090695 0x293638e873c9497) (w 0x159a527c51b0a71 0x4e42a94a518df6 0x15aa52ac51b14a7 0x115c2b2c5650dbe)))) (q (q (q (w 0x10dc2a24a578bde 0x3a41974a59822a 0x297636b839514b7 0x266a3e8c8a30fa1) (w 0x1a3c4fe4a5f8d1e 0x298e36d873c94c3 0x29964e281eb12a1 0x299e2c8858f13dd)) (q (w 0x299c489858d120d 0x1ec646487b094d3 0x150a535c71d0e81 0x233c42e4a6d821a) (w 0x7ac4e1486990d2 0x29c6464882094df 0x25e2539c5110c2d 0xed45354a758b0a))) (q (q (w 0x29e6434853a94ef 0x1b6253dc51b0a9e 0x1c42454c7751152 0x7944a746798cf2) (w 0x1c741de874094fb 0x2a061ff829494ff 0x29423fec8b30ff9 0x24e44c885250c06)) (q (w 0x79449e4a839326 0x16a543c1fb150b 0x229c436405b88be 0x28c43fc4a89912a) (w 0xd6a546c3491517 0x18e2547c6fd07fa 0x232442f4a918c9e 0x25c433889b69527))))) (q (q (q (q (w 0x2a5e3478626952b 0x1fea54cc6710c4d 0x61a538c40914e2 0x26721b7c5a306de) (w 0x22cc43045a3951e 0x150254ec7b31537 0x163c4db4a9f885e 0x2a8e38e873e9543)) (q (w 0x1bec301845f0ad5 0x2a9622f85648ad7 0x207a3ccc7990279 0x1ff41994aa79462) (w 0x1c42554c4091046 0xbdc14a46738ce6 0x2ab6378870a9557 0xb1616282c10691))) (q (q (w 0x249a557c42f0a91 0xc241984ab18b1e 0x1d9e3b3879e9567 0x214a3b8c7710f69) (w 0xa1c25587e91102 0x1ed635882948f3f 0x1c3255ac6f50e19 0xc6419c4ab78dee)) (q (w 0x2aee17f84109573 0x1a3c55ec6b10d85 0x2b061da8740957f 0x1fae143876b0fd5) (w 0x22c2546ca8d1565 0x2a32561c7fb1192 0x1bf41ad4a8d8612 0x2b1e1df8740958b)))) (q (q (q (w 0x24da564c7210529 0x22b43cd4acb8272 0x2b362ee85428f37 0x1fea567c2a70529) (w 0x277c0094ad19192 0x2b4e34a874293bf 0x22143ff4ad58bbe 0xce256cc86515af)) (q (w 0x8fc1ab4adb877e 0x2b7e1fa829495bb 0x2622432c88510c9 0x7ec4dd4ae183f6) (w 0x14ec54988b095c7 0x2a962f58aa495cb 0x2242573c5f30ac9 0x1bb41ae4891919e))) (q (q (w 0x175430b4ae98dbe 0x2bb637e835c95d7 0xa1a577c6d70a75 0x1bc438647e98fd2) (w 0x2bce2e88a6a95e3 0x16c2563c5d9158d 0x9e257ac52f031e 0x84c13c4af785f2)) (q (w 0xbe43654af985ee 0x1db44024afb8d2e 0x2acc18487fb0696 0x25064a0801295fb) (w 0x2b6a57fc70306b9 0xbfc13b4b01862a 0x1ff44654b038cee 0x2c1621a85448ffb)))))) (q (q (q (q (q (w 0x208a583c4410a89 0x21c2584c7d91166 0x155e40585570ee6 0x1bba585c4350c55) (w 0x1b5c19747278e4e 0x210e4598842961b 0x2352587c71d0e8d 0x22b43af4b1180e6)) (q (w 0x2c5600387e51627 0x1f6258bc3bd0529 0xeb458b47d99166 0x1c589884e962f) (w 0xc241964b138956 0x217c46488409633 0x2c6e1c283389083 0xcda58ec3090691))) (q (q (w 0xf0414a4b1f843e 0x86c3144b21875e 0x1da63b587689647 0xce41f982ad0529) (w 0x1dae18a835f0676 0x2024592c88510dd 0x1d6c415842a964f 0x2cae255884b1653)) (q (w 0xa5255cc0ff1571 0x1bcc3854b2d8636 0x146c2a746418c82 0x13bc34c84be965f) (w 0x2cc620f86c90d86 0x2cce36482ab0d81 0xd3259ac7250529 0x13bc3644b37964e)))) (q (q (q (w 0x211e44288469673 0x24723d4c7730f51 0x2a6c4654b3b81d6 0x1d843af80069197) (w 0xb4c16684108ebf 0xcc436b85388ec3 0x2cf629587269537 0x2cfe1258b2d06b5)) (q (w 0x1f7a5a0c315066d 0x2d0e13087df8ee6 0xa52405c7731015 0x3c45594b458486) (w 0x1dce3b98800968f 0x2d02400cb15050d 0x1f941434b15843e 0x2d2636a83488fcb))) (q (q (w 0x12aa5a5c0750901 0xe9c14a484f909e 0xeec1d58294969b 0x2d464e08921169f) (w 0x1c8c2fe818d0b61 0x2d56347862896a7 0x1fee3fd88c90f45 0xce25abc0eb124d)) (q (w 0x3c41984b59855a 0x2116453884496b7 0x3c459d4b5d8f4a 0xc8606983209677) (w 0x18a25afc8410a75 0x2a4c3d14b618d3a 0x5bc5b2c53b16c7 0x1d6c3ac800696cf))))) (q (q (q (q (w 0x1db442f85388eb7 0x1f6e45387da8edb 0x2ca43ac4b698f4a 0x29042a94759800e) (w 0x146c0978a391653 0x2cde59b855296d7 0x2cd25b6c12f0612 0x2d8c0b44b358d12)) (q (w 0x14e25b8c53916df 0x8145ad4b7396c6 0x109429b4b758402 0x2de6095816c96ef) (w 0xd3a5bdc0d902d1 0x1c743a44b7d87aa 0x2e06094893a96ff 0x5ba5c1c7fb0661))) (q (q (w 0xc241a6406b80d6 0x2e1e212847c970b 0x154a5c4c4410c55 0xddc1e34b8b8dae) (w 0x3b40b74b8d856a 0x1dd4401834c971f 0x1e9c56b832e8eeb 0x2b5e5ae816c9007)) (q (w 0x15225aec4410a8d 0x10d424e4b918882 0x2e5621a85409727 0x25c25cbc3f70ea1) (w 0x14e25ccc99d048e 0x14942b34b9b81b2 0xe041bf86ee973b 0x2e5e3928b96973f)))) (q (q (q (w 0x24825d0c11f0aa5 0x2c9c2a94ba38742 0x2d321a8c351164f 0xab41e34b4d8762) (w 0x2e9e111833a974b 0xf161e2828b0795 0x1b0a1e5ca8b065d 0x5ba5d4c6c909a6)) (q (w 0x1d41304bab96d2 0x2ebe2c68672975b 0x1bdc5d8c6670e15 0x2ed636986369767) (w 0x3ac48f4bb78aa6 0x2eee2df8a4e9773 0x32408c4bbd81d6 0x2f062bc8ab4977f))) (q (q (w 0x59a5e1c2a7066d 0x3640b34bc59482 0x2f262df8538978f 0x6060bf81810f3d) (w 0x1c325e5c21f0529 0x19843854bcd8b06 0x187432446618de6 0x210642084848de7)) (q (w 0x2f3e29585eb0ac5 0x1d2a5e8c15313bd 0x1c0c1f68bd38be2 0x15b4305856897ab) (w 0x2874434853897af 0x1d403788e697b3 0x2f76094894497b7 0x59a5efc5f70e95))))))) (q (q (q (q (q (q (w 0x168c49e4b7396e6 0xd722d1c11f0252 0x277a5f0c05700b2 0xce45a080c90066) (w 0x1b4c31d4be3862a 0x2f9e288849c97cb 0x191a5f4c58d0e19 0xb4c1284beb8c3a)) (q (w 0x2fb63768ae906b6 0x293c434c8690aa5 0x1c3a5f7c51b0896 0x16445784bf18dee) (w 0x221444b863a97e7 0x154c1a8886f0daa 0x21be465873486a3 0x151244ac8a71129))) (q (q (w 0x47c1ae46238c46 0xce41b98ba49197 0x2f942a94ba58676 0x144433486c897cb) (w 0x62e0c5838297eb 0x2fde37e83ed06b1 0xcfa5cec56f1739 0xa525fcc0270052)) (q (w 0x3241af4bfb8706 0x194c4f44bfd8e02 0x1541274bff8cae 0x1cfa600c2d306aa) (w 0x146c4ff4c038d1e 0x19643614c0593ea 0x302606c833e980f 0x24c2567c2cf159d)))) (q (q (q (w 0x302e06c81051792 0x18aa606c10d0a89 0x1bac19b4c0f8056 0x1874354864c9823) (w 0xcea60ac6f91827 0x14946064c178dd6 0x1da63b48006981b 0x192260cc5f10ac9)) (q (w 0x306e30e86590dfe 0xd4260ec2ab0c59 0x112c31e4c1f8896 0x1ac435482509843) (w 0x308e37e874906b2 0x309628886690d95 0x1ecc2a781c90361 0x218446488b310d6))) (q (q (w 0xfec56f47b390be 0x218614783c690bf 0xd62459c6a30e91 0xfec3a48adf85ae) (w 0xd72613c6fd0e3a 0x30a618a835f05a6 0x1b6c3908c2b852a 0x30be380835e985b)) (q (w 0xcea618c6910d8d 0x17c45284b5996b2 0x2d7e5af84809867 0x30d61e686a30ea1) (w 0x2e9a61bc3770ddd 0x20a44134c398212 0x1bf442f835e904f 0xfb437e835e9877))))) (q (q (q (q (w 0xc546138b16987b 0x310659a8748987f 0x310e28886630935 0x311600680090231) (w 0xa52623c5d10a85 0x2f22624c3b70752 0xa3c1e44c4b81ea 0x1b9c3a443c98512)) (q (w 0x313e30e8644989b 0x153a5ecc51b17b1 0x20a43de4c518896 0x314e2308c428f7b) (w 0x2cd262ac75312a1 0x315e3a7874b0d62 0x1c4c1a583cd0e95 0x5145474c598da2))) (q (q (w 0x2a0462b4c5b862a 0x2a0637c86a9172e 0x31764a881391361 0x1cf462fc6e30c59) (w 0xa541fb874a98c3 0x1b6c3a74c63966a 0x4e44d4474d8e9a 0x107c237474f9292)) (q (w 0x11ae20f846a88df 0x14c2234c41f08d1 0x107422145318842 0x295e2bb8a568887) (w 0xc82236c41f08d9 0x1bdc385432186fe 0x1cde39b8b8c98cb 0x289a5c6c5751819)))) (q (q (q (w 0x19ec3464a27820a 0x8e610182388d1b 0x8ea11ec2030479 0x814189423b8406) (w 0x10b620a842c8627 0x1152215c4150855 0x19f43534455882e 0x1a9633e86a48d4f)) (q (w 0x83a30dc67f0c35 0x804108420f8402 0x15ae0ab856a8423 0x2cfa606c13916f9) (w 0xa345984b3f8e02 0x168e09785a29663 0x1daa5f6c6df17d9 0x26b450f476b9852))) (q (q (w 0x1d963b2800698cf 0x1a3aec75d000d 0x1ddc02540078ec6 0x1d8e3c580c68097) (w 0x31a3bbc78d018d 0x1f8414340c78f1e 0x1e363f182868f17 0xa92143c7e7050d)) (q (w 0x1fbc152478f8fda 0xb2e3f882ca854b 0xc4a3f0c7f50625 0x20341b843138fee) (w 0x1f8e42584aa86e3 0x12aa3f3c84d0955 0x214c25547ed90a2 0x12ae42a84aa8fdf)))))) (q (q (q (q (q (w 0x186a266c8570999 0x223c30d47f19116 0x1fde444861a8feb 0x186a406c88d0c35) (w 0x22ac36c461b910e 0x212e460871a8db3 0x1c6a426c8c50e35 0x22ec38d48519186)) (q (w 0x1ee646787b88e37 0x1e3a3b1c8cf0ec5 0x23241b8478f9192 0x1b6646486d886e3) (w 0x1e9a025c8a70095 0x22143dd47a7910a 0x1dde44287768f77 0x1e223dbc8290f6d))) (q (q (w 0x20a406347899052 0xa9641482a4818f 0x204a165c8290595 0x22f43e54813917a) (w 0x20a645e88348f97 0x1f8a3c5c8bd0f15 0x22f430d47e3917a 0x1c6e45e871a8c37)) (q (w 0x21d23e0c8bf0f81 0x22fc44e4835917e 0x1d7645f875c90a7 0x1f9a3c6c8bf0f19) (w 0x22fc3fb47e7917e 0x1e4e45687928fef 0x1f3a3e1c8ad0f85 0x22b441647cf915a)))) (q (q (q (w 0x20e64568838905b 0x1f123f8c8ad0fe1 0x228c41747c59146 0x20ee451883a905f) (w 0xa1a003c8a3000d 0x228c3f642879146 0x1e5e44087968fdb 0x20c23d6c8810f59)) (q (w 0x22043b248319102 0x1fbe44087ee8ecb 0x1e1a40dc81d1035 0x20743e44787903a) (w 0x1ebe40e87ae8f93 0x1df23eac81d0fa9 0x12d4009477d903a 0x10862108012896b))) (q (q (w 0x4a20ec41d0025 0x276c009481d92ba 0x104e209801290ab 0x4a20fc41f0025) (w 0x12bc00944238846 0x12ee25d8012895f 0x4a42bc9750025 0x273400948759392)) (q (w 0x22164da80129103 0x4a443c9e30025 0x2684009488993a2 0x22364ea80129117) (w 0x4a447c9050025 0x2394009489d931a 0x4e49280129147 0x12fa008c011097d))))) (q (q (q (q (w 0x3c25f400b8016 0x12fe10387f4801f 0x186a3fac2071019 0x81c3fb461b840e) (w 0x1fc610387f08fef 0x1082406cb3f06ad 0x1abc453c00f0016 0x2212455c529147a)) (q (w 0x1022456c1490282 0x22ee1ea8a4b154e 0x1a5445585f5114d 0x291c29485270d06) (w 0x314a453c5d10a86 0xe5c49948ab80f6 0xc2c40048bd872a 0xcbc10688bf861a))) (q (q (w 0x19a45c948c18666 0x277a462c5111187 0x284c005800f0022 0x144421c849c9193) (w 0x50420e48cf8cd2 0x5044ef48e58292 0x4e41a549058292 0x1c04324492587aa)) (q (w 0x202c1a5495d848e 0x1c8417c83c292eb 0x1a3c3a1873d0d96 0x1a4c1e3498d8cd6) (w 0xcfc19d8629062e 0x2686335821b182e 0xe8462587b317dd 0x16fc225851b01ea)))) (q (q (q (w 0x1a4428686c08f67 0x17b42fa800e936b 0x2d641e383389393 0xcba4e6c6e70e4a) (w 0xc6419d49d19586 0x2b124edc21b13ab 0x2b9438349e390be 0x19dc24d4a4781ea)) (q (w 0x2652572c511154f 0x1b0a59fc98f0896 0x314e3328b938d52 0x2c3c3a582db0801) (w 0x11343af4c698e3a 0x31ae2a885550a46 0x31b62f385e50fdd 0x17d4637c5070c2d))) (q (q (w 0x250c1ea89a298e3 0xd641fa8ace98e7 0x199451b827704ea 0x31d612386fd0d52) (w 0x292a45dc3951175 0xf5463bc3090796 0x5240a0885698f3 0x31f6123864698f7)) (q (w 0x1bf4335861d0d52 0x3206019833698ff 0x320e0b78b630a7d 0x2b445498aef065d) (w 0x1d041558ac8990b 0x8cc4004ac98e86 0x1c743a54233845a 0x3226091875e990f)))))))) (q (q (q (q (q (q (q (w 0x1d1a0c5c3170315 0x2002645c6a30bc6 0x80412e4c8d861e 0x7c448f4c8f8406) (w 0xc441a54c9191be 0x14ea091c1231927 0x97264aca9301b2 0x1bec6434c97847a)) (q (w 0xf7c14083e29933 0xfb41f8893a87bf 0x37c090816887c7 0x326e2fc88c88243) (w 0x14e464ec6d70695 0x1e8c3d08a931462 0x2e6a64fc12702d2 0x8c431d4ca18b66))) (q (q (w 0x40c08a84129947 0x18042fd88c8994b 0x180606d87648bf7 0x2c00780111109) (w 0x32a6117834c994f 0x3222655c5b30a71 0x78446b412b8256 0x49c1a541f183e2)) (q (w 0xf8414388189913 0x1bec3a8428786c6 0x5440ab89de9033 0x2f460ad8bd0995b) (w 0x32be20c84150a6d 0x2482658c6971545 0x1e2c3f94cb381d6 0x1f8c42c42ed85da)))) (q (q (q (w 0x32d618a83388fe7 0x2c3a65bc3fd190d 0xb5c58b4cb98d52 0xec462b4cbb8d0a) (w 0x18ea65ec3ed0822 0xaec1a74cbf8daa 0x80412f4cc1857a 0x11c31d4cc38406)) (q (w 0x1a4077816e998b 0x33261da8cb4998f 0x22e2662c0451989 0x1c1c0b68ccb8f52) (w 0x333e1e68348999b 0x1b22668c36b07c1 0x6140ec4cd38d52 0x335e03a825e99ab))) (q (q (w 0x104266cc3b51681 0x1b9c3a04cdb87da 0x285453b89be99bb 0x3386354874c99bf) (w 0x198c671c45d0c89 0xe240d74ce58d52 0x33a603a848299cf 0x5ba675c0370839)) (q (w 0x18c5bc4ced80ea 0x33be010825e96f3 0xd7a678c6a90ea1 0x211c45b4cf38e06) (w 0x1bce37d86f299eb 0x2c3a653c9c1194d 0x225445a4cf78d5e 0xef46584cf98e0e))))) (q (q (q (q (w 0x33f6113836099f7 0x1fa267fc011083d 0x191a16fc2df05ca 0x315a680c6ad0496) (w 0x1bf41f68cbd05f6 0x2c0078888997b 0x1912681ca030022 0x1174354856d0dd2)) (q (w 0x1b8c3a84d058cc6 0x1bcc68286451802 0x1bce22e86ff0d52 0x1d463818bd10acd) (w 0x1d2a682c42f0929 0x341e38e8cfb10be 0x14da684c22704bd 0x287c62b4d0b8a3a))) (q (q (w 0xbcc50f8c409a1b 0x44c65a4c4185f6 0x8c412f41138766 0x1bce33186f29a1f) (w 0x344633186a91751 0x253a689c6a91882 0x117424d4d15993e 0x142c4644d178cc6)) (q (w 0x1c8439f4d198a0a 0x2c3c16d8c629a37 0x1cfa68eccfb1932 0x347e14a8b170d2e) (w 0x33aa690c4250901 0x1b8c3234d23801e 0x349e40588989a4b 0x2d3c694c3ff18ad)))) (q (q (q (w 0x28cc1a74d2b8776 0x2a4c29d4a3382da 0x2c2658484089a5b 0x49c5194d2f84c2) (w 0x2da40b64d3187aa 0xbec179829496d3 0x1a1434487469a67 0x34de67d8a1e9a6b)) (q (w 0x46269cc6e70675 0x1adc3a641bd837a 0xec45a68a1f1a77 0x47c222856c9a7b) (w 0x115c22f8cfe9a7f 0x3506081841e99ff 0x192432282d7049d 0x126c01584929a87))) (q (q (w 0x351e08185449a8b 0x1592640cc810671 0x10826a4c45f02b6 0x1ea444c4d4b8a5a) (w 0xa541fb87489133 0x353617e82f5166a 0x1d226a7c6b10e91 0x1b226a8c6b107fe)) (q (w 0x1bc43844d4d9a9a 0x355609389469aa7 0x272a6abc0eb1791 0xbc414a4d59995e) (w 0x1b163628b9705f2 0x2e5e09383d50695 0x9ca362c6a90d89 0x8d41a44d5b84a6)))))) (q (q (q (q (q (w 0x8dc1a64d5d87a6 0x1fa43f287650256 0x13942708636846f 0x1b1633286c49abf) (w 0x33926b0c23f06b1 0x49c5be4ce58df6 0x1914320864696fb 0x13dc23546418de2)) (q (w 0x1bd42bf870c9ac7 0x161e2c386729acb 0x2dfa339c4f508dd 0x1c7c51f4d678dfa) (w 0x35ae3a989849ad3 0x1c426b6c6cf0e69 0x1aa46204d6f8b22 0x1a443654d718df2))) (q (q (w 0xd7402781789ae7 0x35de34e87429aeb 0x16416b864304a1 0x35e603d84208c87) (w 0xed46bdc68f1545 0x35fe09c8a1c9afb 0x36064bb865112f9 0x18aa6c1cc170c55)) (q (w 0x178c3a54d858dba 0x362610f833e9b0f 0x362e349821f0c51 0x2b7a6c6c61d0c51) (w 0x4545d34adf85b6 0x364621a85489b1f 0x2fda6c9c44b0aa9 0x313612586b7189a)))) (q (q (q (w 0x29aa6cac05504a1 0x1da22eec3b90bba 0x12ac6358125025a 0x298c5d84d97909e) (w 0x1f0c4274a638d1e 0x366e544863a9b33 0x15026cec4250a81 0x2b7c59a4d9f8a4a)) (q (w 0x368642f874d0e96 0x2c7a6d1c10f174d 0x16045ca4da58762 0x28b44488bb6972b) (w 0x369e2c18af0976f 0x2f0e3738bc31669 0x1b6c39082b11855 0x30ae5a087410e86))) (q (q (w 0x120a6d4c2cd04a1 0x14443654dab907e 0x36be0d481d69b5b 0x2d626d8c65b18c9) (w 0xeec58a4db381b2 0x48c11a8c8c9b6b 0x185a646c34f0696 0x36e62f78db78a06)) (q (w 0x16762cc859d0a71 0x36ee10182050691 0x238a6dec12f0aa5 0x145c23e8dbf80e2) (w 0x11f620a841709fa 0x36fe0f98dbf02d9 0x150a6e0ca31115d 0x5726e1c541006a))))) (q (q (q (q (w 0x159c067816103b6 0x37162d686f50b56 0x6646e3c37b0e95 0x37262d585af0346) (w 0x37246e5c1ef1245 0x33c6e28903028e 0x16ac2d685790ace 0x1ea40b44dc58dea)) (q (w 0xce418c8cea9b93 0x3a40b44dcd867e 0x160c65285429b9f 0xc1c5cb89b29ba3) (w 0x86450d833b0766 0x6340c7893f0826 0x25cc0b480eb1246 0x16a46e889cb00ea))) (q (q (w 0x193c385418d8b5a 0x63e20a84170902 0x63c0c680d916d5 0x16a42d68dd11396) (w 0x21c43d4880b025e 0x10646de886d108a 0x160c2a1418d882e 0x5a406c80f11396)) (q (w 0x21c43d4818d1316 0x106420b89c71b7a 0x273c09785a90b5a 0x16a42c68a72831b) (w 0x240a0c6c18d0b56 0x267c6e2818d0b22 0x105c6de418d8e1a 0x7ec481418f8832)))) (q (q (q (w 0x636378818c8e1b 0x1d326e2cad9065d 0x16145364dd18d62 0x37560fa89229ba7) (w 0x21746ebc53b01d6 0x24fa6ecc4150832 0x1d2c1e683f1193e 0x376e07585bf0df6)) (q (w 0x248c6ed8ac113c1 0x16a42d585af03ea 0x3764516818f139e 0x86c69e833e9bb3) (w 0x195c328897313a6 0x36f451688af0e0e 0x16042b789c7139e 0x37644e58ca50a86))) (q (q (w 0x16b420c89d9082e 0x271a69ec5a90b56 0x274c2a186510b02 0x316419786f901b2) (w 0x202c3b986d90e5a 0x4bc6de887110d6 0xc2420d8419082e 0x7ac067815c9bb3)) (q (w 0x37762d6856f1866 0x28b46efc8af0e0d 0x105c6de8dd91bc3 0x16b46ee89cf0832) (w 0x34f44c585a90b56 0x27744cf81fb1206 0x1cb45124dd9831a 0x219c42e87731152))))))) (q (q (q (q (q (q (w 0x37644e580f10a76 0xc2420d84150832 0x7ec4818d3d1316 0x37660c689dd133e) (w 0x377628885770c2d 0x1dcc51283850e81 0x3c429d88671bc7 0x45a6f2c4150832)) (q (w 0x150c2a080cb006a 0x273a6f3c5a90b5a 0x379c6f4c56f1b7a 0x3a419787f9145a) (w 0x1d041c283b91246 0x37644f08de51396 0x16a42d78419082e 0x240c69e898b0612))) (q (q (w 0x6344ee899f03f6 0x3766093893e9a7b 0xc2419783951245 0x3294209898b0222) (w 0x28fa652c0d90196 0x27846f3c5a90b5e 0x37b628889c69bd7 0x105c2bd8a55139d)) (q (w 0x106420b8a529bdf 0x26cc3a98dea94a7 0x6360c689dd1a7a 0x347a678c6f919e1) (w 0x34f638e89d91ba2 0x37ae35a84590c89 0x86c19f4df18df2 0x1be435487469be7)))) (q (q (q (w 0x7bc0f2819a9beb 0x338e37f8ce29bef 0x27846fcc71d147d 0x1b126fdc9b30ea6) (w 0x25cc4e9868f0df2 0x1d4c32b865113c2 0x22c46f78707127e 0x32bc42e8a93145a)) (q (w 0x181c30789cb138e 0x16cc4ec85850b1e 0x18a413286468d8b 0x187437c86a918a6) (w 0x195c328897313a6 0x22c434787070c9e 0x1d32629ccaf1526 0x37be3578caf8bea))) (q (q (w 0x66c0ce801106f6 0x17642ea81e51bfb 0x37fe4ec875313c2 0x37f62ec85d51bf9) (w 0x3806008800b0825 0x6344d98dff1bf5 0x381607a832e9c07 0x381e1ba83b3033d)) (q (w 0x1c1a701c1fb1c05 0x195c2404e0999ea 0x350a705c415082e 0x350e37f845d0c3a) (w 0x195c32989c713a6 0x892706c9730c9e 0xee43a14e0f8562 0x5e2709c68f1c23))))) (q (q (q (q (w 0x105c6514e15810e 0x7ac0ce4e178836 0x287c2f88d3a9c33 0x187437f8b9f052a) (w 0x22bc4488e1713a6 0x267c4ec8e0d0e0e 0x35c46694b9f92e6 0x194c4e389d30a22)) (q (w 0x22bc383864f0cae 0x2e7c4e78dbd145a 0x86c209897301aa 0x276420b8223043e) (w 0x267c70189030832 0x34ee2fb874c973f 0xc640cf81e10341 0x6345cf833b062e))) (q (q (w 0x67c1bf8c80973f 0x32c2098e07021e 0x1d321bfc18d173e 0x1cfa5cfc6af0c0a) (w 0x3862703c71d076e 0x17c4686828b03ea 0x38360c689d90df6 0x3752703c69d1c0d)) (q (w 0x3756396832f01d2 0x272c07485dd1245 0x17761848a25065e 0xe743a085d91245) (w 0x21343f585dd070a 0xdac15f8dd513c2 0x1dcc36c834b0e26 0x4bc438886b1016)))) (q (q (q (w 0x38344e78b6d1b7a 0x275c4ad8419082e 0x380c48184a70836 0xdfc4c5899f0612) (w 0x129e3a989b286ff 0x11f46f645dd86fe 0x17762ee89e088fb 0x2b6a4adc71d158d)) (q (w 0x29aa069c0d30196 0x2b6e0ce8dfd06ea 0x17dc68f83ff1a79 0x276438e8adb0326) (w 0x25d64ba88708327 0x64a56dc65113a5 0x34e2ee818d01a6 0x272c5928de90a85))) (q (q (w 0x49c5cb8a351012 0x6242ec893f07aa 0x3540658419082e 0x15bc2a141898612) (w 0x14ec4e785b31396 0x1dc44328dbd0362 0xcbc3fc87ff145a 0x624491839501d2)) (q (w 0x5ec20a8419082e 0x262c18480d50196 0x267c701890301a6 0x32e2ee837f1366) (w 0x21c43b98ca516b9 0x370c2b789cf1b7a 0x28fa069c419082e 0x34c37280d58ba2)))))) (q (q (q (q (q (w 0x22c2069c4130ba2 0x78c0cf4189992a 0x17c464c837b0342 0x262c56389228327) (w 0x2a4c29d80f101d6 0x64c4e78dbd10d6 0x105420c84170e3a 0x240c0c680d31396)) (q (w 0xdfc4d9899f1c06 0x1c22065c0cb0bba 0x1c746a840d38cce 0x154c5208168831b) (w 0x6862ea8ad28327 0x15121bfc3091911 0x385a2eec54309aa 0xe046e347718caa))) (q (q (w 0x2b4e285849c8703 0x292a5aec6f11761 0x273c1ea81390aae 0x105c2fb85f1127e) (w 0x27722abc5e30832 0x12025b6c0cb17e6 0x173c2a44c95908e 0x225c5928dbc994b)) (q (w 0x196c4b989d31c2e 0x105c556864f0cde 0x15e40694d3d8832 0x240c3788d3d139e) (w 0x267c06589dd16da 0x158c02b85668197 0x34f6232856496db 0x17540cd800f02ae)))) (q (q (q (w 0x1c2a6e3c00d0bb2 0xe5c5124dd58dea 0x37b6221862a9bd3 0x105420c80f10a75) (w 0x380e10d833a9bfb 0x19d43858e0d8dc2 0x105420c853b01b2 0x21b444a877112e6)) (q (w 0x21ac5498dfd1316 0x240c2c189cb031e 0x2bc42c689c70b22 0x1c40b6467593a6) (w 0x386623e86169c2f 0x2f043308675139d 0xc241974675933e 0x1c842d7819e9c37))) (q (q (w 0x387e282849c9c3b 0x67a710c6570e0d 0x38743a083751bce 0x379e065800d0ba2) (w 0x10640758a79031d 0x248c386818f882a 0x37fe2d48dfe94f3 0x341ba81e50331)) (q (w 0x37fc0068e1d0e82 0x63c4818a791366 0x24fa53cc9cb1246 0x379c53c4dff83ca) (w 0x267c33a89dd0196 0x379e2ec8df894f3 0x3544e54a7994f2 0x1c74563898b1bfa))))) (q (q (q (q (w 0x10646de886b1526 0x17647094e23882e 0x389637287409c27 0x389e2d585f30335) (w 0x371a714cde51315 0x3471385a90c22 0x38ae1bd8c989b8f 0x67e0068e27033e)) (q (w 0x38ae0068e271c55 0x67c2d6c5ad1865 0x34715819902ae 0x67e37d8d1c82af) (w 0x15bc4e58de51316 0x371c715819902ae 0x344ec8e1d1c4e 0x2b1c71441579206))) (q (q (w 0x272c6e3c5d90e3a 0x273c0ab89030ade 0x37964cf80cb14f2 0x387636d86e516d9) (w 0x38742ec81b90e81 0x29e44e781571bca 0x273c2f8899f0196 0x346fb415794f2)) (q (w 0x55c2bd814b0b5a 0x55e0658a79139e 0x55c0dcc75313c1 0x382a2d6c67513ba) (w 0x29e632b870719ea 0x29ce2d585a914e5 0x3453981eb0335 0x29ce06585ad1366)))) (q (q (q (w 0x33d628484310929 0x16b44d981f514e5 0x1e944228e1894e7 0x7f4471807102da) (w 0x271c0cd85ab0b52 0x7ac49f812703ea 0x7ec481800d14e6 0x267c06585ad1366)) (q (w 0x273c0c789ca8b57 0x1652539c5770b02 0x240c53989cb1bb6 0x1be456d87069bb7) (w 0x36f45168d0d115e 0x271c6ed856f139e 0x6642d7828b14e6 0x182c0fa89230336))) (q (q (w 0x278420c89d9082e 0x16ac0f589dd1206 0x55c2d689b303f6 0x267c065800d0cea) (w 0x1d4c71189e08197 0x63c49181f51366 0x15dc2c089cf1396 0x37646df4157933e)) (q (w 0x371c4f0418f83c6 0x1c7406a419b8ea6 0x16ae3a989e101ab 0x16b634785b30e79) (w 0x1d4c4f0871d18a6 0x55c4e385ab1396 0x105420c8dd68b57 0xbfc36545af9396))))))))) (q (q (q (q (q (q (q (q (w 0xbfc6694a738d1e 0x195c328897313a6 0x11f623e87070c9e 0x21b45168845115e) (w 0x105c2b789cf1b7a 0x11f256dc9c70832 0x218c54988451162 0x271c4cf8adb0b5e)) (q (w 0x55e2d589b302ae 0x22bc5168a551bfd 0x15ec4e784170e0e 0x55c48185851396) (w 0x2c8c4c6447d933e 0x7bc3a989e10d1e 0x25cc4e9861d0c2a 0x11f432786570ca2))) (q (q (w 0x271c0fd89b30d8a 0x267c0ab89030b1e 0x9d402c8ae482af 0x4340ba84130886) (w 0x1a3c4d080fb0212 0x86c314862b09ae 0x129a23ec1fb03de 0xb4436045ab83f6)) (q (w 0x29ac3478b171b5a 0x276428885ab13c2 0x271c0398a788d8b 0x25cc0fc88e30d8a) (w 0x11f60ab847d0d8b 0x1082431c07514f1 0xa4249852900a2 0x231421a8b951616)))) (q (q (q (w 0x218e43189c70a22 0x106452acb6502d1 0x1bc5b34adb882a 0x7a449188e301d6) (w 0x2c8e20a841903c6 0x3ac49181f51bf5 0x2c8c49f812715b6 0x129a431c8631396)) (q (w 0x2b6c075892303ea 0x129a591c99f024e 0x2c8c49f84a783d6 0x9c4027808a9647) (w 0x26cc17f81fd04f2 0x272c5858b890ea6 0x18a434789e11646 0x240c43189730436))) (q (q (w 0x11f64cf815708fa 0x35a431c10d1b21 0x1ba4375814301f6 0x1ec22f849a9647) (w 0x11ba591cb230826 0x13e40438ae5001e 0x185c36086c50bda 0x2c8c218861d13b2)) (q (w 0x32c0ab85110872 0x1b12591c47d0c3e 0x1444591849d010e 0x6243834b2382ae) (w 0x1944362821b0676 0x29b44e58b23138e 0x1bac0ab84150832 0x11f430e89d30dd2))))) (q (q (q (q (w 0x14ec07589228313 0x22c43d48a93031e 0x106432887071172 0x66c491418f882a) (w 0x16bc29d89b301d6 0x105420c88b11526 0xcea0cdc533133e 0x17cc49f45af81b2)) (q (w 0x2dac56d89cf024e 0x185c4b9821b0b5e 0x14440cd87070ca6 0x1bac20b818f138e) (w 0x240c23e861d13a6 0x63e4cf81570312 0x24fc45c81271b91 0x1cf44f084a70e0e))) (q (q (w 0x271c06c861f0ca2 0x272c5ca85430a82 0x274c0c48903031e 0x11f437186e90c3a) (w 0x238a0c4c157133e 0x1cc481818f83f2 0x211c4e38e0b00ea 0x271c4b98771112e)) (q (w 0x1964334866b13a6 0x3a0c4c99f0312 0x185a23eca57154a 0x37fc48144a78be2) (w 0x106420b8dbd14a6 0x187e29485428b5f 0x2a4c6ac85d10371 0x1b162d987071162)))) (q (q (q (w 0x1b041688b171545 0x193c4ec868f0d96 0x6e40c486130d8a 0x1c446289c68373) (w 0x1ea44e5816d00ba 0x66e0ab88b90336 0x1b6c3708b4d17f5 0x1a4c50f8d0d0d62)) (q (w 0x1b164ec86cb0d92 0x10345e183170705 0x2764179840f1a66 0x66c383864f0d8a) (w 0x240c49f88e3024e 0x26cc0fd81eb03fa 0x32c30986090372 0x38020c4c189133e))) (q (q (w 0x1a3c68d419b801e 0x66e4ec819a8373 0x34f2362c2cf0d8d 0x20446747718296) (w 0x117c67a847c94a7 0x2c1223ec07b0296 0x18743154a6d8a52 0x3d46e58902954b)) (q (w 0x371429d4adb81e2 0x2d9620a84191647 0xc246bd838515b6 0x272c0c4898b133e) (w 0x1c36078870c95b7 0x2d9442e872d1151 0x1d4c4d9870d0a76 0x105420c8adb13c2)))))) (q (q (q (q (q (w 0x262c4cf83090836 0x2782386c9cb0312 0x5a43a980d9114e 0x2e5c09388090f4e) (w 0x78c48189b3127e 0xc240ab81ef03ea 0x1c340c4898b133e 0x17b439185b095b7)) (q (w 0x1c34065852716cb 0x21c40748dc88197 0x7ec2d781391206 0x17dc4d989cf127e) (w 0x143430b85570be2 0x55c0658c710336 0x248c4cf81891316 0x3a41e540cb95b6))) (q (q (w 0xf34481893f06fe 0x1abc3a685ab03d6 0x1d4c1d089b30bea 0x170c2e789e10336) (w 0x267c18480cb0ba2 0x248c38681891316 0x13cc3a640cb95b6 0x2db420f415789e2)) (q (w 0xf2e22c84928313 0x1cf222cc4350925 0x2db22abc5410dca 0x3f420945ab8a56) (w 0x1c36337870e8b5f 0x32e065867513b9 0x16ba33ac3970659 0xefc53545af8216)))) (q (q (q (w 0x2b6e1c28c02933f 0x11625b3c5050d91 0x116622b85050cd2 0x1b025e1c6b30d85) (w 0x1abc3644bfb8d5e 0x1e403f841298a7 0x346e235856299eb 0x367a431c58910c5)) (q (w 0x14ac2b34d3d886a 0xd5c18d8ace9ab3 0x91c13a827706ba 0x194432b89d312e6) (w 0x15026c8c0cb13b2 0x1c745ea4d9f8b9e 0x33d418e835c9b7f 0x195c4e98973048e))) (q (q (w 0x28f267ac0cb0ca2 0x383c3134dc78d52 0x375e3748dcb8c56 0x9d26ecc70113a5) (w 0x274c10e8ddb848e 0x32c32b865112e6 0x1bac3048da09bcb 0x18bc313873d055a)) (q (w 0x1bf438e868f1806 0x7ec4d9875313c2 0x29b26fbc0cb13b2 0x2fc44ee4a6d81fa) (w 0x35d25f8c0cb1bee 0x2adc0654d758292 0x29e4039818e9bef 0x27745f8866b12e6))))) (q (q (q (q (w 0x19a44e3418f9bee 0x154a0c7cbf1031e 0x5344e78a799bc2 0x2fc620c8417023e) (w 0x22c43834df78196 0x37fe32c89d29bf7 0x29e620c841714f1 0x32c4ec885f1019)) (q (w 0x33d667a8d909c03 0x66a6c8c1fb1365 0x17542e287470d5e 0x1c74347873d0c0e) (w 0x7ec4d9875313c2 0x1d2a0cdc0cb0dfa 0x382e1fe8a8f0dce 0x32a0c7c19b031d))) (q (q (w 0x63c4ee819b9766 0x383e2e88540831f 0xcea70cc24706b9 0x2ecc4ee4e23821a) (w 0x33d2713c0cb0ea6 0x32c32786511bb2 0x36467138d9099eb 0x1a5c4e4885f18ad)) (q (w 0x229c39e85af09ae 0x276437e871d0ba2 0x27842c2818f0196 0xab470045af9b22) (w 0x26cc71389e11546 0x32c472862503f6 0x2d847004625831e 0x7ec4d9875313c2)))) (q (q (q (w 0x229e30e819b13ba 0x18940c780cb11ca 0x189401b88a68c4b 0x271c6f28bf1031e) (w 0x32c312802b0872 0x18960cd89dd031e 0x229e0cd8df713b9 0x10225f8c3150675)) (q (w 0x238c0d68d9185d6 0x26cc0f781f91246 0x89c1ab81fb079a 0x224429d85370c76) (w 0x22c445788271526 0x194c45387071172 0x106c20a8419082e 0x27742d789cb0196))) (q (q (w 0x3ec19d48a78336 0xaa413c48e38436 0x1a4c17c8dac9bb3 0x33d44f189c71bcb) (w 0x262c0f78923148e 0x2394209831d11c6 0x32c20a841913b2 0x27742d789cb031e)) (q (w 0x274c45389730336 0x33e431d45af8c4a 0x271c13a8651044e 0x105c0158439006e) (w 0x66c4ee818f0836 0x18944e988a712e6 0x9d410b885e8337 0x16bc122807906ae))))))) (q (q (q (q (q (q (w 0x229c4b9819b11ca 0x32c4ec862513a6 0x66e335818f831e 0x66c4b988a71bfd) (w 0x17c43a3418f831e 0x16be2fa8cf68337 0xd82312c2270c7d 0x2fc2453c6fd07fa)) (q (w 0x3c451c48e58436 0x272e522834c938f 0x3c00580111101 0xfdc0c549d393f2) (w 0x3ec08488808317 0x159c2338d4a93b3 0x200267ac6ff0aca 0x35741a683cf0182))) (q (q (w 0xc5c19b48018692 0xbbc5554cf78436 0x1ab417886c29557 0xd626a5c7431642) (w 0x1442374d5d8e02 0x37de249849d09ee 0x192a6ffc6f90c89 0x3806354864b8df2)) (q (w 0x380a713c0370449 0xefc4904e2981b2 0x9e416682749c57 0x8e2716cb17066a) (w 0xb0e31b863b0586 0x1da2717c61d12b9 0x223a718c0e501ee 0x2444005800f0022)))) (q (q (q (w 0x359e42f8d669c67 0x28c40978a450695 0xdcc14a4e35945a 0x38de3a0873d056a) (w 0x2f3a45fc8bf065d 0x4245ac4e398df6 0x5342bd85649c77 0x38be32f8e2e9c7b)) (q (w 0x83a54fc5cf153d 0x1d943e1813b1952 0x154a654c7e90fca 0x202c516834d0092) (w 0x38fe09d88b9115e 0x19d610082050ce9 0x2072720c66f12a5 0x390e03c807f13b6))) (q (q (w 0x5a4722cccb0e0d 0x50461c881c9c8f 0x1c2a724c3150292 0x257a725c6f70cde) (w 0xfac6b0466d8cda 0x36ce6d985389c9b 0x81c101844b0c75 0x8041018cd69c9f)) (q (w 0x39465ac8c3a99af 0x257a729c75312b1 0x17c471e4e558cd2 0x395e3a989689c7b) (w 0x2da466b4e599766 0x2d3419b4b6980ea 0x2fdc4b3823f04ce 0x99e18a8e5912b2))))) (q (q (q (q (w 0x99c4a98b691ca9 0x47c3278e4911f2 0x99e72c8959187a 0x300a5b4c21b19b1) (w 0x395638e8967187e 0x2072133c26712d6 0x207272cc1490282 0x5ba72dc0fb0212)) (q (w 0x394c4b54ccb9996 0xcdc1de8b4d1ca7 0x259c10d83f5052a 0x25a418a835f1852) (w 0x9c13a4e5d9766 0x84c42f4e5f8432 0x397c40e804d04ea 0x324133896706aa))) (q (q (w 0x1a3c3a9896a9cc3 0x2d346404e638c5e 0x86401a8e6312b2 0xd6402a823f103a) (w 0x259c72e80c91cc2 0x99c5d98969062a 0x39861f58adc9cbb 0x57a72ec6fd1cb9)) (q (w 0x2392067c245019e 0x392447c4e5d9cba 0x1c1a731c6fd1852 0x195c66b87db116a) (w 0x2fae1258bea9ccb 0x395405f81bf078d 0x257c14782890a2a 0x17464782dd1cca)))) (q (q (q (w 0x1f7c12f806f11b2 0x2ecc4b487071172 0x254c73182010406 0x7f418a83391cba) (w 0x1f7c12f806f11b2 0x254c38382011172 0x25a41018e631cba 0xd6205fc2d51766)) (q (w 0x1bf418a80bf07f6 0x194c5f58964817f 0xc5437e8adf017e 0x254c1338bb312d2) (w 0x2b7c5f540bf9cba 0x6fe13383150e02 0x259432980d91c8d 0x254c05f811f037e))) (q (q (w 0x23e45d989691cba 0x2fe37e8c291c92 0x1a3c0dc8bcb0c51 0x2fc1338967162e) (w 0x25a432989650c3a 0x6fe72e89531766 0x35c4133c6a917e9 0x25ac3a989590a2b)) (q (w 0x195c4af8967037e 0x39744a9865312ca 0x394a0dfcbb312d2 0x25a44b38b4d162e) (w 0x256205fc0bf1766 0x323e3a98bcb83f6 0x14e4724ca931bf5 0x30ac28d85b31ca7)))))) (q (q (q (q (q (w 0x3640868e5912c2 0x323c4b583391902 0x2fc0df831512ce 0x30ea615cbb312d2) (w 0xac456385d1177e 0x259c551871d14d6 0x2fc64083370672 0x1bc12f4bbf862a)) (q (w 0x22e40fe87df11b2 0x25ac3a9870712b2 0x6fc1008203177e 0x39744a98c2b11f2) (w 0x20720dfcbb312d2 0x2efe4e480110016 0x341c2ea85c50bea 0x1d4c4b586fd14d6))) (q (q (w 0x2fc5d9896912ce 0x258c2f88cbc817f 0x2fe05f8959037e 0x13dc1d681a1001d) (w 0x30646348b0f0b56 0x2fc4b386fb0be2 0x30ae6b28968837f 0x7ec0a581e5037d)) (q (w 0x257c6a18964837f 0x193c4a986570ca6 0x86c3478d8c9a87 0x3956327865112ca) (w 0x51c6e683ad18d1 0x5e42b0855f093a 0x257c0438ae50a22 0x396c3278d431caa)))) (q (q (q (w 0x6fe05f81fb037e 0x157e37d85f1190d 0x377a2b0cdbb079a 0x6fc2b08d439462) (w 0x18e20dfc0bf12ae 0x30aa72cc807112a 0x393c33641bf837e 0x79449a466d8c9e)) (q (w 0x37041a64c2b8272 0x8141018e5d8e0e 0x193c732cc2b1cc7 0x2fc4ab81bf12c6) (w 0x258a733caf112d2 0x2fc4ab81bf1cca 0x38b20dfcaf112d2 0x257c60b8c11010e))) (q (q (w 0x259c3478e550c52 0x399c57889690436 0x2c5c6e64e2d837e 0x1b0472d86270d5a) (w 0x144430e88ab0d1e 0x195c329895f12ca 0x399c0df8e2d12a6 0x6fe578896912ce)) (q (w 0x2c00780111039 0x373637c8bde9157 0x1c4c72783cd12ca 0x202c36c88911b76) (w 0x22e445888af126a 0x36ee73187070272 0x2fc4ab86571cc9 0x81c1028dba9c5b))))) (q (q (q (q (w 0x38b44a98e550a36 0x16444b480bf12ae 0x16144b0858f12be 0x6fe0df857b12c6) (w 0x36ee1a6812f12c5 0x38b610282030ac2 0x24d437d85f11a39 0x5a451c812712c6)) (q (w 0x1c74563891901d6 0x38b440487a712ce 0x2fc4ab81bf11f2 0x16042e88d3c9a3b) (w 0x36428c8c469ccb 0x185c2f181690aa2 0x258c09785110ba2 0x2c943d385811cca))) (q (q (w 0x6fc47c8e2d1012 0x34744b080bf12ae 0x395432b89529a3b 0x22bc3838d1d12be) (w 0x6fc47c8e2d1462 0x2ab2716c0bf12ae 0x395671689690c9e 0x39967168aad12d1)) (q (w 0x36ea733c12f0699 0x97c3eb8a311782 0x80c68e895f00ea 0x2fc4ab8201040a) (w 0x38b44b481bf11f2 0x25a47328e411caa 0x87c5b041bf9c5a 0x14942b88b049a3b)))) (q (q (q (w 0x38b637c8b7e9b77 0x4bc7314e418d52 0x399632989649cab 0x110a734c5e30e99) (w 0x399c47c4e6b89ae 0x255c102820317e6 0x39b65e08963017e 0x2ab432d866d12c9)) (q (w 0x258c7368807112a 0x146c36c466d9782 0x2592736c207040a 0x39be35186a90c7e) (w 0x6fc4b5866d1cad 0x1cc0fb88d89ce3 0x39c44ac87df1986 0x39ce7388bca83ef))) (q (q (w 0xa52721ce5b1c85 0x1a4c72dcb4d19ee 0x86c13886290486 0x195c4a982ff0c3a) (w 0x19b44b489670c9e 0x396a73ace7112b2 0xbfc34982710486 0x18a4738895912ce)) (q (w 0x396e32f861d0436 0x22e43ef8cd712a6 0x39d473988f90e0e 0x257a66bc66d12d2) (w 0x335e30e8cd719ca 0x25a405f8e5512ad 0x7dc45c4ce58cda 0x39d4672870711f2)))))))) (q (q (q (q (q (q (q (w 0x335c4b1866d12d2 0x25644b3851483ef 0x254c0fb895f1ce2 0xe9c67b41f79cb6) (w 0x335e03c8e428a2b 0x276c60b8c0f1039 0x19ac1388279009e 0x25644b385151556)) (q (w 0x35b24edc21b1ce2 0x231c3178bc90d16 0x320c3d184251526 0x24641c285bf02de) (w 0x40c4b080ff066e 0x364013881d0632 0x13c66b88f913b6 0x19ac13c827100ba))) (q (q (w 0x259c10d85151556 0x39c44ac81bf12d6 0x1bc0f388d8837f 0x22e449a87df1986) (w 0x25647318707024e 0x194c05f89571ce2 0x19b44b481f712ca 0x11f205fc1bf12a6)) (q (w 0x2fc47c41bf8afa 0x7b44ac40bf9ce6 0x19d419683a11232 0x2fc4aa8ad10402) (w 0x19d44aa41f7840a 0x1604582447d817e 0x11f40fa89588cdb 0x2b4419880e91232)))) (q (q (q (w 0x7dc47c8201040a 0x24620fbc0bf12aa 0x2d9a23ec0e903ea 0x1cb419646758d5e) (w 0x236610a8278903b 0x11a249ac21d04f1 0x37fc32385070492 0x1be43548d710d92)) (q (w 0x254c30e875312b2 0x257c328865712ca 0x276e327854b12ce 0x193c35484351bed) (w 0x35c4732895296cf 0x25645b386c905fe 0x25842a589670ea6 0x16044ed85110c9e))) (q (q (w 0x22c4383896113b6 0x19844b2495383ee 0x224c2c3895f1c9e 0x25844a9896903ee) (w 0x8141018e668b0f 0x2d9e632895693b7 0x25a40fb880513b6 0x7de2c3864f12a6)) (q (w 0x7dc47c858b0e21 0x254c4b485870c9e 0x30ac1a641f792c2 0x39b22c3c2050406) (w 0x161c4028ad1103a 0x2fc4aa8201040a 0xc6c1ac481d83ee 0x303e0f7891892a7))))) (q (q (q (q (w 0x2d9a615c66f1add 0x199c6478969103a 0x2ab240ecc8f12d2 0x1cac29c4b678cde) (w 0x1fe43ff88a910ca 0x207447c80f116ea 0x81c10281f70a36 0x25aa0fbc0bf12aa)) (q (w 0x14e42d98713147e 0x22a40fb80f1103b 0x2fc4aa8207040a 0x2b6c1964c8f8a36) (w 0x303e07a8c0e95b7 0x81445481f7103a 0x146c05f8955040e 0x35ea40ecc8f11f2))) (q (q (w 0x20743fc832d070a 0x7dc4b58201040a 0x2b6a40ec0bf12aa 0x2fc4aa8201040a) (w 0x21743b988a90e26 0x81c102881d10ce 0x207628d81f712d6 0x312256dc6e50a8d)) (q (w 0x161c47c4c8f8d62 0x17447128c468b0f 0x3641c28cc38b0a 0x20145688ab3065a) (w 0x258410082050b0e 0x25540fb896b103a 0x2f2a2c3c8f9017e 0x330c0838919072a)))) (q (q (q (w 0x41e05f8955070a 0x1a6c2f68967177d 0x217c6b38c8709f2 0x1bf45358a4d056a) (w 0x25ac5dfc5d112ce 0x255c40e896103ee 0xe1453545878b0e 0x2fae3808bea9987)) (q (w 0x28c44ed8bbf12ad 0x29ac1c2832d0ff2 0x258410082050ba2 0x25540fb896b103a) (w 0x14e20fbc587017e 0x37544b1458795b2 0x22aa40ec66703ee 0xd344ab48ab92ce))) (q (q (w 0x814101811f029a 0x25824edc1f712c6 0xcb41988107181e 0x2fc4aa8201020f) (w 0x20145688bbf840a 0x2fc4aa8203163a 0x1d1c4488e6e981f 0x30642f887f9088a)) (q (w 0x255c381871d177e 0x258c1038203181e 0x157c4b14bbf83ee 0x157e5df83cd03ee) (w 0x276c4028ad1020d 0x255410082050abe 0x7dc4b1857b017e 0x157e01b8442820f)))))) (q (q (q (q (q (w 0x1b2c35984cf1155 0xdc11282f10d86 0xf0459086290c4e 0x28fc53586e30e3e) (w 0x176405f89670d1e 0x1a5428686ca977f 0x18e423b895e981f 0x1a5c4b28dad0c7e)) (q (w 0x5bc55482dd0d52 0x2f5442f8959072a 0xf343518a8d12ae 0x80c2f88c870e8e) (w 0x1fe4448820712ce 0x3a419887ff0f4e 0x41c47c8bbf1232 0x80405f8955040a))) (q (q (w 0x1c740fb89630df6 0xe143728c02820f 0x1dcc4ed832d0ace 0x80410288b91016) (w 0x2fc4aa81f712c6 0x193c40e89690e0e 0x7dc4b1857b020e 0x28c42b089570e06)) (q (w 0xcb40fb89630ff2 0x7bc4ac8919072a 0x2554100820503f6 0x15bc6234561817e) (w 0x3644b0895f8a4a 0x804102833116ea 0x158447c81f712c6 0x37ea2b0c0bf12aa)))) (q (q (q (w 0x20744b4856115a2 0x2b52083c1070c9e 0x17c408345618772 0x41e0fb896312d6) (w 0x2076083881d1cad 0x1bec5e949619796 0x2a324b4c1f712c6 0xf341f6895708fa)) (q (w 0x2fc4aa82010406 0x1b2c4488a9088fb 0xcb428686990ff2 0x1abc1d089651156) (w 0x1d3448c86a30d52 0x80c2f881f51a1a 0x1bec1038201040a 0x2fc4aa81f712c6))) (q (q (w 0x25a43928d330e46 0x41c4b088f908fa 0x2fe40e895912ce 0x1fd2083c18f1205) (w 0x106c3f8418f8836 0x80620d84be83ef 0x1fda101c41b0c35 0x37f408342058836)) (q (w 0x106e08689d8840f 0x29b223ec5711a79 0x160446244bf8b12 0x1fc62c78a528c37) (w 0x273222cc57108b1 0x15dc6dc45718e3a 0x1fde37e8d068feb 0x313240ec6f91a25))))) (q (q (q (q (w 0x1bf46d048ab8e02 0x23e63328d4a918b 0x2072471c31911c5 0xfec455481d8966) (w 0x260c03e89de9157 0x2400681bc9207 0x2fc0738600837b 0x24660088d228c03)) (q (w 0x241a4aacbff1b01 0x22c24abcbdb1622 0x1c1a4acc707190a 0x2fc3ac496193a2) (w 0x258e17e86ca8eb3 0xe1429c8ad90665 0x259639e873f0b66 0x1d0a4b3c18d18c5))) (q (q (w 0x28b44e5496989ae 0x13542af496b9462 0x1a3c53186270c52 0x273637e8cb69397) (w 0x27460b48a411439 0xd224ecc1091159 0x18e24edc36306ca 0x112c31b4a419692)) (q (w 0x29b6097816a94a7 0x1bba546c71d19e1 0x185a548c71d0dfa 0x8e2554c5110b02) (w 0x316c4a84239807e 0x2c464cd89151362 0x47600680090239 0x153c09284511625)))) (q (q (q (w 0x17a2589c0bf143a 0x2dd63f38b4990fa 0x35025dfc44b0aa5 0x16d429b4bcb822a) (w 0x1da43ac8bd38956 0xc441a64c47817e 0x1e4407c4c4d826a 0x120a62dc0bf0eb6)) (q (w 0x2cbe2238b2f09c6 0x140265bc2990421 0x1efc1084cd785ce 0x341e6f08a1c99cb) (w 0x3c00580111145 0x4ec62d4d1391de 0x2f5a691c12f026a 0x15bc7074d3d8df6))) (q (q (w 0x352e1f88bde9a83 0xd2c1a48045027d 0x1bfc22e8bce827f 0x4a42f285509b03) (w 0x20f641e84549b43 0x5a402080ef0ed2 0x36f405f812102da 0x22e445787a9145a)) (q (w 0x36e6094851b0e0e 0x1cf2511c30b1445 0x1ba42a34dfb8d3a 0x3896094816c9bfb) (w 0x23020c0c0bf0301 0x2fc11948c1817e 0x1d6e05f875a8467 0x1d72003c0bf000d))))))) (q (q (q (q (q (q (w 0x2fc3b4475d817e 0x1d7e05f875e8ed3 0x1fa23b2c0bf0ec9 0x2fc3f547e9817e) (w 0x1f9605f87e48fd7 0x1e323c5c0bf0f15 0x2fc635478d817e 0x1e7e05f879e98d7)) (q (w 0xbb216fc0bf05bd 0x2fc14342ed817e 0x4ae05f812a850f 0x323211bc0bf046d) (w 0x2fc6cb4c8d817e 0x200605f88009b2f 0x38c245fc0bf117d 0x2fc6544e31817e))) (q (q (w 0x244c2ba8a04817f 0x15cc2c5890a9953 0x2b40ec458b9952 0x390e51b835c9953) (w 0x1fa43d582c919a9 0x1de2164c7650ebe 0x1d943e34cd58eb6 0x4bc4e84e4f841e)) (q (w 0x1a5428586c09cab 0x396e3b484aa9caf 0x22441a686d50c71 0x398e45c88af1016) (w 0xfc447f8a4b11ed 0x159a732c3cd07da 0x399e296870302a6 0x25a2736c68f0d95)))) (q (q (q (w 0x323c5bf496989aa 0x9dc0148270991f 0x39c607489289cdf 0x11ac2b24e7381e2) (w 0x847274e7599ea 0x18ba73bc32d065e 0x38c41004e798442 0x1e6273dc44b089a)) (q (w 0x4a44e847998eba 0xa2414783c29cfb 0x9242338648851f 0x30462d4e7f8dfe) (w 0x278c11f8b2c9d03 0xe547024b2d86ae 0x3a0e2138e5a9c0b 0x2eec29b80f301c6))) (q (q (w 0x3a1622684470a36 0xd2a70cc7011c31 0x2a6a743c309025e 0x22e445887731526) (w 0x3a2617f89809537 0x1a0c34285110d81 0x189c2af86289d17 0x3a3634386830966)) (q (w 0x11a269ac6f91a69 0x1c0463e4e8f80a2 0x3a4632c864698fb 0x20e6427883908a9) (w 0x2532749c1f7109d 0x4e41a84e959afe 0x3a5e2d98bee86a3 0x18ba74cc2311639))))) (q (q (q (q (w 0x194c7444e9b8886 0x3a763338a129d13 0x3a7e1188127069d 0x189c24785831d19) (w 0x1a1433386c10e22 0x1212247c6870d06 0x1cc13187dd108e 0xc0c68982dd13da)) (q (w 0x109425984bd0972 0x1a1c31482090c4e 0x1a1434186c109fa 0x38ca3eec9811d16) (w 0x112c681814d02da 0x10941ab8481023e 0x89c118862d135a 0x211c13182610412))) (q (q (w 0x22e445b87a90fbe 0x12f425c84b30e0e 0x27b403986870d06 0x103416e87dd0cd2) (w 0x12e41818d131302 0x284c74484b3097a 0x3c40b544b3891e 0x1f76212853e897b)) (q (w 0x17dc5018e951359 0x1d3437d86fd0bc6 0x344e34286890e92 0xd6a744c23104c1) (w 0x373a6cac3591b2a 0x12ca74ac7ff0f4e 0x1be43a444b385fe 0x3a8e097896a9d43)))) (q (q (q (w 0x110a41ec7691079 0x1b5c6de4ea5806a 0x3a845054ea7869a 0x1a24342840d0966) (w 0x18a471386268967 0x3aae09a85509d53 0xcf2756c5170d81 0x1a147564eaf870a)) (q (w 0xa4414683050d06 0x17dc2004ead8966 0x3ab632c8eac9d63 0x1a2439e4eb38cbe) (w 0x1a1463e4eb58d06 0x32746de4c7d8d0e 0x28b445c880b025e 0x14946a04c9d915e))) (q (q (w 0x17442928dc29a83 0x3ae657485669d6f 0x16475986f90c8d 0x34d275dc6870d0a) (w 0x12e475d84690be2 0x1a14759864a8973 0x3acc1348dfe9d67 0x9a675686870d0a)) (q (w 0x1a143448eb11d41 0x34d425982930522 0x9a425c866318fa 0x1bec0cd42699d5a) (w 0x3a320cdc6850d12 0x285c7458eb50ba2 0x12e625989c10ea6 0x284c2c1858d1d19)))))) (q (q (q (q (q (w 0x12e450987110972 0xc2c18682328973 0x31f666a80768d0f 0x2f96229813b17c9) (w 0x2f7a66ac66b0971 0x253469ac6fd07fa 0x1d47448e25135a 0x9a450582dd0d12)) (q (w 0x1f7c3d4819b1406 0x253665f834884d3 0x38824d6c80b1122 0x7e448882691172) (w 0x2604182866913da 0x12cc148828d19aa 0x12e474e84b90c9e 0x564574856c84d3))) (q (q (w 0x12ce119825c851b 0x11aa25cc6fd0e8d 0x824196498180b2 0x1a0c34286c299ab) (w 0x28b45df4e8b84d2 0x3a763b287d29d1b 0x3212756c2090665 0x1a146034eb181e2)) (q (w 0x280a603c2690d06 0x1c40cd84830896 0x38244f684fd11de 0x301c50585110a2e) (w 0x1a1436186c70c9e 0x123c50982690d06 0x9a601982248337 0xd220cdc19b1221)))) (q (q (q (w 0x16d468548ef861e 0x226e3c5889a9223 0xb7a4f6c2330c75 0x1fcc2804a038eca) (w 0x256607889588fe7 0x282e3f2822f0ebd 0x301e092812d0ed1 0x12e2704c5d11d69)) (q (w 0x3a9a25cc6850d12 0xfe0978041007e 0x1da2342c0d911c9 0xda40c14ea78092) (w 0x3ad61838ba69d67 0x2e42708c5d91c21 0x122c31741118222 0x1d4c50b448b891a))) (q (q (w 0x1cf430484b8891b 0x100225cc6890d06 0x28b468984b903ca 0x38244fc8707115e) (w 0x284c0cd82930522 0x123c509848d091e 0x66e0cd81fb1382 0x3a2a148c08715c9)) (q (w 0x18e20cdc19b0c9e 0xf3473442938d9a 0x9741838cfc891b 0x123e3b987df065a) (w 0x4fe09f80070f39 0x14fa25cc57d1c29 0x4b40b546838852 0x124130468980c6))))) (q (q (q (q (w 0x27e622a80411383 0x341c2a780471d01 0x1c1c4578a2d0a36 0x17dc4e64a13820e) (w 0x2e460948e46942f 0x14da67ec4e70aa5 0x16646854d138eb2 0x342e41984ab0856)) (q (w 0x3826496895b141d 0x385648f88a7122d 0x1a0414287e11151 0x20cc2158bd29cd3) (w 0x3a2e353863897a7 0x170275dc59b1151 0x170275ec7ed10f2 0x153c603859d10f6))) (q (q (w 0x10544578a2d0aa6 0x146c29c853b098e 0x125a75fc8b11526 0x1be45874ec18a22) (w 0x32e2762c6a91d87 0x12942e04ec78e02 0x154c03189c09d93 0x1d324e0cc070ed2)) (q (w 0x3b2e35485f707fa 0x17a2734c67f1cd1 0xed47154ecd90fe 0x247c61e89209c57) (w 0x25440f089329d9f 0x285c49e4ed1938a 0x3b5653b8ed3933a 0x97c13182bb0479)))) (q (q (q (w 0x171c2eb8ca69daf 0x336401981189db3 0x256c48f4edb9992 0x24840f1893c9dbb) (w 0x21cc27387e29dbf 0x131c2ce85c11d7e 0x2a4c28d85390a76 0x179c76a4ebf9162)) (q (w 0x3b86024825e9dab 0x3b8e09680630aa6 0xc4a546c3f11519 0x22a4772c21104fa) (w 0x1f343e3859b1dae 0x80403a84471b2e 0x301c3ac875d0eca 0x105c0968125025e))) (q (q (w 0x365e2638a2d0a9e 0x3852736c6691cd9 0x1d62773c31512b6 0x3ba620b844b198e) (w 0x4bc0038e691b2d 0x153c20b812d024a 0xc544534d97945a 0x3bb64d889511dd7)) (q (w 0x365a774c4c71dd1 0x14e429d8ee9198e 0x22e43ef87a90646 0x146c2a788b11526) (w 0x49438388af145a 0x8f26cbcd07025a 0x32dc108826104f6 0xf942044ee99dae)))))))))) (q (q (q (q (w 0x84413e827b053e 0x3b9c76e43e5996e 0x3b9c3a98eec9dcf 0x3b7c1f2825f044e) (w 0x1d743b288150f8e 0x365c07580ef02c6 0x22e43ef88270646 0x4b4092812f023e)) (q (w 0x153c20b8d070252 0x1c1c4578a2d0a36 0x3bb63ea8ed69dcf 0x384e6648e13123d) (w 0x7c2777c209067d 0x98c15d80af0172 0x3b3c1d98eef04be 0x16ec29b84c30996))) (q (q (w 0x11447098ed1188e 0x1f1c7348ee90896 0x1d9400387830f9a 0x3ac07781630eba) (w 0x3b9c2018d9701b2 0x4940968129082e 0x341c2a7811f025e 0x1e243ef83230a36)) (q (w 0x28b44588a931172 0x12aa057c707115e 0x1d647348ce909c6 0x4bc20a8c07000e) (w 0x24f205cc54d024a 0x2e20f8c99d1dd6 0x211c4578323198e 0x1a24057859d116e)))) (q (q (w 0x14ec26388b90f52 0x22c4549851b0a72 0x7c23c1ce470e0e 0x13ac31e82270ea6) (w 0x22c45498d0b0b82 0x4a408f80eb1122 0x39a43ad88730ed2 0x3ba428d88af000e)) (q (w 0x1d743e687650f8e 0x4bc09680ef01be 0x166419188b90fbe 0x22dc42385350902) (w 0x7c62a681630e0e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(31,103374594950219900188172295),(37,128450951049373550557331463),(45,64987179143083960426365063),(53,1261048029516038149),(87,448170868064697155577037791257),(92,2531928081750235247084369025129335220547210933495538958340),(95,3456759799952514301659015063176339587286056964),(99,130869245464505973024653331),(101,1491011),(103,529893651406141811864989008023),(105,16712122584),(106,2072789),(131,548888),(136,990910679572783237),(137,959372835784401053),(142,954862087519248519),(144,1261054626988498963),(145,1396149973036507155),(149,14647012062339038109700),(159,421964425521710937570674693505602948218884),(171,14027448510),(192,2150128559605231334346751075393563),(196,609133602681357536394053042308),(197,9224218816401206665373),(198,139104731127967),(199,27112816739),(201,3210102802479491235860),(205,235),(207,9335106465670058385567),(208,16980222140),(219,102265185853589),(220,16980082875),(222,995412076083191943),(223,1053960523794817159),(248,143687991542786044072567952909998217855308095662776341),(251,26643054691),(256,27381252195),(257,26106183779),(258,26374619235),(259,186922681524277),(263,1315075283132653572),(264,1315079681447600132),(281,2150190453584585897409895756611588),(283,3456759802610970293228846808983953707041439748),(284,10846928735012546469897),(285,10847144907794660253702),(286,10847144912193109417990),(307,15503794352),(308,810742502202318997),(323,32038895686789422668677150),(326,74357129229051205103435935),(327,864795044384989340),(328,972888033719558297),(329,13208422760010325221414),(338,130870204740245898366582796),(353,7261830578286269596025549368918022),(354,1396146124410445839),(356,214020748107315215904636059987733521290945508352770052),(357,130870278536229392593764366),(367,14905446628855839596585),(374,32038895664264827462058000),(393,14905230450026009223186),(400,100067639189659),(424,2109625640725028670359478737354783),(427,104465886920854),(431,1107989974220185750),(439,1270082716897075218),(440,126035017979635242799349786),(447,11437260579116945760281),(448,135254829916315),(482,1135012671898681500),(484,1135011022027219100),(485,70126220906302428560302276),(495,1432179870104207390),(497,106115690315806),(498,6491158491287503189338437913395204),(521,80273342496835),(525,815235655193903188),(526,108311694327940),(527,109411205955716),(528,116008275722372),(529,124804368744580),(533,1459208065542299652),(534,1459212463857246212),(545,954875284611965060),(554,12027736546106405347334),(556,118211795869897),(564,963883583378350214),(565,1035941177416278150),(566,1035945575462789254),(567,1035945575865442438),(574,120960709206217),(581,1062960026334036105),(582,15972687935),(583,589409937122046760968407870430560546791460),(595,120960776331472),(597,15053020595190753755202),(599,112709740839044),(601,3300654586388159899674493626128887334977028100),(602,113809252466820),(604,7933005268139210096788),(605,120406322233476),(606,10330559516384411435016),(607,117111478493331),(614,130567973429475023482552332),(650,106115422920873),(664,981902380739747986),(683,9335115471769868869828),(687,954875284611965093),(688,139101979811997),(690,999917878962077846),(693,972895730502197383),(696,1130509071734243476),(707,1391662868097286164),(709,977398225181523992),(718,1531276106215890964),(721,7084351412871190749207),(725,9076798003793396162695),(726,16980590685),(727,16980558031),(750,972894631594926228),(765,9150589481488032718968),(768,14942159953224739758086),(781,14295834760),(783,990910679572709523),(785,8597155632980245651604),(786,13208620918393862373446),(800,1121527164670107874),(801,131404995559591),(805,1071984270166769830),(816,2040039),(822,117112082866324),(825,1035950524204638342),(826,127557242003632),(828,136903694819497),(833,12544200348022356475909),(834,100617462030357),(835,2150190453584401461496005454520324),(836,10330568516986596392967),(838,200118431744044),(850,201218077802574),(851,201218077605934),(866,1071986467646464175),(876,1878068121400131634),(889,1040453574143320232),(902,136905708208297),(909,1751968433023172666),(915,9076816018191502762162),(923,1130533811484336284),(934,15973728446),(935,8486322015906839584791),(936,614085362838499057492575682680),(940,22972247214609227875139588),(941,1751936540138848260),(942,1769950938648330244),(943,1787965337157812228),(944,106115489980583),(945,124824616366432827151122451),(946,1823994134176776196),(947,3318039),(948,1842008532686258180),(949,74357571806784438597238932),(950,1878051627853299732),(951,31133308234815862091358230),(952,8191327264457945718919),(953,3547445),(954,1860016886029533206),(955,129660319644891343849947155),(958,3350793),(961,448170868064665629277181648916),(963,3350799),(964,3547409),(965,1751958533056086060),(966,1769972931565568044),(967,126034501461787381667758092),(969,3252501),(971,3318037),(972,163424406791147737239764647940),(973,3252503),(975,262470492037476332793191841836),(979,3514649),(980,3547417),(982,3318043),(983,3350811),(984,3416349),(985,309516142871316460355549650973),(986,131407344517292),(987,3547421),(988,3383583),(989,3514655),(990,3547423),(992,3219749),(993,3252517),(994,3285285),(996,3350821),(997,3186983),(999,3252519),(1000,3285287),(1002,3350823),(1004,3449129),(1005,3481897),(1006,1531332181376016404),(1007,3547433),(1008,14757656497436332810258),(1009,14352044320389790793794),(1010,1783483730447679532),(1011,14499618272979467206722),(1012,1819512527466643500),(1013,1842030525603495980),(1014,14794766178158820032578),(1015,14942340130748496445506),(1016,13490135173),(1017,32039854998555396720312336),(1018,120960709157065),(1019,1139539363484852405),(1021,2531609),(1022,3121461),(1024,3456759802610970310560007358970267057571020804),(1025,1265544484197122068),(1029,3547447),(1030,8634116662475879710870),(1033,3187007),(1036,1126030763626258622),(1037,3350847),(1038,127007351972033),(1043,3547457),(1044,3187015),(1046,3252549),(1047,3285317),(1048,3318085),(1050,3219805),(1052,2150187984958800258232302042628102),(1053,3285319),(1054,252563344724350999821138575364),(1056,12581147876616525348872),(1057,3449161),(1058,3481929),(1059,3514697),(1061,1801508028924248122),(1062,1837536825943212090),(1063,14610298737421724516418),(1064,1819522427433730106),(1065,3219821),(1066,80273342496875),(1067,756685010740740136),(1071,128655679742124),(1072,9298023808193663434908),(1073,990909029500231833),(1074,3514709),(1076,1535775307192647702),(1079,12581242475300793319484),(1082,900800198816596040),(1088,954843394345042004),(1090,864771401797632064),(1091,1134987379439861884),(1092,963850593599782998),(1093,819735405523927094),(1094,1035908187637710950),(1095,684627416702812184),(1096,3383655),(1098,3481959),(1100,2941209),(1101,1643872141999194156),(1102,810728206269186100),(1105,657604719426961424),(1107,824256599485046934),(1108,1860053722890649650),(1109,127006546518191),(1110,7084373967159050666048),(1113,137455463809135),(1117,26296534901074886576562205),(1118,1134992872366907445),(1119,51177427936563469212387987540404125700),(1120,51177427936563469212387987541813526534),(1121,972894631460675720),(1122,1053964370877759660),(1123,3416445),(1124,1117012568181407864),(1125,1107986125593821207),(1127,118760745795717),(1132,8560081978854747472005),(1137,99517144965267),(1138,100617462030484),(1143,1396149973305188390),(1148,76473266007797407371567261),(1153,74960817064825511073480744),(1154,9150409303414520447096),(1160,1531292598890307652),(1164,8634058124478226407589),(1170,11437373174605322534943),(1178,1044931881915711621),(1184,711649014467035166),(1190,886458763716739087169086742566),(1193,1107989974488637606),(1194,1035937876733272169),(1195,900803498021822473),(1196,36573843348953219870400537),(1197,16980025501),(1198,8560329705973257527465),(1199,139102651064468),(1200,4464580473187864035348),(1201,1062977069368320145),(1202,626473226449374387265144651796),(1203,9335160515463126286495),(1204,139101979844796),(1205,15237433991081509568534),(1210,1544768760739938326),(1216,1035941177416278183),(1222,76472675594872015193186460),(1231,139102986346653),(1232,9298023803795214139540),(1238,1072180899449401205105204060198),(1242,15973810381),(1248,4560967948561005706329091604529189115362689028),(1251,10330568541177865740313),(1252,128657827397767),(1253,9335174025162765533384),(1254,139103120580767),(1256,3468379745755899019284),(1257,981901280825409620),(1258,99516809379987),(1260,58035191665068833410031680),(1261,1396149423549374502),(1263,1116972980930379896),(1265,1053942930065424534),(1270,3991977687542609296293890848450006720660520964),(1276,6612798422729536300421297610293289),(1281,2150098845719447346883892655210500),(1285,17613609726801645310645872814238875652),(1289,20106683039604657009802977272479784964),(1291,16980041887),(1293,846776247090651269),(1294,1540282755446382614),(1295,128655814025388),(1296,3468379737509561810952),(1297,11363577188362718978073),(1298,11363577188362450542617),(1299,869294245831483545),(1300,9076770979996205965510),(1301,972895731106570438),(1302,3383639),(1303,886458763716739087168616841238),(1304,3383607),(1305,2287643984011888607240),(1306,3136225745947647483926),(1307,1071984270166614182),(1308,1261055728110739476),(1309,846776247694729364),(1310,15973728467),(1311,16980590812),(1312,886458763938104537795170590758),(1313,1265563178176757782),(1314,1540282755446104086),(1315,36573843348960916988665885),(1316,1396149973036736534),(1317,11437373172956055117855),(1318,16980476124),(1319,1531274456680013844),(1320,999917878962176150),(1321,108202919607636519910301769),(1322,3136315825085141401620),(1323,118211393167510),(1324,7969952822025367494789),(1325,11363464594523139842073),(1326,11363568183911840456729),(1327,130304208502836),(1328,130306355986516),(1329,16980582620),(1330,138546787123230),(1331,119307280253000),(1332,119305065267224),(1333,16980345020),(1334,10330568524683177787400),(1335,136350113136704),(1336,1391648023146627120),(1337,1139538263033782441),(1338,977373488384475176),(1339,139102986444981),(1340,544992735355494422),(1341,3468379745758919294996),(1342,136349710483486),(1343,139102986346669),(1344,1053969321297281183),(1345,65288635762643739615854622),(1346,105563384447006),(1347,10268180510),(1348,2941271),(1349,2548021),(1350,1139537714217492639),(1351,100617260621974),(1352,1139534964633034930),(1353,3416405),(1354,1049444271125954600),(1355,139103792021700),(1356,1062973770363863209),(1357,13909259409475521249300),(1358,2793757),(1359,972894631594926281),(1360,977386682523910208),(1361,16980476092),(1362,127558852575396),(1363,7969930299079226892424),(1364,122060556378313),(1365,1053948428160475305),(1366,2040040),(1367,8117540287063462060180),(1368,977366891314610204),(1369,1387138925356941332),(1370,16711876823),(1371,16711876791),(1372,103366241001619),(1373,106115624304809),(1374,129757942775983),(1375,139103791612079),(1376,1139548159443738805),(1377,3088693),(1378,104465887019158),(1379,139104999612573),(1380,9335106464568734785710),(1381,6198817625339981004823),(1382,9335025395928627650708),(1383,1053947328648847525),(1384,3416373),(1385,8560262140434176311432),(1386,139101979771037),(1387,180871340670984),(1388,2793781),(1389,1130524467044843668),(1390,855784546259771542),(1391,1108016912255041711),(1392,98966314680372),(1393,117658012532800),(1394,972888033719558280),(1395,972895730300870806),(1396,116010759012502),(1397,1139532766012637389),(1398,100617260679318),(1399,1531270607113969684),(1400,2040024),(1401,16980287676),(1402,9224371956933029240979),(1403,1044930232648499336),(1404,8560158544446727987336),(1405,1139538263033618601),(1406,2287643992258964013076),(1407,968374537145335958),(1408,1139511323186667668),(1409,905329639316308104),(1410,972894631594893460),(1411,972894631594459269),(1412,1337604827618181168),(1413,1044959372659728548),(1414,1387154318989631508),(1415,139104731644126),(1416,9297717489193711812632),(1417,31240779577655527425639675988981227375052806209540),(1418,103366375415981),(1419,1139539361270243502),(1420,1387141674270367780),(1421,99517748903997),(1422,1396149973036736550),(1423,103366241173677),(1424,1139539361270186141),(1425,25692699239116721896177684),(1426,3514711),(1427,1400667318371532822),(1428,1265559329550417942),(1429,262470492037476336092465086468),(1430,8633932011042128601238),(1431,846850122625723134857041223688),(1432,8781695134059420057773),(1433,130857454665901),(1434,16845750444),(1435,26297162157928486757777430),(1436,1071984268556165296),(1437,810733700538114069),(1438,9076816018191838306482),(1439,8486403092793753395252),(1440,103366375415972),(1441,15975348768584749072392),(1442,8634116660276118233255),(1443,11363577185613537116185),(1444,1765463286771990558),(1445,99135754459968184181399577),(1446,1053948428361834670),(1447,1053946228801650845),(1448,7084401004151520624668),(1449,990912328638914717),(1450,139103792021668),(1451,7379400237759766667285),(1452,99517749108884),(1453,11363577184513824161817),(1454,249),(1455,257517220870620737397615394824),(1456,1139538264241578148),(1457,2793753),(1458,120960977617050),(1459,2039977),(1460,1139516820879220905),(1461,3210116313280386637844),(1462,9076798002144061571207),(1463,187468410437652),(1464,3394583760612538630164),(1465,27808430166937916458303496),(1466,32040039506528530462162974),(1467,1531332181376016466),(1468,1261038134985170951),(1469,153941627314198),(1470,11437274089914821238809),(1471,139104731644094),(1472,6715326459403781218327),(1473,1265540635704983572),(1474,1396146124611698710),(1475,12101951365465422479368),(1476,1044959372659425413),(1477,1540278906014556182),(1478,968391031027835033),(1479,1261037034399662085),(1480,4464580488029794410516),(1481,129757943226544),(1482,120960574963913),(1483,11437274089915626545177),(1484,8523260544995784310824),(1485,1531305793096949842),(1486,1108007568553975958),(1487,13893091487),(1488,1540314091527749702),(1489,7084252354570109820981),(1490,76169411045732989051043988),(1491,99517748904069),(1492,130857454641328),(1493,163279154610184),(1494,89464347903039054343880729),(1495,2040009),(1496,2040054),(1497,2039991),(1498,13208364209916567248966),(1499,124825649627337670324174870),(1500,6715317451105014849557),(1501,12544348967910376710164),(1502,12544348967910376710169),(1503,12618036865013211799574),(1504,2040023),(1505,1062977069301235887),(1506,1544748417559986184),(1507,1261089810957910024),(1508,12544348966810663755796),(1509,959376134184804486),(1510,16712122581),(1511,1108005919353659590),(1512,9150553435095270719608),(1513,555397317540356100734312358901908198932484),(1514,137453383458999),(1515,1108003719927611542),(1516,3468402264857574031380),(1517,900799093062967305),(1518,7822131103828367581207),(1519,137455463809183),(1520,1107994922022486151),(1521,74960337616136971368841336),(1522,886468435123296013547863326727),(1523,1044953874296242312),(1524,16712122569),(1525,1071984270166646959),(1526,8486452634044358377606),(1527,31133234447846165530722324),(1528,100617461989524),(1529,2039961),(1530,15973556400),(1531,106115154460838),(1532,103366240837765),(1533,129757943038159),(1534,8523251546600475107475),(1535,1035937873579024425),(1536,105014636109975),(1537,16980590780),(1538,1035945576267300947),(1539,15089828501747556081668),(1540,103366241058837),(1541,6896633338210592205112012689809490),(1542,11437373174605322436639),(1543,139103791849648),(1544,124807187701924),(1545,135255433986214),(1546,15503769766),(1547,124806717800596),(1548,118761685827734),(1549,127008023036070),(1550,1017921279804940452),(1551,2109625640725028683870277619466262),(1552,108202919607636519171989542),(1553,9224227821401236897926),(1554,15839338672),(1555,139100503294127),(1556,1107986125795221654),(1557,16711491737),(1558,76473819410093227761827990),(1559,1040435979809628310),(1560,130855844028592),(1561,118761685926038),(1562,1126035161671917631),(1563,9076816013242291151026),(1564,99517748945029),(1565,1053942930266751126),(1566,106115154485398),(1567,1139539361270259893),(1568,1108016365921902769),(1569,1040450274668888200),(1570,954848893111279751),(1571,3791296842547661555304992802129661419673665540),(1572,1139539361538744494),(1573,12544348966810663952413),(1574,1396163716931960851),(1575,1108016365787996358),(1576,12618036868861838114889),(1577,127557309161648),(1578,1134993975636664350),(1579,135254829940908),(1580,11438089333262300667926),(1581,163423802254450952530827460612),(1582,9297978755151536250903),(1583,138004548583588),(1584,1139540462862368932),(1585,9076852048635373125791),(1586,16712007863),(1587,869299743658180662),(1588,76473634888614243275817118),(1589,983027757818548728225922727940),(1590,122407650373614628820762655),(1591,122060556402895),(1592,14765719759),(1593,7379517371482253041727),(1594,1053969318680010888),(1595,26296424243129542303277076),(1596,26296534923593984560586772),(1597,6752265019837868179496),(1598,178283313818643190094904737796),(1599,15503646889),(1600,103366241173637),(1601,3394583752915957219336),(1602,15384967400829514850324),(1603,139104731513022),(1604,11437260579116744433689),(1605,137455463161951),(1606,421967749342159460831587756568784098344964),(1607,9335160515461180276925),(1608,869294787264741392),(1609,1396149973036482579),(1610,15827774829740914409480),(1611,49187399129987718660769329979488239622),(1612,139103120842942),(1613,9150589481488167305336),(1614,13909236883231651323929),(1615,27808430076882417189330964),(1616,1531345379340755026),(1617,108202698242201285109932073),(1618,972894631259308180),(1619,981897982156210240),(1620,47525377332660032134062992879830302726),(1621,1531345375045763092),(1622,9150553421901131186296),(1623,15973605566),(1624,16980082861),(1625,7084252332579876970517),(1626,103366375415956),(1627,1315079681783144452),(1628,139104731586782),(1629,1139542110049312935),(1630,122058744193205),(1631,13208337187766832357414),(1632,1396146124343336982),(1633,16980344893),(1634,13208337187768711176199),(1635,1261054627659587589),(1636,1139516820879220884),(1637,207259619721224),(1638,544992731194376200),(1639,1396220891536703526),(1640,11732683208822041722910),(1641,127558852673712),(1642,1387199398966370354),(1643,101552757571491347288137769),(1644,1139516820879220900),(1645,106115490046128),(1646,139102986404019),(1647,990891432146198592),(1648,15503966398),(1649,8781695141208057897161),(1650,1747425245675167748),(1651,85836131535096576324304908),(1652,99135754491495030974652441),(1653,108312969494662),(1654,1261048030589820948),(1655,89464347758918367367462917),(1656,137454457438398),(1657,968378385771700374),(1658,8523395679932774531204),(1659,103366643851433),(1660,24093073512),(1661,16980025517),(1662,12618000836216192884758),(1663,70730204196258027646017668),(1664,9076843046387410460847),(1665,981902380337037398),(1666,65289853509026811628535944),(1667,4464580491881843695638),(1668,10921224649951181832200),(1669,67797524066767954539052582949081333764),(1670,1108014166093340844),(1671,89464348038150891455676424),(1672,127007351972016),(1673,56494056013017053014136944502079799300),(1674,5030428807029197617494281119014932),(1675,8523368657784785150088),(1676,1117012568382709880),(1677,4990042282019735149658621567631494),(1678,1139538264241643693),(1679,9335178529859219923118),(1680,12101951378659562012680),(1681,215421516141055859897210675204),(1682,9261373541367982907558),(1683,2941239),(1684,1108007565869285535),(1685,74357571982429223587668125),(1686,1878047779361161236),(1687,257511175503594342411764285448),(1688,2398324448454548594696),(1689,128655813984433),(1690,16778715295),(1691,1139539361538760885),(1692,138000857333908),(1693,15973466271),(1694,118211594469526),(1695,9076798001593969074199),(1696,139102651064516),(1697,20871848040),(1698,8560262142083443769477),(1699,7969952822025031950483),(1700,8191327264457543311495),(1701,137455463833759),(1702,74357719610448650104463505),(1703,137455463809199),(1704,137455463686303),(1705,16712007896),(1706,7895918079571503816727),(1707,12544348966810663755801),(1708,9076798003793396162710),(1709,4706088535477877643381044008779910),(1710,1040435979809603750),(1711,13208337187768711651407),(1712,9076653868811560542377),(1713,1076486768202145926),(1714,16711868569),(1715,1139541563313414316),(1716,16980345051),(1717,1134999473194803240),(1718,14020088505352483135548),(1719,16712007833),(1720,128658364178609),(1721,127557309145264),(1722,74356907723996135383269511),(1723,139102986404013),(1724,7785431306752970793092),(1725,2072764),(1726,16980123829),(1727,12617996332616766644255),(1728,1040451924943102153),(1729,1044942877837525140),(1730,135805256892580),(1731,137455463809119),(1732,103366241132692),(1733,127558516908205),(1734,129757943226532),(1735,117110136520837),(1736,11806208975238779445265),(1737,12618036868861838041110),(1738,74357424264358147099312296),(1740,10810269458237556883522),(1741,12654934865557425012774),(1742,990910679573217349),(1743,972894631594926276),(1744,12617982821817683009561),(1745,99517748977797),(1746,106115020243117),(1747,2040021),(1748,1035925232349929606),(1749,15200585535083281694728),(1750,129757942980784),(1751,708130115659372115451963482134),(1752,16711999671),(1753,102765373190334010310172754),(1754,100617462063261),(1755,999920078052516041),(1756,164713947622700627054478782081040935804953),(1757,118211795820692),(1758,12617964804669589348377),(1759,139102650900663),(1760,3088695),(1761,990910679573217413),(1762,1535760461839351828),(1763,15503966419),(1764,238045945315348),(1765,8560307171481238175876),(1766,137454457176223),(1767,1261037034668236822),(1768,14899724463),(1769,990909030104211609),(1770,16712007895),(1771,8560239617486827618436),(1772,8560140525649903517832),(1773,8560329682331811217544),(1774,122060556394697),(1775,27649843304),(1776,23019331688),(1777,1072132547803592818863674662937),(1778,127556839121065),(1779,2072733),(1780,93091900179186579986096153),(1781,9076843046387410657481),(1782,70126036420845093461983364),(1783,1695934),(1784,1044962122311262409),(1785,103366241099924),(1786,16779108574),(1787,591805464962424588981524570308),(1788,2072796),(1789,139104999932077),(1790,1022438075987951764),(1791,1071984270166999238),(1792,127558852591782),(1793,99517749076116),(1794,11363577191111095369757),(1795,16980123821),(1796,1035927428419862556),(1797,1108007566406049942),(1798,135801834119316),(1799,1139529467276443844),(1800,139104060186781),(1802,53803323994527478711566364),(1803,1261048029516054545),(1804,1040432131183288470),(1805,1387141674270367764),(1806,1130525566757953671),(1807,8560262141533687939208),(1808,206716306792489),(1809,959366238378950809),(1810,1261055726500126728),(1811,887308094182588581),(1812,99517749075989),(1813,1139514621720789020),(1814,139104194715838),(1815,127006882062505),(1816,15089819494550180372486),(1817,981897982155882520),(1818,15237433991081979469849),(1819,9335178529861501706414),(1820,120411020517574),(1821,815249400700018821),(1822,118210789040281),(1823,13909236889828251287559),(1824,16980435134),(1825,74357719601440899416244374),(1826,18858582120),(1827,544992731194376212),(1828,22885113960),(1829,16711606441),(1830,9076667379610442653865),(1831,19948899517284195091136516),(1832,8633900484745627877524),(1833,4464580490782197825556),(1834,3468379745757912309780),(1835,1139541563179376841),(1836,11474370266987869519910),(1837,262470492037476332790507159556),(1838,4464580470438883541014),(1839,8560104494653659848837),(1840,869295345141883030),(1841,113945317250806005604073494),(1842,93698872323617310477033496),(1843,999917878961954963),(1844,124836348752399673659392018),(1845,1067469673342738564),(1846,139102181204144),(1847,1044931881915957381),(1848,7822122094977765023765),(1849,954848886466486293),(1850,549710667369995835210221011076),(1851,6247145584145743035067464222392326),(1852,1062977068563013765),(1853,245138425051357206955090681877),(1854,3468379745756301697044),(1855,8560329705974398263431),(1856,163423802254450953630540414980),(1857,17614096571487847391846150224063021060),(1858,462804790350073675779050220645598882185245),(1859,11437373172956055117849),(1860,89464348038150891925479432),(1861,906280311455140562511805661222),(1862,15237474523479968129046),(1863,963883583378350217),(1864,1108016365720846502),(1865,32040297801484556246286402),(1866,1391641423861981206),(1867,66796951954847347794690068),(1868,11437445230550093045801),(1869,71335183601388607151308932),(1870,1328598175166021636),(1871,93695551328666361425813529),(1872,137454927274174),(1873,15237433991081509568537),(1874,954875284611965077),(1875,15089756444154457636868),(1876,8707908162161353261224),(1877,12617996332616565317651),(1878,1387199398966370324),(1879,815249400095998013),(1880,15384967400829514850329),(1881,10404369016175280226331),(1882,99515735515187),(1883,1139529467410686085),(1884,74357129233564150579642518),(1885,15237452008780970213426),(1886,307041169708493860410606764060),(1887,513166414500880521990613024570865698897924),(1888,1044945627757707400),(1889,139104194715870),(1890,16980435166),(1891,139103724880055),(1892,12839492372788234780700),(1893,15503646879),(1894,1801492083790954526),(1895,6678423998692394975260),(1897,1139516263136411678),(1898,626464157476630468185081511990),(1899,6004321182859828938078344638955526),(1900,995408780232728640),(1901,626461740068109465145184551058),(1902,1139510773430009884),(1903,105557411479580),(1904,89464347894028006462652423),(1905,6937316976387409642879596074573831),(1906,1000343805319901705229530447876),(1908,402943177485957363023024755741180993519620),(1910,8296238419832624837505483630772230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612836,get4 s2612836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16640f8849f0bd1 0x1d7443e8129015e 0x4b43c180ef01be 0x98c175850083e3) (w 0x12946748edf07ca 0x153409480b90eb2 0x1d943e3885b102a 0xc8c097812d0eba)) (q (w 0x21f409485e8902b 0x127c250812d0eba 0x146c0f88537102a 0x22e43ef8827115e) (w 0x22dc42388b11526 0x3bc07580af0e0e 0x7c63c1816301be 0x4bc08f81f51d9d))) (q (q (w 0x1e0c07581f10806 0x248c0f1893e83e3 0x1e0c075812903e2 0x1da465b8ee283e3) (w 0x3b8a40ac7c91382 0x39a43e280070422 0x17a2491ca2d04fe 0x24fe2a984e70b32)) (q (w 0x29e440a8883015e 0x1e0c07780df03e2 0x22e43ef88af145a 0x270628d83230e0e) (w 0x27126cbc753137d 0x23ca709c921133e 0x37e44998ed183e6 0x3b9e42888a89dc7)))) (q (q (q (w 0x16ec712806f1dc5 0x3ac3d489230956 0x3bc06f8a79102a 0x22e43ef88af145a) (w 0x16cc28d83230e0e 0x3bae2dd84aa9dc7 0x3bbe2d989bf1c26 0x2de403a8e9f1079)) (q (w 0x3b8c7778e2507aa 0x1ea440585991382 0x2bc2a984e701d6 0x37c0f88a79102a) (w 0x22bc516878301de 0xc8c38388b90fbe 0x1f1c77449c18a36 0x2de63ae87650f9a))) (q (q (w 0x342c03a844b089a 0x3b7a771c5e90942 0x3b8a777c78301d6 0x139c4588a931246) (w 0x29e440a88830aa6 0x22bc51680ef01be 0x146c38388b90fbe 0x98c104833a9247)) (q (w 0x22a4183830f05be 0x112c22682010eca 0x12842cf8d0b00ea 0x3bbc49185e90952) (w 0x2bc2a984e701b2 0x7c453c88151106 0x28b43c180ef01be 0xc8c45c87df115e))))) (q (q (q (q (w 0x146c38388b11526 0x3a2465b825e9247 0x1d9441e87c70462 0x1bc0f988e09dc7) (w 0x1fda777c921199a 0x19a47604ef18336 0x268c77889f09de7 0x109422287531de6)) (q (w 0x22c4549853700ba 0x146c4578a2d0aa6 0x22e43d48e2500ea 0x8c46064ef58e0e) (w 0x1d4031883d1dea 0x27044918eef1c4a 0x178c45c87a91016 0x1e0c06f80ef01d6))) (q (q (w 0x7c42a984e714f2 0x146c38388af145a 0x220c49f4923815e 0x3bc06f8a79102a) (w 0x22e43ef88af145a 0x24fe28d83230e0e 0x139c21584a10bd1 0x205444188330aa6)) (q (w 0x1f7c4578a2d14f2 0x2a4c29b83231172 0x270628d87071162 0x2704777c07502d9) (w 0x3bc06f87a9127e 0x26c249fc7071172 0x1b5474549c194ee 0x8c474f834d07b6)))) (q (q (q (w 0x32dc1304db99b72 0x32f448f4e8b84be 0x22444058db903ea 0x28b453c8815114a) (w 0xc8c45c87df115e 0x24fc777851b0e0e 0x139c07585e30f52 0x28b407780df0aa6)) (q (w 0x146c38388b9115e 0x24fe76e89b0902b 0x1e0c0f888151245 0x11d43ac40af815e) (w 0x1e0e0b781f1803a 0x341c2a78125025a 0x28b445c87a912e6 0x14e429d84c7115e))) (q (q (w 0x1c1c4588a930a36 0x78c49b4815815e 0x36e60578b911247 0x139c00e84751655) (w 0x2612777c55302d6 0x36e448d8bc9142e 0x1674777812f12de 0x25cc5c88937102a)) (q (w 0x28b445c87a912fe 0x14e429d84c7115e 0x1c1c4588a930a36 0x16747774815815e) (w 0x14e429d84c7143a 0x78449b4db98a36 0x285c6b54ef58252 0x1d4c2e04d6b92de)))))) (q (q (q (q (q (w 0x25c46b589369def 0x246c09781291dea 0x35ae057881501d6 0x3bd6273875d1691) (w 0x17423a8ef312ed 0x1ea421289231c4a 0x2054075891b1172 0x28b46b58553088a)) (q (w 0x2bc28d8707115e 0x1f8c4398ef69de7 0x154c273897f12e6 0x3bde2cc8971145a) (w 0x3bdc2dd899f1309 0x2a4c77985370b66 0x2054075891b1162 0x22bc5168d6b143a))) (q (q (w 0x7d4057851b0e0e 0x2bc40a80eb1236 0x20565478938815f 0x266a4cfc68f18c1) (w 0x35ae4c38939142e 0x1e0e45c87a90f05 0x105c683812d024a 0x131c4578a2d0a9e)) (q (w 0x2a4c28d85390a76 0x35aa779c7071162 0x3c44c48ef78ea6 0x341c094812f1de6) (w 0x4444e4ef9815e 0x352c37388a69df7 0x24e474582270dfa 0x3bcc0788163130e)))) (q (q (q (w 0x22e43ef87650f8e 0x4b4092812f023e 0x153c20b8d070252 0x1c1c4578a2d0a36) (w 0x22e43d48ef9198e 0x3bba0b1c0af0e0e 0x1a2451689970172 0xc3445440b9882a)) (q (w 0x36e40f886810cfe 0x1d62777c55302d6 0x1054344812519da 0x1a2451680b91dde) (w 0x14ec26384150b3a 0x22e43d4851b0a72 0x211c45788b11526 0x58c0578707116e))) (q (q (w 0x58e3b283128173 0x1c74777ca5f0e79 0x3c459d899b0bb2 0x2bc07889890ea6) (w 0x3c77d4ef38172 0x7d459d4ef98016 0x2bc05c8ef31df7 0x1f3431b8ed68173)) (q (w 0xaec3cf878d09d6 0x2e2779c25f04c6 0x1c1c45c87a9198e 0xc1c1cb89608173) (w 0x25bc50b8a8f130a 0x24dc6dc811f025e 0x22e43d489711722 0x25fc4b988af145a))))) (q (q (q (q (w 0x2a4c05c896d01e2 0x331e05787071162 0x4a477ec1eb126d 0x22e43d48cc71b72) (w 0x25fc4b988af145a 0x2a4c05c896d01e2 0x2be05787071162 0x23da4b9c1331509)) (q (w 0x30ea663c8ff142e 0x66c4e2899d14fe 0x3c060cd8c3a9dff 0x198c781c5110925) (w 0x124c33189489e0b 0x3c1e2c7851103ca 0x7ac47b4f09936e 0x30f447f8d7f1e17))) (q (q (w 0x3ba2787c8fd1e1b 0x1f8c42787bf0f9e 0x3c4e6fc89149e23 0x4d47744f158b66) (w 0x12ac3e487d50ed2 0x14e43a98f149e2f 0x146c38388b11526 0x3c5478689009e2b)) (q (w 0x28b4683811f11fa 0x1d62786c707115e 0x414580497392e6 0x22a41a28e8a9603) (w 0x1d9410087c71e2b 0x2c044ce81350ed2 0x146c2cd85b71242 0x11d42258f171312)))) (q (q (q (w 0x131c4e28973088e 0x1f547744973808e 0x1f5610182010f7e 0x245a580cd7f1509) (w 0x29ac1df8f1783ca 0x16cc2288b2b0b6e 0xa0464b4f19898e 0x22a4175871b07ca)) (q (w 0x3ba40c784a500ee 0x31428d8f1908aa 0x4cc5888d6b1062 0x41c0238759026a) (w 0x20ac41487cb1026 0x10ac419877d0f92 0x166c7884281898e 0x2de406287d51152))) (q (q (w 0x1f1c2cd8f1487cb 0x1da43b284ab0402 0x11d422583e5026a 0x146c4b98281088e) (w 0xa0602384c7020e 0x262454281391dfd 0x2bb449f43e5823e 0x1df66fc899a8e37)) (q (w 0x16dc45483070e35 0xf440ec471b8b36 0x170409e80ad0302 0x1e7c439879b0f0e) (w 0x41c3f1884f0956 0x18d47768200815b 0x5fc0ec478784be 0x1d9c2e0813d07a2))))))) (q (q (q (q (q (q (w 0x1f343e988350f1a 0x2b427484511dae 0x47c28d87870e36 0x97c11382bb008e) (w 0x2b613182e505d6 0x8c46fc8f0713e1 0xf943be80ad1afe 0x10a400e802504be)) (q (w 0x209c68382810006 0x16cc45c87bd0fbe 0x153c22284c7084a 0x146c38388af145a) (w 0x41418a8e50815b 0x66c4c48ecf133a 0xf9608f87530503 0x8c43ac802504bd))) (q (q (w 0x3c2238dc1f10896 0x111c72d4787888a 0x1d4c3c3478d8852 0x35fc09a871b0f1a) (w 0x2b45dd85b507ca 0x109445c87df020e 0x2a4c29c853b098e 0x28b42a780471162)) (q (w 0x341c28d8707115e 0x3b3a056c0af1e1a 0x24721f2c40303de 0x2b21f2c3e503ea) (w 0x2b60578f0d03f6 0x1e1e6fc87531429 0x22c454985390b66 0x26fa3cdc51b0e0e)))) (q (q (q (w 0x243c3cd87cb83f6 0x1e7a056c0af015a 0x22a23cdc451045a 0x35f448a481386ce) (w 0xfb41ad483591fa 0x25ce0cd8c2c927f 0xa52324c24d0c91 0x66c1ad83e707d6)) (q (w 0x87c4b98c02985b 0x16f472d4c979682 0x33ba6bec0f30b6e 0x841314cef8032) (w 0x846844e518032 0xc545098aed0032 0x16cc77f899d0b7e 0x22e43ef8d07023e))) (q (q (w 0x28b44808b010e0e 0x2bb2580c707115e 0x3bb676e8d09862a 0x1d4c783cd091361) (w 0x97c1138eed1e13 0x47c50980190042 0x1c1c45c87df1a0e 0x98405d80769ddb)) (q (w 0xf5c1e8823d05be 0x13a4223845103b2 0x1f347348d7d09c2 0x1d743b280070ef6) (w 0x3cc0d581a70f32 0x1f7c06081071dda 0x11c45c87890f7a 0x1c1c4578a2d0a9e))))) (q (q (q (q (w 0x23520d5cd070a36 0x254211ec8f503e6 0x19fc45443d183ca 0x7bc78b477b8d02) (w 0xbac776c23d11ab 0x22e43ef8a131ca2 0x22bc51681ab1afe 0x7e446b4f0d8e0e)) (q (w 0x16cc6fc4f1183ca 0x35f422882009e2b 0xd0c428877b1152 0x6b428d8409079e) (w 0x1d943b485bf0b6e 0x6b602380c101e6 0x3c541a1c3d11229 0x6ac6bf8f0d0b7e))) (q (q (w 0x28b405680af1602 0x24520d5c707115e 0x109c25543d183f6 0x33240fd88fe90a3) (w 0x3c6617087e49e2f 0x3c6e105829b0665 0x248214ec29d04c5 0x3c7e07a8f1d83de)) (q (w 0x2de2790ce7b1151 0x19a459f4f238046 0x3c96316862f0c3a 0x163c28886690925) (w 0x3ca657088fc9e4f 0x3cae23a844b1dad 0xe92796c0bb18f9 0x1f3c76b4f2f8b6e)))) (q (q (q (w 0x1e6e12f87e50f36 0x37fa4cfc425133d 0x3cc632c86a90c3a 0x1e342da899f141e) (w 0x16cc10487590896 0x1d624cfc445098e 0x1d743e6899f1e56 0x131c45c87df020e)) (q (w 0x22c454985390a76 0x22bc516854f008e 0x267e683851b0e0e 0xe143998a6b0685) (w 0x16cc1868133065e 0x1e6c4078f2e9e67 0x3c6c15d84070f16 0x97c131830b0e66))) (q (q (w 0x83400e83310666 0x11c2638107133e 0x22bc516854f1e66 0x22c454985390a76) (w 0x22e43ef87730a36 0x26fa407cd070e0e 0x1bf4183893f0f0e 0x22bc40789ab0ef6)) (q (w 0x14e42d98d07023e 0x146c38388b11526 0x20bc223842a8f0f 0x170443988790fc6) (w 0x112c749480f898e 0x1144101482f888e 0x20bc2158b2b1056 0x131c407872f1152)))))) (q (q (q (q (q (w 0x20bc3f78ee6927f 0x1e1c056499f888e 0xf5c2044787815e 0x1d943af82df0fca) (w 0x7bc49943d7820e 0x3d46fc89151d27 0x3c6e3a98ee78b66 0x39ec454872b0ea9)) (q (w 0x3cbe19488d30a36 0x2f4c4548451031d 0x3cce28d85bb0e56 0x267279ac6fd06c1) (w 0x359a79bc91f0772 0x66c42f4d678336 0x3cce799875490bf 0x2a4c45783291e5e))) (q (q (w 0x3943b287071162 0x41c71888d301ee 0x16ec2da884e9e73 0x1d7c22387551e77) (w 0x39407b8e3111a6 0x26dc5508c429e7b 0x123c1f68901137a 0xb9c78c448f8dfa)) (q (w 0x89c60a89a89887 0x31f4621825d091e 0x2f4c2288ed700ba 0xc2c19387550b76) (w 0x11144588a930a36 0x1f3471888d30ebe 0x3cf407280f70eba 0x1c1c45c87df1e72)))) (q (q (q (w 0x22bc79e8f33020e 0x1d9438388b11526 0x38c446980f701ca 0x7b44df448f820e) (w 0x3056487892f17a7 0x47c07a8f1b091e 0x1bf4609448f808e 0x304e3a989b1141e)) (q (w 0x18b430e8b211259 0x3c660cd868f1806 0xae41138c13084a 0x1c6416f87e504c2) (w 0x109c42788a90e26 0x111c22584751cf6 0x1f7c45780f50a36 0x82422287071172))) (q (q (w 0x249a609c3290416 0x19a43174f1b8bb2 0x37e478d8f398d1e 0x3c9c4f84f3d8412) (w 0x3d46098f3d122a 0x3943b2875f088a 0x1094083804701ee 0x22c4549848f0a6e)) (q (w 0x304e3a9851b0e0e 0xc9c16f878f07ad 0xf5e08387650616 0x101c1c983870965) (w 0x132c41e83d7065a 0x3cac3ac849f0992 0x1dcc3ef88271826 0x1d743e687991172))))) (q (q (q (q (w 0x41c07280f7008e 0x22c4549848f0a6e 0x28521ebc51b0e0e 0x3d41eb892f1bce) (w 0x22bc516854f0ea6 0xf5e28d87071a0e 0x213c45487150ea9 0x146c2238e7b084e)) (q (w 0xb1c16444b38652 0x1b343f282330c72 0x1ef43aa87350e2e 0x1e6444888c71172) (w 0x13242508c150ebe 0x14dc3ac849f107a 0x341c02388b11526 0x22bc516854f020e))) (q (q (w 0x12cc164c51b0e0e 0x3943af820b0656 0x11c71888d301ee 0x153c2478537020e) (w 0x2a4c68388af145a 0x305428d87071162 0x8ca3c7c0f507ae 0x20f460a82c9071e)) (q (w 0x2a4c29b8759093e 0x41c68380471162 0x1c1c4578a2d0a9e 0xa92609c7550a36) (w 0x132412e8c13073e 0x1f3479587590996 0x11c45c87df0eba 0x341c4578a2d0a9e)))) (q (q (q (w 0x22c45498537020e 0xa963aa851b0e0e 0xe3c12f8c4318f9 0x30543af82c91826) (w 0x41c3ae87cd1e56 0x11c4588a930a6e 0x22bc516854f1a0e 0x1c1c45c87df0a36)) (q (w 0x32a2164c2a50eaa 0x9ec173818507ba 0x1ef415282c904fa 0x1eac3c288170f32) (w 0x1d64250849f0ebe 0x1f7c3ae87cd1e56 0x28b42a780471172 0x2a4c29b8d07115e))) (q (q (w 0x41c28d87071162 0x11c71888d30f1e 0x123c08380e501ee 0x341c4578a2d0a9e) (w 0x3d41eb851b0e0e 0xaec63e825e854b 0x41c3af87e51886 0x1e1c05782a48593)) (q (w 0x16cc0d5877c854b 0x10240e381b28357 0x84465b83990542 0xe641c48232838f) (w 0x31f405d81cd0812 0x736083826304ba 0x101c16f817f0365 0x130c265883d039a)))))))) (q (q (q (q (q (q (q (w 0x71c7958759093e 0x1c3e687c71cd2 0x3a043cc875d0eca 0x41c0d585370046) (w 0x1d4c20182a5015e 0x1f7c41387870182 0x2a4c45c87890f6e 0x28b42a780471162)) (q (w 0x341c28d8707115e 0x35f427481d8838f 0x3c9c4db41a7834e 0x217c1ab41cd9202) (w 0x23fc79389a283b3 0x18e411381d905cf 0x1d6424f883d0d4e 0x1cd436687151d0a))) (q (q (w 0x234c45284450eaa 0x14dc21281070ed2 0x11d479141d98a36 0x69c0ec43898896) (w 0x9ec14f82a307ba 0x39a4108829704fa 0x1d9400388170f8e 0x8474087990ebe)) (q (w 0x1ef4060811f020e 0x22c44638a931172 0x28b42a780471122 0x341c28d8707115e) (w 0xf5e5808988834f 0x28b408f83e51e1d 0xf5c6838707115e 0xf4478b8ae087bb)))) (q (q (q (w 0xf5c1ee85bf106a 0x234c3aa43dd81b2 0x14dc01183e58ed2 0x11c4588a9307ba) (w 0x22bc516854f020e 0x341c060851b0e0e 0xe8c1c887e4891f 0x8b405d81c50366)) (q (w 0x1d7c131825d18fa 0xe4439a41c5820e 0xe8c0ec43918e2e 0x41c3af87e5052e) (w 0x9ec16441d98722 0x123c0e2839103b2 0x130c26484cb107a 0x1c3ac8e69093e))) (q (q (w 0x8c1c48e810f32 0x41c0d383dd0a6e 0x1edc3ef80c1023e 0x231c54988b90f12) (w 0x153c02388911162 0x146c38388af145a 0x2a8478241a79a0e 0x71648089b7137a)) (q (w 0xa943c380af034d 0x127c76441a7838e 0x7667968260838f 0x41c11982c904b9) (w 0x76608381d8854b 0x131c3c6818f1d75 0xc243bd85390a76 0x12121eec44b0a36))))) (q (q (q (q (w 0x1314247cb1d04ae 0x166c42685c1079e 0xc2428d8e7b1152 0x1f92274c53510f6) (w 0xe1c3c2c25d0452 0xc2419684070726 0x8a416282ca8f0f 0x1c6405f82df07a6)) (q (w 0x14dc45484270f1a 0x1a941ee84e91cf6 0x2a4c40584470896 0x1dec45b88471162) (w 0x22943b2851b115e 0x22e43b98e050ed2 0xb1610583090e0e 0x14e429d84c70eb1))) (q (q (w 0x1a96118880089d3 0x1e3e24f81c71a25 0xb1427486a5107a 0x1d4c70287870416) (w 0x22e43b987df1016 0xc243bd88b11526 0x1d7c28d8707115e 0x2132162c76910f6)) (q (w 0x20062cd878786ce 0x3cec797832d1e42 0x22e43b980af020e 0x1c1c45783090ef6) (w 0x1f9240bc4470a36 0x22a4114829b06ce 0x63c12f8263065a 0x205c29b84750966)))) (q (q (q (w 0x1dcc3ef844b07ba 0x1dec4588a931172 0x146c38388af0612 0x1da446987650ebe) (w 0x12ce0578107058a 0x66c48a8c4914d5 0xc243bd8f32902f 0x1da44698765115e)) (q (w 0x22c454984b3058a 0x146c05781070e0e 0x2c0639d862c9543 0x2fa609c10707c9) (w 0x1b3438b8639058e 0x8c474c8c130e6a 0x1d6424f84c9107a 0x82c1958aa10a6e))) (q (q (w 0x1dec44888c71016 0x13a416288af0612 0x22e44588a930966 0x41c09a813b0e0e) (w 0x63a550c51b015e 0xe3c1cf88a9054a 0xc243bd83e50e5a 0x2a8419681070eca)) (q (w 0x2bc08382c50966 0x1dcc3ef813b026a 0x1c1c45783091172 0x83455942c58a36) (w 0xb7c3c243e581ee 0xc241968393070e 0x12ce12b8b1c870f 0x2134262836b091d)))))) (q (q (q (q (q (w 0x21ec29a859b0b82 0xaf4130448f81ea 0x1c6405f8229163a 0x14dc23a84270956) (w 0xc2428d820b091e 0x11d4131448f888e 0x20041d285370536 0x146c247832d06ce)) (q (w 0x14da14dc0f50612 0xa6c79d871510a2 0xc243bd8e7b1152 0xa6e22388110a36) (w 0xd9e3b4887b0f1d 0x22e43b983e50589 0x37e44a842c58e0e 0x2c5c0c68948874b))) (q (q (w 0x3c9458086dd0c3a 0x6360cd8c030d1e 0x9841a384090ea9 0xa7c6be853708ea) (w 0x146c1088cb704fe 0x2a4c45c87df104e 0x1da446987071162 0x4d43b284470f8e)) (q (w 0x1dec6be427f8276 0x97423a83450a6e 0xdbc454448f84c6 0x97c04983450366) (w 0x6ac29b8475084e 0x4e4201840705d6 0x1d7c3d587810f6e 0x123c2258765031e)))) (q (q (q (w 0x2b4509844704fe 0x2a4c516854f058a 0x4ec45c87df1162 0x341c38388af026a) (w 0x146c0578107034e 0x4ec3b488d30eaa 0x41c0d38d07026a 0xb943aa436f815e)) (q (w 0x1f7c13f848f06de 0x284c4588a931172 0x1da446982c5015a 0x4d405781070276) (w 0x28b42a784471a0e 0x146c0d38707115e 0x22a438a8e8484ff 0x11d474583450ef6))) (q (q (w 0x63c13f85bf0a6e 0x22c454988b90fbe 0x1f1c16280ad1426 0x2bc08381350eca) (w 0x153c2258d070276 0x69c38388af145a 0x6b43aa427f8a36 0x20f424f87590a6e)) (q (w 0x146c108825d0462 0x1d943e3876911a6 0x6ca1b7c13b026a 0x14dc3ac84a1030e) (w 0x4e4457851b035a 0x2a4c45c87b7104e 0x1d7c3d587071162 0x1d54083813b026a))))) (q (q (q (q (w 0x1da4469829f0542 0xdbc13e81350276 0x146c516854f1426 0x209c3ef88b11526) (w 0x341c38388af1172 0x213445441ad820e 0xd1441e818f094a 0x9f40d6825d0462)) (q (w 0x22e43ef882706de 0x28b42a788b11526 0x284c28d8707115e 0x41c09a87650ed2) (w 0x1d520d6cd070276 0x100c0d5436f85d6 0x22bc516854f058a 0x69c683851b0e0e))) (q (q (w 0xf5c0fd88348357 0x127c3ac85370356 0x6b41b78c7d1dc6 0x22c454988b90fbe) (w 0x28b42a782c5015a 0x234c28d8707115e 0x2bc08381350ed2 0x9fc0d38d070276)) (q (w 0x1cd435382928357 0x974108829f04f6 0xe441188c7d1886 0x128c264883d1dc6) (w 0x16fc29b8759093e 0x2a4c45c87df0356 0x284c44888b1118e 0x28b42a782c5015a)))) (q (q (q (w 0x1d7c28d8707115e 0x1d943e38769114a 0x4ec0578107026a 0x6ae13f81a71a0e) (w 0x6ca0d6ccdf132d 0xc3c4ed834906d2 0x3b8c1188c7d1886 0x1d6424f84cb107a)) (q (w 0x6ce083875f0a6a 0x8f413dc1e51271 0x3c3a11ec2eb1e1a 0x2bc11e83d703f6) (w 0x39440798139023e 0x8c29b88b90fbe 0x153c16280ad0356 0x2a4c68388af145a))) (q (q (w 0x146c0d387071162 0x69e6fc89c4815b 0xc344cf8813065d 0x6ae28d882f0f1a) (w 0x8f63be8ac1034d 0x364213fcecf1239 0x315445e88f303a2 0x24540f781f903ca)) (q (w 0x11340d542939e2a 0x285448a8f2713e2 0xa4c2a984451e2a 0x22e43b98827020e) (w 0x131c2ce88af145a 0x146c29d84250a72 0x6ae38388b11526 0x29ac1c28ead18c1))))))) (q (q (q (q (q (q (w 0x176449742938d1e 0x3c6c1048f38858b 0x12ac1858427065a 0x10243b4876505be) (w 0x39407b81d1026e 0x179c07a82c5084a 0x11343c641d18bca 0xdcc3da4369884e)) (q (w 0xab436e8c57161e 0x1a3c3348f390c4e 0xdbe0cd871d1806 0x17940e883690aa5) (w 0x3d416280e50a36 0x1ac431b8f1883a3 0x18b436386190d46 0x120c16e820909fa))) (q (q (w 0x11401e826104be 0x1c74083854d0f32 0xca479543d78d1e 0x167c3ae88a90f9a) (w 0x154c1b48e7b089a 0xdbc78d81d107ae 0x41c28d8c03070a 0x3dc4488a2d0bc6)) (q (w 0xb14212871d01ca 0x3c5429b8df901ea 0x4dc71841d18a36 0x109c1b484ab0aa6) (w 0x179c2f280e50a36 0x245407a8e92858b 0x1f7c41381d107af 0x22c454988b90ee6)))) (q (q (q (w 0x1c1c45b8847115e 0x6ae05780ad0356 0x154c0e8c0411dc1 0x17942558e31026e) (w 0x2522203c51b0bce 0x97a247c93b1d8e 0x7442a98045007a 0xa4c1e889c483a3)) (q (w 0x14e429d85b3084a 0x1bf479b43d18a36 0xf8c3478c871546 0xdbc78d44c59da6) (w 0x41c26282c51bf2 0x109407a8c150bc6 0x3b9c29b44c587ae 0x28b41e8851b098a))) (q (q (w 0x13160fa88f487a3 0x6ac1e8459b9202 0x22e43b980ad015e 0x1c1c45788b11526) (w 0xf461f68c868357 0x4dc2a947158dfa 0x1cb63e5890e8e33 0x1d564ce89cd1279)) (q (w 0xcca3c2c0670905 0x1da23c7c20b073a 0x1e642a947b5861a 0x4d43ad47cb8bce) (w 0x170440788730aa6 0x4d43bb4801898e 0x13ac31e818e9023 0xf7425582291152))))) (q (q (q (q (w 0x13a43b480bf1096 0x6a440880070eca 0x224440588b7071a 0x38fc457877b07ca) (w 0x131c184832f0b3a 0x2a4c28d85390a76 0x1dcc559820b1162 0x167440087071172)) (q (w 0x22c454985390a76 0x22e43b983e5145a 0xc2471f88af0ef6 0x120a1c6c51b0e0e) (w 0x138c1b383cf0966 0x220c2f4884d09ce 0x1a9410088a90b3e 0x202c49283870416))) (q (q (w 0x211c4588a930fbe 0x3d4457877b116e 0x3943af87651c62 0x146c1848e3f071a) (w 0x22e43b983e5020e 0x8c441e43878e0e 0xb142a9834d07bb 0xc2428d81390bce)) (q (w 0xb1c35344b381ca 0x63c1188e990c7a 0x167c68588a91cf6 0x1dec44884a50942) (w 0xb1e452851b0612 0x2132252cf111201 0x18f410088a906d6 0xdae1848891163a)))) (q (q (q (w 0x80419687871151 0x120c1b5823104ae 0x139c27184eb06ce 0xd9e44183090bd2) (w 0x1d9471880f5058e 0xc243bd84b301ca 0xdae0838a2d0a36 0x154c1a6829b07b9)) (q (w 0x28b428d83670272 0x1d7c71880f50612 0x14dc2cc81c701ca 0x1f7c405838706d6) (w 0x22dc42388b11526 0x38c443d80f5115e 0x1dcc1f280ad071a 0x1c1c1848e3f1172))) (q (q (w 0x2bc08381ab0a36 0xa6e3548ea08357 0x1be43a085d91259 0x12aa1b3c71d0e96) (w 0x1da460a878d0f96 0x41c28d830d0eb2 0x21f409985e886d7 0xe1e25587e70ed2)) (q (w 0x10ac31e82570905 0x22bc44888330402 0xb2a1c6c8b7108e 0x18f21eec25b04ae) (w 0x10ac4158203045a 0x1fac1ef83dd0906 0x13ac2f3838d1036 0x154c1c384e309da)))))) (q (q (q (q (q (w 0xe3c397893f1152 0x1dec198832f0416 0x22dc423889106d6 0x14e42dd87531896) (w 0x28b4549853b0b3a 0x22e43b988b1115e 0xdae28d81070e0e 0x120c13082e10a01)) (q (w 0x1134033885b0456 0x8ae59587e70f3e 0x10ac4168c431dd9 0xf4022848304c2) (w 0x139c27185e70aa6 0x41c1858c150456 0x63a170c1d10416 0x120c31e842b1062))) (q (q (w 0x138c275803d008a 0x24fc11588a90aa6 0x1dec197838f0e5e 0xdac0e8820b05c2) (w 0x312c45b88471122 0x167429c85bb0ea6 0x22bc5168a930a76 0x22e43ef87731162)) (q (w 0x8ae28d81070e0e 0xaec60a879b1de5 0x98c36a830b073e 0x74198833304be) (w 0x1d4c1158001041a 0x14e429d859d0b76 0x22e43b987df020e 0x2a4c62588af1122)))) (q (q (q (w 0x8ae28d87071162 0x1d643cc8f2b0aa5 0x1cd433d84c9080e 0x1f3419386d10a6a) (w 0x146c19481d10eba 0xaee08380e501ee 0x101c79d879919f9 0x3dc28d81d10ebe)) (q (w 0xb862dd810701ca 0x14dc17087531829 0x22e43ef83290576 0x312c4578a2d118e) (w 0x146c38388b11526 0x167c45442bb8456 0x1e642a983691cf6 0x3dc5168107058a))) (q (q (w 0xc9e28d877b01ca 0x319c36e86930c59 0x1a8c3a6874707da 0x20f40e682330c72) (w 0x2402194c107088a 0x1aa4748436b9e3a 0x24b21eec6f90c3a 0x8cc1ee890d03da)) (q (w 0x1d2a0f6c107044e 0x32441efc6fd07da 0xdac0f681d91886 0x1c5c1948553039e) (w 0xcac39a87130d9a 0x1d7c2f182090416 0xb0405d41ed820e 0xb2476b825d00ee))))) (q (q (q (q (w 0xe3c1cf87e9054a 0x1d942f481ed065a 0x1d743e6875b0ef2 0x130c26484cb020e) (w 0xc9c215849f0942 0x38c441988830ea6 0x1e243b987df020e 0x224451688c71172)) (q (w 0x3dc4588a931896 0x22bc15d877b01ca 0x14d4212851b0e0e 0x1a2c31640778456) (w 0x167c45487350c32 0xb145a441ed8a36 0xa9607b8b2b0fce 0xf7c3a586f91351))) (q (q (w 0x22a4389836b07c6 0x18f4215882b0406 0x154c01e80450906 0x139c27184eb0bce) (w 0x22442f18107054a 0x146c516877b01ee 0x23fc0f7891e854b 0x1cd4389836b07be)) (q (w 0x178c0f682a50992 0x312c45b8847118e 0x82421288b11526 0x28b40e8832b0ea6) (w 0x14d403b88b90fbe 0x146c38388af0576 0x2bc05681ab0456 0x7b609e855280ef)))) (q (q (q (w 0x12ac3ce84e70bce 0x41c28d8e31000e 0x1202152c0e501ee 0x752160c44d00ce) (w 0x1c5c3cf8185057a 0x10c13081f71152 0x154c020804908a6 0x12ac3d78a2d026e)) (q (w 0x21f42f4877b020e 0x1f7c0838f3b0fce 0x22bc3bd88b90f7a 0x16ec2cc851b0e0e) (w 0x6160fd890c8087 0xdac1f1874d0d52 0x179c2a980450c7a 0x1d4c02184e709d6))) (q (q (w 0x16ec170820b054a 0x1dec03b85370b32 0x2bc11580e50576 0x22e43ef80ad0bc6) (w 0x312c4578891145a 0x1c1c4588a930356 0x1da41c640438a36 0xe1c09a84e309d6)) (q (w 0x1cbc49f88a90aa6 0x2acc2ce832f0b76 0x312c51685390a76 0x1dcc1f288b11526) (w 0x38fc457877b1172 0x1de28d87070612 0x762115c2310c79 0x2fc1148b1d057a))))))))) (q (q (q (q (q (q (q (q (w 0x1dfc184820b012a 0xcb204ac1070eb6 0x22a438b80950e5e 0x13ac23d822b0402) (w 0x3cec27384e309da 0x1f7c40585350b76 0x22dc42388910f12 0x1dec4588a931896)) (q (w 0x3943af8e31115e 0x146c1848e3f00ee 0x22e43b983e5020e 0x202c16340958e0e) (w 0xf9407287651526 0x1dc71888b90ee6 0x146c45783091c7e 0x17a215dc7071162))) (q (q (w 0x79c47642c79106 0xf343a586f90e9e 0x96c12b80bf0596 0x178c083832d0416) (w 0xc241a087731016 0x9720f3c4eb09da 0x1fa41148b1d057a 0x1c5c0f3832b073e)) (q (w 0x80425288a90e26 0x154c241822b00e6 0x139c27184eb0856 0x12cc15d82c7093e) (w 0x20cc04a85370ea6 0x1dc0728e310eca 0x202c05680af020e 0x211c4488a2d0fbe)))) (q (q (q (w 0x22c454981ab116e 0x1dec45c877307ca 0x1c1c1848e3f115e 0x3ba2021c0430a36) (w 0x1de2a98bbf08ea 0x2562158769018a 0x267448088ad15d9 0x2fdc4e089868357)) (q (w 0x6bc2e041ab8356 0xd9408387ed10f2 0xc00f831306da 0x1f1c3e9882b012a) (w 0x41c3f787e30956 0x22e43db87df145a 0x14e429d84c70b3a 0x146c38388b11526))) (q (q (w 0x743e88ed6812b 0x4f43cc879d004a 0x179c2a98637018a 0x41c04a84e709d6) (w 0x1f7c4488a2d0daa 0x22c4549853b1172 0x3b9204ac51b0e0e 0x138c3c240c58f8e)) (q (w 0x20c43f7842b09ce 0x1400081d1018a 0x14ec2ce84c7012a 0x1f7c54988470a72) (w 0x1c1c45c88b1116e 0x2bc51681070a36 0x1fda04ac043015a 0x28544d5819b0bc6))))) (q (q (q (q (w 0x4f602180ad132e 0x25609e80951bbd 0x4ce0be81330eed 0xb9416f818119cd) (w 0x3b5c12f8263045a 0x1da4012801d003e 0x1f4c43e85e90266 0x1fbc3f384ab1d7a)) (q (w 0x37e4588401f898e 0x16cc083801f0bce 0x1f7c45b8043015e 0x22bc3bd88b90f6e) (w 0x14ec056859d012a 0x1c1c4588a930a72 0x1c642f4401f8a36 0x1f9c595887d089a))) (q (q (w 0x20c43e3413d8002 0x1142418e8b0856 0x139c2718553007a 0x1142a941e78002) (w 0x1f1c22680671d16 0x40f387ef1656 0x261c1e8898884af 0xc54560899c84b7)) (q (w 0x96e37386e104b6 0x96c4cd83151361 0x7412f82270356 0x4cc3b48015004a) (w 0x21f42f181070bd2 0x16cc3f384ab1d7a 0x14e42638257003e 0x22c4549853b0b3a)))) (q (q (q (w 0x2543bd88b7108e 0x22e43ef88af145a 0x41c05680430e0e 0x2c4200ac51b015e) (w 0x542f38d6b1daa 0x16cc2638257003e 0x211c29c853b0b3a 0x1f7c5498a2d0ef6)) (q (w 0x22e445888af116e 0x2bc083851b0e0e 0x5604a8043015a 0x27e200fc5b30ef9) (w 0x4dc65b855308a6 0x3cc6be81d10582 0x3af43e3883701c6 0x14d428d87ef0fce))) (q (q (w 0x5040a48886812b 0xc545d38b591876 0x66c4cd89151362 0x17542d78ef88357) (w 0x96e0cd877d0b8a 0x396a15dc9870dfa 0xaf62f285e704ae 0xb060cd87f71355)) (q (w 0x3043e387d300ed 0x31b412b8b2b00ef 0x17942f38023057a 0xb267788edc858f) (w 0xb2e778836f1345 0xb2a170c4f70d81 0x146c16082c7084e 0x3640d585e3020e)))))) (q (q (q (q (q (w 0x22e43ef82bb084a 0x22dc42388af145a 0x3640d58f150a6e 0x146c38388b11526) (w 0x1e641c485528577 0xc4e01181070a36 0x82458086dd12cd 0x33ec601831303a2)) (q (w 0x1c741658ef11276 0xb2407184250a36 0x3640d58d6b1bf2 0x3c5429b82bb0336) (w 0x22e43ef85e30a36 0x22bc51688b11526 0xaee06c81ab0e0e 0xb264c387151311))) (q (q (w 0x95c3f780770625 0x41c28d8023084e 0x1de01181071656 0x58c5f8820903a1) (w 0x41c142877b0186 0x189a0b1ca2d01b2 0x38c6be42858dc6 0xc9e54289008597)) (q (w 0x10c05680af0575 0x1e3441c4015802a 0x24942a982310622 0x146c09c85e7181a) (w 0xaf418881328577 0x1a8c1154133908e 0x1be43a68995167e 0xca638e8d4b07e2)))) (q (q (q (w 0xaec195c3dd1411 0x3034113822f0462 0x22bc51688b91016 0x14e429d84c70b3a) (w 0x1c1c4588a930a36 0x10a438d84548577 0x1f9c09988370006 0xaec0d682571d7a)) (q (w 0x1f7c09c85e70aa6 0x211c4578a2d1172 0x131c2d9859d116e 0x2a4c28d85390a76) (w 0x2c3a099c7071162 0x2c5c0d6c6f90d6e 0xd9632c86268577 0x26f21b6c1351925))) (q (q (w 0x66c53b8a6b0576 0x9400e825e8577 0x14e21c3cc4d0ed2 0x2a4c28d83899e2a) (w 0x4cc1a187071162 0xf744ca4133820e 0x8c1b4883c871b 0xf9678a853687a3)) (q (w 0x8bc118832b07a2 0xf54606836d044e 0x2a4c45c880b020e 0x28b409c85531162) (w 0xcae28d8707115e 0x30c1b683d9133d 0x17942f382bd1656 0x8c51681390aa6))))) (q (q (q (q (w 0xac43708d0c880f 0xed4551833f0672 0x101c213819b039a 0x3ca4222880b020e) (w 0x211c28d81390aa6 0x1f7c4578a2d116e 0x179419587071172 0x178c09980d90bce)) (q (w 0x16f470941cd884a 0x14dc2d9809514ee 0xcac794872d039a 0x2a4c45c87df020e) (w 0x4cc45b88471162 0x22bc51685e50bce 0x283a04ac51b0e0e 0x3034113823107ba))) (q (q (w 0x7340fd89c4839b 0x22e44058095122a 0x10474540958e0e 0x9ea195c22f039b) (w 0x154a203c8fd012a 0x1d7409d822f039a 0x101c00a41cd8f82 0x101e02180af015a)) (q (w 0xe1c414823108a9 0x10ac3e4882b0656 0x129625084a91a16 0xb7c13182090319) (w 0x1d9410088a9061e 0x8c21281070ed2 0xf346e6418d8e3a 0x38c1b68917125a)))) (q (q (q (w 0x1c745638df9031a 0x113445c87df1016 0x1c1c4578a2d177e 0x2a020c6c4750a36) (w 0x63425244b399f6 0x1f7c40581070a9a 0x1c1c4588a931172 0x6362cf84a90046)) (q (w 0x1a8c36a8ccf0e99 0x13b6118822b0c76 0x1b746348d5118c5 0xa5c1d6873b0c5a) (w 0x9741048211067a 0xc1c187834505be 0x13b41008df91152 0x100c06c88910682))) (q (q (w 0x1efc3b28769084a 0x8c08380c10eb6 0x2b42f1819b0e3a 0x10c45c87df1016) (w 0x22bc51685530276 0x634057851b0e0e 0x2b405784a90b3e 0x109c22a418d8086)) (q (w 0x154c3bd823116ea 0x1409a80c3189a 0x21f443f81cd1076 0x41c28d818d0bd2) (w 0x202c02180ad015e 0x22bc51688b90fbe 0x25020c6c0230e0e 0x2c008888d0966))))))) (q (q (q (q (q (q (w 0x66c2ea85c5001e 0x139c2758df90456 0x22442f1818d09be 0x2540998707115e) (w 0x2bc0568043002a 0x2a4c28d83e5080e 0x2541a187071162 0x2bc0568043002a)) (q (w 0x8460fd89bc831b 0x89c1ee83e5921a 0x11d43ad87bf1d16 0x21f42f484a5089a) (w 0x28b4083851b039a 0x1be47158994880f 0xdb41e68c8706ce 0x8c2f1840701c6))) (q (q (w 0x1c2528ecc86cf 0x8c42298bbf189a 0x41c28d854d06ce 0xf92003c023145a) (w 0x178c00384ed1d8a 0xca44c440079122 0x7ec71943299272 0x17142ea8ca706cf)) (q (w 0x1d6423883290576 0x79c2a984ed0182 0x1c26f849f09ce 0x28b42f181070a36) (w 0xd92003c0231122 0x66c50f42bb8c3a 0xa560cd82948653 0x1daa1b2c19b1019)))) (q (q (q (w 0x66c59043e58336 0x12a60cd8b4e880f 0x2b3a259c19b1699 0x66c62445018336) (w 0x17060cd8b168a9b 0x30fa352c19b18c5 0x66c4f146a78336 0x1c660cd8c748d9b)) (q (w 0x2b22005c19b0015 0x66c007471b8336 0x460cd8010801f 0x67a397c19b1391) (w 0x66c620419f8336 0x1dde0cd8d1e8ed7 0x34aa3bcc19b1a19 0x66c699477f8336))) (q (q (w 0x1e1e0cd8d4c8f0b 0x35c23c6c19b1a6d 0x66c67f479b8336 0x1f2e0cd88c48f3b) (w 0x38da0dfc19b037d 0x66c55547d18336 0x1fb60cd88f88fd7 0x2d123f7c19b1231)) (q (w 0x66c64747f78336 0x66e0cd8b2c9003 0x3304621829905d9 0xcac4fc830f0f86) (w 0xf441b48e3f03a2 0x202c28d81cd106e 0x22bc51688b90fbe 0x16cc11e42ed8046))))) (q (q (q (q (w 0x146c003871d0a6e 0x2a4c45c87df1016 0x22dc42388af1162 0x4cc0c680950e0e) (w 0x2b40218729002a 0x22a2003c2550172 0x2a344ca423d861e 0x22a2195c9391312)) (q (w 0x33bc07c47c399a2 0x1f0c1b6480d989a 0xe1c3b482290186 0x1f821c3c81b0046) (w 0x22a407c868d0722 0xa6410187971142 0x1efc3e387c90f8a 0x154c0228e8b04c2))) (q (q (w 0x744002844d00ce 0x31445447c3945a 0x10ac41588310406 0x74400280230f86) (w 0x167c03b40c5945a 0x146c0f380c50d02 0x5402180ad0172 0x231c45c87df04aa)) (q (w 0x211c4578a2d1162 0x31629a8707116e 0x154c45484750fa9 0x146c18980c10186) (w 0x1f7c12a80430172 0x1c1c4578a2d1172 0x80c45443138046 0x311c21580c31056)))) (q (q (q (w 0x146c03b859f0626 0x2e40838043015a 0x22e43ef8255002a 0x22bc51688b11526) (w 0x8c38388b7108e 0x3043cc4077818a 0x58c4d54203820e 0x80c67e4163932e)) (q (w 0x28b405680c500ee 0x22e43ef802302c6 0x2e40218707115e 0x3a2a03bc51b04aa) (w 0xf62a98045007a 0x3160e88cb713f2 0x31410184550aa5 0x21f443f87c11076))) (q (q (w 0x127c25084270bd2 0x2b405c851b00ee 0x22e43ef82550086 0x8c38388af145a) (w 0x3ca4259833e80ef 0xe443c582b9038a 0x1f1c14c879701f2 0x12474582610f7e)) (q (w 0x8242a984450082 0x36400281d1026e 0x31f462180ba83a3 0x3a045bc875f0722) (w 0x2ee08380c1039e 0x22a438983df05cd 0x30c41b8205038a 0x154c22283d108aa)))))) (q (q (q (q (q (w 0x132426581d10176 0x179416384c3084e 0x8c0b180770bce 0x41c28d84250a6a) (w 0x1f7c00a80ad0bc6 0x22c446388b90f12 0x22dc42388af145a 0x95405c80430e0e)) (q (w 0x1f14273803c80ef 0x58c3c887950fc6 0x41c002800101f2 0x139c5ba4001945a) (w 0x28b408382030aa6 0x1d9c27381ec807b 0x3b5c3e687d30fce 0xf400180190042))) (q (q (w 0xe0008a2d020e 0x28240a2870107c9 0x243c4cb89ab1296 0x22b2001c0d90006) (w 0x248418a82811b46 0x22a201ec99d1202 0x41c62d80c30e56 0x640108ed68177)) (q (w 0x3cec3e781f70176 0x400185e7182a 0x14dc2df85990b76 0x22bc3ef8a9300ee) (w 0x5438388b91162 0x2e408380430a36 0x1292000c255015a 0x4ec12b8553089a)))) (q (q (q (w 0x41c02180ad0a36 0x1f7c40582550172 0x28b44588a931172 0x1c1c45b8847115e) (w 0x196428b87868007 0x26f447086f90d52 0x7ec7854021927a 0x86039802100ef)) (q (w 0x10c05c83451d16 0x95438388b90fbe 0x1cd4151829c8177 0x3a2c11487e90746) (w 0xc3c05d855303e2 0x12ac3df859f1152 0x1d6c3b287590402 0x231c05680030ed2))) (q (q (w 0x1f7c4578a2d1162 0x41c02187071172 0x2ee28d82550172 0x79c3ac8021165d) (w 0x10c28d80e30176 0x95405680b9020e 0x22bc51688b90fbe 0x438388b7108e)) (q (w 0x1cd2010c0230a6a 0xf8413e83630d1a 0x8040fb881b113e 0x8a45ba859f1152) (w 0x316c0618c4d06da 0x348c2a984e70006 0x10c056851b0042 0x202c12a80b9020e))))) (q (q (q (q (w 0x28b445888c71172 0x14d40008707115e 0x95405c872d0046 0xe1a001c00714ca) (w 0x1f04102883b018a 0x17a443e887f1106 0x12842138023145a 0x2b428d8003093e)) (q (w 0x95405c81070086 0x22e43ef880b115e 0x26f2001c0010e0e 0x1be40c2402199e2) (w 0x1c4c01080bb98b2 0x30c1b688a9079a 0x41c63682bd031e 0x22e43ef880b0bc6))) (q (q (w 0x10c01188b7108e 0x4e412a80b9015a 0x1c1c4578a2d0006 0x2c6a010c51b0002) (w 0x265c3bd8735060e 0x231c457867b0d02 0x81445440c19162 0x30c22a88370176)) (q (w 0x178c08382ed000a 0x17942f388b91016 0x3040108427038a 0x36429a80ad012a) (w 0xc09c8553088a 0x438388af145a 0x2e402184250a36 0x16ec532400384aa)))) (q (q (q (w 0x2e42cc810716ea 0x14dc0038255015a 0x1c1c4588a930006 0xf7448640058a36) (w 0x33bc113832703f6 0x41c02185bf1a46 0x14dc45c87df0172 0x154c00188b11526)) (q (w 0x954056800509ce 0x438388af145a 0x1c05c83430a36 0xf744de400584aa) (w 0x30c05d88a88043 0x30e38b823c8177 0x647288cd70909 0x3e405d8020818b))) (q (q (w 0x20e406187e9018a 0x2034113822f0452 0x1f8c3c981f710b2 0x16fc2dd8f3b18da) (w 0x4e42f380950aa6 0x2e40838043000a 0x22e43ef880b0bc6 0x22dc42388af145a)) (q (w 0x2a4c00185370b32 0x146c00087071162 0x24ba000c255015a 0x1618385bf144e) (w 0x265c3bd8a15137e 0xc29b8001121e 0x1c1c45888af1526 0x95402180b90a36)))))))) (q (w 0x32f447f4001800e 0x22b4562400383f6 0x240418a8c39174a 0x10c7948003133a) (w 0x95405685e30172 0xe0d180d9000e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,299612925341899657821999669269),(1,2454429079867296291765577314443285),(2,477899564702761043419875418163),(3,9334597494032388759593),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,415985334364876313903940157481),(15,98964368760884),(30,58035117351116949699133464),(31,103374594950219900188172295),(33,50779349004302458756177961),(37,128450951049373550557331463),(45,64987179143083960426365063),(53,1261048029516038149),(59,12952256536),(74,168800160675827558414922192547973473493016),(86,50779349004306307181355049),(87,6198651001501764984857),(92,50779349004302458756079641),(95,3456759799952514301659015063176339587286056964),(96,113946719297933401211420724),(97,15237573608719084118071),(99,130869245464505973024653331),(101,1491011),(103,529893651406141811864989008023),(105,16712122584),(106,2072789),(131,548888),(136,990910679572783237),(137,959372835784401053),(142,954862087519248519),(144,1261054626988498963),(145,1396149973036507155),(149,14647012062339038109700),(153,168800160675827558414922192547973473435668),(158,465523892145839736004354691103508266500103),(159,421964425521710937570674693505602948218884),(171,14027448510),(192,2150128559605231334346751075393563),(196,609133602681357536394053042308),(197,9224218816401206665373),(198,415985334364876313903940247593),(201,3210102802479491235860),(205,855784546058444950),(207,1139532765945307295),(208,16980222140),(211,120959164973120),(213,9297825614067810074648),(214,139103724880047),(217,8559163104883130859750492976087820341133389807951831645452854033882595332),(219,102265185853589),(220,16980082875),(222,995412076083191943),(223,118210990121095),(227,1567320846287626268),(230,4382561986972760721196805858379533469094133764),(236,221518342828355277054247029325926969585245561955598340),(259,186922681524277),(263,1315075283132653572),(264,126454105686080),(277,108202919607636518030991401),(281,2150190453584585897409895756611588),(283,3456759802610970293228846808983953707041439748),(284,10846928735012546469897),(285,10847144907794660253702),(301,1139545957735563316),(307,15503794352),(308,810742502202318997),(317,98966314582046),(319,5756059726129482072092),(322,138004548878532),(323,32038895686789422668677150),(326,74357129229051205103435935),(327,864795044384989340),(328,972888033719558297),(329,11364333881070241357844),(330,12483674284),(333,16779108542),(338,3813571724458719117348580249998586405498036230),(349,15839584452),(350,17176161203670754364925274384673899612115186154468928288604164),(352,1139532763662999606),(353,7261830578286269596025549368918022),(354,465523892145832307759323987083322233970709),(356,9335052399374651277364),(357,262471398990104467994314973190),(367,14905446628855839596585),(368,1062977069368598727),(400,100067639189659),(404,12953575596),(405,76472749255698034656182302),(424,2109625640725028670359478737354783),(427,104465886920854),(431,1107989974220185750),(434,1040435979809554582),(435,981897982156218392),(436,2150158273491421285300415744196626),(437,105557411463192),(438,1396163717401862163),(439,139103120728260),(440,126035017979635242799349786),(447,11437260579116945760281),(448,135254829916315),(452,1531362967231807508),(454,98967187406900),(466,120956883271710),(482,1135012671898681500),(484,1135011022027219100),(485,70126220906302428560302276),(491,9297717506236209102869),(494,1892518),(495,137453853221047),(497,106115690315806),(515,139100905914525),(521,80273342496835),(525,815235655193903188),(526,108311694327940),(527,109411205955716),(528,116008275722372),(529,124804368744580),(534,1459212463857246212),(545,954875284611965060),(556,118211795869897),(564,963883583378350214),(565,1035941177416278150),(566,1035945575462789254),(567,1035945575865442438),(574,120960709206217),(581,1062960026334036105),(582,15972687935),(583,9335052387282573508638),(594,139883456399158823654544471481173276227535529768110522004404510724),(595,120960776331472),(596,103915996954781),(597,15053020595190753755202),(599,112709740839044),(601,106115557138606),(602,113809252466820),(604,7933005268139210096788),(605,120406322233476),(606,10330559516384411435016),(607,117111478493331),(610,106113072857112),(614,130567973429475023482552332),(628,6896229739833882389283882276012036),(630,886458768070175210306647023657),(640,105015844151461),(650,106115422920873),(664,981902380739747986),(678,139101174472878),(683,9335115471769868869828),(687,954875284611965093),(688,139101979811997),(690,999917878962077846),(693,972895730502197383),(696,1130509071734243476),(707,1391662868097286164),(709,977398225181523992),(717,83567178907672),(718,1531276106215890964),(721,7084351412871190749207),(725,9076798003793396162695),(726,16980590685),(727,16980558031),(736,139100905971886),(750,972894631594926228),(765,9150589481488032718968),(768,14942159953224739758086),(781,14295834760),(783,990910679572709523),(785,8597155632980245651604),(786,13208620918393862373446),(800,1121527164670107874),(801,131404995559591),(804,74357498236005667501957255),(805,1071984270166769830),(816,2040039),(822,117112082866324),(825,1035950524204638342),(826,127557242003632),(828,136903694819497),(833,12544200348022356475909),(834,100617462030357),(835,2150190453584401461496005454520324),(836,10330568516986596392967),(838,200118431744044),(850,1108007565802176671),(851,139100905988277),(866,1071986467646464175),(870,100617260728470),(876,1878068121400131634),(889,1040453574143320232),(902,136905708208297),(906,139103120662711),(908,127005875314824),(909,1139531664621707438),(915,9076816018191502762162),(919,14966947975),(923,1130533811484336284),(934,15973728446),(935,8486322015906839584791),(936,614085362838499057492575682680),(938,9335052405971721043998),(940,22972247214609227875139588),(942,1769950938648330244),(943,1787965337157812228),(944,106115489980583),(945,124824616366432827151122451),(946,1823994134176776196),(948,1842008532686258180),(949,135255903707313),(950,1878051627853299732),(951,31133308234815862091358230),(952,8191327264457945718919),(953,3547445),(954,1860016886029533206),(955,1139548157161939118),(956,135254829965484),(957,227056332455986),(958,120958359666740),(959,9076797987298372477085),(961,7646656608923630373723058814992390),(962,12953534641),(964,3547409),(965,1751958533056086060),(966,139101174489269),(967,11363433064927097757716),(973,15503728817),(974,8043748802220925706372),(975,262470492037476332793191841836),(979,3514649),(980,3547417),(982,3318043),(983,3350811),(984,3416349),(985,309516142871316460355549650973),(986,15089733919010300411908),(987,3547421),(988,3383583),(989,3514655),(990,3547423),(997,122058073063596),(1000,1139548159443722414),(1004,3449129),(1005,3481897),(1006,1531332181376016404),(1007,3547433),(1010,1783483730447679532),(1012,1819512527466643500),(1013,106115355779241),(1014,9335115477817450897565),(1015,981897982156251301),(1016,13490135173),(1017,32039854998555396720312336),(1018,120960709157065),(1019,1040433780048076967),(1021,2531609),(1022,3121461),(1024,1139545958608519357),(1025,1265544484197122068),(1029,3547447),(1031,20605184100368234455149270467235512324),(1032,1062178850868946647605405974547),(1034,6752319076777224208414),(1035,8117436682827998396440),(1036,1126030763626258622),(1038,127007351972033),(1043,3547457),(1046,3252549),(1050,869278299288141848),(1052,2150187984958800258232302042628102),(1054,252563344724350999821138575364),(1056,12581147876616525348872),(1057,3449161),(1058,3481929),(1059,3514697),(1062,1837536825943212090),(1063,14610298737421724516418),(1065,3219821),(1066,80273342496875),(1067,756685010740740136),(1071,12819292332),(1072,9298023808193663434908),(1073,990909029500231833),(1074,3514709),(1076,1535775307192647702),(1079,12581242475300793319484),(1082,900800198816596040),(1088,954843394345042004),(1090,864771401797632064),(1091,1134987379439861884),(1092,963850593599782998),(1093,819735405523927094),(1094,1035908187637710950),(1095,684627416702812184),(1096,3383655),(1098,3481959),(1100,2941209),(1101,1643872141999194156),(1102,810728206269186100),(1105,657604719426961424),(1107,824256599485046934),(1108,1860053722890649650),(1109,127006546518191),(1110,7084373967159050666048),(1113,137455463809135),(1117,26296534901074886576562205),(1118,1134992872366907445),(1119,51177427936563469212387987540404125700),(1120,51177427936563469212387987541813526534),(1121,972894631460675720),(1123,3416445),(1124,1117012568181407864),(1125,1107986125593821207),(1127,118760745795717),(1130,10267901980),(1132,8560081978854747472005),(1137,99517144965267),(1138,100617462030484),(1143,1396149973305188390),(1153,74960817064825511073480744),(1154,9150409303414520447096),(1160,1531292598890307652),(1169,92369513152542),(1170,11437373174605322534943),(1178,1044931881915711621),(1183,37726193079699449773473483994620402963522458451972),(1184,711649014467035166),(1190,886458763716739087169086742566),(1193,1107989974488637606),(1194,1035937876733272169),(1195,900803498021822473),(1196,36573843348953219870400537),(1197,16980025501),(1198,8560329705973257527465),(1199,139102651064468),(1200,4464580473187864035348),(1201,1062977069368320145),(1202,626473226449374387265144651796),(1204,139101979844796),(1205,15237433991081509568534),(1209,9335183005420965167254),(1210,1544768760739938326),(1216,1035941177416278183),(1222,76472675594872015193186460),(1232,9298023803795214139540),(1238,1072180899449401205105204060198),(1242,15973810381),(1248,8117436687227991064630),(1251,10330568541177865740313),(1253,9335174025162765533384),(1254,139103120580767),(1256,3468379745755899019284),(1257,981901280825409620),(1258,99516809379987),(1260,58035191665068833410031680),(1263,1116972980930379896),(1270,3991977687542609296293890848450006720660520964),(1281,2150098845719447346883892655210500),(1285,17613609726801645310645872814238875652),(1291,16980041887),(1293,846776247090651269),(1294,1540282755446382614),(1296,3468379737509561810952),(1297,11363577188362718978073),(1298,11363577188362450542617),(1300,9076770979996205965510),(1301,972895731106570438),(1302,3383639),(1303,886458763716739087168616841238),(1304,3383607),(1305,2287643984011888607240),(1306,3136225745947647483926),(1307,1071984270166614182),(1308,1261055728110739476),(1309,846776247694729364),(1310,15973728467),(1311,16980590812),(1312,886458763938104537795170590758),(1313,1265563178176757782),(1314,1540282755446104086),(1315,36573843348960916988665885),(1316,1396149973036736534),(1317,11437373172956055117855),(1318,16980476124),(1319,1531274456680013844),(1320,999917878962176150),(1321,108202919607636519910301769),(1322,3136315825085141401620),(1323,118211393167510),(1324,7969952822025367494789),(1325,11363464594523139842073),(1326,11363568183911840456729),(1327,130304208502836),(1328,130306355986516),(1329,16980582620),(1330,138546787123230),(1331,119307280253000),(1332,119305065267224),(1333,16980345020),(1334,10330568524683177787400),(1335,136350113136704),(1336,1391648023146627120),(1337,1139538263033782441),(1338,977373488384475176),(1339,139102986444981),(1340,544992735355494422),(1341,3468379745758919294996),(1342,136349710483486),(1343,139102986346669),(1345,65288635762643739615854622),(1347,10268180510),(1348,2941271),(1349,2548021),(1351,100617260621974),(1352,1139534964633034930),(1353,3416405),(1354,1049444271125954600),(1355,139103792021700),(1356,1062973770363863209),(1357,13909259409475521249300),(1358,2793757),(1359,972894631594926281),(1361,16980476092),(1362,127558852575396),(1363,7969930299079226892424),(1364,122060556378313),(1366,2040040),(1367,8117540287063462060180),(1368,977366891314610204),(1369,1387138925356941332),(1370,16711876823),(1371,16711876791),(1372,103366241001619),(1373,106115624304809),(1374,129757942775983),(1375,139103791612079),(1377,3088693),(1378,104465887019158),(1379,139104999612573),(1381,6198817625339981004823),(1382,9335025395928627650708),(1384,3416373),(1385,8560262140434176311432),(1386,139101979771037),(1387,180871340670984),(1388,2793781),(1389,1130524467044843668),(1390,855784546259771542),(1391,1108016912255041711),(1392,98966314680372),(1393,117658012532800),(1394,972888033719558280),(1395,972895730300870806),(1396,116010759012502),(1397,1139532766012637389),(1398,100617260679318),(1399,1531270607113969684),(1400,2040024),(1401,16980287676),(1402,9224371956933029240979),(1403,1044930232648499336),(1404,8560158544446727987336),(1405,1139538263033618601),(1406,2287643992258964013076),(1407,968374537145335958),(1409,905329639316308104),(1410,972894631594893460),(1411,972894631594459269),(1412,1337604827618181168),(1413,1044959372659728548),(1414,1387154318989631508),(1415,139104731644126),(1417,31240779577655527425639675988981227375052806209540),(1418,103366375415981),(1420,1387141674270367780),(1422,1396149973036736550),(1423,103366241173677),(1425,25692699239116721896177684),(1426,3514711),(1427,1400667318371532822),(1428,1265559329550417942),(1429,262470492037476336092465086468),(1432,8781695134059420057773),(1433,130857454665901),(1434,16845750444),(1435,26297162157928486757777430),(1436,1071984268556165296),(1437,810733700538114069),(1438,9076816018191838306482),(1439,8486403092793753395252),(1440,103366375415972),(1441,15975348768584749072392),(1443,11363577185613537116185),(1445,99135754459968184181399577),(1448,7084401004151520624668),(1449,990912328638914717),(1450,139103792021668),(1451,7379400237759766667285),(1452,99517749108884),(1453,11363577184513824161817),(1454,249),(1455,257517220870620737397615394824),(1456,1139538264241578148),(1457,2793753),(1458,120960977617050),(1459,2039977),(1460,1139516820879220905),(1461,3210116313280386637844),(1462,9076798002144061571207),(1463,187468410437652),(1464,3394583760612538630164),(1465,27808430166937916458303496),(1466,32040039506528530462162974),(1467,1531332181376016466),(1469,153941627314198),(1470,11437274089914821238809),(1471,139104731644094),(1472,6715326459403781218327),(1473,1265540635704983572),(1474,1396146124611698710),(1475,12101951365465422479368),(1476,1044959372659425413),(1477,1540278906014556182),(1478,968391031027835033),(1479,1261037034399662085),(1480,4464580488029794410516),(1481,129757943226544),(1482,120960574963913),(1483,11437274089915626545177),(1484,8523260544995784310824),(1485,1531305793096949842),(1486,1108007568553975958),(1487,13893091487),(1488,1540314091527749702),(1489,7084252354570109820981),(1490,76169411045732989051043988),(1491,99517748904069),(1492,130857454641328),(1493,163279154610184),(1494,89464347903039054343880729),(1495,2040009),(1496,2040054),(1497,2039991),(1498,13208364209916567248966),(1499,124825649627337670324174870),(1500,6715317451105014849557),(1501,12544348967910376710164),(1502,12544348967910376710169),(1503,12618036865013211799574),(1504,2040023),(1505,1062977069301235887),(1506,1544748417559986184),(1507,1261089810957910024),(1508,12544348966810663755796),(1509,959376134184804486),(1510,16712122581),(1511,1108005919353659590),(1512,9150553435095270719608),(1513,86321931313216),(1514,137453383458999),(1515,1108003719927611542),(1516,3468402264857574031380),(1517,900799093062967305),(1518,7822131103828367581207),(1519,137455463809183),(1520,1107994922022486151),(1521,74960337616136971368841336),(1522,886468435123296013547863326727),(1523,1044953874296242312),(1524,16712122569),(1525,1071984270166646959),(1526,8486452634044358377606),(1527,31133234447846165530722324),(1528,100617461989524),(1529,2039961),(1530,15973556400),(1531,106115154460838),(1532,103366240837765),(1533,129757943038159),(1534,8523251546600475107475),(1535,1035937873579024425),(1536,105014636109975),(1537,16980590780),(1538,1035945576267300947),(1539,15089828501747556081668),(1540,103366241058837),(1541,6896633338210592205112012689809490),(1542,11437373174605322436639),(1543,139103791849648),(1544,124807187701924),(1547,124806717800596),(1548,118761685827734),(1549,127008023036070),(1550,1017921279804940452),(1551,2109625640725028683870277619466262),(1552,108202919607636519171989542),(1553,9224227821401236897926),(1554,15839338672),(1555,139100503294127),(1556,1107986125795221654),(1557,16711491737),(1558,9076667379610442629270),(1559,1040435979809628310),(1560,130855844028592),(1561,118761685926038),(1562,1126035161671917631),(1563,9076816013242291151026),(1564,99517748945029),(1566,106115154485398),(1570,954848893111279751),(1573,12544348966810663952413),(1574,1396163716931960851),(1575,1108016365787996358),(1576,12618036868861838114889),(1577,127557309161648),(1579,135254829940908),(1580,11438089333262300667926),(1581,163423802254450952530827460612),(1582,9297978755151536250903),(1583,138004548583588),(1584,1139540462862368932),(1586,16712007863),(1588,76473634888614243275817118),(1589,983027757818548728225922727940),(1590,122407650373614628820762655),(1591,122060556402895),(1592,14765719759),(1593,7379517371482253041727),(1595,26296424243129542303277076),(1596,26296534923593984560586772),(1597,6752265019837868179496),(1599,15503646889),(1600,103366241173637),(1601,3394583752915957219336),(1602,15384967400829514850324),(1603,139104731513022),(1604,11437260579116744433689),(1605,137455463161951),(1606,421967749342159460831587756568784098344964),(1610,15827774829740914409480),(1611,1139514072100151446),(1612,139103120842942),(1613,9150589481488167305336),(1614,13909236883231651323929),(1615,27808430076882417189330964),(1616,1531345379340755026),(1617,108202698242201285109932073),(1618,972894631259308180),(1619,981897982156210240),(1621,1531345375045763092),(1622,9150553421901131186296),(1623,15973605566),(1624,16980082861),(1625,7084252332579876970517),(1626,103366375415956),(1628,139104731586782),(1629,1139542110049312935),(1630,122058744193205),(1631,13208337187766832357414),(1633,16980344893),(1634,13208337187768711176199),(1635,1139494272232570904),(1636,1139516820879220884),(1637,207259619721224),(1638,544992731194376200),(1639,1396220891536703526),(1641,127558852673712),(1642,1387199398966370354),(1644,1139516820879220900),(1645,106115490046128),(1646,139102986404019),(1648,15503966398),(1649,8781695141208057897161),(1650,1747425245675167748),(1652,99135754491495030974652441),(1653,108312969494662),(1654,1261048030589820948),(1655,10920940888539839766533),(1656,137454457438398),(1657,968378385771700374),(1658,8523395679932774531204),(1659,103366643851433),(1660,24093073512),(1661,16980025517),(1664,9076843046387410460847),(1665,981902380337037398),(1666,65289853509026811628535944),(1667,4464580491881843695638),(1668,100617462005910),(1671,89464348038150891455676424),(1672,127007351972016),(1674,5030428807029197617494281119014932),(1675,8523368657784785150088),(1676,1117012568382709880),(1677,4990042282019735149658621567631494),(1678,1139538264241643693),(1680,12101951378659562012680),(1682,9261373541367982907558),(1683,2941239),(1684,1108007565869285535),(1686,1878047779361161236),(1687,257511175503594342411764285448),(1688,2398324448454548594696),(1690,16778715295),(1692,138000857333908),(1693,15973466271),(1694,118211594469526),(1695,9076798001593969074199),(1696,139102651064516),(1697,20871848040),(1698,8560262142083443769477),(1699,7969952822025031950483),(1700,8191327264457543311495),(1703,137455463809199),(1704,137455463686303),(1705,16712007896),(1706,7895918079571503816727),(1707,12544348966810663755801),(1708,9076798003793396162710),(1709,4706088535477877643381044008779910),(1710,1040435979809603750),(1711,13208337187768711651407),(1712,9076653868811560542377),(1713,1076486768202145926),(1714,16711868569),(1715,139104194322604),(1716,16980345051),(1717,810716106271916062),(1718,14020088505352483135548),(1719,16712007833),(1721,127557309145264),(1722,74356907723996135383269511),(1723,139102986404013),(1724,7785431306752970793092),(1725,2072764),(1727,12617996332616766644255),(1728,1040451924943102153),(1729,1044942877837525140),(1730,135805256892580),(1731,137455463809119),(1732,103366241132692),(1733,127558516908205),(1734,129757943226532),(1735,117110136520837),(1737,12618036868861838041110),(1738,74357424264358147099312296),(1739,105561505865835),(1740,10810269458237556883522),(1741,12654934865557425012774),(1742,990910679573217349),(1743,972894631594926276),(1744,12617982821817683009561),(1745,99517748977797),(1746,106115020243117),(1747,2040021),(1748,1035925232349929606),(1749,15200585535083281694728),(1750,129757942980784),(1751,708130115659372115451963482134),(1752,16711999671),(1753,102765373190334010310172754),(1754,100617462063261),(1755,999920078052516041),(1756,56831393532348856878730946588411346964),(1757,118211795820692),(1758,12617964804669589348377),(1759,139102650900663),(1760,3088695),(1761,990910679573217413),(1762,1535760461839351828),(1763,15503966419),(1764,238045945315348),(1765,8560307171481238175876),(1767,1261037034668236822),(1768,14899724463),(1769,990909030104211609),(1770,16712007895),(1771,8560239617486827618436),(1772,8560140525649903517832),(1773,8560329682331811217544),(1774,122060556394697),(1776,23019331688),(1777,1072132547803592818863674662937),(1778,127556839121065),(1779,2072733),(1780,93091900179186579986096153),(1781,9076843046387410657481),(1782,70126036420845093461983364),(1783,1695934),(1784,1044962122311262409),(1785,103366241099924),(1786,16779108574),(1787,591805464962424588981524570308),(1788,2072796),(1789,139104999932077),(1790,1022438075987951764),(1791,1071984270166999238),(1792,127558852591782),(1793,99517749076116),(1794,11363577191111095369757),(1795,16980123821),(1796,1035927428419862556),(1797,1108007566406049942),(1798,135801834119316),(1799,1139529467276443844),(1800,139104060186781),(1802,53803323994527478711566364),(1803,1261048029516054545),(1804,1040432131183288470),(1805,1387141674270367764),(1806,1130525566757953671),(1807,8560262141533687939208),(1808,206716306792489),(1809,959366238378950809),(1810,1261055726500126728),(1811,887308094182588581),(1812,99517749075989),(1814,139104194715838),(1815,127006882062505),(1816,15089819494550180372486),(1817,981897982155882520),(1818,15237433991081979469849),(1820,120411020517574),(1821,815249400700018821),(1822,118210789040281),(1823,13909236889828251287559),(1824,16980435134),(1825,74357719601440899416244374),(1826,18858582120),(1827,544992731194376212),(1828,22885113960),(1829,16711606441),(1830,9076667379610442653865),(1831,19948899517284195091136516),(1832,10920940892388331790341),(1833,4464580490782197825556),(1834,3468379745757912309780),(1835,1139541563179376841),(1836,11474370266987869519910),(1837,262470492037476332790507159556),(1838,4464580470438883541014),(1839,8560104494653659848837),(1840,869295345141883030),(1841,113945317250806005604073494),(1842,93698872323617310477033496),(1843,999917878961954963),(1845,1067469673342738564),(1846,139102181204144),(1847,1044931881915957381),(1848,7822122094977765023765),(1849,954848886466486293),(1850,549710667369995835210221011076),(1851,6247145584145743035067464222392326),(1852,1062977068563013765),(1854,3468379745756301697044),(1855,8560329705974398263431),(1857,17614096571487847391846150224063021060),(1859,11437373172956055117849),(1860,89464348038150891925479432),(1862,15237474523479968129046),(1863,963883583378350217),(1866,1391641423861981206),(1867,66796951954847347794690068),(1868,11437445230550093045801),(1869,71335183601388607151308932),(1870,1328598175166021636),(1871,93695551328666361425813529),(1872,137454927274174),(1873,15237433991081509568537),(1874,954875284611965077),(1875,15089756444154457636868),(1876,8707908162161353261224),(1877,12617996332616565317651),(1879,815249400095998013),(1880,15384967400829514850329),(1881,10404369016175280226331),(1882,99515735515187),(1883,1139529467410686085),(1884,74357129233564150579642518),(1886,307041169708493860410606764060),(1887,513166414500880521990613024570865698897924),(1888,1044945627757707400),(1889,139104194715870),(1890,16980435166),(1893,15503646879),(1896,138549002207248),(1897,1139516263136411678),(1900,995408780232728640),(1901,626461740068109465145184551058),(1902,1139510773430009884),(1903,105557411479580),(1909,1010196854899861889354893475906),(1911,9335178522162235408436),(1912,139103120580789),(1914,235235810914898493923309699076),(1915,6641372837828102619166),(1917,869293689833463829),(1918,106114146697246),(1919,66498004443762913324826678),(1920,100617462055062),(1921,1044953874296258756),(1922,1040450274668888260),(1923,9297974255951700525110),(1924,76169005104756330500464694),(1925,106113072873496),(1929,120956480618520),(1930,2072669),(1933,1139532215181967388),(1934,105563384447004),(1935,7084238821780995088405),(1939,110514207752345),(1940,98960341893144),(1944,1892550),(1946,855784546461073558),(1949,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612836 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23fc47a83b31969 0xc794803d03f6 0x36412a80430172 0x862f184ec8007) (w 0x139c22584a50bd1 0x2b40e6887d0042 0x33bc62d85bf0a6e 0x10c05c81070fbe)) (q (w 0x28b44488be504aa 0x41188c4d115e 0x2a4c00188b91016 0x8628d87071162) (w 0x132c0e981b303b1 0xd3c5df85530986 0x2b428d8139057a 0x22dc42387890f6e))) (q (q (w 0x41c3ef8cef18b6 0x2f9412a80430172 0x31344578a2d1122 0x1c1c45c880b0462) (w 0x316c2df85370042 0x8c46268be519de 0x41c021851b0006 0x202c00082550172)) (q (w 0x22c454988b90fbe 0x1c1c4578891145a 0x26fc00280c08003 0x448789970ef6) (w 0x2e428d8707115e 0x606c82550086 0x400a809514c9 0x95405c8043015a)))) (q (q (q (w 0x2eec78e4001800e 0x438388b11526 0x2e44808007138a 0x13140fd800384aa) (w 0x2eec00182550172 0x438388b11526 0x16005889c8007 0x2b400181330029)) (q (w 0x412a80b90086 0xe1e987e88003 0x40c687530001 0xcac4cd400184aa) (w 0x56164899a800f 0x222a010c2cb0a75 0x1d2a01ec00b0022 0x1c7453f86fd10be))) (q (q (w 0x23f448a88ff0087 0x2b62de8b74812b 0x223205cc011110d 0x2ee0058011001e) (w 0x2be00080af11f5 0x2402060c6b10965 0xec45a040c580ee 0x38e18a87cb0426)) (q (w 0x1faa063c17d018d 0x3c472940f98e4a 0x38fa099c9891202 0x138c23d41638612) (w 0x58c718418589ce 0x3060608410831b 0x63e043867717cd 0x2b940bc84451741))))) (q (q (q (q (w 0x360a0d9c58f010e 0x245a0e2c21b0cd6 0x1de20e6c1f503d6 0x37cc19d83b10dc2) (w 0x2bc06c85e30436 0x7463588bf4839f 0x394a0e9c23f0965 0x13120e7c51b039e)) (q (w 0x7660e788fd01ea 0x79e008800f0009 0x73e0e78efb03b1 0x19ac10b86930c51) (w 0x146c0e78e5283b3 0x10940e241cf83f6 0x7c6349862e83db 0x292a0fbc66b042e))) (q (q (w 0x1cd2100c8b91016 0x1a2c62c833d070a 0x18ac31786dd0dd6 0x14dc212821b0cd6) (w 0x22c44058a93118e 0x267409787071172 0x27142f180d911ca 0x4cc00089711202)) (q (w 0x146c72981cf0a36 0x1bf40a28e0a8407 0x24840ef893c840b 0x26244db80f5058a) (w 0x26cc28d81c50366 0x28b429b842501b2 0x146c45888af1526 0x73c101800112e2)))) (q (q (q (w 0x1b9c358874683bf 0x268419d84a90dc2 0x315a101c21b1be6 0x95e37e823d90be) (w 0x18a20efc1df0e0d 0x1d2c3a686dd0d76 0xa5459a8cf706e6 0x9d413c824105f2)) (q (w 0x80c084888500f2 0x9f633588e30436 0x77e28d81df1ca5 0xa061da878d1575) (w 0xa76005801110ad 0x2b1c49080eb1ca5 0x1c7428d89010266 0x1a92099c1df039e))) (q (q (w 0xffc6e842a39aa2 0xce4163c5c1057b 0x1c7467d82a30dc2 0xb2e3538cb48593) (w 0x380c370831718d1 0xffc7068c8685cf 0xb9e6f985c105ce 0x44b885e30596)) (q (w 0x3c7c4c442ed81b2 0x4cc28d8e5305da 0x23fa099c1cf03be 0x77e4c381cf81e2) (w 0xe0c1ac81db019d 0x1bf40cd82950636 0x63628d818c819f 0x154a0edccc50585)))))) (q (q (q (q (q (w 0x2bda020c7690082 0xb0e33b87cb0426 0x37c09480411c49 0x3a9c2a940418a36) (w 0xf5409c8c0d06da 0x2a92176cb750956 0x3c05c43138cbe 0x3640f640b98016)) (q (w 0x2a4c29c83278a6e 0x1d4c4c287071162 0xcae09980010a36 0xa5211dc6350475) (w 0xd161ff834387ee 0x1d4c4cd80f107ad 0x1c1c4588a930a72 0xcae099851b0656))) (q (q (w 0x1065ba80410955 0x8fc44384a91435 0x2a3c1ac8155029e 0xd8e18a86fd07fa) (w 0x11142258e2f141d 0xe1e2c782908707 0x17021c8c0d91ca5 0x1a3c31743a38d62)) (q (w 0x38ca1ebc66b07a3 0x10941eb43e18d36 0x1c1c4588a930a6e 0x2bc195851b0436) (w 0x10ae18386d887cb 0x37ca22ac44d0aa5 0x17941764485877e 0x163c0c742ed8bce)))) (q (q (q (w 0x127e1208274831f 0x1e4601866b0b82 0x238c17381091116 0x44b7871d0436) (w 0xffc56544a18806 0x1ac44be874d177e 0xdbc2e089771d8a 0x10940e2871d1806)) (q (w 0x28b429c853701b2 0x1c1c45888af1526 0x178c000851b0942 0x4ce1f2832b0266) (w 0x22c43e58a931b65 0x4cc18a851b0e0e 0x3d447e41338bc6 0x247a0e2cb3b11ea))) (q (q (w 0x14e44c380f51bce 0x4cc38388b11526 0x189a1f2c32b0a36 0x96c52f86dd0cd6) (w 0x1a8c3a644a18e52 0x4250896c894b 0x2a4c29b84250656 0x146c09987071162)) (q (w 0x132e6f3891a8943 0xe1466a44ed8002 0x3d42768c0307ae 0x1c741f284a10612) (w 0x109445c87730656 0x22c454985390a6e 0x35da1f2c51b0e0e 0x7142ec885f080e))))) (q (q (q (q (w 0x1c1c4588a930a72 0x1bf428d8c8707f6 0x13b62038a6a8943 0x96a29ac6771b59) (w 0x249a2cfc6fd0e52 0xb140f7891b0366 0x584083851b11aa 0x14e429b80f501b2)) (q (w 0x22c44578a93145a 0x428d859f0e0e 0xcac09983e50942 0xb1c53541338bc6) (w 0x25441b189328367 0xcae10d8b40858b 0x78c49d4363877e 0x146c6f08dbc877f))) (q (q (w 0xf941df891e87cb 0x2dd42738753018a 0x4cc2dd80cb0b32 0x1ea45168040877f) (w 0x2e4445c88af01de 0x32c09985990e0e 0x7d44ce40418bce 0x10602088fe8943)) (q (w 0x484077803f0ed1 0x28b409c8a3902da 0x22e4457880b0f52 0x1d4c480459f8e0e) (w 0x1042cf81f50e2f 0x16ec06585e70956 0x23d2020c1330b32 0x12ac020891f0b3e)))) (q (q (q (w 0x16642dd83bf0bce 0x2542020c0cb0266 0x3aba1dfc93303c6 0x323417484090436) (w 0xf54492883d060e 0x2714479803f00e2 0xf940fa81f302da 0x1ea44058827025e)) (q (w 0x1c1c4578a2d1172 0x36407780df077e 0x22c42638a930a76 0xf9427387071d7a) (w 0x1044d889151266 0x32c09985990a36 0x4bc723403f815e 0x26c448a804181d6))) (q (q (w 0xfe099803f0b7e 0xfe01f8f150265 0x7941d243bf91aa 0x4cc2d983bf0b7e) (w 0x1d4c4ce43a5807e 0x1cae3a98920877f 0x1cb62df81fb03de 0x4ca189c21b0625)) (q (w 0x55a396c03f0e5a 0x9bc0078157859e 0x185c5b2824109a6 0x5dc19a81b71116) (w 0x1d6e07d810902ea 0x178c00082e712dd 0x170463486df0eb6 0x1c74535873d075a))))))) (q (q (q (q (q (q (w 0x44b789b11382 0xfc09985b30bc6 0x1d6e39683a50386 0x16cc0008df91309) (w 0x37e449947678266 0x9ba3c4c5b30f0f 0x9042698ca702ae 0x6dc442861716ca)) (q (w 0x42419a817502ee 0x31a436f82e701f6 0x29ac39e83ad0b82 0x55e0fd89c50e3a) (w 0x10241748df911e5 0x20e411a879f0732 0xc3c079853b06d2 0xdb417685530092))) (q (q (w 0x2a4c5168c0d124a 0x22c445788271016 0x55c1ea87071172 0x7bc0fc87890b7a) (w 0x16642d985e30a36 0x4e42f381c30266 0x1cb43ad80cb0ece 0x31ea01fc03f074a)) (q (w 0x246c6da8f011b46 0x12618a8001015e 0x2212079c7531279 0x217c6b042e78ea6) (w 0xc541dd8b5105db 0x36d442f43998dfa 0x22141d2c24506b2 0xe6450d8cb501fe)))) (q (q (q (w 0x12a21ccc6fd062a 0xc5465a83bb05da 0xe6402442ed8dfa 0x7d401f81330b7e) (w 0x124071872b0ea6 0x178c09985bf007e 0x1cae1228aec8093 0x10c4c2472d8292)) (q (w 0x364176475b8002 0x68c1b182c51722 0xbb63538a6a858b 0x47c54743639266) (w 0xc545c889511c8e 0xb141b180eb0086 0x2563ad8341012a 0xb16043858f02f1))) (q (q (w 0xd8e0b083410355 0x3ec084872d110d 0x1d6c04a804306c6 0x178c01f83150092) (w 0x2dd201fc1330b66 0x16642dd84ab0b3e 0x10e1f284e70266 0x4cc4c588fd003e)) (q (w 0x1d4c4c4401f807e 0x16fc0f7891c8093 0x25601f8133003e 0x154c59f8445070d) (w 0x1c1c4578a2d1bea 0x146c0f289390272 0x266c38e800112da 0xfc2f1801f012a))))) (q (q (q (q (w 0x1ea402f816c803f 0x3bc06f88b90ed2 0x4a45c887070956 0x7cc49c88dd0bce) (w 0x166447e898b03c6 0x4cc2df891d0b76 0x16fc48e81ef007e 0x13b204ac03f0266)) (q (w 0xd8e38e874b07f6 0xfec3e843e58dfa 0x266c38e859f8e96 0x7c4c386fd012a) (w 0x4cc2d985e3007e 0x9409e875e803f 0x14ec1978333061a 0xbc417c8294807f))) (q (q (w 0x4f633b8273012b 0x1d7c1b68eb31021 0x634198853b004a 0x22dc28d81630612) (w 0x2a4c45c87731016 0x36e21b6c7af1162 0x4a46e7472d825e 0x220c718853a8eb7)) (q (w 0x16645ba85e9098e 0x21ec1b688768bd3 0x58c2cc85e9038e 0x71e4588a930a36) (w 0xdb649d81eb1339 0x17a60f181f51279 0x248454786e707bd 0x47c1b685e9122e)))) (q (q (q (w 0x146c4578a2d0aa6 0x16ec5ba84e70bc6 0x1d4c38381330b32 0x1054399895886db) (w 0x7c099836d020e 0x14ec00e816e86db 0x22e445887a91526 0x146c07887071d7e)) (q (w 0x331c48a45e9803e 0x2a4c10385e88ecf 0xdb43b387071162 0x28b46dc436d803e) (w 0x22bc53c87a91526 0x1c1c09488b91162 0x24322f4c01f01e2 0x154c22284531c5e))) (q (q (w 0x166428d82a5026e 0x22bc51688ff015e 0xe5c01f85bb0e0e 0x166428d85bb1e76) (w 0x1dcc08385e70266 0x28b44588a931172 0x17a42cd8707115e 0x245201fc01f06da)) (q (w 0x23fc37e803f06c6 0x178c1b685e911ea 0x24ea01fc1330b66 0x3b4c1ef836383d6) (w 0x283a1b6ca650e3a 0x7fc35489a9142e 0x2d420483cd0e9a 0xa8445f809305c6)))))) (q (q (q (q (q (w 0x1e043d58187035e 0x1b5401286370ebe 0xe547028a230666 0x4b4092836d0806) (w 0x2dd427384eb0aa6 0x28b444882070a76 0x209c3b987b71526 0x1c1c45c88b1115e)) (q (w 0x16642f1851b0ece 0x16fc00f80f50346 0x24e099803f0b7a 0x16fc0498b911e25) (w 0x4cc2d9803f01ea 0x7ec78e403f803e 0x61e17b8b348127 0x1e1a0d7c093007d))) (q (q (w 0xa862d981ef0ea6 0x1ed209bc13708a9 0xa9429d832f0852 0x179c255851b026e) (w 0xa840d74137820e 0x167a0d7c133007e 0x27144ce871d0dfa 0x6bc2df85b30bc6)) (q (w 0xa8601f81fb0266 0x139c2758637091d 0x41c2f1895116ea 0x2caa152c1e502c2) (w 0x9415285e7026e 0x224470283330daa 0x22bc3b98a93145a 0x291c38388b91162)))) (q (q (q (w 0x166428d82a1072a 0x3d401f8161020e 0x6bc2de85bf003e 0x24c2cd403f8266) (w 0xfc1a080cb0086 0x8ec45440438ea6 0x6343ae884d0f9a 0x131c29d80f701ca)) (q (w 0xd342a983db07b2 0x179c09c8a4b1d7a 0x16640008043038e 0xc2428d81630266) (w 0x22e440583410196 0x22bc51688b11526 0x10e00f803f0e0e 0x6a41ce88111c9d))) (q (q (w 0x2acc197853b004a 0x1dcc549804301ea 0x32c45c88b1116e 0xd0438381630612) (w 0x428d801f007e 0xfcc14a401f8266 0x20d4480403f87f2 0x4ce61e85a28087)) (q (w 0x104417782f7019d 0x4bc68340cf87da 0x341c08f8c3c826f 0x44b6896f12e2) (w 0x26741658988831b 0x13dc3a341a9938a 0x66a0d7c46f09ea 0x1734653419b90be))))) (q (q (q (q (w 0x8ee34b8a4c838f 0x14da150c02509d1 0x1702152ca9303da 0x395c39f86cb05a2) (w 0x329a171c6950a16 0x1b1a177c5fd0c0a 0xeb42e080950d62 0x1a5439e873f09a2)) (q (w 0x84c5a043f38e3a 0x11560fa898887f3 0x2ee447f448f91ca 0x10440e98bf689d7) (w 0x24840e9c3ed05fe 0x123c2504599862a 0x74c480448f81b2 0x13ac18a859901d6))) (q (q (w 0x2f64057848f038a 0xc5409941d3803e 0x166c22a8133823e 0xd8a247c1a30942) (w 0x23fc1b1c99d0252 0x30f409989008b33 0x1b9c5ef4133823e 0x4a41f688151272)) (q (w 0x1bf409988fd1312 0x74e0e9811f0b32 0xecc06780f90821 0x68c2a5839907da) (w 0x3e622a80af0942 0x247c4c385bf1381 0x10421ccc5b3133a 0x8fc25980cf030e)))) (q (q (q (w 0x61e18a83ed17ee 0x24842df82ed1389 0x6ba0c3c5b3030e 0x22ac0cd849500ae) (w 0x1c42a683b7131e 0x2374306860b00ba 0x1c740fe8167019e 0x14ec00a899b084a)) (q (w 0x26240e2891d1776 0xe6437e818711fa 0x21ac3d48a9301f2 0x146c2a58a1d10e2) (w 0x4a46b54015815e 0x9fc09985bf11fa 0x5408f848f0b32 0x2f2200ac01f03a6))) (q (q (w 0x2a4c47a85bf064e 0x3146bf886b03ea 0x4dc47e80431202 0x7c28d80af002a) (w 0x10e0fd899c802b 0x634021868517b1 0x3ec0848884818b 0x2bb461e824511ca)) (q (w 0x10c18a80c5023e 0x276477f40c5831a 0x7bc49085bf0352 0x3142d9804303f6) (w 0x7ec4b8404395c2 0x329a07cc001018b 0x36415241878d36 0x146c50e8bd910d6)))))))) (q (q (q (q (q (q (q (w 0x63409c8a86831b 0x17b40c3873c831b 0x27140ab871d0bea 0xd040f280930b7e) (w 0x7c0c681fb0b66 0x7c00a804301f2 0xb2200ac01515c2 0x4a449d80438bee)) (q (w 0x245207cc8ff1362 0xb2c0abc9510252 0x47c07c8315151e 0x146c3a98d070722) (w 0x26a207cc01f002a 0x170400e81ad1626 0x1d042fb853b02de 0x24ec2de85b701d6))) (q (q (w 0x26c4094871d1dba 0x11c20b85b311fe 0x55a0c3c51b0a9e 0xc540cd8a8f14fe) (w 0x1ea45498a2d030e 0x22e445888af023e 0x16cc3a987071a0e 0x2bc00a801f01f2)) (q (w 0x341c0948ef681f3 0x5400f80f911fa 0x6cc65082c881f3 0x23f428d8753122a) (w 0x17dc38388b11526 0x54683813911ee 0x3e600f80f9026e 0x175407d800f10ad)))) (q (q (q (w 0x2d6471d85f50bda 0xc547808ef114fe 0x55e000896f130a 0x305c0c3c65f0c55) (w 0x17b4397803c831b 0x26a437c8df50b5e 0x268c38e844b07e6 0xe0c4f841a99362)) (q (w 0x28b42a781a90596 0x146c0f6853710ba 0x6a20d6c11f058a 0x221a0d4c445070e) (w 0x3c041ae824519f6 0x153c0d486fd062a 0x42429c885d145a 0x55c0d680d901f6))) (q (q (w 0x55e683811f0a36 0x283a0d4c1e5126d 0x86c2258c17030e 0x1d3a0c3c42513e2) (w 0x250c225821b031a 0x6a416281870086 0x14dc2a780d9084a 0x22bc5498a2d0a72)) (q (w 0xd0409c87071162 0x146c683811f02ae 0x5407c87530002 0x96c4cd4157803e) (w 0x261c0c6c6fd030f 0x341c09c827a8353 0x3e43a981570352 0xd7a0abc01f002a))))) (q (q (q (q (w 0x1c7408f8c290fa2 0x25bc4c28d070dfa 0x5840d541a98002 0x144433b86c88357) (w 0x6ae6fc81aa835b 0x16cc0d541b382e2 0x3c2412288868357 0x3ec0848df91362)) (q (w 0x16cc0d481b30356 0x7c00a875302ae 0x79462e41a981f2 0x6a41a08d071e2a) (w 0x7c00a80f90ea6 0xda401040f982ae 0x862db851b088e 0x55c2d980f90ef9))) (q (q (w 0x31a00ac0150ea6 0xda427440c7861a 0xa8419840f9804a 0x3d42cd41578a76) (w 0x128448f41a981e2 0x168c1f18ac48357 0x24fa0d9c129023e 0x105c4b08331004a)) (q (w 0xc1c0d981aa83a7 0x312c2da859b03a6 0x14e445788b90ee6 0x1c1c4588a930a76) (w 0x6a428d801f1a0e 0x73449e41ab802a 0x166c094836d0bee 0x841838156839b)))) (q (q (q (w 0x11c20b81250366 0x33a010c51b0a72 0x240448a871d076e 0x152c2cc819b0042) (w 0x6ac0e6811f0352 0x22e445887731526 0x2bc00f8d070e0e 0x37842a74021802a)) (q (w 0x8600f851b0042 0x2404683813900ed 0x8600f8021026e 0x1de2fa85ed07c1) (w 0x321a0abc5d90475 0x29340ab885f00ee 0x71448a86fd0bb2 0x1d4c19180f103be))) (q (q (w 0x243203bc0150042 0x1a8c11382470c72 0x1bf442f8d6706c2 0x293434e86d5060e) (w 0x16cc661832e82af 0x24540ab89150a72 0x1dcc08f80af11fe 0x22bc3a988911172)) (q (w 0x14e42d9801f1a0e 0x22c4549851b00ee 0x2be00a80210e0e 0x153c02382070f05) (w 0x14e426388af145a 0x22c4549851b0a76 0x2bc68381250e0e 0x1de00f801500ee)))))) (q (q (q (q (q (w 0xc2470281e311e9 0x23dc38388b90ee6 0x540108d070272 0x8600f8077026e) (w 0x24a03bcb351165 0x2be010801501ea 0x146c0498e491895 0x28a092c021002a)) (q (w 0x1cf401c869b0d3a 0x2a4c29d8425043a 0x28745ec886b0b66 0x47c0b988ad02e2) (w 0x1c740fc81fb0a36 0x1a74309873c8073 0x66c38e8a950936 0x163c043847103f6))) (q (q (w 0x28c38c81ae8147 0x14cc04382c5023a 0x267437e80010a96 0x37ea051c71d03f6) (w 0x329a0abc5390b66 0x17142ea81a98d6a 0xd5c37587d10c9a 0x112c4de8b991c32)) (q (w 0x2174516854f088a 0xa2405189b702ae 0x1bf438e80390336 0x146c0fd899d138a) (w 0x24c0d18001018a 0x9414f8e4e8073 0x2a4c559832f0a76 0x22e445881350ee6)))) (q (q (q (w 0xc2438381631a0e 0x146c05781250072 0x54191801f0002 0xe60108161020e) (w 0x24b2051c4cb1309 0xb14493844b1c5e 0x28c22281ef123e 0x3643a9811f0002)) (q (w 0x4e446a40a381ea 0x28b42a780f50146 0x341c28d8707115e 0x540108039003e) (w 0x1dcc14989328147 0x109429c85b31172 0x22c4549851b0a76 0xcca057c1ef0e0e))) (q (q (w 0xe542db830d01f2 0x58408380af1c0a 0x1d4c02388b90ee6 0x2a4c28d853b0a72) (w 0xa72023c7071162 0x3c01e40af801e 0x28b4023854e807b 0x8400f8d07115e)) (q (w 0xe4383851b0146 0xe4c7274015802a 0xf9c14a401f804a 0xe634787ec8043) (w 0x2272023c4290901 0x37dc0d640a38192 0x2b72062c2ff0cee 0x3e61de85c1007e))))) (q (q (q (q (w 0x3a0a010c3eb0041 0x3bc3b441258852 0x197c13a415781be 0x19944ae41638492) (w 0xa120d5ce190dd6 0x6be51f866b0d1e 0x89c12386391411 0x28520d9c67f0cfa)) (q (w 0x38c4df87530582 0x44bf85e31356 0x232a071c015132e 0x28b44488a450366) (w 0x1a0445888af0db2 0x33ec50a41cd8cfe 0x26fc42f81d38ea6 0xc5437e8bf706b2))) (q (q (w 0x3c040e989be83bf 0x2c9450e811f187a 0x38c0ef81b3112e 0x265c000897f1356) (w 0x38a429d40e3802a 0x8e011875883a7 0x7ec4978041121d 0x543a989bf03ea)) (q (w 0x174536404181c6 0x63c0118ec1121e 0x111422984250cee 0x294c31b81d313d6) (w 0x224450483070622 0x37d43d48a930db2 0x1c1c45c88b1115e 0x19f425186810a36)))) (q (q (q (w 0x44bf89d70cfe 0x10450a871d01c6 0x178c011c015132e 0x4e4021894a83a7) (w 0x74c0208a151a0e 0x10e00a899701c6 0x285401183f30e5d 0x2154000897f0082)) (q (w 0x265c021810901f6 0x38c0e98137121e 0x47c4534023802a 0x10e2ec83e48083) (w 0x38e5e98753142a 0xc24383877b115d 0x243c071892e826f 0x27aa071c0f101ea))) (q (q (w 0x294c4878425031e 0x22445048b910a76 0x22bc6fa894b1526 0x285438e89cd1162) (w 0x19fc33e87530e0e 0x4dc4d5800112fe 0x74e00a851b0046 0x26fc5fb8cf90365)) (q (w 0xf7c37381371356 0x178c07181d3137e 0x4dc4d5800112fe 0x38e00a851b0046) (w 0x1bf4458842b0399 0x25fc33f86810e0e 0x8c09b89ab0002 0x607180150a36))))))) (q (q (q (q (q (q (w 0x312c2df83a110dd 0x24c40758912802b 0x38e5448bbe8047 0x217a09bc58d0cf1) (w 0x1bf41ac826f0552 0x7364828f008367 0x23da0e9ce9d0471 0x12ca0efc91701d6)) (q (w 0x131c75e41ed9c9a 0x8ee25483f88473 0x3ec482872b13bd 0xc540f6425b8212) (w 0x9ee747827683db 0x96e472831504b5 0xb3c48180c906ad 0x19c472f827104ea))) (q (q (w 0x8fc10d88e504aa 0x28644f7832b0b82 0xa1610b8b6084ff 0x232214ec6ad0c8d) (w 0x2cd40c542a18b8e 0x2d8c51c418b852a 0xb065998b34854b 0x244a165cd9b1b79)) (q (w 0x2dbc5e442ed83ca 0x244c1528bc88623 0xa96498851b0046 0x30617f80c10e99) (w 0x1b1a193c6951191 0x170439d82f10d66 0x244c0118b7086db 0xe462fe88c88707)))) (q (q (q (w 0x253a1c9c05d1465 0xb4c1c983d51a76 0x9e4138822705ae 0x277a1c9c4a905e2) (w 0x9e41388399809e 0xcfc50d809501fe 0x7bc489839319ee 0x36e21c9c21b0cd6)) (q (w 0x202454987a7164a 0xe1c4f743bd900a 0x154c02c8a0d0896 0x1e4516827502c6) (w 0x42460589df10ba 0x146c33581ef1342 0x58e47187290436 0xfce347866b0c51))) (q (q (w 0x33dc6088b610529 0x9d413c82cd0b82 0xa54481849e87f3 0x2d8418c8035083a) (w 0xcfc60883370c56 0x19c410d825519ee 0x1fc03c88868857 0x11567358628888f)) (q (w 0x123e08284a9067d 0x12aa1fcc21b07f1 0xd4735415782ae 0xcec24fc62b0c52) (w 0x42250c6dd0dc2 0x110a251c5c70bae 0x18a426784ab843a 0x19bc39e86e30c4e))))) (q (q (q (q (w 0x132e69486a4898f 0x270a12dc00104b5 0x96c489459983f6 0x23fa12dc001135e) (w 0x96e12d8c2b1c96 0xd641fd823b10bd 0x43c4ef82450dfa 0x16fc49888e501fe)) (q (w 0x253a11dc3150002 0xfee08f8129151e 0x3fc08783a513bd 0x437e831511ca) (w 0x178c16189ee821f 0x1c645068bd917de 0x43c0118b7300ba 0x58428d823b07f6))) (q (q (w 0x1e82087c3150002 0x59c506823b9d1a 0x9bc138805d0cca 0x170404a823f0436) (w 0xb0e000851b075a 0x1d0408c80c912e5 0x46618a8cb51902 0x47c09480f9129d)) (q (w 0x46413f80010586 0x14cc53f895b0046 0x3e60008a1902c2 0xcac08cc50706d9) (w 0x3e42e285d51192 0x44d7810f1432 0x86c250870a81f3 0x3e4087c1370cde)))) (q (q (q (w 0x14da07cc53304b6 0x16fc09c813790d2 0x24c42128445129e 0x7bc0c7838703ca) (w 0x25413c425b8a36 0x253c03c8bdf07ee 0x4e408486e30846 0x58c4d084a1093e)) (q (w 0x19ac10d88e303de 0x3e439484030a66 0x4bc1c941638002 0x58c13fc913054a) (w 0x9fa0b1c00101f2 0x407c816304b6 0x1c433b89ee82c7 0x7f419488f115f2))) (q (q (w 0x178c5b9805d0182 0x244c011812f17b2 0x24c42df851b03f6 0x3e40b189c303ea) (w 0x1e421140f98002 0x19ac1fc83f300fe 0x28fa0b1c21b11c6 0xac22186e30baa)) (q (w 0x19ac1fc83d707e6 0x450c85330436 0xeb404a8dac84b7 0x96c33b842b0d1e) (w 0x3b0a12dc0011432 0x3e412d427f8d6a 0x11147008a0c81f3 0x28cc6de8bbf044e)))))) (q (q (q (q (q (w 0x253c3d083d5145a 0x23c403881e302da 0x146c4f781f30cd6 0x448982a5025e) (w 0xa862eb82a084b7 0xa9635882f117e9 0xb0e34884310c5d 0xdb62f685f51191)) (q (w 0x1c7415285c11805 0xe4630283908727 0xe966f98c11093d 0x3e4087c533021d) (w 0xfe62c9867881f3 0x3e40008b671331 0x10ae03888dc81f3 0x116c007459382da))) (q (q (w 0x17142ea81e68b37 0x13dc04a827a8b3f 0x38640d5831b146e 0x13bc23741ab848e) (w 0x18ba13dc499093a 0x168e338821d0872 0x28b43d388651b71 0x28942dbc7f90ffe)) (q (w 0x376c13d45e9825e 0x24140a4821d0872 0x24c213dc0870ce2 0x1a0607a867983de) (w 0x3812342cbe1083d 0xb3412946d995b2 0x1d3e13c82750e57 0x1e7a3acc4251a59)))) (q (q (q (w 0x1a323b3c5bb0b6a 0x1dc31e477d9136 0x89c11f835505f2 0x19ac10e827504f2) (w 0x112c5df886d112a 0x428d8719141a 0x27ba03bc11f0dfa 0x1fc03b8a6904f6)) (q (w 0x4489854b120a 0x8162fb820480ef 0x1c6450687b30cf1 0x1434221427b8002) (w 0x9ac34981f70d96 0x1e44ef831d06ba 0x14cc17c827b00fe 0x8144a7819b0dfa))) (q (q (w 0x286407c84710002 0x19d4237426b8002 0x19dc1c3871904f7 0xb1408e808705f2) (w 0x66c13589ef03de 0xc8c2a5853300ee 0x1de000891301f2 0x47618486d91895)) (q (w 0x1abc135c6930d8d 0x26bc08e8678858b 0x28644e1851b00ee 0x1de000891301f2) (w 0x28b45df8c7f1419 0x3c428d81690f42 0x1d2c37383fa823b 0x4a44a785f707fa))))) (q (q (q (q (w 0x96c4d786fd023a 0x407c816108e2 0x29142f38b2a823b 0x28b4199832f004a) (w 0x16ec2da8ad1190a 0x5a45b887a30f42 0xc4449881e3129e 0x3c41cb89dd0a36)) (q (w 0x543458dac84b7 0x315c498871305f2 0x17dc1fe81e317be 0x4a44d7894f0dfa) (w 0x27bc33b825b025e 0x407c851b023a 0x44e180771432 0x4760fd891280ef))) (q (q (w 0x24c212dc0770002 0x16d62df83fb83ea 0x7d436cc3111261 0x146c0f5894f0252) (w 0x142c365478181e2 0x43c08a188f07 0x1de07c825b00ee 0x4a4078851b16e1)) (q (w 0x1e062f688c884b7 0x2dc23c3c3cd0811 0x111424b4789825e 0x16cc3b6478d80ba) (w 0x1e4e18489248f23 0x28d22f4c0f10bd1 0x1a4c365479587aa 0x1de5ae80768f2f)))) (q (q (q (w 0xd3415f829f050d 0x114c2288e5a850f 0x154c012880e853f 0x3814198853b0a72) (w 0x20245688a93164a 0xc2428d834b100a 0xcc64ba8a1c857f 0x3c4197801f16b5)) (q (w 0x17142ea88c8803f 0x17b435088c88f33 0x17641f28a4d0bea 0xf3c00143e58336) (w 0x1adc1ff8b7e8007 0x1a0407c46a18df2 0x2a8a3d5c0011226 0xd4c1aa869d0366))) (q (q (w 0x87437e8c8710be 0x178c4d7890500fe 0x14e427380ac8367 0x28b443285530b3a) (w 0x24c470287f90ffe 0x277428d81c31bce 0xafa056c1b30612 0x253a15fc5e507aa)) (q (w 0x1ca40d982bf015a 0x24414f40ad93ba 0x28340da8553011e 0x1ad43db80c7145a) (w 0x14e4464886710ba 0x1f442d985c50baa 0x66c5878c870512 0xe542f2871d0dfa))))))))) (q (q (q (q (q (q (q (q (w 0x79449888f1129e 0x146c4d781ef03f2 0x448989dd01f2 0x13b2047c5e300ee) (w 0xafc53e40918bb2 0x3e43d580ad011e 0x1dc48989dd0e52 0x2a7429c408f8002)) (q (w 0xe540e485b30362 0xa24498894f0fa2 0x66c0218205190e 0x47c2f1871d0dfa) (w 0x428d89af0d02 0x2b609c8a7c8087 0x244c07c808f0086 0xfca021c00100ee))) (q (q (w 0xc9a047ca3f0dc6 0x31e39e85f50bda 0x3d449885d9011d 0x16cc04741b38002) (w 0x241410e81b317b2 0x6ce0008913135e 0x1cf407a85b317b1 0x66c1f2869d1262)) (q (w 0x44d781b30e3a 0x29a40438aa68367 0x28342a7844b13de 0x2c3c27986b509ee) (w 0x232442e85f5145a 0x16cc2e285d50a72 0x1a74498873d01ea 0x1c7437e819b07ca)))) (q (q (q (w 0x146c4d781b3023e 0x29f20d9c0011226 0xc9e184833107aa 0x24c407a85871c09) (w 0xc9a1a9c5b30bb2 0x3e402181b3015a 0x166400080771226 0x2f0a021c0011226)) (q (w 0x6ce1d78407012a 0x8e62f285e70471 0x2912193c29d0529 0xe14197853b0472) (w 0x29ac5688a93145a 0x5a45b887a30f42 0x17640f1894f0252 0x2774394851b0346))) (q (q (w 0x1dc07c804301e2 0x14343f742398002 0x26340d7871f0a0e 0x1da1d7ca3f011e) (w 0xf9600089af142e 0x38143e88d871489 0x29ac5688a2d051e 0x1e8c3d0871d0dfa)) (q (w 0x4a41c181690b66 0x8e449883e5129e 0x3c40b083230a36 0x26bc07c80430806) (w 0x271a11cc0770002 0xe0e1848e050ff6 0x1e541f2c1e3129d 0x139e1c18931025e))))) (q (q (q (q (w 0x3e402180010472 0x13b62f187148473 0x270c38e80c70e29 0x31e00080770472) (w 0x1dc06386090e29 0x1de00082391386 0x2b443f4839d1449 0x1e8c63683d907b6)) (q (w 0x24c46e785bd146a 0x7ac4a7825b03ea 0x3954063c12f13ba 0x10c0788077135e) (w 0x411c89c301f2 0x1de38e80ce8087 0xa4a01cc5d90071 0x14ec29c84250b66))) (q (q (w 0x17142ea803c819f 0xe7609481688527 0x71a021cb670085 0x378c43841c78bbe) (w 0x146c5ec85510b66 0x2422143db81e2 0x16f670383288b3b 0x13e4643469d8e96)) (q (w 0x287238ac71d0e92 0x7f45ed47ab978a 0x1ed65e28bbe8f5f 0x4923dfc5c5015d) (w 0x1d846ca4125882a 0x1e3c46047c186b2 0xc241de834c8f87 0x32c435247c5825e)))) (q (q (q (w 0xffe64383ff0b82 0x5aa3e2c0f10f89 0x1aac36047c78ff6 0x1f3e2d288c88f93) (w 0x15345518a6b09b6 0x321c71687150d6e 0x25a23eace070652 0xdc7138443076e)) (q (w 0x1a3c32c86270c52 0x1be43ea47e18c3a 0x1f8e166864a8fab 0x4723f3c139129d) (w 0x1ec4ef411d96ba 0x10e4111862a901b 0x20464b48442901f 0xf8455148138446))) (q (q (w 0x1adc40b854d0b4a 0xca46438e2d0e2a 0x1ca448686f91c0e 0x1fbc28286ca87c3) (w 0x189c38f87850862 0x6e43c245a58c52 0xf860fd83e0902b 0x9da40bc31b1ab9)) (q (w 0x1b8c2d2481b8fd6 0x16963478c030372 0x16f42a686b71c59 0x15343c28abc9053) (w 0x193c3478c030752 0xed4409482b8e3a 0x1a3c3f086290c4e 0x204e32789550c3a)))))) (q (q (q (q (q (w 0x1a3c10e88110c4d 0x27ba408c61d07e6 0x2d744f786690b4a 0x7ec2d28906905f) (w 0x20c641780010c9e 0x2afa41ac2ed129d 0xea447d854d0fd6 0x194c327883103f6)) (q (w 0x1fae1f0811d0002 0x1fac08e86510001 0x4a44a7411d87c2 0x1f1611887c487c3) (w 0x8a2d2c6690b49 0x4bc1ed47eb92b6 0x39b2063ca11018e 0xea43c283db8a22))) (q (q (w 0x2d744f7882f0753 0x2b7408f89d0905f 0x81c18684e89063 0x13a62de8c86840f) (w 0x20ac00048378df2 0x39bc026808a9057 0x2c00788749073 0xa1c743483b8022)) (q (w 0x16dc1de85e9168e 0xc241a080cb025e 0x16de41b8a08850f 0x29aa003c287000d) (w 0x33c212dc25b0b66 0x1c7412d89950b7a 0x178c39485b7000e 0x20ac4174007823a)))) (q (q (q (w 0xa1e010883084b7 0x1cb22dbc7fb0665 0x28b43bd87a710ca 0xc2451287f90ffe) (w 0x1ac46b345e98a36 0xa1e27682868e5b 0x1eac23c847714f5 0x153223bc12f0002)) (q (w 0x11e640886c30d5a 0x1ca44ca8a5f05fe 0x1a3c23c44ed8c9e 0x104223cc2ff1352) (w 0xed410f8021102a 0x86c1d2477b99b2 0x26bc50b894e874b 0x28343da87c50252))) (q (q (w 0x284428d80750faa 0x1eae4cc80f113ba 0x2002063c0c7135d 0x31c03b83ed0dfa) (w 0x152c4cc87ab1306 0x1ed2063c71d02c2 0x4bc3ea8a0d0fd6 0x31c03a81610a36)) (q (w 0x30f40de8be28f57 0x6f653b83b51992 0x26bc3d582811305 0x2d7429980c7037a) (w 0x31e12d811d02c2 0x13b4078800708ed 0x31c00088130ca2 0x474299825b08e2))))) (q (q (q (q (w 0x193c03b8478800f 0x4740b0854b000e 0x96c23888130ca2 0x1e29980c70002) (w 0x3c41a080cb0bd1 0x6f41438478837b 0x1c1c283b70a9a 0x193c08e84ed01e2)) (q (w 0x96c23888130ca2 0x1e29980c70002 0x204c00383b50749 0x11c406380010c9e) (w 0x6a2003c53304b6 0x25a460186c30e3e 0x3aa431382ad054e 0x26f4347861d0c52))) (q (q (w 0x31e32782550ca6 0x133c26a87ed1319 0xfcc313821d0886 0x19444de868f0c3a) (w 0x31c4b8864f08e2 0x6a60d981c6823b 0x22b40cd82ad1bb1 0x219c3b98e1b133a)) (q (w 0x6a449080f50a72 0x300c2d985a3070a 0x240404381a70d1e 0x262432787290a36) (w 0x1c744db80c712e2 0x2d744e18001023a 0x1d520d9c0070a66 0x1ea43ad893d05de)))) (q (q (q (w 0x6f449088670586 0xe140d485390412 0x1a3c60185b312ca 0x146c0d980f1034e) (w 0x25c44c4864f0e52 0x47438e89b7018e 0x14cc5ae89c30002 0x1fdc14e40c7800e)) (q (w 0x1b0208ec6f9052a 0xa5465386ad0a0a 0x1a3c60181b90e3e 0x1b0c24387e2834f) (w 0x69c2e086ad0d82 0x187468e86270862 0x195c32989b7137a 0x4f20d3c68f0c9e))) (q (q (w 0x1b0c3658cbb0922 0xeb432882f1136e 0x187460189bd0b82 0x86c1eb86290dc6) (w 0x193c34781a712e2 0x2d7400389c30002 0x1c047214007818e 0x4f6040880c818f)) (q (w 0x69e20383c10e59 0x1d2a0d4c6b30d81 0x359c42f86af0f9e 0x2a8c3a086970d2a) (w 0x1b2a0d9c6fd0e3a 0xab431441b9854e 0x1b6c36e8c031d52 0x2ec40e3c6670d1e))))))) (q (q (q (q (q (q (w 0x3aa40dc862884b7 0x1cfc2e686e31a32 0x6e6334868f0e86 0x37e437e85af0f31) (w 0x3aa415386288503 0xf0c1b98d94850f 0x28fc60185d90552 0x1b7437186eb0c3a)) (q (w 0x144436082d1050e 0x27bc334868f07b6 0xbbe12d80070806 0x173468c81a91191) (w 0x3aa43718a3f0bbe 0x1a3c0dc83c1080e 0x31e44a741b98cd2 0xe0c07a839505da))) (q (q (w 0xbbc4d781b91262 0x96c4cc89ef000e 0xbbe68082948373 0x157a1c1c1a70389) (w 0x1b8c313862912d2 0xe96333868f1806 0x27b21d6c6591b19 0xeb450686550896)) (q (w 0x824105820d1122 0xc34185896510ba 0xd4c39c85390daa 0x2774508851b0b66) (w 0xd4e6bd868f000e 0x18ec5af806d0465 0x224c36a830d0616 0x193c6428b230896)))) (q (q (q (w 0xeb43148425141a 0xf0c14b82ad18c2 0xd4c51f86e30e42 0x277450884030a36) (w 0x35ec1c2868f000e 0x379c4cc893101ea 0x6e60dc825b1306 0x96e34d85df0e79)) (q (w 0xf0a1a9c06302d9 0xab431643c186e6 0xf5e1848e048787 0x2faa0c1c5a10305) (w 0x139c4d744078d6e 0xbb600382ed142e 0xcb223bc8270f0d 0x1c543c044798416))) (q (q (w 0xa3c34d87d10e96 0xa3e38e8a6b0e7a 0x30e2243c5771b01 0x15bc75b4491862a) (w 0xb0e33482c289db 0x37aa2d0c7011a01 0x180c0cf45a38cc6 0x177e2908da0833f)) (q (w 0xa322f4c6531d11 0x1c0c75c428d8e06 0x62e254818a8d67 0xa7a1b4c41706d1) (w 0x49c3ca429f882e 0x1cb633389ca8d87 0x6aa39cc0e91721 0x105c77a41ab8cca))))) (q (q (q (q (w 0x150431087108eab 0x174439e85830dbe 0x9f23adcbcd0db6 0x58c101427d82c6) (w 0x1e0603a8a6c8407 0x36543538cb110bd 0x1a9e18a86f7184e 0x1cb65d886dd0e59)) (q (w 0xffa1fbc3f70eed 0xf541a843ff8bee 0x1e1e299872c86a3 0xa4e2d782931bf1) (w 0x1b2a3cac07102dd 0x1b02263c4c705e2 0x1bdc5f447ab9bee 0x14cc5d7872c8f6b))) (q (q (w 0x253c2f18e7c8f8b 0x1bf4176885f18ae 0x8e4327851115f6 0x284400384e7135e) (w 0x1f144cc89130372 0x1b6c373836085db 0x7a43ca88f08f9f 0x16cc52788670f52)) (q (w 0x6e420181e3075e 0xbb44f78913000e 0x1f1427347d58f8a 0x24414744e7800e) (w 0x16cc5df8a0d080e 0x1e845b886fd145a 0x1f544a78129073a 0x8e432784030a36)))) (q (q (q (w 0x27bc50880070372 0x244c27389af05da 0x8e60f287c51332 0xc241ea81390661) (w 0x11bc02b819a851f 0x14441c3871915f6 0xbb637e85af010e 0xa3a140c281135d)) (q (w 0x253c1408139057e 0x284439489990472 0x8e600387c513ba 0x1702140c669152d) (w 0x14344b486c10d5a 0xeb431382230886 0xa3e34786590c3a 0xafe43389ad10b9))) (q (q (w 0x244a198cd270c75 0xe8c6b3440782c6 0xb220d9ccfb0366 0x1a3c6018629066a) (w 0x33ec1c882a30dba 0x1c7432782a385c6 0x36bc12c84088593 0x2b1c5ec834f1262)) (q (w 0x21c4413880b0f7a 0xf5438e851b0aa2 0xb244a78139000e 0x8e40d989af13de) (w 0x16cc3ee42598f8a 0x20146fc836f1526 0x37d45068231181a 0xb244a782590bc6)))))) (q (q (q (q (q (w 0x6cc4d7871d000e 0x9663e289ef0472 0xa8e38e86690545 0xb2609c812f1069) (w 0xb2438e85ad17b1 0x1f1411c81b3135e 0xa8e15189ee8593 0x16cc29f84251e4d)) (q (w 0x28e44898a690c2e 0x20242228a930f4e 0x253c6068351100a 0x283411885110546) (w 0x96416485e31bea 0x1c74003851b13de 0x1f1411c81b3135e 0x1a841fb8e4084b3))) (q (q (w 0x2a4c1c442a38e3a 0xa8c5068c5110d6 0xa8e3e282390a36 0x4e43b7828f1419) (w 0x26bc29982a3129e 0x11c43e282390366 0x253c1638c028547 0x112c32a823106a2)) (q (w 0xa8c2f18df5141a 0x1c74003851b04b2 0x1f1411c81b3135e 0x8e41c989ee84b3) (w 0xa8e3e282591306 0x6cc4d7812f080d 0x283474b8df88367 0x6cc16485e31bea)))) (q (q (q (w 0x1f1412c89830546 0x1e820d9c71d0472 0x7e447842398eea 0x11ba151c2eb04b3) (w 0x2b94288868f05c2 0x1b5459b42c78ce2 0x125a164c12f0596 0xb4c1ee42cb80ba)) (q (w 0x12445ac81cc85c3 0x36c435341cd862a 0x196c35a864085c7 0x2d5c48343518c3a) (w 0x23ec075891a86df 0x8c432a8c1e8713 0x1bbc00885308723 0x29ac0d083170b8a))) (q (q (w 0x347435b85c1052a 0x187432d83510c82 0x24321a8c6f10e3a 0xe441a88e0901d6) (w 0xffc0ef83d50272 0x152c1c484eb06de 0x1c28d85330e52 0x1bc45f4871d158e)) (q (w 0x6cc0dc82e317e6 0x249c07a898e83bf 0x202c44a894c85c7 0x1d321a8c87110da) (w 0x141c35786c7059e 0x2a8c3cc85c10bea 0x6e40ef868f1bf2 0x1c2436d8eee8373))))) (q (q (q (q (w 0x7142ec87290b1a 0x6cc07880f90c9e 0x4400241df8372 0x131a002c5ed0e5e) (w 0x1764299872914be 0x193c0ef81c50122 0x6cc0dc80f101f2 0x77e2c68d5281f3)) (q (w 0x77c048868f098d 0x3e448780430c9e 0x7140dc85330bb2 0x1e1c0dc83f90366) (w 0x2434075892c8087 0x6e4087804281f3 0x3c434089128087 0x10c4cc80430366))) (q (q (w 0x6cc06c8484821f 0x6e20efc10f0372 0x6cc0ef802302c6 0x1b02021c043021e) (w 0x300c28885c10d62 0x2e4a087c68f0e3a 0x10c000864f050e 0x2ba0b1c61d0d1e)) (q (w 0x175435780bb0ca6 0x14446fc86c10b8a 0x6ce347864f12aa 0x6cc0b1810f051d) (w 0x10c000864f0a66 0xeb41568ea8821f 0x2cc408e41638c3a 0x14443e4411d812a)))) (q (q (q (w 0x17142ea84430fde 0x189c10e8039075e 0x193c299861d075a 0x10c00384030002) (w 0x14da01cc68f021e 0x824212832d15b2 0x6ce34783f30c4e 0x17142ea85af0175)) (q (w 0xfca0dccdf90dfa 0x2c00780110846 0x17142ea85af0412 0x1c746fc86fd12ca) (w 0x77e347810f0a36 0x2a8c78d82ed0705 0x19440ef80f51bf2 0x4327854b0372))) (q (q (w 0xe4087868f0086 0x2ec36e85ae8373 0x17142ea83850366 0x37e455183090b66) (w 0xa4a0d9c68f1352 0xfcc3b986dd1c36 0x259429c820910ce 0xe146fc85b30e3a)) (q (w 0xb1a0efc68f1546 0x2ac41c380870b36 0x77c07a81c505c6 0x37e42e285d50bb2) (w 0x152c0dc81b30ca2 0x43c000864f0a36 0x167a0d9c0430072 0xbc404883af0d5e)))))))) (q (q (q (q (q (q (w 0x263c28883db0d82 0xe40d989950ca2 0x100c000864f0d1e 0x1e0878043000e) (w 0x108a01cc0111281 0x46400780110016 0x17142ea86e31806 0x1c10d808f07e6)) (q (w 0xfc1b04007821e 0x10e5218168807f 0x2ba047c71f0e79 0x2b32048c5c90bb6) (w 0x29aa087c1010a52 0xcc2a441199052 0x274a019c4411712 0x2c2a0d9c5c50baa))) (q (q (w 0x23220dcc61d0cba 0xa520efc5c90bb6 0x144457d4287859e 0x187410e8b888527) (w 0xb8e185832e858f 0x1072176c2eb04c5 0x110421d800f0022 0xd4e09683528617)) (q (w 0x32c184820b017d 0x2bd400840bf8682 0xe0e1848b968417 0x2e021c8c1a715a9) (w 0x148c7554393825e 0xd9601083648747 0x25aa1d7c5bd0e29 0x1fec70d43db8462)))) (q (q (q (w 0x8c472e43f382d2 0x11a21fbc3090ca6 0x291419743f989ea 0x1e8c3d08ad1145a) (w 0x19640b143ff82d2 0x80438341638d1e 0xf6e09c83da8403 0x22ba1fbc12f07ed)) (q (w 0x398c38343db87b6 0x23c403889ee880f 0x1a5c15486c6890b 0x23da273c4f1098f) (w 0x1002278c139025e 0x151a200c2890516 0x2c0078421022e 0x166e34d830b0022))) (q (q (w 0x3a42cfc5b702dd 0x2b5c24145ad872a 0x6bc38f830a8b6f 0x1b4c19845bd947e) (w 0x1b5c198cb37069a 0x9a42a342c98592 0x139c58742698c5a 0x139e35786fd1ace)) (q (w 0x38922e4c5ed1be9 0x19064f785db80ea 0x2e7a302c6050579 0x2f0c14a465b87e2) (w 0x1b8c3908285012a 0x386a142c66b0d1e 0x4a41ff468181d2 0x28fc14285bc8d37))))) (q (q (q (q (w 0x1b4c52942858ba2 0x178c35186a198a2 0xb2609782c88d4f 0x112c16446ad8462) (w 0xf3425242c98462 0x4bc4578c9d176e 0x1b6e2c08db68d6f 0x185a38cc0c9022d)) (q (w 0x3892284c5810a12 0x1e02390ce350f42 0xbac45d476f9706 0xc2c2cd85568eeb) (w 0x3c21045578ba2 0x43c08886e504b6 0x174418585571c1e 0x9fe2fa827e821f))) (q (q (w 0x2422164c6550591 0x195c22586ad03f6 0x354003897913ca 0xa3e14787e08aaf) (w 0x1ce42cdc1eb1289 0x1c4bc89e50cae 0x32464b46ad81aa 0x26441da8cc91db6)) (q (w 0x26940fd89090d5a 0x24a414789f50aae 0x3544fd868f1c22 0x1ddc1e0428f800e) (w 0x1b1c2638373059e 0x141c2fa86af0e9a 0x37e455185d90366 0x1ca41478a610e3a)))) (q (q (q (w 0x1c22147c00701aa 0xb442e081c70c22 0x6cc28386cb0d82 0x1a3c3338a63074a) (w 0x71e06a8007051e 0x141c0d9808f13a5 0x19ac17f8c0f0d96 0x178c2aa408f8d1e)) (q (w 0x4bc45786b7145a 0x6cc2838bfa851f 0x1ca45308df90cd6 0x71e0e380d5000e) (w 0x217a168c3a90b49 0x1abc0d943a59666 0x37e428886690d82 0x354003872914c2))) (q (q (w 0x18141a140d5838e 0x1cc17641c7973e 0xedc1da8ea885db 0x1a3c51f8a6b0dc6) (w 0xbd617a82948687 0xea620b84190a9d 0x2e3a1e0c069180d 0x74216406980d2)) (q (w 0xa3a20bc48308f6 0x3743b444198896 0x18cc2aa44c781da 0x10822abca2d12d6) (w 0x19444c746058016 0xf9c40b46ad932a 0x112c5a543e79036 0x9a61e182688d6f)))))) (q (q (q (q (w 0x375a1e1cefd12e1 0x149c5a947098216 0x127402884928eef 0x1e1e59f828e80a3) (w 0x18f23e2c0e91c8d 0xd1e4488bb7068e 0x1aa071c0e30c75 0x1f343e9875d0c02)) (q (w 0x17c42bb856280d7 0x191459882948c03 0x1b8c39187250b42 0xfb4354879b1d42) (w 0x280438186590b43 0x28523aeca091356 0x26fc2f887531972 0x26ac50087030eba))) (q (q (w 0x28243308a111412 0xa4e1498a148ebb 0x1cfc156848b119d 0x1d2c50a885f0d2e) (w 0x158c5ea89bf0ea6 0x399c3818b6d10aa 0x19dc46c42ad8be2 0x1f2c32182f70106)) (q (w 0x365c1f68bf70e9a 0xab4373871d142a 0x1c0c5b688550ac6 0x18da156c5f11cce) (w 0xab44f5865119f2 0x19fc33e8563088a 0x27aa156c5f10e06 0x193c32887530526)))) (q (q (q (w 0x18fc44888af0e0e 0x1acc3668bed044e 0x19f4222855d17c2 0x17c431887030cfe) (w 0x1b945ea89bf0dda 0x1f442ea800a8527 0x1d2c50a8adf0d5e 0x56c42a87530e8e)) (q (w 0x2f544df82931832 0xab437286ed0a56 0x17c44d587031cce 0xbde2ac8ae8855b) (w 0x5b4077807503a5 0xbdc2b6811f1c8e 0x89c146894b0242 0x18dc31c8445089e))) (q (w 0x22e445787a91122 0x19fc33e82830e0e 0x19444d5870313ae 0x15bc2bb89f713d6) (w 0x28043ae85f1055a 0x4845ae8a108243 0x243 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,14905446628856175190060),(2,1004415980292964404),(3,16979255381),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,37783433354946641343717405),(15,419242000493701092102178197566111518703622),(16,106115691372716),(17,9150287705672744869909),(25,8560307184677793996933),(28,65894058146376852752597022),(30,981897982156128310),(31,74355690216365974753632406),(32,824256599485046807),(33,3468379744106631577620),(35,99135754514013029111234565),(36,864790092891234356),(37,128450951049373550557331463),(40,8560262142083443753095),(45,64987179143083960426365063),(52,1261037035473543173),(53,730469250679269274514310184966),(59,76472454166386937446080664),(71,1139527266910675028),(72,9335047913926496157736),(73,10268180508),(74,12483698857),(81,6641507992001781465140),(86,9150274177279461875735),(87,981897982156013608),(92,1135026966690889852),(93,1035947774888738918),(95,421967749017621098016838501415330152333316),(96,999905232900497577),(97,15237573608719084118071),(98,569517707961677439213285941417),(99,8781695141205171814550),(101,1491011),(103,102770059001050325406097428),(105,16712122584),(106,2072663),(113,2109625644049759195789689912344598),(121,864777998263328798),(124,8486204919017993052181),(131,548888),(135,76472601843936063990956184),(136,990910679572783237),(137,959372835784401053),(140,139103724863681),(142,589329584920792354773838282921),(144,58829643890713),(145,1396149973036507155),(146,262470492295739760873408970758),(149,14647012062339038109700),(153,6752323566078972657687),(155,27808503967456349481631766),(158,9150490368207477612664),(159,421964425521710937570674693505602948218884),(171,2150158272886700134584116373004294),(177,1139537712002793640),(192,2150128559605231334346751075393563),(193,10404391531424638009371),(194,12101532538946816909380),(195,135252010827828),(196,609133602681357536394053042308),(197,815247201609703581),(198,100617394552884),(199,110514073313433),(201,3210102802479491235860),(205,100616858050710),(207,139102650802335),(208,16980222140),(211,139100905988253),(212,1062977069368598703),(213,8523359642337515217046),(214,130855374028969),(215,139102986469545),(217,1139532215988371540),(219,102265185853589),(220,127007888842916),(222,3210116307782828728345),(223,118210990121095),(226,810733705034899477),(227,13892944031),(230,9150409318807817584760),(231,6715299436706505596949),(232,13490323631),(236,15168020649),(237,7261830578286269596025549368918039),(239,9335169515514951745656),(243,981897982156111924),(246,9076667382909313130665),(248,127556503576740),(251,13154754729),(256,36573843357957120254713887),(257,8191219159372641018004),(258,12282224793),(259,6896229739833882330754129684643844),(261,75566055071188231870718099),(263,1315075283132653572),(264,126454105686080),(277,108202919607636518030991401),(281,2150190453584585897409895756611588),(283,3456759802610970293228846808983953707041439748),(284,1265541735216627734),(285,10367534088020646502422),(286,135254829883564),(299,14899667116),(300,136349710483472),(301,139104999809181),(307,15503794352),(308,4787208281858330549579497157853352),(309,130855843791021),(317,70126184003803233058685062),(318,8191219159372641017920),(319,16980435151),(320,139103389163716),(322,16980287657),(323,105015844151468),(327,113945095885364726375833625),(328,972888033719558297),(329,534855084519510881119274623079),(330,12483674284),(333,16779108542),(334,9076843046387410395302),(335,262474421489161483201370275844),(336,1117014217448464504),(337,9150274177277985431593),(338,13490315433),(349,15839584452),(350,14899601567),(351,103064763508823717417771046),(352,1130534363924660398),(353,13758963876),(354,114363102265517),(355,1044962121438535813),(356,3800421132487614603289),(357,8560226109437932765193),(360,16980189377),(367,14905446628855839596585),(368,15503712431),(369,1387141674538803220),(371,7084207323526202368121),(374,89464347903048400192700433),(375,74357498236005666696650924),(378,102266461061265),(389,119861063303365),(392,37782068178760806374227988),(393,127006747828393),(400,100067639189659),(403,74357498236005666696560806),(404,12953575596),(405,103366375415977),(408,257522661221262924919569956886),(417,1139538263839088808),(418,12819202207),(419,1022571721747150195295640870967),(424,103669226418631032005124134),(425,1261055727171215367),(427,104465886920854),(431,1107989974220185750),(433,6715006691185854193687),(434,1040437629076996246),(435,981897982156218392),(436,262470492369558262365773406226),(437,105557411463192),(438,136354408792184),(439,7379400274594278998037),(440,126035017979635242799349786),(447,11437260579116945760281),(448,135254829916315),(449,11437274089915827871769),(451,110514207531161),(452,6198808653876867432469),(454,98967187406900),(456,139101979730077),(457,819741999438700567),(460,9150337241971252297848),(462,1261055726500126740),(465,1540282755446136851),(466,1071984268623208631),(468,188022797295683),(470,15839584420),(471,139104731390145),(478,770030744179842629739735072788),(479,864791192402862134),(480,123615875086324775648419849),(481,92363272028190),(482,1135012671898681500),(484,1135011022027219100),(485,70126220906302428560302276),(488,139103791775908),(491,11363577191111229612061),(493,113945058951344181303648287),(494,1892518),(495,137453853221047),(496,9150296695277598482455),(497,106115690315806),(498,136349978918942),(499,70126220802705890685010056),(505,2213857015963387609108),(507,36573806464465124410597401),(508,1004420378071195782),(509,136352394838044),(511,28412966764657727445843988),(512,864796144030818462),(515,36574064795469738422878230),(521,80273342496835),(523,812186592599899358982828531782),(524,113945095885364726577160217),(525,815235655193903188),(526,108311694327940),(527,109411205955716),(528,116008275722372),(529,124804368744580),(533,6641476425017444212745),(534,1459212463857246212),(545,954875284611965060),(547,9297920205609078169724),(554,70126036420842894237401220),(556,118211795869897),(564,963883583378350214),(565,1035941177416278150),(566,1035945575462789254),(567,1035945575865442438),(571,1950163646374445104),(572,11363464594523139973161),(574,120960709206217),(578,9150485859658302169097),(579,127008291610825),(582,15972687935),(583,815247201072816281),(584,100617461899397),(591,8560307180278673342613),(592,9113736524087724253348),(593,121509860581523),(594,14899724399),(595,120960776331472),(596,103915996954781),(597,7822338331541218074789),(599,112709740839044),(601,106115557138606),(602,113809252466820),(604,7933005268139210096788),(605,120406322233476),(606,10330559516384411435016),(607,117111478493331),(610,106113072857112),(611,15089733919008555704326),(613,135254829793439),(614,130567973429475023482552332),(627,139102113996983),(628,139104731513025),(629,6715317487940734992405),(630,139102651064453),(632,711652309847171095),(640,105015844151461),(644,999920077851173065),(650,106115422920873),(664,981902380739747986),(666,129755862401193),(678,139101174472878),(683,124825465155388385798840342),(687,954875284611965093),(688,139101979811997),(690,999917878962077846),(693,972895730502197383),(696,1130509071734243476),(707,1391662868097286164),(709,977398225181523992),(713,84631448849449059673645078),(716,136349710483520),(717,116561185243166),(718,954875284611965063),(719,2213847999418284015624),(720,1108013067185692855),(721,1108012517094449353),(722,139101711376572),(725,9076798003793396162695),(726,2398315440155648008200),(727,16980558031),(730,9150454324015550668885),(731,31435023117833409453539336),(734,1139531666299666601),(736,139100905971886),(740,16779108571),(749,10330568534579856269337),(750,972894631594926228),(751,1540281106178498585),(756,89464975227449398050234376),(765,9150589481488032718968),(768,1108003719927636166),(770,8043730788922128744582),(781,14295834760),(783,990910679572709523),(785,8597155632980245651604),(786,13208620918393862373446),(800,693321382779867170222953979929),(801,131404995559591),(804,74357498236005667501957255),(805,1071984270166769830),(813,13893116063),(816,2040039),(822,117112082866324),(825,1035950524204638342),(826,127557242003632),(828,136349710483484),(832,11363464595622852796441),(833,12544200348022356475909),(834,9076694401208206639236),(835,2150190453584401461496005454520324),(836,10330568516986596392967),(838,200118431744044),(845,28412966764657727848521748),(846,1139548161188806849),(848,886468435344661454830715985993),(850,1108007565802176671),(851,886468440104457354753797185609),(854,8486403092796035375156),(857,8191327264456335212694),(859,812120101642940573180854870041),(865,3136239256746529644569),(866,1071986467646464175),(870,100617260728470),(876,5030423856781230768170588828778516),(877,999920077851189449),(889,1040453574143320232),(900,574468561313719730156464185493),(902,136905708208297),(906,139104731390142),(907,864774699728445464),(908,6641530511650326749316),(909,1139531664621707438),(912,28412966773666026614890504),(915,9076816018191502762162),(917,1035927981732978822),(918,139104932757704),(919,14966947975),(923,1130533811484336284),(924,36573843357952170841579545),(934,15973728446),(935,70126183859670450447646854),(936,614085362838499057492575682680),(938,28715308949552778044293124),(940,1878109352213757972),(941,16980582613),(942,58830717894710),(943,1787965337157812228),(944,106115489980583),(945,124824616366432827151122451),(946,1823994134176776196),(947,2535563671855448907461402672087084),(948,1842008532686258180),(949,135255903707313),(950,1878051627853299732),(951,1764750391388116592179034271719444),(952,8191327264457945718919),(953,3547445),(954,215421213909605466986906886161),(955,990912328840241309),(956,135254829965484),(957,139101174423733),(958,4021867631414518071340),(959,9076797987298372477085),(960,84628017435285879810891796),(961,1062977069167222960),(962,12953534641),(963,62644534750803421608210869781671608345),(964,27808503967456348474646548),(965,1751958533056086060),(966,8560226109437797523465),(967,11363433064927097757716),(968,1878122546353291284),(969,11437373174605322559519),(970,1261048029516038161),(971,127557308907693),(972,1139547059999326328),(973,15503728817),(974,8043748802220925706372),(975,262470492037476332793191841836),(979,3514649),(980,3547417),(981,584377824726712307332129824964),(982,3318043),(983,900826031097847817),(984,3416349),(985,309516142871316460355549650973),(986,16711753911),(987,3547421),(988,3383583),(989,3514655),(990,3547423),(991,9335047910078071242792),(992,609136019684333936175377432744),(993,51177427936563469212387985891740778502),(994,4464580469337962520598),(995,1391626030229389320),(997,122058073063596),(999,1130507972356915350),(1000,1139548159443722414),(1004,3449129),(1005,3481897),(1007,3547433),(1010,1783483730447679532),(1011,9150296695277598728215),(1012,1819512527466643500),(1016,13490135173),(1017,32039854998555396720312336),(1018,120960709157065),(1019,1040433780048076967),(1022,3121461),(1025,1265544484197122068),(1029,3547447),(1031,1044959371854258309),(1033,76472380410938587771510889),(1034,139101174464689),(1036,1126030763626258622),(1038,127007351972033),(1043,3547457),(1044,139103724642493),(1046,3252549),(1052,4706014257261873500687430625394825),(1053,981897982156275784),(1056,12581147876616525348872),(1057,3449161),(1058,3481929),(1059,3514697),(1063,14610298737421724516418),(1065,3219821),(1066,80273342496875),(1071,12819292332),(1072,9298023808193663434908),(1073,990909029500231833),(1074,3514709),(1082,900800198816596040),(1088,954843394345042004),(1090,864771401797632064),(1091,1134987379439861884),(1092,963850593599782998),(1093,819735405523927094),(1094,1035908187637710950),(1095,684627416702812184),(1096,3383655),(1100,2941209),(1102,810728206269186100),(1105,657604719426961424),(1117,26296534901074886576562205),(1118,1134992872366907445),(1121,972894631460675720),(1123,3416445),(1124,1117012568181407864),(1127,118760745795717),(1143,1396149973305188390),(1154,9150409303414520447096),(1160,1531292598890307652),(1169,92369513152542),(1178,1044931881915711621),(1184,711649014467035166),(1193,1107989974488637606),(1194,1035937876733272169),(1195,900803498021822473),(1199,139102651064468),(1200,4464580473187864035348),(1201,1062977069368320145),(1205,15237433991081509568534),(1216,1035941177416278183),(1232,9298023803795214139540),(1242,15973810381),(1257,981901280825409620),(1258,99516809379987),(1263,1116972980930379896),(1281,2150098845719447346883892655210500),(1285,17613609726801645310645872814238875652),(1294,1540282755446382614),(1296,3468379737509561810952),(1298,11363577188362450542617),(1300,9076770979996205965510),(1301,972895731106570438),(1302,3383639),(1303,886458763716739087168616841238),(1304,3383607),(1305,2287643984011888607240),(1306,3136225745947647483926),(1307,1071984270166614182),(1308,1261055728110739476),(1309,846776247694729364),(1310,15973728467),(1311,16980590812),(1312,886458763938104537795170590758),(1316,1396149973036736534),(1317,11437373172956055117855),(1319,1531274456680013844),(1320,999917878962176150),(1321,108202919607636519910301769),(1322,3136315825085141401620),(1323,118211393167510),(1324,7969952822025367494789),(1325,11363464594523139842073),(1326,11363568183911840456729),(1328,130306355986516),(1330,138546787123230),(1331,119307280253000),(1332,119305065267224),(1333,16980345020),(1335,136350113136704),(1336,1391648023146627120),(1337,1139538263033782441),(1338,977373488384475176),(1339,139102986444981),(1342,136349710483486),(1345,65288635762643739615854622),(1349,2548021),(1352,1139534964633034930),(1353,3416405),(1355,139103792021700),(1356,1062973770363863209),(1357,13909259409475521249300),(1359,972894631594926281),(1364,122060556378313),(1366,2040040),(1367,8117540287063462060180),(1369,1387138925356941332),(1370,16711876823),(1371,16711876791),(1372,103366241001619),(1373,106115624304809),(1377,3088693),(1378,104465887019158),(1384,3416373),(1385,8560262140434176311432),(1389,1130524467044843668),(1390,855784546259771542),(1391,1108016912255041711),(1392,98966314680372),(1393,117658012532800),(1395,972895730300870806),(1397,1139532766012637389),(1399,1531270607113969684),(1400,2040024),(1401,16980287676),(1406,2287643992258964013076),(1407,968374537145335958),(1409,905329639316308104),(1410,972894631594893460),(1411,972894631594459269),(1412,1337604827618181168),(1413,1044959372659728548),(1414,1387154318989631508),(1415,139104731644126),(1418,103366375415981),(1420,1387141674270367780),(1422,1396149973036736550),(1423,103366241173677),(1426,3514711),(1427,1400667318371532822),(1428,1265559329550417942),(1432,8781695134059420057773),(1433,130857454665901),(1434,16845750444),(1436,1071984268556165296),(1437,810733700538114069),(1438,9076816018191838306482),(1439,8486403092793753395252),(1440,103366375415972),(1441,15975348768584749072392),(1443,11363577185613537116185),(1448,7084401004151520624668),(1450,139103792021668),(1452,99517749108884),(1453,11363577184513824161817),(1454,249),(1457,2793753),(1458,120960977617050),(1459,2039977),(1460,1139516820879220905),(1461,3210116313280386637844),(1462,9076798002144061571207),(1464,3394583760612538630164),(1465,27808430166937916458303496),(1467,1531332181376016466),(1469,153941627314198),(1470,11437274089914821238809),(1474,1396146124611698710),(1475,12101951365465422479368),(1476,1044959372659425413),(1477,1540278906014556182),(1478,968391031027835033),(1480,4464580488029794410516),(1482,120960574963913),(1483,11437274089915626545177),(1485,1531305793096949842),(1486,1108007568553975958),(1487,13893091487),(1489,7084252354570109820981),(1490,76169411045732989051043988),(1491,99517748904069),(1492,130857454641328),(1493,163279154610184),(1494,89464347903039054343880729),(1495,2040009),(1497,2039991),(1498,13208364209916567248966),(1499,124825649627337670324174870),(1501,12544348967910376710164),(1502,12544348967910376710169),(1503,12618036865013211799574),(1504,2040023),(1507,1261089810957910024),(1508,12544348966810663755796),(1509,959376134184804486),(1511,1108005919353659590),(1512,9150553435095270719608),(1514,137453383458999),(1515,1108003719927611542),(1517,900799093062967305),(1518,7822131103828367581207),(1519,137455463809183),(1521,74960337616136971368841336),(1523,1044953874296242312),(1525,1071984270166646959),(1527,31133234447846165530722324),(1528,100617461989524),(1529,2039961),(1530,15973556400),(1531,106115154460838),(1532,103366240837765),(1534,8523251546600475107475),(1535,1035937873579024425),(1536,105014636109975),(1537,16980590780),(1538,1035945576267300947),(1540,103366241058837),(1542,11437373174605322436639),(1543,139103791849648),(1544,124807187701924),(1547,124806717800596),(1548,118761685827734),(1549,127008023036070),(1550,1017921279804940452),(1552,108202919607636519171989542),(1553,9224227821401236897926),(1554,15839338672),(1558,9076667379610442629270),(1559,1040435979809628310),(1560,130855844028592),(1561,118761685926038),(1562,1126035161671917631),(1563,9076816013242291151026),(1566,106115154485398),(1570,954848893111279751),(1573,12544348966810663952413),(1574,1396163716931960851),(1575,1108016365787996358),(1576,12618036868861838114889),(1577,127557309161648),(1579,135254829940908),(1582,9297978755151536250903),(1583,138004548583588),(1586,16712007863),(1589,983027757818548728225922727940),(1590,122407650373614628820762655),(1591,122060556402895),(1592,14765719759),(1593,7379517371482253041727),(1595,26296424243129542303277076),(1596,26296534923593984560586772),(1601,3394583752915957219336),(1602,15384967400829514850324),(1604,11437260579116744433689),(1605,137455463161951),(1610,15827774829740914409480),(1612,139103120842942),(1613,9150589481488167305336),(1614,13909236883231651323929),(1615,27808430076882417189330964),(1617,108202698242201285109932073),(1618,972894631259308180),(1619,981897982156210240),(1621,1531345375045763092),(1622,9150553421901131186296),(1623,15973605566),(1624,16980082861),(1625,7084252332579876970517),(1626,103366375415956),(1630,122058744193205),(1631,13208337187766832357414),(1633,16980344893),(1634,13208337187768711176199),(1636,1139516820879220884),(1637,207259619721224),(1638,544992731194376200),(1639,1396220891536703526),(1641,127558852673712),(1645,106115490046128),(1646,139102986404019),(1648,15503966398),(1649,8781695141208057897161),(1650,1747425245675167748),(1652,99135754491495030974652441),(1653,108312969494662),(1654,1261048030589820948),(1657,968378385771700374),(1658,8523395679932774531204),(1659,103366643851433),(1665,981902380337037398),(1666,65289853509026811628535944),(1668,100617462005910),(1671,89464348038150891455676424),(1672,127007351972016),(1674,5030428807029197617494281119014932),(1675,8523368657784785150088),(1677,4990042282019735149658621567631494),(1680,12101951378659562012680),(1682,9261373541367982907558),(1687,257511175503594342411764285448),(1688,2398324448454548594696),(1690,16778715295),(1692,138000857333908),(1694,118211594469526),(1695,9076798001593969074199),(1696,139102651064516),(1697,20871848040),(1698,8560262142083443769477),(1699,7969952822025031950483),(1700,8191327264457543311495),(1703,137455463809199),(1706,7895918079571503816727),(1707,12544348966810663755801),(1708,9076798003793396162710),(1709,4706088535477877643381044008779910),(1710,1040435979809603750),(1711,13208337187768711651407),(1713,1076486768202145926),(1714,16711868569),(1715,139104194322604),(1716,16980345051),(1718,14020088505352483135548),(1719,16712007833),(1721,127557309145264),(1722,74356907723996135383269511),(1723,139102986404013),(1724,7785431306752970793092),(1725,2072764),(1730,135805256892580),(1732,103366241132692),(1733,127558516908205),(1735,117110136520837),(1737,12618036868861838041110),(1738,74357424264358147099312296),(1740,10810269458237556883522),(1742,990910679573217349),(1743,972894631594926276),(1745,99517748977797),(1746,106115020243117),(1747,2040021),(1748,1035925232349929606),(1749,15200585535083281694728),(1750,129757942980784),(1757,118211795820692),(1758,12617964804669589348377),(1759,139102650900663),(1760,3088695),(1761,990910679573217413),(1762,1535760461839351828),(1763,15503966419),(1764,238045945315348),(1765,8560307171481238175876),(1768,14899724463),(1769,990909030104211609),(1770,16712007895),(1771,8560239617486827618436),(1774,122060556394697),(1776,23019331688),(1778,127556839121065),(1780,93091900179186579986096153),(1782,70126036420845093461983364),(1783,1695934),(1784,1044962122311262409),(1785,103366241099924),(1786,16779108574),(1787,591805464962424588981524570308),(1788,2072796),(1790,1022438075987951764),(1791,1071984270166999238),(1792,127558852591782),(1794,11363577191111095369757),(1800,139104060186781),(1802,53803323994527478711566364),(1803,1261048029516054545),(1805,1387141674270367764),(1806,1130525566757953671),(1807,8560262141533687939208),(1808,206716306792489),(1809,959366238378950809),(1810,1261055726500126728),(1817,981897982155882520),(1820,120411020517574),(1822,118210789040281),(1826,18858582120),(1827,544992731194376212),(1829,16711606441),(1832,10920940892388331790341),(1834,3468379745757912309780),(1836,11474370266987869519910),(1840,869295345141883030),(1842,93698872323617310477033496),(1843,999917878961954963),(1846,139102181204144),(1848,7822122094977765023765),(1849,954848886466486293),(1850,549710667369995835210221011076),(1851,6247145584145743035067464222392326),(1852,1062977068563013765),(1855,8560329705974398263431),(1859,11437373172956055117849),(1862,15237474523479968129046),(1866,1391641423861981206),(1868,11437445230550093045801),(1869,71335183601388607151308932),(1871,93695551328666361425813529),(1873,15237433991081509568537),(1874,954875284611965077),(1880,15384967400829514850329),(1882,99515735515187),(1890,16980435166),(1893,15503646879),(1896,138549002207248),(1900,995408780232728640),(1903,105557411479580),(1909,1010196854899861889354893475906),(1918,106114146697246),(1920,100617462055062),(1921,1044953874296258756),(1922,1040450274668888260),(1923,9297974255951700525110),(1925,106113072873496),(1940,98960341893144),(1944,1892550),(1946,855784546461073558),(1949,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612836 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74e292856f0ac5 0x30ca090c121121d 0x15ec71e8a110526 0x1d74090814d1782) (w 0x1c1a090ca011356 0x1aac62742839996 0xa4e1858540851b 0x282a156cb0d0a71)) (q (w 0x1c242a042f78452 0x1324346448b8a92 0x138c369854e8993 0x4ac1a645599abe) (w 0xc2406e80ed05ee 0x191402c824e81db 0x1ff439a412b8c8e 0xe8407a85bf065e))) (q (q (w 0x3d46e28c4a85ef 0x18e62e28d688abb 0x211c0b68d3f0905 0x18fe45c88b70f52) (w 0xa0a1b0c05906c1 0xedc3a1467d80de 0xc1c401467f8d2e 0x92c08f835902ca)) (q (w 0x17b41ef436586ca 0x1a5e22b85628d1b 0x1aae07481f51255 0x1c2606a8dbf13e5) (w 0x13b43a885ef021d 0x1cfe50285250ade 0x17bc0e98e670311 0x14942b784ed021e)))) (q (q (q (w 0x1d414141898e06 0x1d6c141873e8ea3 0x6244c9890b0d56 0x193c1a146ab8c72) (w 0x1bc0fe88ea8e7f 0x1d7439f86aa8ebb 0x18e40c4890b12f6 0x3543bd87090ba2)) (q (w 0x62404782850313 0x6263088d76811f 0x1aae2058add0a99 0x1da384c4f70d8d) (w 0x193c13840779b7e 0x2b4419982090f8a 0x281239fc1690f46 0x8fc08f873f1c96))) (q (q (w 0xe14207854d0d56 0x3ac5b4899300ee 0x36fc48581f51256 0x32fa03bc08f000e) (w 0xccc0128687089e 0x22443c787c3065e 0x1e844ff8ad1190a 0xae40b783650f46)) (q (w 0x8449589931676 0xedc1dc83b50a9a 0xae600389cf070a 0x1d841ac861119b9) (w 0x184438d436587d6 0x821b2c3650822 0x193c15c83650312 0x1ed44f387af0e16))))) (q (q (q (q (w 0x48403b890b12f6 0x1c37b8ab70682 0x33244c94189811e 0xae600380d901e2) (w 0x279c4ff81630b49 0x22dc3838e210ca6 0x58e003897b0f4e 0x279c28983031cd9)) (q (w 0x5bc03788eb00ea 0x624502877b02c6 0x1dc4bd890b0572 0x1a5a03bc08f000e) (w 0x1082047c5ef0aee 0x23c6a48e671a8a 0x1c0c2bb850308ae 0x36fc03b41638bde))) (q (q (w 0x626037816c80ef 0x2ec20e879d1e09 0x15dc00780110016 0x1de0fd80768573) (w 0xd96681800713a5 0x1bfc2b186e90c99 0xee66e08b1c876f 0x79a207c6fb161d)) (q (w 0x1bec30045038a1a 0x16962e587768a27 0x172e35a84631bfd 0x18060ad81530839) (w 0x1d32340c3a10d01 0x5a234bcf3107f2 0x9ca00cc16d0032 0x1aae10e862b0056)))) (q (q (q (w 0x1bde798805907b9 0x20ec38dc30b1b3d 0x11e61cf84788e7f 0x1d761118c171711) (w 0x1dde37086ed0ac5 0x1dee20f84210ac5 0x98a3c7c0011375 0x98e17580731612)) (q (w 0x15523d7c31b0f09 0x1ed65168bb71916 0x2b445168a5d177d 0x3a40b487a30f42) (w 0x17fc2fc81e68f87 0x3544c946f38de6 0x1f363338dca8f93 0x1f4e2f88a3d0a25))) (q (q (w 0x4fa3eac68f0759 0x39618480e501ee 0x1c1a07bc51f0a71 0x11ac2b6413f8ca6) (w 0x1f86277846a8fbb 0x5723f1c5f11739 0x1d323f5c56703d6 0x11ac3f584f707da)) (q (w 0x2b9a3f5c5f10df6 0x2a420a3c57b028e 0x3bc3b247ed862a 0x15bc2a2476581be) (w 0x1fee2b785408fdf 0x30723fec5d30a81 0x17bc5b64801854e 0x20462f58b6c901b)))))) (q (q (q (q (q (w 0x1c8c392811d1bfd 0x37d435486650dc6 0x205e06a8a18823b 0x151240dce21120d) (w 0x1545fb482b8216 0x2222417c315187a 0xce2418c1410292 0x3d45774835821a)) (q (w 0x20de5498ad11c0a 0xa322aec3a10ab9 0x8c45c2428d88c6 0x1dbe184876e907b) (w 0x212e58284351bad 0xcc6118844b0661 0x2136616831b0529 0x3a455981271d29))) (q (q (w 0x13dc27c856490a3 0x215e03a8d0e89f3 0x216637f84631451 0x216e07483a10665) (w 0x3332434c5291a8d 0x130c216486d80ea 0x1f5425582ba885b 0x21be2f58d588957)) (q (w 0x9c22bfc57f0e1d 0x1174782470f85fe 0x10de21b882a90e7 0x20ae29481030a85) (w 0x5636886d70029 0x542ae86cf05ed 0x1b3e34c878285ef 0x1e0e348866b0d95)))) (q (q (q (w 0x1e763ce84570015 0x329243bc0c91b75 0x170c0f348798876 0x52c0a1889c90f7) (w 0x21fe16d829490fb 0x45a2b4c79d0ad1 0x141c28148838012 0x56c0a9889c8a07)) (q (w 0xfc474f89389127 0xad443f4895879a 0x21fe1b986cb0d92 0x23f446e81c50cf9) (w 0x19f60fd81fd03ea 0x2a0a3d7c7af0821 0x266244dc11f024e 0x2d8c527489f96ba))) (q (q (w 0x1c042d047818f02 0x2654450c64f0b43 0x229644f80010ca6 0x79c1f787230e91) (w 0x37c468886a9049e 0xe3437c879b0dee 0x263c4ca861d114a 0x432786570ca6)) (q (w 0x1bca452c255113e 0x35ca379c79b1a22 0x100c57048a78a16 0x229e33488a69153) (w 0x22ae45285f11325 0x227c4ca86530cf9 0x24e40938ccc8cfb 0x1d341f683f1130e))))) (q (q (q (q (w 0x263c32b80751156 0x23f433e86a90de6 0x264c44f82551152 0x153440a467d914a) (w 0x2a7c43d42f385e6 0x15bc292847d08b2 0x1bce38d81e68a9b 0x170c43780c90a85)) (q (w 0x39fc163889d0de6 0x1bfc30e885912da 0x15344c786ad0cae 0xb1e32785250ade) (w 0xaea146c6ff0519 0x2056185854d8d22 0x20442a18dc30145 0x216437985c310de))) (q (q (w 0x28e2b786ff0a4a 0x11ae71c85ab08d5 0x16ae0ac87030ad9 0x1bce79886f708d1) (w 0x1d4c4cd487b8d5a 0x113c2248124913b 0x22a651e8a2a914b 0xeba279c4f309de)) (q (w 0x1bec34e43af8df6 0x2060408d788d3b 0x103e35785ff081d 0x1de2146c6590519) (w 0x149458348ab8df6 0x21f40858575115b 0x21f629285751866 0x220a459c5cf03cd)))) (q (q (q (w 0x10b42404883801a 0x1c42db48bf8906 0x13f422288fd131e 0x185c0fe851111ba) (w 0x30cc2f881d3023e 0x1bec43e85250ade 0x2c3a2dbc89f058e 0x1c743a587d105b6)) (q (w 0x21f62e188b28fa3 0x37e2459c37b050d 0x3544f9840f0366 0x110a460c75313fa) (w 0x252018c03109b2 0x136636487470e4a 0xa1a270c4e10ab1 0x24aa143c3730552))) (q (q (w 0x15664c9890b01d2 0x164e0748593131d 0x25e21e809709b9 0x231638084610c91) (w 0xce2393c52f0e4d 0x30ba19cc31506e6 0xce6066833901a2 0xddc1be8bfd1969)) (q (w 0x187438083390dde 0x362c14a4339862a 0xce430e824b06fb 0xc54064835c8497) (w 0xcf2377c7010496 0x232e10f8629056a 0xce412586ef064e 0x92e18a861d0e02))))))) (q (q (q (q (q (q (w 0xcf414a8531186d 0x11a424f8693096e 0x24111880f0c52 0x19145f5824d083e) (w 0xc5430e87010c8e 0x1072193c6a90496 0x18ac01a849f118a 0xc5430e821f1196)) (q (w 0x2e2420e43398496 0x107c11185318c56 0x18743238645049a 0x1aa438083270496) (w 0xc9e3548644849b 0x14c411186ef883e 0x14c6380861d0496 0x119e38084670c91))) (q (q (w 0xc9e30e8701064d 0x10fc0058b3d05dd 0xce420f82230c56 0x14c412583150e02) (w 0xc9c231861d08ce 0x2c52125c659049a 0x1b32126c0210966 0x242a177c31516b2)) (q (w 0x2712193c909000e 0xcb619688bd1746 0x157219cc30b0c4d 0x44c944678a36) (w 0x2812298c9911332 0x2ba324c9fb000e 0x1402462c5c30b9e 0x3a40b745018636)))) (q (q (q (w 0x191c12184a89197 0x127c2508df31342 0x234e332861d0436 0xd3a46ac11d12e1) (w 0x1bec3f148d98c66 0x23962ec87d091c7 0x23de2e185cf1191 0x146c0978b27069d)) (q (w 0x6ce2e881b291f3 0x20c22bfc6f50afd 0x173c2844831829a 0x1d7608a875c8a13) (w 0x1a32481c581153d 0x14ac408468d8e46 0x1ff62c187fc9023 0x1fba439c57710e5))) (q (q (w 0x17fc27947ef8a4a 0x9361f5824c89e7 0x21fa1f5c6550d6d 0x17fc45446b7850e) (w 0x12ae34784aa90ff 0x31aa42bc65510ad 0x1bdc34b43a98752 0xcc632a83308d2f)) (q (w 0x11b200fc415003d 0x41c07244158fd6 0x41e2c7849a81cb 0x1fae4f88651141d) (w 0x26a2454c78303cd 0x266a48cc9a30ca2 0x154a492c91501e2 0x193c28d84bd0f1a))))) (q (q (q (q (w 0x12f643587a30002 0x1e3649982a50951 0x86c28a87f70e1d 0x36b2387c61d1b16) (w 0xbec3cb47f78d26 0x1536218854c8f2f 0x2c497c41f1e61 0x37c449fc011001e)) (q (w 0x253630e80010c9e 0x25324acc3090ab9 0x1c8c2e4494d8a9a 0x5600a855c8b93) (w 0x283a4a6c5c91299 0x2dc24adc9850ca6 0x71448e81bd0e66 0x1b2c34982950a2a))) (q (q (w 0x146c48d82a505fe 0x58428880010c9e 0x3ac5b8495d825e 0x194c4ae89658b7e) (w 0x257609780010a36 0x259e49680f90621 0x253428d81f512ba 0x24824b4c12f02c2)) (q (w 0x2596097851b12ca 0x86c2128d850e95 0xd3c4c4853b079a 0x1e8c31981bd1526) (w 0x2dc451c8b6b0e66 0x4bc327851b077a 0x43298971137e 0xc5c1be49738ea6)))) (q (q (q (w 0x2d441bec33d0dd6 0x36407889890436 0xa944b281a312e6 0x25a44de865312e2) (w 0x2534000864f0ea6 0x68e2f687230196 0x25c413e89591311 0x24044de836b0ca6)) (q (w 0xa5428a88fc84fb 0x1b2c3458693002a 0x194c47d82a505fe 0x7ec0fa890d11ea) (w 0x9f21b5c5110c9e 0x40d1836b0ea6 0x68e2f6894d0a36 0x109462e85b3026d))) (q (q (w 0x63c0f28617088a 0x146c003858f070e 0x643aa41378a22 0x266c06089c5181a) (w 0xd3462683cd0612 0x36f43198453069e 0x202c3d48a2d0aae 0x194c4c2886710ba)) (q (w 0x86c1be40c1825e 0x36407589250f1a 0x86c6c2437d922a 0xf34184874b1336) (w 0x2daa2abc34f069a 0x14ec21285570c66 0x4bc060837d077a 0x26141528137122a)))))) (q (q (q (q (q (w 0x68c50a8a0f0ca6 0x4327851b000e 0x1c8c0658597129a 0x32ac5b240c18bda) (w 0x1e8c29781971526 0x20c03e816b1116 0x7dc24b829500ba 0x29520cbc2a50a22)) (q (w 0x2ef448f41a38a36 0x21ac4ce8a9303ea 0x26c428d85530ea6 0x10940cb452f800e) (w 0x26740fa84eb0346 0x146c29784450ea6 0x25bc00389b10c9e 0x44a689a90ca6))) (q (q (w 0xd8a0cbc1610182 0x3044d881970ea6 0xdac1df4197800e 0x406089b1032e) (w 0x3064a6851b000e 0x65e4de865312e1 0xbe40cb875312b5 0x1d2c42f86931b5a)) (q (w 0x1bf434687230bda 0x432780070182 0x7dc11e40c1929a 0x136435780b90862) (w 0x217c4a941a38dfa 0x229c0fb809504ca 0x17d405c84310586 0x193c28886fd0346)))) (q (q (q (w 0x283c32989850182 0x68e0038001129a 0x4dc33984310e5d 0x4de2a58387031e) (w 0x1d341e688d916d5 0x63e09786af0bea 0x27140de84051d0d 0x229c10d82ff1336)) (q (w 0xef40c780b90586 0x4dc48a837d025e 0x26140d189b1054a 0x28544f08a0f0ca6) (w 0x2534000864f000e 0x2d1c4c441378182 0x36f443887530ee6 0x11141df87170a36))) (q (q (w 0x193c17f826d092e 0x86c10484310002 0x19d4719418f8586 0x12f4399876c8347) (w 0x14540f381bd01e2 0x329c14a812f083a 0xf4008800b001e 0x30428d82a50cea)) (q (w 0x193c3658693114e 0x4dc3a985110002 0x432788a70346 0x28ec4c441a38182) (w 0xde44b98a3501b2 0x2543a683cd0d6e 0x1abc2fa812f166a 0x2404653899d137a))))) (q (q (q (q (w 0x2534000864f0ea6 0xbc417f80cb0182 0x144409b818f05f2 0x7d44ae418f8346) (w 0x25344be875312e2 0x63c4b788fb026e 0x7d44b3890c831f 0x26a40978753032e)) (q (w 0x63c12a8653121a 0x4dc4a680010a36 0x1d4c0fa89bc831f 0x21ac5498bbd125a) (w 0x17dc4a48129143a 0x65e4a681370bc6 0x1d4c12b87971379 0x4327890d032e))) (q (q (w 0x63c09b894d0a22 0xa9c16180ae832f 0x2ccc6d686af05f2 0x95c0d1c5110d26) (w 0x2b120dec6530c9e 0x4414a815f0636 0x8f62fa85f70e5e 0x229c13289530129)) (q (w 0x68c37e823d0586 0xa940de864f0ca6 0x1b043058df6812b 0x25405784310d22) (w 0x68c0de85f510be 0x2534288864f0a96 0x65c329818f0182 0x6f44ce40958002)))) (q (q (q (w 0x63e0b081fb04fa 0x10c40cbc6910f55 0x6f62fa80ae8347 0x7ec1c384f5194d) (w 0x1d4c0c781a3037a 0x193c28d854b0ca6 0x3044a685110002 0x30604a858f026e)) (q (w 0x3041088753026d 0xb2a04ac94d012a 0x1e6c66940c1884a 0x2cd41668646826f) (w 0x24fa0c7c6f90dc6 0x172459985070a1a 0x9e20d1c64f0d52 0x1b2c28684430056))) (q (q (w 0xbe434981f7042e 0x68e32781a312aa 0x1e0c17f87531379 0x6f650780bb0a1a) (w 0x1aa434b41f792aa 0x8f63a989b68423 0x20ec286878305fe 0x7dc13ec65113e2)) (q (w 0x17d42f6821112aa 0x1c2a5825710be 0x14cc00080950346 0x1c13e800083ef) (w 0x44aa81bd012a 0x17b43798095000e 0x6f604a854b0bea 0x37d43a682e11669)))))))) (q (q (q (q (q (q (q (w 0x141c27d42118d52 0x1a441328dec84fb 0x2d92132c6c10d92 0x994286800f0c26) (w 0xdec3a386dd04fa 0x2cd4004805900a6 0x14cc1698253052a 0x245a132c74d147a)) (q (w 0x2194525853901ea 0xcb43fc87ff1462 0x146c00385b30b8e 0x1c5c48a42a78612) (w 0x3ca165c0f103de 0xb2c57e8c5d0272 0xa9c5b2837b0332 0x3614104821b0d5a))) (q (q (w 0x3c22187230e8e 0x193c00385070a1a 0x7dc108891912aa 0xd1419483cd147a) (w 0x2540d181bd0e9a 0x2400685330002 0xb361538b648333 0xb2c170c5871565)) (q (w 0xb2e29985b30bc2 0xd2c52580f318b9 0xcb43fc8a3101e7 0x31c42ca81ef065b) (w 0xc24166800f0596 0x18ac104821b0d5a 0x1a4445986dd0886 0x66436086c909b2)))) (q (q (q (w 0x1c14003854b0012 0x24644aa864f0a36 0xf3451e81f70422 0x6f43a683450652) (w 0x14cc00080950346 0x2ec328883a8333 0xb6418080b08597 0xb3628384fb0d92)) (q (w 0xb6618480070659 0x12ec16c82a70415 0x82410d821d0d5a 0x254165891912aa) (w 0x202c079420b8002 0x16cc184853710ce 0x22cc19e8b650d5a 0x109422186ab050e))) (q (q (w 0x82c370862b093e 0xb2c39187470dba 0x66423689b5059a 0xf34194834504ca) (w 0x1c2a5874d147a 0x24644aa864f0a36 0x14cc0d181bd0422 0x3ce000809503ee)) (q (w 0x66649386511259 0x22f43a98c7912a1 0x2712132c0f5000e 0x40cc82650aba) (w 0x996184851b000e 0x127c31580310381 0xdec2e38b650dd2 0x33dc35642cd86e6))))) (q (q (q (q (w 0x255432782cd04ca 0x1abc16581f71232 0xd1419481bd0422 0x3cc358829506e6) (w 0x404a85330346 0x7040f7811a859b 0x99415381f30142 0x87410586ad001a)) (q (w 0xdcc16682090436 0xf34194834506f6 0xa540fb891912aa 0x1abc16586b1166a) (w 0x68c0de821101e6 0x28600080950a66 0x185c13281fb0b29 0x1c142d481950322))) (q (q (w 0x64604a85330a96 0x171c17080f50331 0x1ae40c88b650b66 0x87435684430c4e) (w 0x193c28d82090436 0xa540fb891912aa 0x3cc35782cb0d62 0x315c36f86dd0422)) (q (w 0x6f429981a30142 0x356a0c8c001012a 0x110c01586bb0012 0x1b740c88d850c52) (w 0x7dc32780a118ae 0x68c0de821112aa 0x1ac404a80010a66 0x99435640a181e6)))) (q (q (q (w 0x5dc10181ef03ca 0x152c38286170b2a 0x1e0c17f81f71232 0x8444aa80a10a1a) (w 0x429981a3037a 0x3d417040f3812a 0x18bc104821b0d5a 0x16cc2eb84d50332)) (q (w 0x2464050869101e6 0x7dc0de821112aa 0x193c28d85330346 0x1152050c0950002) (w 0x3ce30e83130436 0x6464f886571309 0x18a401586bb04f1 0xc4c10d80f311a6))) (q (q (w 0xae2079c70f0c3a 0x21cc14684870862 0x194c4bc41bd8c62 0xa2443041c193ea) (w 0x80e34c84dc83ef 0x1c0c00681530fb9 0x82e0108358801b 0x270c4dc80a11375)) (q (w 0x8761d08a5a8423 0x99632e84390c55 0x2db2153c66f0afd 0x20ea15cc6fb0be2) (w 0x187a165c5c30b9e 0x3544ff41018202 0xb662f78c6e859b 0x1bac18d81d90529)))))) (q (q (q (q (q (w 0xc4e28680b885c3 0x2612196c3cd193d 0x1c4479436396ce 0xf5403a872086d7) (w 0xdee5d789f086f3 0x24541648bc1140d 0xd8e1bd836317e6 0xd8e1b18661141d)) (q (w 0xd8e1b18bb31361 0x22bc4058891145d 0x170c5ca437b9172 0x12341a7437d8a4e) (w 0x2e9a1c3c80b1d46 0x9bc15483c7062e 0x100c0848219067e 0xb743328278877f))) (q (q (w 0x94c518881f0812 0x89c1c281f7069e 0x2410c83bf067e 0x27144d883d50212) (w 0x28c475a834a877f 0xcfc1c28409103e 0x2614175822307aa 0x281c0a689b1077e)) (q (w 0x7e4479811f0142 0x7ec4e281e512a2 0x28621dfc10903de 0x221a202c3630142) (w 0x1d8222ac10901f6 0x17f43a5446d8792 0x1d643d144878e46 0x12f60fd89a0891b)))) (q (q (q (w 0x64227ac1bd140d 0xf2c05c44fb8a22 0x153427d837d0b02 0x193c20289fd086a) (w 0x26143298a0f0322 0x6443298a0f09ea 0x50c4434191930a 0x170c6e943cb8296)) (q (w 0x43443c44f58a4e 0xf5413144fb8b0a 0x7e44d8895111e6 0x6446ba81e513e2) (w 0x33ac1c28435130a 0x20d425e89c50412 0x28640f781fb1c46 0x4342a4882b06c6))) (q (q (w 0x374c37686df0b0a 0xb3e16783048a5f 0xb3c36386210d91 0x1d3451e84010a8a) (w 0x16142fa86af03f2 0x2e408683410a0e 0xb3e0e184f509f6 0xc540a48ba51845)) (q (w 0x15c416789b105de 0x7ec29785d3021a 0x174c25e81e512a2 0x4aa167c10d0a5e) (w 0x3ec342412b8cb2 0x1faa200c3150212 0x3ce167864f01e6 0x351413c86bf19c5))))) (q (q (q (q (w 0x1d3a25ec6770e9e 0x305c33b84bd08ba 0x5340a583cb0432 0x1014503857d0972) (w 0x86604382cf13fa 0x3ec443845f0521 0x101450381090afa 0x86610c82cf13fa)) (q (w 0xa460bc89d5088d 0xefe1e58173077d 0x27f42028a070522 0x1014503857b059e) (w 0xa4610d82cf13fa 0x27f420282a7140d 0xa4450c82a7859e 0x185c3c888b08523))) (q (q (w 0x119405c850d0e0e 0x30642f8886f0a32 0xf2c06c86fb0572 0x3ec4438405140e) (w 0x3cc14881770212 0x27f410c82a71432 0x147c09240f3859e 0x49629f85390a3a)) (q (w 0x30ca0bbc31515fd 0x8662bd81430a5a 0xa4645c87df0bd1 0x10145038d651431) (w 0x281a153c2cf13fa 0xb3c4fe8405077e 0xa4438343bf854e 0x33d44f88a0f00e6)))) (q (q (q (w 0x42422a817500b6 0xb6c5d28f070166 0x28f43a5864309f2 0x306417586e50dda) (w 0x7bc1df88f31866 0x6444c281f90be2 0x1bec15380f3138a 0xb3c4fe8405140e)) (q (w 0x27f42028a070af6 0x16e0fd81e5059e 0x5ba059c24707cd 0x2272079c1690782) (w 0x1d4c4cc41098f92 0xa46382889e8323 0x28c45168b8b0695 0xb3e21e8548854f))) (q (q (w 0x14e216dcadf1b29 0x10941f543bf8eca 0xbd617e82f48783 0x1ba46eb80291615) (w 0x10f6349896287cf 0x1682223c65719d1 0x266c02484558cb2 0x12614889990f92)) (q (w 0x12435485f10e99 0x264405181088093 0x266a051c2911332 0x264c2f887531d8a) (w 0xfb44c480a30142 0x12614889990092 0xa444cc87530319 0x42601882b68147))))))) (q (q (q (q (q (q (w 0x264a0c6c2e106b5 0xd6e2228b3f03a6 0x63220bc82d082d 0x20c49a418d9cc2) (w 0x344336899088bf 0x1544c9815f0142 0x6341ac88930e32 0xb8422f81eb03f6)) (q (w 0x379401084110792 0x7d417f864f0d5a 0x25b4051898900ee 0x266402489950ca6) (w 0x1552068c6fd0522 0x47c723418d8252 0x25b433b841485c3 0x399c70e85630d96))) (q (q (w 0x264429884db0cfa 0x1abc372887d03ce 0x95c3a683df05f6 0x1240fd86090c22) (w 0x140c06883ed0dfa 0xa4405189890d1a 0x1b8c0ec8b3488cb 0xf24068853117aa)) (q (w 0x7d414882ff19b6 0x766051898900ee 0x79c41f8d2109b9 0x1a8c3578071176e) (w 0x263c1ad82b50566 0x265455482570e9a 0x3441f686fd0092 0x7f446e868d0a06)))) (q (q (q (w 0x264c09482ff19b6 0x23f423281d90b6e 0x26240f5893903f6 0x17d445440498146) (w 0x1a3428182ff0092 0x3332024c0a31312 0x16dc4c981d98252 0x25b433e806f1322)) (q (w 0x23f449c88dd0092 0x3440fd81eb03fa 0xa444cc80a31312 0x34fc31d404988ca) (w 0x1b5c28c86d3069a 0x3461e9878a8147 0x6421adc4451a79 0x1bec0c341918522))) (q (q (w 0x26240c8899b0f92 0x6460278252830f 0xa444cc86ad0f0d 0xf264ca8049130e) (w 0xf4e29580710c7d 0x247404787a90b25 0x7f443e88b91c8e 0x1494383889b03ea)) (q (w 0x1bec163856f0b6e 0x261c14889990a96 0x752047c5330092 0x9f439a80a5034a) (w 0x22c422287bd118e 0x1c1c5c88c9d1172 0x193c38983cd0d16 0x1d1c3a686c71272))))) (q (q (q (q (w 0x17d448e876b0d92 0x21f42e986af0cb6 0x26640c385b30c26 0x1244c3812f0522) (w 0x193c2158ccc814b 0x1dac364898f03fa 0x141c35785f50db6 0x6961488999030e)) (q (w 0xf2403a811d12d9 0xe32163caa9131e 0x89c29084c1053e 0x25ac2aa855103ce) (w 0xb1c2f185ed0746 0x6944cb8ccd0032 0x4bc3e4899b014a 0x1ea40c3808f1326))) (q (q (w 0x1c1c4578a2d1172 0xa444cc8049130e 0xa4443d89988033 0x20742178196853f) (w 0x160455485ed03ce 0x64327829f0a22 0x264c09780a5034a 0x1f244cd8049130e)) (q (w 0x1ab200cc187011e 0x2961488999172a 0x2aa44818c710009 0x29438383c90b02) (w 0x25b2002c2911332 0xf2440581ad112a 0x2ccc32787071172 0x17d43a6832905f6)))) (q (q (q (w 0x14309887d0d5e 0x6436f86f9132a 0x26640c3808f1326 0x1602489870522) (w 0x22ac3278de50345 0x2844c985f1030e 0x6614889991322 0x7ac72381271271)) (q (w 0x25b400c81f51676 0x61c00289910cfa 0x1244c382911332 0x160c384031e52) (w 0x2e5200cc0711999 0x17b427440498a32 0x462047c9ff0df2 0x9fc04783650baa))) (q (q (w 0x23e4ff882915e6 0x1b04052c6af1a05 0x1a3c28885c50baa 0x193c32889e7147e) (w 0xa1c36341198e3a 0x17d435785070e9a 0x300c2e285d51a06 0x61e38e8a3f0d1e)) (q (w 0x69607a83a11c35 0x19d43a683e90f09 0xfe20d6c5f50d5e 0x3cc437b8ce117ea) (w 0x27fc0f3c6a90f36 0x1aa430e812a84ff 0x12cc002412b8df2 0xa7e1dc87068523)))))) (q (q (q (q (q (w 0x391c047c119011d 0x49c0fa892b01d6 0x7ec48581eb128e 0x1f1208cc077134e) (w 0x29dc00242c7824e 0x251c0fa892b058e 0x269c0fd890b03d6 0x4644f985d100ee)) (q (w 0xc1c58f408f811e 0x28c43408c89000a 0x5a43d187a115a2 0x198c09b4119824e) (w 0x102c08c41378a22 0xf341f689a70652 0x7d449581eb128e 0x281c2018ae31216))) (q (q (w 0x36242ac4119811e 0x102c194811901b2 0x4660fa840315c6 0x14243a685c30149) (w 0x10bc68140a59552 0x17b430485f50a92 0x62052c581014a 0x294163c9e70ca2)) (q (w 0x24ac06c80eb13e6 0x4640fe88eb03ea 0x242c0f58947024e 0xb1a052c40315c6) (w 0x145400242c7824e 0x37941528681052a 0x194c3d1897b15a2 0x24ac72381690c9e)))) (q (q (q (w 0xb1c052812703ea 0x7ac4a381fd11d6 0x281c2018ae31216 0x144406240a5811e) (w 0x47c61e8558818b 0x1bc3298ccd0506 0x312152c90b12f6 0x340c12b84d70c16)) (q (w 0x19dc66d8675056a 0x2b8c15282ff0a6a 0x7f447581f50806 0x2944d3868d0c62) (w 0x7b42ac8282858f 0x1c415282ff19b6 0x1bf416389e70ca2 0x242c0fa80a5134e))) (q (q (w 0x7f4475840315c6 0xcba052c11904fe 0x3d4184839514e2 0x61e0c38a068233) (w 0x7b605289bb0ea6 0x340a13fc3b50009 0x391a152c5ed0bea 0x203400742c7824e)) (q (w 0x19646c5438d9022 0x17fc64d43a38c3a 0xee640a8ca6876b 0xb3a125c24b0009) (w 0x10144fe42cf8b9e 0x132429f43c9940e 0x10ae2f8869c87f3 0x10a232c5cf155d))))) (q (q (q (q (w 0x14242a485e301b2 0x124a021c5cf085e 0x19dc22f445b88b6 0x17c412b445f85fe) (w 0xd5c236884c8967 0x86010870319e6 0x3512236c7af0f81 0x178222ec66308ba)) (q (w 0x12e62f787f503a6 0x2f543a686e705b5 0xb6e38183ed0be2 0x14442bb845d08be) (w 0x117e03788ca88bb 0x12b425b84570971 0x1459d8e708973 0x13260508bdc897b))) (q (q (w 0x11ba274c2fb0d9d 0x12b42888497026e 0xb0c21980090052 0x242a219c45d0cd2) (w 0x23a222ec909012a 0x28426489790312 0x1a346f7800a892f 0x3c454d44c987da)) (q (w 0x10ce21984c889f3 0x132649580a11251 0x37bc68180a113a5 0x22227dc3ed0d1a) (w 0x12541b3816103fa 0x4dc20e841f018a 0x1a346f7800f0022 0xd5a062c51107da)))) (q (q (q (w 0x3121b3c04f009a 0x31621984fb0b02 0x54c300841f0925 0x1074249449582b6) (w 0x21bc3ce800f0022 0x1c0c2bb8163092a 0x10cc06285110cd2 0x13a424a8020818b)) (q (w 0x144403b867703ea 0x198c16d41638aee 0x7d401082fb0d9e 0x894161402180ee) (w 0x8216dc66909d2 0x54c257402182c6 0x1192010c02102b6 0x2844fa41638b02))) (q (q (w 0x58c09b846593fe 0x160468244958192 0x15c026813708ca 0x12562888495095e) (w 0x32438c882f02bd 0x7d40b181eb03f6 0x58e65e800482bf 0x125c4bd818911d5)) (q (w 0x70404a80a4892f 0x125c3d388b70e0e 0x7f458180958c62 0x55402a804d08ba) (w 0x229a026c11f0292 0x1e0a04ac0950606 0x117404a815585fe 0x1342578141029e))))))))) (q (q (q (q (q (q (q (q (w 0x57c08f8511092a 0x19dc274819a809b 0x25461e82da812b 0x10cc0628021009a) (w 0x25544ab8ccc8043 0x4a40aa890712ee 0x14340fd81fd120e 0x3332026c94313ce)) (q (w 0x241c4bb89571142 0x2cc1238838812b 0x25417f86650356 0x7ec0fe89070252) (w 0x7ac4f38943009a 0x37bc41d404d8042 0x8402683ed0d1a 0x399c6e18874809b))) (q (q (w 0xe34165883b0bd6 0x256292856f0e06 0x2164733841503a5 0x1c0c1c680950bde) (w 0x2560fd85250ade 0x25425684b10e7d 0x84026856f0a4a 0x68c1708ac4809b)) (q (w 0xfb45ea84b30dce 0x279c48381f506de 0x8402689e50142 0x44c002402183f6) (w 0x25602d8914809b 0x104455d879b1b51 0x35404740b397ee 0x3163938010811f)))) (q (q (q (w 0x39da089cbf31211 0x2a06ec32f01ba 0x3ac641414f887e 0x171c00541558b7e) (w 0x2ddc249415f8bae 0xc64081833c8337 0xd2402280e48357 0x32ba072c3090696)) (q (w 0x32cc29c41c18d6a 0x3552165c5b31db2 0x188c19e42db825e 0xb863a38a3d0dce) (w 0x1e021a5c12702d9 0x18121b7c0eb0b7e 0xf5464f4415801e 0x31618f80c48867))) (q (q (w 0x148c3b181cb0305 0x1dbc10680bf0752 0x1f943f480ed0f5a 0x3a1c51683410196) (w 0x4bc518834d0452 0xe841f940bf8612 0x3b619184bd1252 0xc2410e8479017d)) (q (w 0x185c0f785e0817f 0x159a0c1c4b7095a 0x2aa20a8c52d02a2 0xf3c06841cb8ba2) (w 0x1c5dd840481a3 0x64c09489228453 0x19844be844b0a36 0x2d6430587ca8327))))) (q (q (q (q (w 0x3c40028ab7062a 0x64e47d819301b2 0x12155c2ab1cf1 0x13dc587431f8766) (w 0xd3637d85ff1456 0x1f442a085f90615 0x1bec292834d0122 0x22aa048c0d512f6)) (q (w 0x16844aa434d8d26 0x1b942a243a98c9e 0xf3e09480188767 0x15bc4bd84030786) (w 0x23ec46d8b5d1306 0x79a23cc53314ea 0xea41ee812b05a6 0x7f423c412b92aa))) (q (q (w 0x2d744c1856f0256 0x49c00c41e792ee 0x17244b789550753 0x7f446d8efd0d1a) (w 0x260c4bb81fb11f6 0x4ac1e7447996ba 0x7f446d8efd12f6 0x260c4bb81fb11f6)) (q (w 0x1aa4598412b96ba 0xbec00c864f12aa 0x14942b188ab023e 0x4ac2f886fb11c6) (w 0x236c0fd88fb08f2 0x2d744c181e703fa 0x3c4141401992ee 0xea44b78cbd000a)))) (q (q (q (w 0x22ac0d1897700e2 0x25e4050897b0be2 0x6600c8b5d1306 0xf0c00c81fd11b5) (w 0x7ec47d40198806 0x2844bc40198032 0x22ac32787968257 0xe244bd82c70be2)) (q (w 0x844b785110142 0xf0c0fd88fb08e2 0x260c00c81f50806 0x12e446241e796ba) (w 0xf3e2f886fb1bba 0xb1c1588c090009 0x103420586c70402 0x1abc32783cd0652))) (q (q (w 0x6b628881ad1bde 0x17b405780490085 0x25ec0d688c51552 0x25e42c08091079e) (w 0xf0c0fa812703ce 0x844b781fb11f6 0x260c201801908e2 0x4ac4c1401996ba)) (q (w 0x122a021c58d0b02 0x246a024c589086a 0x385c6ab88db03e6 0x21c443587a91526) (w 0x25f4225812f1b7a 0x25ec4bc851b0cc2 0x1e540f488da8123 0x219c09487a9126e)))))) (q (q (q (q (q (w 0xe242df8bbd17de 0x2444b781931236 0x16444bb897911f6 0x261457880430b06) (w 0x19844be897b01aa 0x143457540439782 0x37e42ea87be8123 0x644b840af881e)) (q (w 0x2bc4bd40198ea6 0x260c00c898501aa 0x1b143a440198086 0x180c26540438d62) (w 0x4160828004815f 0x4ae25b85f908d5 0x46a0c9c3190009 0x46e2e9815f0946))) (q (q (w 0x6b62c2810b059d 0x30ca0f3c3fd090d 0x12064c0cd0192 0x84c00240cd8776) (w 0xb3e19b80048427 0x1218cc33b0009 0xe9c002433786be 0xd7e1d880048677)) (q (w 0x12086c10d0009 0xcfc002433d867a 0x45e1918116867f 0x1207fc0ff0009) (w 0x40c00240fb81f6 0x45608a80048207 0x1218ac3150009 0xeac0024317862e)))) (q (q (q (w 0x86e10d80048713 0x1210fc21f0009 0xc8c11242238446 0xe9e19183c4844b) (w 0x1219ac3350009 0x12a400243ab9682 0xc8619183208763 0x121ddcbf90009)) (q (w 0x2e9400243c3971a 0xf3e2e08004878b 0x12235cbe30009 0x2e9c00244799e02) (w 0x125660880048917 0x1224bcc170009 0x2964002419f833e 0x12a63bf80048947))) (q (q (w 0x1225bc8630009 0x106c00244bd9b46 0x132e71180048837 0x1227dc3231bad) (w 0x2f2c002450397e2 0x124624880048a13 0x71228acd090009 0x4cc00241c58646)) (q (w 0x62e0c580048267 0x12195c32b0009 0x1284002448f891e 0x148e55c80048943) (w 0x120e6c1cd0009 0x20d4002452f901e 0x9a619182688a63 0x12087c323021d))))) (q (q (q (q (w 0xc8c3e645358eba 0x155e19187188aab 0x122acc8690009 0x1fb4002455d905e) (w 0x93612680048ae3 0x122bec3231249 0xc8c441457f9b16 0x16366c780048b0f)) (q (w 0x1227ac4f50009 0x16c002417782ee 0x164e69c800480b7 0x121f3c32307cd) (w 0x25400244018802 0xbbe1778004812b 0x212a0d5c1ab0009 0xe8c00245958646))) (q (q (w 0xb8617080048747 0x122002cda50009 0xc8c08d40498646 0x14ec36b8b5a8237) (w 0x281200dc01d0036 0x19844fa401d83da 0x15ec095432393f6 0x99630e82648b2f)) (q (w 0x168604c843109b9 0x18ba2dbc0711195 0x133e34886cb099e 0xe6007800b0071) (w 0xe2618b83890679 0x31da0cec5a90339 0xa4a2d4c0f50742 0x27ba149c56f0a4a)))) (q (q (q (w 0x21bc2b445c199da 0xe362bb838d02ba 0x170c008887714ad 0x144a2b4c47d0b9e) (w 0x1164007800b083e 0x11f42e185cf0ad2 0x21bc00544598a4a 0x10e401482c31b0a)) (q (w 0x27ea23ec577119e 0x1b54651456997e6 0x202c2fec8910692 0x1d1a2ffc8b9115e) (w 0x180637d87230bf2 0x1b8437681930719 0x10160038404871b 0x185c17a815f03fd))) (q (q (w 0x329c34c850d0d8e 0x1b8c326855b08c6 0x37d43a68c010516 0x1aa42e4811d0966) (w 0x56c44281590be2 0x170c653411d82a6 0x53417741598b9e 0xbbe11885fe82bf)) (q (w 0x22441e684a50455 0xd3a177c8af05de 0x47c3728407186a 0x1bec2f88c190a26) (w 0x22e440582310aee 0x3772252c6530e0e 0x1b4c49e82cb0be6 0x115c1bd8ca3024e))))))) (q (q (q (q (q (q (w 0x2a4c44884a5088a 0x26e438388b1115e 0x2404329823108b2 0x115e26489308597) (w 0xab2252c80302d1 0x14e2156cad11526 0x1dcc43288cd1ada 0x19a431344c98ffe)) (q (w 0x2812289c4310d22 0x2d74502455b97e6 0x180e0f6855a8bff 0x17fa236cabb08d9) (w 0x354502460583da 0x184e2e988bc8c23 0x187e48f83a11361 0x12fc04085891185))) (q (q (w 0x12633480488c43 0x18ce26885050829 0x12431084bf0a4e 0x134c27784148093) (w 0x10d43388a990932 0x20429386e90b12 0x1260248621097e 0x18840248633096d)) (q (w 0x107a024c4bf0a4e 0x144424e849300f6 0x162402484370cd2 0x3c0a024c435097e) (w 0x1b22040c669086a 0x894008826d09ee 0x2c1401482b1022e 0x1b7436f8d850c4e)))) (q (q (q (w 0x14443348049086a 0x9b630d85cf06fa 0x168c0148011083d 0x1362014c61d0372) (w 0x2f436441b98a22 0x19cc02481b90112 0x10d433485111bee 0xdf42e7826d0052)) (q (w 0x2c12014c0810c36 0x10d4041802707ce 0x1164334861b0052 0x165403e861a8053) (w 0x12401480090b0e 0xcc08b40098cd2 0x15042a486e90a52 0x19a402484350012))) (q (q (w 0x1f470f800e8013 0x149c27d84210a26 0x150408881010dd2 0xa60048669086a) (w 0xce007850508b5 0x2600485d30051 0x1564334841f1e05 0x142014c4350012)) (q (w 0x128a019c0330a16 0xa2028c52f0dd2 0x2402884350066 0xb6c4d340098cd2) (w 0xdf400440298726 0x14a429384148013 0x14609783f28067 0x18ba02bc05706c1))))) (q (q (q (q (w 0x22040c693043e 0x40c18c40098b02 0x8c41ee8a0c8107 0x6a41e74089844e) (w 0x4060d78342817b 0x3ce0798353098d 0x1e52081c21f0679 0x3c4072411181e2)) (q (w 0x6a607a82ac81cb 0x3d470286d7019d 0x6be10f84b2819f 0x83c28e84271b31) (w 0x13e429c853f004a 0x6e64588a9301e2 0x11658e80451491 0x83e3ce86af10fd))) (q (q (w 0x1e22136c0d90679 0x10142df851b01d6 0x1c1c5618ab286a7 0xf9e00380a486c3) (w 0xd04014838507e5 0x17442f78a6b03d6 0x109e2ab8564882b 0x3642e8841518dd)) (q (w 0x1d042058714882b 0x10542a186df0dca 0x15bc308440b8ba2 0x15bc047840b0b06) (w 0x364c502408f8816 0x13bc213440b93de 0x15bc0fa86170a86 0x242c2f784ed0a4a)))) (q (q (q (w 0x17440fd808f01aa 0x7ec1d78326811f 0xb244f24415811e 0x10d65ae8648884f) (w 0x384221bc3af011e 0x116e047872914c2 0x194410487d513e9 0x39cc49482c710a2)) (q (w 0x23c21b841508b6 0x29ca22dc08f0b36 0x126632788130a0e 0x7ac46b80710506) (w 0x10dc04782d103fa 0x127620a845b01e2 0x10dc04782d10931 0x116c078849d058e))) (q (q (w 0xf9a20ac437082a 0x10dc20a89e5075e 0x10aa047c2d1011e 0xb4400389e70e3a) (w 0x15bc31c873e875f 0xf9e06a89e70a4a 0xb441f383af13c9 0xb4425543af811e)) (q (w 0x195c00c82ff181e 0x2ea1f3c3af0c9e 0xbfc60783e70c72 0x64328864f011e) (w 0x43a1f3c3af0cae 0x7ec087c56f0c72 0x6414283e6882b 0x2ea1f3c3af0cae)))))) (q (q (q (q (q (w 0x110a05dc8c90cc2 0x40438f8c0f029e 0x1a3c3cc873d05e6 0xf9c20a864f1782) (w 0xd0a080c2d1011e 0x53e32487990b7a 0x19542ea85c50175 0xbce32780190686)) (q (w 0x53c17982850e59 0xebc1f381010c9e 0xc9a080c08f05a2 0x279419185690592) (w 0xc2c134414f800e 0x28fc37186e50e3e 0x6cc0a7868f14d6 0xb442ff8019000e))) (q (q (w 0x2d9c502414f811e 0x32620a7c0d5029e 0x1e6433f85f10652 0x53c5e0814f011e) (w 0x39cc0e28908829f 0x15843a183851c36 0x22e43b985d50d2a 0x6ce0a781010e0e)) (q (w 0x28920e2c63913a5 0x1c1c45c87731986 0xe2134c14f0202 0x23c13485c5058e) (w 0x7ac078814f0202 0xe431c8e328073 0x23c0d981c5011e 0x43c052403983f6)))) (q (q (q (w 0x53c01c80d503f6 0x9fc6bd4039811e 0xf6452540398072 0x213c3f98416811f) (w 0x19440048906814b 0x43e19580188203 0x53e4d280a1134d 0x215a0d9c6d716e1)) (q (w 0x620e2c0751756 0xab4458421b8436 0x9e613c801884d3 0x3ee07d81930631) (w 0x50e0a1814b13bd 0x101a0a5c70d0031 0x244fd427f8462 0x1cc5a18866850b))) (q (q (w 0x1e400c42298452 0xb4638d80ba80f3 0x62179c66f0031 0x1e6c59c427584ea) (w 0x196479886a90de6 0xcae17d82b6864f 0x80a1a1ca3d1a79 0x23a2101c09d0a1a)) (q (w 0xebe47588f10142 0x24621bfcd4306fd 0x19ac54b43d9864e 0x1dc01c888a87cf) (w 0x3544434407910e 0x105e1f38554882b 0x3502215c2811075 0x10544448887083a))))) (q (q (q (q (w 0x10de33b8018882b 0x12ec20e84230855 0x10ae25a84af110e 0x108c32b83e70031) (w 0x3c472343e7883a 0x1dec08f857b111e 0x107c37d85f11a7a 0x12bc25d83650842)) (q (w 0xf9c20a8881096a 0x23221f3c8870856 0x107421183e7082e 0x12d425788870976) (w 0xa962f882a487cf 0x79a20bcbbd0809 0x12b440a41e78dfa 0x4ae37d812a8857))) (q (q (w 0x82a221c3ef1a9d 0x14b4006420b862a 0x116e37d8596801b 0x1df2057c6fb015d) (w 0x1ecc20244998cf6 0x128e2d48404893b 0x101223ec66908f9 0x1cec05e436f86de)) (q (w 0x6e077801a817b 0x6217cc2f90031 0x84c00c4215842a 0xbfe17f80188427) (w 0x62255c66b0031 0xc0400c44b78cbe 0xbc617880188603 0x62042c0850031)))) (q (q (q (w 0x1fc00c4087810e 0x1f603e801880ff 0x6211fc23f0031 0x90c00c42418482) (w 0x92612480188487 0x62123c2470031 0x91400c4217842e 0x9c61388018848b)) (q (w 0x62137c26f0031 0x9cc00c427784ee 0x93e12a824e8033 0x892128c25504a1) (w 0x954182422584aa 0x4c41878a0284ab 0x4c61ea834f0692 0x19c098819f1281))) (q (q (w 0x8c412e825f00da 0x12ec1b2841310aa 0xa0443a84af096a 0x1f7c405862d0412) (w 0x101c44287071172 0x105415d888d0956 0x189c327866713be 0x221c211841d0d1e)) (q (w 0x15c4445406787ce 0x10841f3842300ce 0xa943bd4067910e 0x4c637d854b095e) (w 0x47c418886d111d 0xcda0cfc87513be 0x67c69e425d849a 0x199c2a58421083e)))))))) (q (q (q (q (q (q (q (w 0x67e32786690956 0x108420f815d1a79 0x4c6098819f0af6 0x2ba0cfc75300cd) (w 0x215c104862d0d26 0x67c4ef4273911e 0x7ec13942818cce 0x108c4458281110a)) (q (w 0x1f7c09884ab083a 0x196444687071172 0x21d433389df0c9e 0x17cc2d542738cd2) (w 0x108420f82730503 0x46c2a041318262 0x46e3f7856f022e 0x108c42b82090c55))) (q (q (w 0x1c1c45c87df083a 0x9cc140888a84e7 0x4c4210841f111e 0x250420f81471282) (w 0xa062bb8f0284e7 0x223413982bb90ea 0x4c420f841d125e 0xc1610d862a84e7)) (q (w 0xe5c00981e11109 0xc2407889610742 0x223c08d888b1102 0xc142f981470b56) (w 0x19c20e842304e6 0x4c425a8421083e 0x3cc4446411b9282 0x107414088750ca2)))) (q (q (q (w 0x46e08d8131083e 0x4c408d8dd513bd 0x158c2bd815c8237 0x1bec25982a51a7a) (w 0x1d4c4ef41e18a96 0x4c40338dd504e7 0x222c381820a8503 0x89c60d888d10ae)) (q (w 0x8242bf841f04be 0x4c420e84230c56 0x22140fd888f00ea 0x4fc4ef420b8502) (w 0x22d47988aad111a 0x4c420f820b0fb6 0x18ac15882248417 0x82c211841d0c4e))) (q (q (w 0xbfc13b420b8262 0x78410b81f08503 0x12bc210841f083a 0x46e08d81c30262) (w 0xaec08d86570415 0x46e098841f083a 0xb9a098cbc113bd 0x46c09841c383f6)) (q (w 0x40608089088237 0x19a098c3ed08d9 0x2443a41c38386 0xb4c12741e18cae) (w 0xaee18a85308417 0x2222173c4ab0609 0xc1644080a10236 0x277a19bc2f31add))))) (q (q (q (q (w 0x277a1a4c1c30b22 0x199c1a481c30e22 0x1bba0e1c1c313be 0x25021a4c4b70846) (w 0x46c44485f70d36 0x70c44780e90bc6 0x7d400980670742 0xf7c028888a86cb)) (q (w 0x4c1d980e90742 0x19c1b281f5022e 0x22240e1888f083a 0x1b7c06943658236) (w 0x1d4c4ef854501a7 0x70c20e8067022e 0x1ff208bc365110a 0x9cc20e811701a6))) (q (q (w 0x34e0338365110a 0x277c0cf81eb1109 0x223208bc0d30b06 0x21d43838651064e) (w 0x372445c42738236 0x45c4a0812904e6 0x46c444819f110a 0x34c2c189df0b02)) (q (w 0x151a08bc1c3111e 0x45c06c841d0842 0x1cd43458c5e822f 0x222c368820907be) (w 0x231c340821d10b6 0x9cc45c88b10ee6 0x4c1d08753110a 0x45c2d985d30c0e)))) (q (q (q (w 0x34c2c0858313be 0x19c0e1888f083a 0x34e37c83488027 0x277a009c0130609) (w 0x4e009811796ba 0x46c44480a1022d 0x7f40c488a2833f 0x1d4c44281c3111e)) (q (w 0x1d4c099811700ce 0x78438388b90f52 0xb9c033819f1102 0x70c20e84230026) (w 0x19e08b811b1112 0x222c164892f1119 0x24173887500ce 0x46c444819f1102))) (q (q (w 0x108c0e1888f0026 0x238c5034067883a 0x3ac08f812913fa 0xd8c50c8751199a) (w 0x85c00c411780ea 0x1b5c103413385f2 0x24cc23a8836833f 0x5842be81f30506)) (q (w 0x1ea408888f31162 0x76a0f0c7071172 0x1b54186806500d6 0x27140b48e050506) (w 0x1ea40b0857d13c2 0x22bc44888b90ee6 0x1c4768406b8e0e 0x24cc0b0857d0506)))))) (q (q (q (q (q (w 0x6c023406b80d6 0x22c454988b90ee6 0x12da00dc8b7108e 0x1b8c322864d049e) (w 0xcf2023cdf50d52 0x12242b341db819a 0x10c436e85fb0ada 0x10e4656862f0c52)) (q (w 0x198450442078c5e 0xbc414a424f9422 0xe5c70d427385f2 0x21c21b849a860b) (w 0x1a4421d862e861b 0xd9629287fa8693 0x2ffc36582ff0479 0x27c4286842b0d22))) (q (q (w 0xd9425889e701aa 0x193c2c085cf0876 0xece17f86ca847b 0xb343f58753137a) (w 0x12c4286842b0d22 0x16042e7843b06ca 0x8f432b86510c9e 0xb36258842a847b)) (q (w 0xf9e47883010d95 0xccc3ff87a70f2a 0x143448989c3072e 0x28641d9840781b2) (w 0xce43718dfd0e7a 0xd2434882090436 0xb3450686550a1a 0x12b4327823d13de)))) (q (q (q (w 0x16142e7843b0962 0x1b2a11ec5830b02 0x143434882ff0956 0x894026809e8767) (w 0x7d404f404d805e 0x1343168dfd005a 0x16dc44c8636805b 0x18b41d586a30c32)) (q (w 0xabc15986c71262 0x137401682fb013a 0x112c11e88f10a1a 0x244c1d982c9135e) (w 0x28342c089ef0b0a 0x173c21d8365140a 0xb60fe86910b06 0x120c2dc84e10149))) (q (q (w 0x2244422839b036a 0x1e9450c87b1145a 0x5bc0d087a30f42 0x284426080d9066a) (w 0x13603a844b13ba 0x120c2dc84e30149 0x28b442281b518a2 0x1e8c3d087a50f62)) (q (w 0xfa159c44b02de 0x97c4a7811f044e 0x1ea43ef864102da 0x1da441988bf1092) (w 0xe6c15980e701b6 0x14a42108a190076 0x151c39e86df0a32 0x89418a804d15b6))))) (q (q (q (q (w 0x8f429984c10412 0x270c22589dd1422 0xb244d78075005a 0x16044f785851226) (w 0x10ec1b28a05141a 0x29201dc5830b9e 0x1484529848309ca 0x1e941598891108a)) (q (w 0x28640b7839b0f42 0x18646fe873d01b2 0x24c401d862d18be 0x137404680990136) (w 0x8f429984c1012e 0x283422589dd1422 0x173c21d8365140a 0x27bc03a802d1386))) (q (q (w 0x160c2c289130b02 0xee348850f016a 0x178c2fb83e11441 0x7fc62f8d34807f) (w 0xfc12b809d055e 0xec286869109ba 0x244c03a82c9135e 0x2814506844b0b0a)) (q (w 0x27bc2e7843b06ca 0xee2c1802d0b02 0x86c39e84071431 0x18bc3718dfd0412) (w 0x12b434884ab0672 0x173c21d85850962 0xb42c1858113de 0x892016c2cd0076)))) (q (q (q (w 0x18b426e82af005e 0x26a46c989a2805f 0x1a44017403b934e 0x35448a402f8a1a) (w 0x170c2e78e32809b 0x1fe45188382811b 0x7dc1288358812f 0xc5415d8d75078a)) (q (w 0x26608681fb0dfa 0x1a8c36a8ccf1031 0x28c4448822b1946 0x924325409b8462) (w 0x11041e140b588c2 0x39e6e1855681b7 0x7de218866915a5 0x89613c872b04e9))) (q (q (w 0x9da115c2f30e15 0x8f61ab835d0a02 0xc6c1ab823f0529 0x9e211fc6cd10be) (w 0x86c281424985f2 0x91c25b8276855f 0xace1c782e284ef 0x23ba15dc8330859)) (q (w 0xe17282df0006 0x1f411ec23d04e9 0x2ca434442cd848a 0x1c22096c12d08a6) (w 0x157405942df89de 0x10a059c3ed062a 0x68439e83cf09a2 0x33a021c71d0d2a))))))) (q (q (q (w 0x1ac430040cf9526 0xb8e134813e8343 0xb964fa827f1349 0xca2134c2690e0d) (w 0x17e41a642f38426 0x914140431b801e 0x2d2140c07d086e 0x9e205ac4370d52)) (q (w 0x90402782950426 0x1abc27986c8866b 0xca410982708673 0xa44098841104a6) (w 0x243f5435785fe 0x1044179833e86cb 0x15d41e58a5085e7 0xf0e3718b548707))) (q (q (w 0x90e25b82430539 0x22e440582311481 0x46a14ec8af1122 0x1714005800f0022) (w 0x103c6fc811b8baa 0xf2e06a81ed078b 0x189c5aa8c0f0abd 0x28fc1bb86e304e6)) (q (w 0xf86255868f14d6 0x101e03982eb0bd1 0x2c20afc40102bd 0x1dc40a383b705aa) (w 0x118c13e857b03f2 0x1b4c66240b18bde 0xe403b89a4828f 0x2d59372)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,1000349247404609903721594560550),(2,106114818875444),(3,16979255381),(4,1745097),(5,119860593524869),(6,69521425950597087592112275),(7,119860593524871),(8,119860593524883),(9,80273342496821),(10,4612172453921891459101),(12,8560081975006121230376),(13,933438224828762001422367793157),(14,16644751446),(15,51177002013390943920313896783812116486),(16,106115153993800),(17,9150287705672744869909),(20,963870386418819095),(22,119311307481208),(23,8338919225947834458153),(24,116561655931021),(25,117112150016204),(28,16980123703),(29,846820508001935232743575568406),(30,981897982156128310),(31,74961628604443672029896712),(32,824256599485046807),(33,139104731373620),(34,1396149973036736519),(35,74357461301969729199915142),(36,14295834777),(37,128450951049373550557331463),(38,83571205922840),(40,3210003715043230949396),(43,9076694405056833142919),(45,138548733771828),(51,9798992004),(52,1261037035473543173),(53,23020791828300940577376988394880826324668482125849),(59,16980123831),(60,84121834545192),(62,110510113611816),(63,84121834528808),(64,127556503576628),(65,959364588171845684),(66,84122371432488),(67,110511187370024),(68,1116958681976872999),(70,995412629462908952),(71,11437373171306787676191),(72,139103120851149),(73,10268180508),(74,138546787024920),(75,11400380601768408768537),(76,5111736737828145618171040608190505),(77,8377254203431098132222269440057385),(80,8120885333),(81,59489240967485719974240879451782438950),(82,446468079780808867576428799230444495716368),(86,9150274177279461875735),(87,14429814943),(88,1071983719337287833),(89,106115490046004),(90,127007082995752),(92,1135026966690889852),(93,981897982155620454),(94,76473118375285377283366964),(95,562197647966791730944219014152751562432537),(96,8560226109437931724809),(97,15237573608719084118071),(98,9076816011044274528403),(99,8781695141205171814550),(100,118761685426323),(101,1491011),(102,103915459944500),(103,126041881028631935878340637),(104,14352044306644888641580),(105,1040411787265081384),(106,2072663),(109,968391028141760564),(110,6247145584145743035067464222449670),(113,2109625644049759195789689912344598),(114,767548819398283230912360726549),(115,4462664967283387007182228157538357),(118,524933729376030558131255975958),(121,123622995624126565484666905),(123,1531274456545263635),(124,8486204919017993052181),(125,90170222338100),(127,86321663205428),(128,5608355191693888880664),(129,846774598091571252),(130,86321931657268),(131,8560226109437932413064),(132,584371778990724007074964283556),(134,117108257234996),(135,103366374359080),(136,10330559527381406785553),(137,136903425425432),(138,117107988668468),(139,623959260337491264700028264473),(140,25692072022793869228113949),(141,139103053734094),(142,609136322727454583524286455872),(144,7181353014),(145,1396149973036507155),(146,841831266642862133021270769670),(149,1035948325315731656),(150,31133049957863237821300743),(152,1108011965123887287),(153,1044930232446943272),(155,15503794369),(158,9150490368207477612664),(159,206716307038249),(161,9150553418602596302968),(163,13208337187767704543239),(165,136905708208168),(167,963886880704634934),(168,9076798002144061153427),(170,4612068861781056102408),(171,2150158272886700134584116373004294),(172,995412629463236672),(175,9076766467598673190964),(177,122058744193076),(187,968374536339898420),(192,2150128559605231334346751075393563),(193,76170517962984446752317593),(194,12101532538946816909380),(195,14362312790),(196,1261030437330010129),(197,783720903834050612),(198,12617996332615759814681),(199,9261337509272361509036),(200,1035927981531652233),(201,12013690932),(203,574473699433001613256491081924),(204,8486403079601895841820),(205,6896593734709465370646640165822546),(206,995397782834741403),(207,841824919044295263234681782276),(208,14698602671),(209,954873083776147561),(210,11363757346091440709661),(211,139100905988253),(212,15384998935372755279901),(213,959370085729984564),(214,117111746928773),(215,118209782259764),(217,3394583743570108399636),(219,102265185853589),(220,513163423453911509957464081487281065885721),(222,15503909065),(223,118210990121095),(224,15503843518),(225,84122438516868),(226,31132533327431984753090580),(227,13892944031),(229,139103120826569),(230,9150409303414319022132),(231,6715299436706505596949),(232,13490323631),(233,1108007568553976006),(236,4464580488029794410504),(237,6567820103146626252852),(239,9335169515514951745656),(240,41873197185628627518249793082567860249),(243,14698340511),(246,14362288214),(248,127556503576740),(251,118761014763656),(256,36573843357957120254713887),(257,990904631118110877),(258,12282224793),(259,5030621959529787548095291619270776),(261,860287595594170409),(263,8043753311868269723849),(264,1117010369560707136),(265,95118829191208),(266,95118829854760),(267,11611185192),(268,14429659283),(269,11073388584),(270,11363757328498918924313),(271,11611185204),(273,11074052148),(274,70126183859667699789512744),(276,17281728725311295388871088463302262801),(277,16712122408),(281,2150190453584585897409895756611588),(283,3456759802610970293228846808983953707041439748),(284,1265541735216627734),(285,10367534088020646502422),(286,74357498019799896817729576),(287,100616857894952),(288,96218475716648),(289,1108012517094187048),(290,100616522227752),(291,127005875298344),(292,1044930232312725544),(293,15503646772),(294,106115691372596),(295,8053940326),(296,1035923583015108649),(298,7084346957107567919145),(299,14899667116),(300,136349710483472),(301,139104999809181),(302,1107991623487373364),(305,257513593465923049908695498769),(306,127007083233413),(307,15503794352),(308,36573843380487763110830100),(309,130855843791021),(310,846774597486805013),(311,792724804889280552),(312,1044931881714614312),(313,12483698728),(314,1044926384022028328),(315,1040432131048800296),(316,1044931881580167208),(317,70126184003803233058685062),(318,1071978770998018190),(319,36574064795469738422902806),(320,905329640255578152),(321,544992731194359816),(322,136352931709012),(323,12819341489),(326,15503909071),(327,113945095885364726375833625),(328,106115557081140),(329,990911779219087566),(330,12483674284),(333,16779108542),(334,113945317250806006073974825),(335,4464580474287509905446),(336,1117014217448464504),(337,9150274177277985431593),(338,14966947926),(339,15237402456538739040278),(341,1044942877569163397),(342,15384998935372755279892),(343,100615246479400),(345,1387177408666705940),(348,118761685926023),(349,1837514832891912196),(350,14899601567),(351,103064763508823717417771046),(352,1130534363924660398),(353,13758963876),(354,114363102265517),(355,4464580470437608366100),(356,3800421132487614603289),(357,4361215774714949560711960620097577),(358,74357498100874035959226408),(359,103366039732276),(360,65894427121819315724025958),(362,139102448681024),(364,120960776331471),(365,963857185367072791),(367,129756265242800),(368,4990062092385131085117382385106996),(369,299612622741500851746626674708),(370,4665479150427130598729029437956118),(371,124257967702056),(374,89464347903048400192700433),(375,113949449321478517550407721),(376,11879702568),(377,7121289985948788359208),(378,12483698833),(379,563009332753899549),(380,11879686184),(383,12953460776),(384,11879456808),(386,11363757335096324431892),(389,119861063303365),(390,7969930299079226761256),(392,37782068178760806374227988),(393,1135026966892232828),(394,12282388532),(395,12550823988),(396,97867541938228),(397,8744725078121601572999),(399,106115556941876),(400,100067571884085),(401,116556286443604),(403,127007955943617),(404,12953575596),(405,8707732500884695056524),(406,57729602470344312626552852),(408,31133049917338539434254358),(410,70124560519169264784408616),(411,16711360552),(412,1044953875235856560),(413,106115557187636),(414,846774597487591476),(415,103365100077108),(417,1071978771534889110),(418,12819202207),(419,1022571721747150195295640870967),(420,127557644689572),(421,1261038134314082312),(422,130307027820737),(424,103669226418631032005124134),(425,391859900516638745),(427,609136625512316308043482955816),(429,118211594076231),(431,106115557072948),(432,4464580470439084851220),(433,16913473660),(434,9298194958170220077161),(435,104465886683271),(436,262470492369558262365773406226),(437,9297807599670575439881),(438,136354408792184),(439,26297272851903727293145113),(440,126035017979635242799349786),(444,232759024215745508842280312857),(445,113945095885355379520225302),(446,14698586313),(447,36573843245363281145356313),(448,135254829916315),(449,623988883115879604343081566332),(451,1072180904393056551017377898518),(452,842263300809064500),(454,532375879525924735474849742900),(456,139101979730077),(457,819741999438700567),(460,9150337241971252297848),(462,1261055726500126740),(465,15503564852),(466,1071984268623208631),(467,1135012671898484789),(468,36573843294902875569987601),(469,103366375276596),(470,15839584420),(471,1117010369560313872),(472,103915527053364),(473,13758898216),(474,1117015317564457080),(476,8523377663884393971776),(477,103363288014900),(478,770030744179842629739735072788),(479,1002834193910409026763430764550),(480,99139185689483229163495449),(481,139105067139236),(482,2072791),(484,138552828133500),(485,2072697),(487,139100905914420),(488,139103791775908),(489,62644859323838232885417311783771906065),(491,11363577191111229612061),(492,64684910916306936429092918),(493,113945058951344181303648287),(494,1892518),(495,137453853221047),(496,1139531666232508456),(497,106115690315806),(498,136349978918942),(499,74962108724259270552780816),(501,99135717629532080812924953),(505,2213857015963387609108),(507,36573806464465124410597401),(508,110024793861844320016236564),(509,136352394838044),(511,28412966764657727445843988),(514,8322211925),(515,732897077063346542967601307665),(517,846825948168123464490605592598),(519,16980304079),(523,1531271707766267929),(524,113945095885364726577160217),(525,689132665597231156),(531,524947026748403106550892535833),(537,27808430090393216071442452),(538,139102583947384),(539,15638011944),(542,127557308883089),(545,137455463833775),(547,99136381680793537099407385),(554,15503728823),(555,1117010369560412188),(556,14430150857),(557,1035948325248499865),(558,7896161337179810766872),(559,10330415394599534272529),(562,1035945576267456614),(563,4612077878327770497053),(564,963883583378350214),(565,74960337616120477553459252),(567,1035945575865442438),(571,1950163646374445104),(572,100616857894964),(574,968387183072428165),(578,9150485859658302169097),(579,135254628614303),(581,97866468073524),(582,1265619802891370516),(583,783716505653289012),(584,100615582687284),(586,124807187562548),(587,124805576818740),(588,490934144717930540),(590,31133049971391630768594973),(591,8560307180278673342613),(592,9113736524087724113972),(593,26297272802364132197392413),(594,2213848007114865426452),(595,120960776331472),(596,9076797987296896065588),(597,1908776),(601,14429905068),(603,15638257704),(604,9298267016869340323996),(606,97867072053300),(610,106113072857112),(612,93394131737687874129592340),(613,959364588171894836),(614,130567973429475023482552332),(615,127557107581092),(624,108211478896886720404004943),(627,139102113996983),(628,1044947826982265005),(629,6715317487940734992405),(632,711652309847171095),(634,120410818682932),(636,13909259409475521249305),(644,959376132037197876),(649,15168282825),(650,100616455241780),(657,103364630306868),(666,127557644099636),(678,15503827145),(685,117658012811350),(686,106115154108468),(690,999917878962077846),(693,972895730502197383),(702,9297843628468399939605),(703,127558516842548),(707,702645114753835061),(709,977398225181523992),(710,117109934825524),(713,137999716352052),(716,136349710483520),(718,954875284611965063),(719,2213847999418284015624),(720,71334740861516989435453585),(722,120410818732189),(726,2398315440155648008200),(727,16980558031),(730,9150454324015550668885),(736,84633957858870501090467860),(740,1892571),(741,1044962122311327951),(749,10330568534579856269337),(750,972894631594926228),(751,1540281106178498585),(756,89464975227449398050234376),(766,8377402720568368475406257415856166),(768,15973703895),(769,14362550358),(770,1753174),(777,9298154425769613828149),(783,9297978754047796494389),(785,8597155632980245651604),(786,13208620918393862373446),(796,2072795),(800,693321382779867170222953979929),(804,1139547059529613432),(816,2040039),(826,127557242003632),(828,136349710483484),(832,11363757329598631878681),(833,12544200348022356475909),(835,2150190453584401461496005454520324),(838,14698422455),(845,28412966764657727848521748),(848,886468435344661454830715985993),(850,1108007565802176671),(851,886468440104457354753797185609),(857,8191327264456335212694),(859,127557309030589),(865,3136239256746529644569),(876,5030423856781230768170588828778516),(889,127007955992776),(891,1892487),(923,1130533811484336284),(924,36573843357952170841579545),(934,15973728446),(936,4464580480333884104724),(941,16980582613),(943,1787965337157812228),(947,2535563671855448907461402672087084),(948,1842008532686258180),(949,135255903707313),(953,3547445),(954,215421213909605466986906886161),(955,999917878962077875),(956,135254829965484),(962,12953534641),(967,7896071221203576725568),(969,11437373174605322559519),(970,1261048029516038161),(972,1139547059999326328),(974,981902929958609095),(975,262470492037476332793191841836),(979,3514649),(980,3547417),(984,3416349),(986,1022614039389716536647129546774),(987,3547421),(988,3383583),(989,3514655),(993,255041944922882352690147565590),(994,4464580469337962520598),(995,1391626030229389320),(999,1130507972356915350),(1001,130856313757894),(1004,3449129),(1005,3481897),(1007,3547433),(1008,1035942826683719814),(1009,135254360367254),(1011,9150296695277598728215),(1012,1819512527466643500),(1013,9298194951023394496617),(1016,13490135173),(1019,127556839145645),(1024,124257968726189),(1029,3547447),(1032,1108005919353659527),(1035,136347764326487),(1037,13872852346926061133848),(1043,3547457),(1053,981897982156275784),(1054,11437445226701668032534),(1056,12581147876616525348872),(1057,3449161),(1058,3481929),(1059,3514697),(1065,3219821),(1067,89464311009554755215458329),(1068,1040450275608510671),(1071,12819292332),(1074,3514709),(1078,4464580480333884104726),(1079,1108005919353659542),(1084,118761551667348),(1096,3383655),(1106,262474421489152474352848510994),(1107,13758963888),(1109,122060220670124),(1110,972895731307413637),(1117,26296534901074886576562205),(1118,1134992872366907445),(1120,116556353404993),(1123,3416445),(1124,1117012568181407864),(1130,1040453572598693928),(1137,14430150806),(1138,139104731512989),(1147,1117014217918627960),(1148,26297272838396777641328665),(1154,9150409303414520447096),(1160,1531292598890307652),(1164,8486403093895547002934),(1199,139102651064468),(1200,4464580473187864035348),(1216,1035941177416278183),(1242,15973810381),(1263,1116972980930379896),(1281,2150098845719447346883892655210500),(1294,1540282755446382614),(1296,3468379737509561810952),(1302,3383639),(1304,3383607),(1305,2287643984011888607240),(1307,1071984270166614182),(1308,1261055728110739476),(1310,15973728467),(1311,16980590812),(1316,1396149973036736534),(1317,11437373172956055117855),(1320,999917878962176150),(1321,108202919607636519910301769),(1323,118211393167510),(1326,11363568183911840456729),(1330,138546787123230),(1331,119307280253000),(1332,119305065267224),(1335,136350113136704),(1342,136349710483486),(1349,2548021),(1353,3416405),(1364,122060556378313),(1370,16711876823),(1384,3416373),(1400,2040024),(1401,16980287676),(1420,1387141674270367780),(1426,3514711),(1432,8781695134059420057773),(1433,130857454665901),(1438,9076816018191838306482),(1450,139103792021668),(1454,249),(1458,120960977617050),(1461,3210116313280386637844),(1464,3394583760612538630164),(1465,27808430166937916458303496),(1469,153941627314198),(1470,11437274089914821238809),(1475,12101951365465422479368),(1483,11437274089915626545177),(1485,1531305793096949842),(1487,13893091487),(1492,130857454641328),(1494,89464347903039054343880729),(1495,2040009),(1497,2039991),(1498,13208364209916567248966),(1499,124825649627337670324174870),(1503,12618036865013211799574),(1504,2040023),(1507,1261089810957910024),(1508,12544348966810663755796),(1511,1108005919353659590),(1512,9150553435095270719608),(1514,137453383458999),(1515,1108003719927611542),(1517,900799093062967305),(1519,137455463809183),(1523,1044953874296242312),(1527,31133234447846165530722324),(1529,2039961),(1531,106115154460838),(1535,1035937873579024425),(1538,1035945576267300947),(1542,11437373174605322436639),(1548,118761685827734),(1552,108202919607636519171989542),(1554,15839338672),(1558,9076667379610442629270),(1560,130855844028592),(1570,954848893111279751),(1576,12618036868861838114889),(1577,127557309161648),(1579,135254829940908),(1583,138004548583588),(1586,16712007863),(1590,122407650373614628820762655),(1592,14765719759),(1593,7379517371482253041727),(1601,3394583752915957219336),(1602,15384967400829514850324),(1604,11437260579116744433689),(1610,15827774829740914409480),(1615,27808430076882417189330964),(1617,108202698242201285109932073),(1619,981897982156210240),(1622,9150553421901131186296),(1624,16980082861),(1638,544992731194376200),(1641,127558852673712),(1648,15503966398),(1650,1747425245675167748),(1652,99135754491495030974652441),(1674,5030428807029197617494281119014932),(1675,8523368657784785150088),(1677,4990042282019735149658621567631494),(1682,9261373541367982907558),(1687,257511175503594342411764285448),(1688,2398324448454548594696),(1690,16778715295),(1694,118211594469526),(1696,139102651064516),(1697,20871848040),(1700,8191327264457543311495),(1710,1040435979809603750),(1711,13208337187768711651407),(1713,1076486768202145926),(1714,16711868569),(1715,139104194322604),(1721,127557309145264),(1723,139102986404013),(1725,2072764),(1742,990910679573217349),(1743,972894631594926276),(1747,2040021),(1749,15200585535083281694728),(1750,129757942980784),(1761,990910679573217413),(1763,15503966419),(1768,14899724463),(1770,16712007895),(1774,122060556394697),(1776,23019331688),(1780,93091900179186579986096153),(1783,1695934),(1784,1044962122311262409),(1786,16779108574),(1787,591805464962424588981524570308),(1788,2072796),(1792,127558852591782),(1802,53803323994527478711566364),(1803,1261048029516054545),(1805,1387141674270367764),(1806,1130525566757953671),(1808,206716306792489),(1810,1261055726500126728),(1817,981897982155882520),(1822,118210789040281),(1826,18858582120),(1827,544992731194376212),(1832,10920940892388331790341),(1834,3468379745757912309780),(1836,11474370266987869519910),(1842,93698872323617310477033496),(1843,999917878961954963),(1850,549710667369995835210221011076),(1851,6247145584145743035067464222392326),(1859,11437373172956055117849),(1862,15237474523479968129046),(1868,11437445230550093045801),(1869,71335183601388607151308932),(1871,93695551328666361425813529),(1874,954875284611965077),(1880,15384967400829514850329),(1893,15503646879),(1900,995408780232728640),(1903,105557411479580),(1909,1010196854899861889354893475906),(1925,106113072873496),(1944,1892550),(1946,855784546461073558),(1949,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2612836 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x329a1dbcd7704ad 0x12545aa44018a1a 0x2f6255821b017a 0x5ac29c81470249) (w 0x22bc3d48a931122 0x1d409f88b91162 0xb6418541478ca2 0x15bc31c8d410ba2)) (q (w 0x129c638831282d7 0x1aa189c57b08b6 0x7844a883d7022e 0x23cc0f981e91266) (w 0x1ea43b9857d0f2a 0xf2c48a87071172 0xbe4365406b8ea6 0x9b208bc4ab0d26))) (q (q (w 0x1adc5cb82c7060e 0x2bc62b89b112a2 0x1bec2f881170966 0x86c1e584ab0ea6) (w 0x2e41e988f283c3 0xf4e27e850d0a2e 0x824259831503b5 0x23cc20382ed1362)) (q (w 0x364075893303e6 0x202c3a981e10ea2 0xf2c38388b90fbe 0x7861e5875313e2) (w 0x784176c50707a5 0xc4c48a806b0e0e 0x230450789f10fd6 0xf2c37d85f10ea6)))) (q (q (q (w 0x129c638840080d7 0x24f20f0c57b08b6 0x12cc057899d024e 0xc4e0b48751022e) (w 0xc4c28b879511c1 0x3c438388b90f52 0x6bc0ed43d38ca2 0x267412b831503b7)) (q (w 0x3b7c0f988e10752 0xc4c06c80eb1242 0x17c438388b90f52 0x26dc48083d30ca2) (w 0x1bac75283188627 0xa5410f857f0102 0x2d9435886bd0702 0x1434653852b0c02))) (q (q (w 0x24041e983130a0e 0x26e44db89bd03c2 0x1ae37d85f100d6 0x7bc49988bd0351) (w 0x16cc02d87071162 0x6a61e587530fd6 0xa0c3a88065003d 0x13e429f80f7064a)) (q (w 0x22e43b9857d04d2 0x245438388b11526 0x6200fc7530796 0x89c02e88f30602) (w 0x25445be834b0752 0x45c25980af1362 0x1d4c1e584ab0436 0x113c1df800280cb))))) (q (q (q (q (w 0x8c417785e90146 0x22e43ef880b0df6 0x22bc44888b11526 0x24ca001c0750e0e) (w 0x364075833d0762 0xc540d782890506 0x1d400189b10966 0x28544f085f100ca)) (q (w 0x1ea440583cb0ea6 0x7c17687071172 0x1fac0d489150e0e 0x1d4c4608a0f13e2) (w 0x16cc1e586fb0be2 0x3d4134400380d6 0xf2c4e280930742 0x7e4db89bd0ca2))) (q (q (w 0x18ba032c5070305 0x346a07bc4ab0436 0x60e37d85f10572 0x18b40d7829d1339) (w 0x1d2c35183cd01ee 0x60c37286e9147a 0x7c26a84db0e0e 0x15ec22d8065194e)) (q (w 0x1ac2d986fb0be2 0x26f432889b90796 0x6e200fc003136e 0x248476c84df028e) (w 0x1c1c13483a1073e 0x26fc4d985b301e2 0x2e6c19e40f78ca2 0x1adc64483070dae)))) (q (q (q (w 0x315c4ce893d079a 0x86c08b84b3015e 0x6a637d85f10956 0x267442b82090b25) (w 0x76c12b41af9202 0x1d1c06c86e7035e 0x3b6426f86af028e 0x26fc2d986fb0be2)) (q (w 0xf2c4e2890101ee 0x357c2248ce8835f 0x3ac5e481470da6 0x16cc0d481af1242) (w 0xf2c4e280f7137e 0x2a4c45c87df1016 0x211c45788911162 0x24043288707116e))) (q (q (w 0x4ac76c85e081ef 0x3dc30785070a1a 0x26e44db89bd003e 0xe1e5806b0006) (w 0x8643f881bf00cd 0x3062035c003003f 0x47c2eb85c70f3a 0x15dc1348e47117a)) (q (w 0xf2c2f88ddd0b66 0x26c4361895081ef 0x194c08b84b3015e 0x2454288857d01ee) (w 0x3de1e58753141e 0x254435b826d058d 0x2bc62b838d1362 0x86c08b82c30966)))))) (q (q (q (q (q (w 0x245428886fb0be2 0x66a0a3c3cb0cd2 0x8c417780a3088a 0x2a4c45c880b0df6) (w 0x28e45788911162 0x399c040843900cd 0x26c40cdc4b31a92 0x15dc33481470146)) (q (w 0x17c46ee85b30a22 0x1f4a051c7070796 0x171c05c879d0d5e 0x51e2f88ddd0bae) (w 0x315c4d8832d12a1 0x194c08b84b3015e 0x51c49980eb0146 0x2304507891501ee))) (q (q (w 0x16cc28886fb0ea6 0xf2c2f880031bba 0x295c76c40a380d6 0x391c1d0811f1242) (w 0x3ae07885b304d2 0x315c4ce832d1279 0x194c08b84b3015e 0x144437d80f101d6)) (q (w 0x27142f88ddd0b66 0x2672075c9bd0796 0x2a4c0d482cb0336 0x1c1c45c88b11016) (w 0x16cc28885770cd2 0x26e448085f11bba 0x1adc1368c9e81ef 0x26741c6893d079a)))) (q (q (q (w 0xb0c25980af18ae 0x193c329821b022e 0x26f448080eb01ee 0x16cc03580a31372) (w 0x1bec00185111bba 0x1d4c10840038be2 0xf2c38280030792 0xe0c0b888ac8007)) (q (w 0x1cdc19e406b8a4a 0x1b2416f85090c46 0x7fc48a82f50f8a 0xae43f5893300d6) (w 0x37bc0ee84ef023e 0x1b9c63885d311c6 0x74c27b87470e4a 0x11642b785250306))) (q (q (w 0xf2c2f886fb0006 0x5c4456806680d7 0x238c29282b90432 0x1cdc17040a38ade) (w 0x1f1436482df0a12 0x28c0ff890105ea 0x26dc4de89210ca2 0x174c392806b0ea6)) (q (w 0x37bc638874703ba 0x60c08f84ef09ee 0x116447181d30572 0x17c437d85250ade) (w 0xcc6ce406b8006 0x185c27e850d08f6 0x9ac12b40eb98e2 0x80420489b105ba))))) (q (q (q (q (w 0x1abc0f283cd12a2 0x184c05c85071bde 0x161407585c30b9e 0x22e44138a0f0896) (w 0x7b438388b7108e 0xf2c035875300b6 0x14646cf405b8006 0x17b42a780b90616)) (q (w 0x161402d85e30bea 0x28b4507844b0006 0x1d4c0f68707115e 0x27c43f583cb00d6) (w 0x267202dc3cb0ea6 0x1dcc70d828b04ae 0x150c42480d9036e 0x1c8c01985b101d6))) (q (q (w 0x31c430b850d194e 0x143465384f50742 0x31c430b809303ca 0xf2c4e289b70b0a) (w 0x22dc2128c948127 0x1b8c71080731002 0x95c3a3811704d6 0x3ae100899d0dfa)) (q (w 0x12ac10d86b7067d 0xbbc04c899c81ef 0x3ac08680f7027e 0x194403581ed0896) (w 0xf340fc88e1137a 0x16141e581e5127a 0x141c6f786af0006 0xc04981590ba6)))) (q (q (q (w 0x194403581ed0896 0x24e02d89b7137a 0x1ba404f802f022d 0x1a442a084dd021a) (w 0x6b40fc830b10f2 0x2662c281ef0a1a 0x17d42f68159194e 0x16e001805b0126)) (q (w 0xfac07980690575 0x1a62258117088e 0x13f428b836b0905 0x211c4d8825700d2) (w 0x22e445b84190f52 0x278400185330e0e 0x283c03581ed0896 0x1c1a049c3cb0ea6))) (q (q (w 0x1ac0f6809f8832 0x3ae1e58753141e 0x34d462f8b9f0615 0x23ca079c1e707fa) (w 0x1d403881170a2e 0x1a4c079895103b2 0x7b40018257043e 0x24c1e5875300d6)) (q (w 0x1d4c1e580eb1362 0x3ae6f0818c8127 0x24c2f185f712a2 0x27c43f5804d0896) (w 0x16c1e58753141e 0x2382026c06b03da 0x13f428b848300e2 0x211c4ce825700d2))))))) (q (q (q (q (q (q (w 0x22e445b84190f52 0x26cc00185330e0e 0x7b4225805b1202 0x26dc4de865100d6) (w 0x27c4ce4069809a 0x21b408b40938ca2 0x1c43da8daa813f 0x145c65388e10e46)) (q (w 0x27c27e85070a1a 0x87c079893d0252 0x1944225800300d2 0x24c12b86930dfa) (w 0x16c4db89bd1202 0x1a6026806b03da 0x178c2fb80eb1279 0x2404225865100d2))) (q (q (w 0x16c02689b7137a 0xc004806b03da 0xa344da80b88007 0xb4c160404d8cb2) (w 0xf74026846909de 0x172432c86f71e62 0xf2c354874d1bea 0x1bca026c7530006)) (q (w 0x13402dc5f10bea 0x241e4404d8006 0x2ccc0c787470be2 0x134288866304ce) (w 0xc37c86a90ea6 0x19644da404d8796 0x1aa42e48ca700d3 0x11a035c003009a)))) (q (q (q (w 0x15b41698053023a 0x118c058864d04fa 0x28f43a686e300d6 0x1aa410885f11bea) (w 0x13400186f90e0a 0x2674765893c80a7 0x1d4666812f0252 0x16142b7890103da)) (q (w 0x564653850d0c2e 0x235432b80530b92 0x14e02689b70006 0x1aa46698b33031d) (w 0x141c049c65900d7 0x16c0018df500a6 0xee410840538006 0x1ac3a385f10bea))) (q (q (w 0x13402985110cc6 0xc2e486a90df2 0x9c04540038e0a 0x15f41638a64809b) (w 0xf2c4fe89151362 0xd6a029c0030806 0x16e13f82ef023e 0x3c470d87330249)) (q (w 0x88421f8c5e813f 0xa3c38340b18d3e 0x1d3427b81828173 0x17c4292856f03a6) (w 0xc0fd805281d7 0x4a029c3cb0fd6 0x3ce0058011001e 0x1bec3a587230766))))) (q (q (q (q (w 0x3de6f780030be2 0x112c383828f1211 0x7b4232814f0142 0x3de00181fb01ee) (w 0x119445580a10549 0x19440d183b313ea 0x249a07bc00301ee 0xe141d082b7013a)) (q (w 0xd844b086990412 0x22ac39181a301e6 0x7b42f886fb0e96 0x241c05080f10612) (w 0x7ec07b89e51346 0x14c00182ff1bde 0x1dcc0d284c4813b 0x242447f87071172))) (q (q (w 0x27419481a300a6 0xcaa07bc00303f6 0x10940188c85070a 0x1a4c383862f1162) (w 0x26940e784ab042e 0x112400d8236823b 0x39404f82350566 0x48c4a589451292)) (q (w 0x1dcc54980451912 0x1c1c45c88b11016 0x3dc08e8309053e 0xf3402980cb03f6) (w 0xca40d1829707e2 0x6e2a58003013a 0x53c05082011289 0xdfc483404583da)))) (q (q (q (w 0x6c4d1894303f6 0xca41f881a3008a 0x6e001809d079a 0x187c48f85bf05c5) (w 0x26940e789a903ea 0x14e00183cb1362 0x1bec3a586e500b5 0x16e2f8874d0d46)) (q (w 0x283c48686811259 0x3a641e6805a813b 0x202c3b981f5013a 0x7ec02987071172) (w 0x6c5ff80030796 0x4e42fb894480a7 0x2794225833105de 0x53c05087070612))) (q (q (w 0x2ffc02981ed08ca 0xa44208401b8036 0xeec04540539ba2 0xcfc622825304de) (w 0x84c1af81fd03ea 0xbfc0fd832907de 0xbfc029801b0006 0x6e2f880030036)) (q (w 0x1d42029c5070589 0x23fc4d181f509d6 0xc0fd8bff134a 0x47c1a1409f8036) (w 0xa741a784450d46 0x202c2f8823105de 0x3e43a840e59172 0x3de4f489f5121a)))))) (q (q (q (q (q (w 0xc0fd870700b6 0x39407b405b97fe 0x27c383805b079a 0x7ec00d8bff03ea) (w 0x194405c401b8006 0x2844f289090896 0x6c0f68465029e 0x9aa00dc00303f6)) (q (w 0xca43f086af081a 0x74c07582b90306 0x17c437d85250ade 0x385202dc01b0006) (w 0x4a436a85a5043a 0x294c113811f0052 0xc843518c21176e 0x170c2f68b650e9a))) (q (q (w 0x112c1d980f30066 0x26c447f89a31352 0x224445c87731bde 0x7ec0f68707115e) (w 0x16c1e580030036 0xd1c5258f0a813f 0x249a05cc9070896 0x10644f8868103ea)) (q (w 0x22bc00183cb0172 0x1a8c45c87731016 0x37bc07985ed0e9a 0x2e40fa809c8173) (w 0x22e43b980030796 0x7b4383809f0766 0x27600181fb00b6 0x4bc04fc0e907e5)))) (q (q (q (w 0x3961d081010173 0xe8407280b91219 0xd9448c81f50332 0x16c0f68533013a) (w 0xf2c001801b03f6 0x1ce40fa891e813b 0x202c7328e8707c6 0x16c0f687071172)) (q (w 0x1fa205cc003079a 0x75c0ea8c6d0152 0xe3c3988733099a 0x3744f5894311ce) (w 0x23b2054c1010ca2 0x3764f4890d1c2e 0x75402f80b70151 0x19444a188e702da))) (q (q (w 0x2d940bd80dd0202 0x2b443d387bb0b86 0x202c0798033084a 0x145c31788051012) (w 0x1a4c52484fd0a0e 0x13c41d98217022e 0x193c1ec83650612 0xca41f882970172)) (q (w 0x14cc065809d079a 0xf2c001801b03f6 0x152202fc05b03da 0x21c426b87a9178e) (w 0x182c01d803d0d8e 0x178c2f686090c1a 0xa4403886b11ba2 0x23fc4d188df0726))))) (q (q (q (q (w 0xee0fe81eb1bde 0x150436f86e50885 0x182c71986c709ae 0x1ac46e885ed0c1a) (w 0xf66f7808d0522 0x154441d85190bb9 0x37442f185ed0c16 0x28b406e82910832)) (q (w 0x22e445780d90f52 0x7f46f787071c8e 0x1c600181eb09e2 0x9c413c82410115) (w 0x193c10d85350522 0x7f401d803d00e2 0x6c0fd82ff0822 0xc02d805f03da))) (q (q (w 0xf619a82708077 0x6ac08a80670956 0xfa41af821305e6 0xbfc02f803b0652) (w 0x2fa01dc01b0006 0x177c052405f811e 0x7ac49d83930312 0xfac22384c309c2)) (q (w 0x1ea45168891108e 0x112c45c88af116e 0x23fc4d189a9027e 0x6c29980cb1356) (w 0xc0fd803b17fe 0x13c200dc05b03da 0x112c1bd82ef0bee 0x2434483881b0462)))) (q (q (q (w 0x21b44f4407197fe 0x1c1c2f183da811b 0x9fc4a186a30e9a 0x7ac046812f0592) (w 0x2ffc00d8071025e 0x7b400181fb0076 0x350c1a7407180b6 0x7f406e408d8462)) (q (w 0x6c2788e45011a 0x7ec03883cd07e2 0x16c0f6803b17fe 0x2c033401b8006) (w 0x141c005c011001e 0x12dc17f8cd31752 0x1bca007c6a90b92 0x6c67081c10be2))) (q (q (w 0x193402a8d3c8023 0x1aa451e86f9008e 0xee2f88df50dc6 0x11e28686990d8d) (w 0xec231805b8016 0xfbc0d182fb008a 0x441e6832907e2 0x6c35485c90006)) (q (w 0xac437382ce8077 0x17d4022c6c71bea 0xd7c17d86a90a0e 0x4419482fb00b6) (w 0x1aa42e480030076 0x182c2a040118036 0x173c28686c709ae 0x1b94392800b0f0a)))))))) (q (q (q (q (q (q (q (w 0x1724670829b0382 0x141c135403b8d52 0xbec35485c901e6 0x6c008803b0652) (w 0xd7c022405b8006 0x2c02d85070bea 0xec19482fb008e 0x6c2e486a90022)) (q (w 0xecc00540118006 0x4434683ed1bde 0x15c69e401b8006 0x12cc058801302b6) (w 0x2f5400686e50dce 0x37bc00586fd0be2 0xf7a006c68d07da 0x47c2f182270f9e))) (q (q (w 0x1a8c5db86a10c7a 0x28b444886910d8e 0x1194710844b115e 0x6c5ff800d03da) (w 0x37bc005850d0042 0xc008868d07da 0x28b444886a68077 0x3884457876b04ae)) (q (w 0x2ffc25981ed08ca 0x8401d82ff05f6 0xee00180110dfa 0xa443c286b11861) (w 0xba022c0b30676 0xbe37185cf0876 0x2c286804507be 0x11e34683ed1bde)))) (q (q (q (w 0x243449687391291 0xc35186a103ea 0x15c017874880af 0x28b444880470bc6) (w 0x6c5ff8e21115e 0x7b40fd81eb0042 0x1434022803b01d6 0x1bf43468def0016)) (q (w 0x6e001801107da 0x2c00d86a900d1 0x441f6868d1bde 0x1a4c1d640118006) (w 0x11941fb814e8037 0x269417b891e8077 0x94c13840479362 0x22ac27482b10636))) (q (q (w 0x19d46d681370be2 0x144417f86c90d62 0x2840764057886e 0x7b41e4845d0052) (w 0x36b4345804700ae 0xf2c21b82ff0042 0x7ac0fa801108e2 0x2a014c00303f6)) (q (w 0x1b246fb842f06fa 0x4dc21b82ff0cea 0xa422c85810a22 0x1fda014c0110006) (w 0x22ac17d80478cd2 0x15e00180110be2 0x15c0f6803b08b9 0x4423881370042))))) (q (q (q (q (w 0x24014800303f6 0x31141ab40298022 0x7d420882f30e8a 0x3c36486b10522) (w 0x44288843705fe 0x3e001802903f6 0x21bc0ae80c9067d 0x36b42f0831b0562)) (q (w 0xbec1af866909d2 0x144425381eb1156 0x7d41e586fb0972 0x11c401085770be2) (w 0xc01481fb0022 0x22bc35183868053 0x194c09f82e51172 0x4bc09b89f50462))) (q (q (w 0x7b422e814f0142 0x11c400780210052 0x2400181fb0022 0x1fc00940038022) (w 0x4618e800f80f2 0x4e122815b02ed 0x158a010c78f1371 0x1d343728e1d1ac6)) (q (w 0x2ba014c6fb0e96 0x19a01dc4ab0102 0xbc401e827900fe 0x12ac082848f0712) (w 0xa9201ec21b01f6 0x15e38e88e504b6 0x45a02dc0910015 0x121c00540718a1a)))) (q (q (q (w 0x314a047cdef011b 0x86c267800b0a0e 0x1a4c74d409d8956 0x17e42e683b6814b) (w 0x103c1c881a70016 0x2ce10982488153 0x2de37d815f1c79 0x175c2e3820f0015)) (q (w 0x2e62f88ddd0aee 0x16613a80590449 0x2fe2bd814d0d65 0xfd4007827304ed) (w 0x28dc0638d5d0282 0x31e35484b7048e 0x1ac2e5850d0015 0x17242f88df50dc6))) (q (q (w 0x10c300800a8193 0xc5c18c4043881e 0x86c121849f052a 0x37625b861d0746) (w 0x37c414a80c501a5 0x86c2a682650486 0x12dc37c861d0746 0x2d637c80dd016a)) (q (w 0x26a05fc5f1017d 0x159c2b286e5088a 0x26e41e811f0df6 0x2a062c51f0465) (w 0x34e372872310b2 0x2cf2066c0cd0205 0x394434140dd862e 0x3460688ce481cb)))))) (q (q (q (q (q (w 0x3ae1ee86f70415 0x1bec2d7863900b5 0x1c8c005405b8be2 0x17c437d8def0e96) (w 0x10c35883ce81db 0x2a021c6fb1af6 0x1a635485c900d2 0x2c286800d0089)) (q (w 0x3634683ed1bde 0x1c9413984ab0671 0x14940c186af0e8e 0x11637d856f08b2) (w 0x11602284b70191 0x1772079c10b0385 0x3de2928575021a 0xf4207cc4ab1ae5))) (q (q (w 0xccc21282090956 0x40656880f1190a 0x1a4c10b81090c5d 0x6ec579410385f2) (w 0x34c6fa410992be 0x31c425381830a1a 0x14942d985f101a7 0x2f044fd856f08b2)) (q (w 0x1bec2a580568217 0x12cc10180ec80af 0x10244d78425079a 0x28641cb8de91d62) (w 0x1e8c56882eb1bf2 0x23c408887a7104a 0x47605c89ef03e6 0x82421284ab03e1)))) (q (q (q (w 0x28641cb859f1d62 0x1b0c4d780a90966 0x121408887a3023a 0x2e40f989ef11e2) (w 0x78c4a7891301e2 0x7bc5e085b30216 0x1e8c56880ce8153 0x27ec2df85c11432)) (q (w 0x244c074856f0aee 0x33e5e080a91262 0x24431c82d90015 0x149422c80d28123) (w 0x24450c85bf13f6 0x2a42f88931019e 0x27ea067c5b31782 0x24450c85bf008a))) (q (q (w 0x2f0405485f11262 0x2862048c0cf0b66 0x15dc4fd85bf07c2 0x24c406780910ade) (w 0x2462d98bc10152 0x4aa054c0e70a85 0x1444286800b0b92 0x15ec067c4a718e2)) (q (w 0x26ba048c5b30122 0xa4a03bc03900ee 0x39d2069c5eb0bde 0x370c2a180a90b0e) (w 0x16d44fd40a98a4a 0x39e03b8a1908b2 0xb64069856f0151 0x24c42df89fb0ade))))) (q (q (q (q (w 0x39c03b8a190b66 0x270c0fa80911386 0x7ec054cbc10122 0x2a45f980911386) (w 0x147c28e88a48123 0x34e219894e8153 0x229c36583b50699 0x1f1c70d40e78cd2)) (q (w 0x2a085c3a101d2 0x2e2bb8a5710de 0x132208ec1270215 0x214c14b89fb07f2) (w 0x17c44688779008a 0x1ffc43287570df6 0x24407483a1043a 0xc244e180771432))) (q (q (w 0x4964e183fb1226 0x26bc1f683b301d9 0x24c2092c9c3024a 0x7ac4a781f5023a) (w 0x270c03b8a191226 0x244c0928075135e 0x270c22a800c8257 0x1702006c9ef0256)) (q (w 0x20f2095c2ad0f46 0x4fe09381a51516 0x26bc25982fb01cd 0x244c0de8a0d027e) (w 0x144409280771432 0x7ac4a7845913f6 0x2832006c9c3001a 0x47409f805d1a2e)))) (q (q (q (w 0x7d4006893081cf 0x4441f3400d9386 0x4043cc87a30a0e 0x1a3c0b589fb07c2) (w 0x40625589ef1226 0x253a022c5f10089 0x12cc05789af0d86 0xe9c02289fb0206)) (q (w 0x100c48984ab0202 0x4060068931072a 0x4262ec810907c1 0x4762b785d3019d) (w 0x444092c1f311e1 0x27ec07882ad0f46 0x42450c8397023a 0x27bc489800d0122))) (q (q (w 0x4ac4fd41018202 0x7fc17e80528213 0x3b44d783fd10be 0x47c2e788f70216) (w 0x5ac50c88e3019e 0x3a41ca81090ade 0x3420180911262 0x244c4f7810100ea)) (q (w 0x42202bc0570217 0xe5c08e89fb01e2 0x40408580571432 0x15e489800d0122) (w 0x24602b857700b5 0x26bc4a780970609 0x286408b84b3015e 0x27ec07880910a22))))))) (q (q (q (q (q (q (w 0x15c006891308b2 0x19c08f847c812f 0x28c42b58151107a 0xc1407387f9129e) (w 0x27ec0788577001a 0x24c404b891308b2 0x12e42f88a190a22 0x6f450686fb0122)) (q (w 0x10e4155400d80ae 0x3524733804700ce 0x19a400689af0966 0x2e42f880570aee) (w 0x15e2cc800d80ae 0x16e006857b00b5 0x143408c82dd01f1 0x33c01485e1079a))) (q (q (w 0x27ec02d85f108b6 0x15ec02b8931008a 0x28c0064045801a 0x28c42f8809a8123) (w 0x2444fd83d70ff2 0x342bd80450caa 0x283402b89ef1262 0x340a688e2808b)) (q (w 0x2fc032898080af 0x16c02b85f11c7a 0x342bd8045135e 0x11432c80c8808b) (w 0x11400f800c808b 0x14fa006c00d03de 0x2ed429c40459082 0x1e8c3d08a931122)))) (q (q (q (w 0x15e641816f08e6 0x211429c80a919d1 0x1143d187a51526 0x5bc02b804580ea) (w 0x2f04006405780ea 0x9c40c88278801b 0x196242816680b7 0xb6168802d1191)) (q (w 0x34048c8171409 0x1e8436b8e8c812f 0x4a41cb839d094a 0x23c204dc00d140a) (w 0x1ea4612830308be 0x105c00a88670d16 0x281428d80771432 0x17a00ac913001a))) (q (q (w 0xe8404f405f9462 0x29bc4a7812907f6 0x270c03b8a191226 0x2fda03bc00d140a) (w 0x1d3437386a30c4a 0x1b4c2f183ed07be 0x28b44488bbf0816 0x24c407480650f42)) (q (w 0x1dc4d781f503fa 0x253c0948a0d0896 0x244c0068a0514de 0xc9a032c9c313de) (w 0x19603289c3001a 0x135c3bc860b0925 0x4c423788c9056a 0x36b437e868d0cea))))) (q (q (q (q (w 0x3421b82ff0502 0x26bc03285111386 0x54142407780ee 0xfec03b80651386) (w 0xe841ff40159386 0x5203bc12901d2 0x564e18065026e 0x1bf41fe8071011d)) (q (w 0x1444d785e304ae 0x34502893101d2 0x5404b83971226 0x12dc1238d2480cb) (w 0x283435486f91bea 0x26bc032894f0136 0x281449880e900a2 0xe5c489800d13de))) (q (q (w 0x1962f18015012e 0x13f45c3407183c6 0x45c34982170c5e 0x380204fc44b0956) (w 0x91c35485c91662 0xbe404f8a0d096e 0x21143c989af04ae 0x38943d087a51462)) (q (w 0x281400a891313de 0x7cc242409f801a 0x194038894f013e 0x317a032c5e31226) (w 0x1a4c50680718782 0x95c7658d35108a 0x5bc10489af0f4a 0x24c407485ad00a2)))) (q (q (q (w 0x25c1cb800d140a 0x19403a85e3002a 0x27e0f1891313de 0x6e104801b1419) (w 0x4a403a85ad0f86 0x2b4402f89af04ae 0x1942ed87a10f46 0x253c2f18a1113de)) (q (w 0x281400a809f1226 0x6a051c097001a 0x95c03a859f0136 0x1e8c568805f135e) (w 0x27bc03285db0f42 0x244c4a785e31422 0x281400a8397013e 0x232200dc097001a))) (q (q (w 0x1d2c017809b8e46 0xbac20483cd1bde 0x3c44fd81f311e2 0x1bf405189310036) (w 0x2b44412805f135e 0x176c3d187a10f4e 0x178c032809f129e 0x344f78a051422)) (q (w 0x5404b83971226 0x31447658a0c8037 0x1e845688a2d14ba 0x5bc4a789af0f46) (w 0x24c4074807700a2 0x244c00689ef140a 0x6c00a8097072e 0x3cc4506402f83c6)))))) (q (q (q (q (q (w 0x4a451084450896 0x27bc502802f129e 0xbe00d8913001a 0x24c403b81e9129d) (w 0x6c04b800d140a 0x7cc489802f090a 0x6e489802f090a 0x1922017c1cb0c91)) (q (w 0x6c006805f8012 0x2a4c20b828480cb 0x34502816f0f46 0x25e48980e90036) (w 0x27e12b8511022d 0x1bc47882fd008d 0x26bc12b8097013e 0x6c0068a0500a2))) (q (q (w 0x244c0748015072a 0x28e2f18931012f 0xbe2f1802f1431 0x27ec506812d033d) (w 0x27c10680091e62 0x4a436b8553088a 0x2a4c516894f065e 0x1e8c3d081e315a2)) (q (w 0x1440b7859f135e 0x178c2388913140a 0x6c051802f072e 0x2aa2054c015001a) (w 0x1bc09240bf8ba6 0x14405489af013e 0x3c400a802f072e 0x28c05f89fb1226)))) (q (q (q (w 0x34502801b0bc6 0x253c2fb8096805f 0x244c0068a0500ee 0x19450c8931005e) (w 0x3402f8a1880a3 0x1a442d0405f8036 0x78c34d894e80cb 0xbc489800d140a)) (q (w 0x5402f839700a2 0x540788284802b 0x8f200ac01b1226 0x12dc123835d0022) (w 0x3f407940118e02 0x1abc6588d668037 0xbe6fc81df09ce 0x270c028c1fb0029))) (q (q (w 0x1be0f2801480bf 0x184025c2270095 0x39dc00c844d014e 0x660fc88f10956) (w 0x9c422680a70095 0x21447884ab1cee 0x27bc18489dd00ba 0x201c16e8139002a)) (q (w 0xa64104830501c2 0x1e4c4028ad11632 0x22ec1ca80d51432 0x26bc02f806f129e) (w 0x62025c00d140a 0x4e4184801513ba 0x2b4458c8209100e 0x345028793100a))))) (q (q (q (q (w 0xa6402589af00be 0x2b441828b1901c2 0x35440282dd1432 0x1bc4a787931176) (w 0x17c0068a05072a 0x5433c89ef135e 0x94c2ce862e8033 0x12ac09982170d26)) (q (w 0x6600480188097 0x644fd84a30cf1 0x17c037894f07aa 0x540068a05135e) (w 0xa2c0ce85428033 0x12ac11e405f847e 0x5e400d82450dfa 0x6e00a80190b0a))) (q (q (w 0xd546f7809b0e95 0x95c17c821504de 0x24140d686fd06da 0x6e00a80190036) (w 0xc7406b81ef00bd 0x3c07e85290282 0x642c281e50036 0x127433c400f802a)) (q (w 0x2834102894f0037 0x27ec00a80190022 0x3450289ef001e 0x31c00d8a0c80bf) (w 0x6402f8145129e 0x27bc00789fb002a 0x292007c00d140a 0xbe413d401b899e)))) (q (q (q (w 0x4437e823f059a 0xc3421b8019001a 0x54007858f0a22 0xd546f7846e8023) (w 0x52401b8275048e 0x2f9c1868011120a 0x163c2888087086e 0x540068019001e)) (q (w 0x253c3ba88f0801f 0x3450281e503f2 0x1444e1800f002a 0x544d781ef1262) (w 0x253c11380408023 0x12741148bef060e 0x3d42df801988ce 0x28142c2803793f6))) (q (q (w 0x24c40088015001a 0x3c17589ef0caa 0x262020c0511386 0x150a02fc36d0bda) (w 0x23240198b65036e 0x185c12b850d0516 0x4400a81e500be 0x2864020803718e2)) (q (w 0x440068a0501aa 0xbac4f786551262 0xde02889c3001e 0xdc2020c5d10c91) (w 0x8b434384990302 0x1cd423f826109fe 0x109446388430fb2 0x20044108823041a))))))))) (q (q (q (q (q (q (q (w 0x102413186e30e26 0xf343a3829700a6 0x17d46f786af04ae 0x79447b894f09be) (w 0x1bf400a8a1113ba 0x281422583950022 0xbac4f780730caa 0x24c402889c3001e)) (q (w 0xdc0208a190b66 0x62029c00d141a 0x286402989fb01ea 0xbac01b85b30082) (w 0x24c4008800d140a 0x283432a80511386 0x1922008c9ef001e 0x4412c4019805e))) (q (q (w 0x24c6fa4011802a 0x1a400885f50a0e 0x4600a81ef0022 0x28144d788bb0b31) (w 0x219a017c015001a 0x169c29e874b08ee 0x178428d80f5084a 0x19a40fb89fb17ce)) (q (w 0xe540068a050012 0x144430b85b31262 0x1bf400a80110b1e 0x270c175802f0032) (w 0x7944a7800f03f6 0x6600a800d1262 0xd7406b8dc704a1 0x4f40b98175063a)))) (q (q (q (w 0xa2c0ce801900f6 0x163c12b86170512 0xbac01786fd0a22 0x253c00781fb1386) (w 0x24c400a801103ca 0x10c40348196801f 0x3c1b685f50cd2 0x144400a858f001a)) (q (w 0x7bc00a82590022 0x156c485400d802a 0x365ae800c801f 0xb52008c3c3147d) (w 0x1abc1d24007800e 0x1d6c1b140159bde 0xbe0f584f08033 0x30b2006c0030019))) (q (q (w 0xde3818153063a 0x141c0e0801501d5 0x1b22020c6f30cb2 0x1ac6fa405185fe) (w 0x14e03485070bea 0xa5402fc00d01b9 0xa3412182e70616 0x3437f861d0746)) (q (w 0x28642b98ab480c3 0x45445640698006 0x1a60b5806880d7 0x3410d84ab0021) (w 0x1a400180908023 0x180c48540198032 0xf42bf83c680d3 0x244a037c00d0956))))) (q (q (q (q (w 0xc4e140778006 0x2160fd807680f7 0x7ec265831700dd 0x125c19f80190e52) (w 0x1be006810d0436 0x36c1da814314a1 0x3c2c5852501ee 0x19546974087801a)) (q (w 0xe6c03982eb0462 0x10449888f1141a 0x641ea81ef03f2 0x7ec4e1804913de) (w 0x28c42fe40198a96 0x21c00c8a7c8093 0x6603b806f0006 0x1aa037c1930105))) (q (q (w 0x1adc0d5406b801a 0xae40e989df0fc2 0x1841da80ed0df6 0x2410d84ab0692) (w 0x28142b7806b0a4a 0x1ba030c00d0006 0xe64138406f801a 0x12ac17f853504f2)) (q (w 0x270c006821b00de 0x6542bf82948107 0xcc46486dd16ca 0x37bc04782bd11ee) (w 0xf341ea894f06da 0x2dec19e4087801a 0xcc5b2831706ea 0x1abc04e829511ee)))) (q (q (q (w 0x145c08b86c90d62 0x1e8470b88f10602 0x4bc4f7844b054e 0x21c00c800900c2) (w 0xc255821b0692 0x14c5064033801a 0xc255803300c3 0x1ba019c0030106)) (q (w 0x201c3ed88570412 0x8c46f783cd069e 0x60c08f8cad02ba 0xd0431888e30572) (w 0x27bc019801902c2 0x15bc03585250012 0x2f3a041c003140a 0xb42a188110a12))) (q (q (w 0x283437f885911ee 0x2814292856f0106 0x102016c00d0006 0xb41648a0d0a96) (w 0x244f780330032 0xa1c1b340198006 0xb6122827104ea 0x1ac0a9815b00cd)) (q (w 0xce381856f0fc6 0x26bc489810d0399 0x1ae00680030032 0x277c041c4ab0059) (w 0x86c087806f0b1a 0xc00c89af062a 0xcc502406f801a 0xce0018019135e)))))) (q (q (q (q (q (w 0x1e943da884500e1 0x195409485db0f42 0x10ec04740718896 0x253c69a83fd18be) (w 0x95c10f869300e2 0x1bc03a86fd007e 0x27bc019844b00d6 0x26bc1258a0d0012)) (q (w 0x369c00680030032 0x1b5436b80e28013 0x6622582310662 0x1b412f80250901) (w 0x892012c83f0fae 0x332019c06700fe 0xfe006857f0dd6 0xc7c29183bb00cd))) (q (q (w 0x1f424f406b801a 0xcfc24a827900d6 0x86c004831f05fe 0x81a035c00d0956) (w 0x10c502406d8dd2 0x244fd84051432 0x6cc11c4043801a 0x71c046406f82d2)) (q (w 0x34289857f068a 0x1f6004811280e3 0x1f403fc00313f5 0x141c05e407d8012) (w 0x4600680110236 0xc62043c00d059d 0x341af408d801a 0x24e00683148123)))) (q (q (q (w 0x87a04bc00d062d 0x341114099801a 0x27e00683aa8137 0x122a051c00d08d5) (w 0x340b140a5801a 0x2a600684a8814f 0x124205ec00d0979 0x3428a40bf801a)) (q (w 0x326006818a818f 0x732067c00d0941 0x342ae40d5801a 0x36e006824c81af) (w 0x92a06ec00d0afd 0x3404a40e1801a 0x38e00683a2812b 0x106a073c00d01fd))) (q (q (w 0x3400240e9801a 0x3ae0068104800b 0xe22078c00d063d 0x3404040f3801a) (w 0x3d6006821a8103 0x11e207bc00d04b9 0x3407d40f9801a 0xf6006803c81f7)) (q (w 0x43a04ec00d0139 0x3415740fd801a 0x2ce00680b281ff 0x4a01dc00d0075) (w 0x340664013801a 0x34600680d0819b 0x2d205bc00d016d 0x6fc019400d801a))))) (q (q (q (q (w 0x2d607a80fb086e 0x61a080cbc100ed 0x1f404a8405078a 0x127c3748bd6812b) (w 0x16400480b5019e 0xcc03c827500aa 0x41a02ac0f501f6 0x1f9c5f740b58a22)) (q (w 0x2d406789ef17be 0x1a422b80a10b7e 0xddc06c833700aa 0x25c043808d06e6) (w 0x1e413c805904e6 0x2401e80fb0066 0xce25580f50c62 0xcc2558dd500ed))) (q (q (w 0x33a01ec07d012a 0x284489822b175e 0x12ac019803d1216 0x25403e800901ea) (w 0x1cc1cd8d2e8067 0x23c449883cd05d6 0x7e42f881ef0052 0xc4e189ef0caa)) (q (w 0x18c46b2857b003e 0x102200fc1fb0462 0x7bc22b839b0546 0xf546068a31103e) (w 0x163c57881e5129e 0x2b400c40298012 0x2bc44f7803d8caa 0x126118804880ab)))) (q (q (q (w 0x1542c8803d14cd 0xc00782310052 0x3e04a8033003e 0x7c0078bf30421) (w 0xcc04a800903f6 0x244a00fc101001f 0x3baa014c0a115e2 0x244429b8769030a)) (q (w 0xafc42380250a9e 0xf3444b889106a2 0x1b8c30c874b1946 0x1a9404080dd084a) (w 0x8c437885f7057a 0x4ec22586670a36 0x13c432a8019026a 0xa453486550032))) (q (q (w 0x7c48580a11226 0x32c019800f121e 0x14a007c09500fa 0x2fcc0078a0d0cb2) (w 0x198403b40198006 0x3e0078019121a 0x2f0400880031431 0x2ac0bd81d48023)) (q (w 0x1d9c29587230b62 0x102416e82e9013a 0x20945cb830f0e66 0x1e9c11a87b91462) (w 0x49c1a58d310f42 0x121447881e3129e 0x17c450885b303e6 0x2f0405c800913f6))))))) (q (q (q (q (q (q (w 0x2bc05481028033 0x7e37d84ab0012 0x9cc14a81a10139 0x12ac07a803f01e6) (w 0x36400c8c9e804b 0x7c4a7802507aa 0x2f0400489fb0172 0xf3468a40198be2)) (q (w 0xb0c00580ed03ba 0x1bec5e0800913f6 0x133c015804a8017 0xec15e82f90036) (w 0x12ac07a8009015e 0x8c2df800b01a6 0x27ec2f880191262 0x32c00486310006))) (q (q (w 0x3d45e0800f02c2 0x17c05d400b8022 0x90c1d682950d22 0x1874071828d0dfe) (w 0xc00cc0f5141a 0x10a005cbc10016 0x1b200fcbc10006 0x2bc03880990d26)) (q (w 0x280a012c6690df6 0x5c0bf817d00c6 0x6d40d881650812 0x28c43d887a7103e) (w 0xf5474f88051012 0xe6c012894f024e 0x283449880230b66 0x5840de80b91bba)))) (q (q (q (w 0x2f04508800913f6 0x34c44a740178be2 0x11423980488053 0x10a432a81c501a2) (w 0x38c506402b8f42 0x16fc0aa85c10056 0x78c14b89310046 0x27bc03a8029015e)) (q (w 0x27ec5088089002e 0x2f04005801f0006 0x3c0b080cb0012 0x5e21a83c88017) (w 0x33c115401f8012 0xae25580f50012 0x322019c42713e5 0xba41d7403b857a))) (q (q (w 0x20940f9879f0812 0x1e9c2dd87330186 0x28e45b886350f42 0x115c28d812f16d6) (w 0xa5201ec23506a6 0x144408b827303a2 0x179c01e8c0c8087 0x36472a83bd0bca)) (q (w 0x253c1ea804301e6 0x45c50684570076 0xdb4097800d06a6 0xb0c4fd8a11140a) (w 0x7c0048511175e 0x385c092403d81ea 0x115c5df88710f52 0x146c0068353141a))))) (q (q (q (q (w 0x27ec50289ef025e 0x36004803d0056 0x14da01ec3d507c9 0xec79d80290182) (w 0x287401f875f0bc6 0x2c9406c80ef01be 0x201440483bd1526 0xd3c222845108a6)) (q (w 0x283422b803d11f2 0x146c044805306a6 0x27ec5088a05025e 0x19a4006801f0012) (w 0x2832014cbaf0a22 0x28144f782c90082 0xf616d8a328077 0x24ac040842502a9))) (q (q (w 0x17dc15e81e30d4a 0xf201fc00913e6 0x8c401f894707aa 0x279c4ff86f100ea) (w 0x2f6a01ec6670cc2 0x78c6398a3303e6 0xcc1648353124e 0xce09780090462)) (q (w 0x14dc29d85bb02ad 0xa9c117812306d2 0x179c2f28a931462 0xde43d187a11466) (w 0x78c4a485db07aa 0x27a403a836f125a 0xcc1278c050646 0xec330803d025e)))) (q (q (q (w 0xc00f800d0052 0x3c06580090016 0x16c16b82708017 0x292006c2ff00a2) (w 0x22c30a8777004e 0x13c28885170fc2 0x9c413c83b5001a 0x6417f83b30c62)) (q (w 0x3d425580031386 0x2f04005800f02c2 0x1a8c72c8e9e801b 0x18643a58747079a) (w 0x253c3168c5f0caa 0x11c0f5803113de 0x1a4c048832b141a 0x22ac04c80e305f6))) (q (q (w 0x270c37d80890be2 0x245e0800d0006 0xaa006c00b001e 0x16fc0374019975e) (w 0x1742df8b72803f 0x9e422b80230a36 0x1ac50289fb005e 0x3d4255801905fe)) (q (w 0x2401c83c902c2 0x26f43308210804f 0x245ae82108053 0x115c011801e8057) (w 0x27ec097816103ea 0xac013823116ba 0x1c1e4800f0006 0x24006800b0c0a)))))) (q (q (q (q (q (w 0x19a45ae8060800f 0x9c5ae803a803f 0xc0038029003e 0x3c004800b001a) (w 0x1bd42bc814a800f 0xc5ae89ae8017 0x8c1884007800e 0x146c00b816108ae)) (q (w 0x20c074400d940a 0x3f407a80091212 0x5a007c00701fe 0x4600480110006) (w 0x3d405f80fb00cd 0x7e03b8017800e 0x2e00580070026 0x4327802d003d))) (q (q (w 0x1c07e80f50e0a 0x20c00b400180d2 0x1c07e80f51226 0x3c00580010032) (w 0xc63289fa8003 0x2e00380090956 0x2cc02185170099 0x12ac259828b022e)) (q (w 0x58400380ff0026 0x39c033400f8002 0x1c07f8093017a 0xdb4392874a8027) (w 0x144416180430d6e 0x1bf425580fd01ea 0x34d44a74017800e 0x2fbc62886e30392)))) (q (q (q (w 0x6c400b89ef093e 0x219c42e87b7145a 0x4c22b85bf082e 0x283428d84ab005a) (w 0x3d40708009140a 0x3fc06c80fd070a 0xc0078011000e 0x600c80010016)) (q (w 0x2f04005c00900fd 0xc1e28a18801f 0x144421e81fe8023 0x12cc05b80b90cd2) (w 0x16fc02b4013800e 0x1b1c01189310d46 0xbac478851703e6 0xd042a5812105ba))) (q (q (w 0x3c25986930022 0x27bc32a80b71226 0x1c0708003141a 0x33401140178002) (w 0x66003809301b2 0xe2c29c80e50189 0x20945d684090e66 0x1e943d38a930fb6)) (q (w 0x5c2e086550f46 0xd042a5812113de 0x38450689dd0022 0x6414b89130002) (w 0xc00380b70966 0x940094011801e 0x89c5e88f348027 0x3b43a58bad0162))))) (q (q (q (q (w 0x19543d283cd0fb6 0x27bc00b85c10022 0x12cc48980190026 0x404980b70be2) (w 0x283400787030806 0x2f04001800701c2 0x193c1758228801f 0x11c00d83af13de)) (q (w 0x24c404f82a903f2 0x36407582270132 0x241406a80c701f2 0x2c0508913017e) (w 0x1c00780690012 0x4e5ae80118002 0x95a00bc00f0039 0x1c02388a706da))) (q (q (w 0x1ac412a401b8006 0x95c1b689b500ca 0x144400a82a10002 0x6c00180070cd2) (w 0x27bc11d8640802b 0x12341ce401b8252 0x19a400a80190102 0xc506800d0036)) (q (w 0x1fc00e81290a36 0x100c00380e10012 0x40098161001e 0x5a006c0071766) (w 0x1702007c0071766 0x105c28988670f52 0x34d401189310dc6 0x253c1fe81e3011e)))) (q (q (q (w 0x58400580030dfa 0x3400380010022 0x2e0038bb3001e 0x26f44e186530041) (w 0x2c042807a801b 0xed43488c5e801f 0x38412880a70886 0x26c06d83590002)) (q (w 0x56c03380a5006a 0x1401b870301ee 0x1ec00180070126 0x1b62002c00b003a) (w 0x4a405180f10046 0x270c4a780f701ae 0x101428d80030dfa 0x1c004807f000a))) (q (w 0xe00781610016 0x1c07080090019 0x142a5800b0002 0x40f580028003) (w 0x71766 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h58 h59 h64 h80 h81 h92 h112 h114 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4127,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1600,Z2426⟩,⟨⟨Z182,Z3756,Z182,Z182⟩,(R u21 Z1050 21),(R Z1842 u44 44),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z492,Z3925,Z492,Z492⟩,(R u120 Z1227 120),(R (R Z2035 u48 48) u56 56),(R u121 Z3040 121)⟩,⟨⟨Z622,Z4029,Z622,Z622⟩,(R u85 Z1493 85),(R u112 Z2260 112),Z3375⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u114 Z928 114),(R u101 (R u65 Z1703 65) 101),(R u114 Z2579 114)⟩,⟨⟨(R Z296 u69 69),Z3817,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1082 21),(R u37 Z1875 37),Z2799⟩,⟨⟨Z513,Z3946,Z513,Z513⟩,(R Z1282 u81 81),(R u57 Z2076 57),(R u121 Z3138 121)⟩,⟨⟨(R Z670 u69 69),Z4052,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1519,(R u37 Z2291 37),Z3432⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3653,(R u1 Z92 1),(R u1 Z92 1)⟩,Z968,(R u114 Z1758 114),Z2630⟩,⟨⟨(R u1 Z408 1),Z3870,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1141 21),Z1905,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z541,Z3968,Z541,Z541⟩,Z1341,(R Z2164 u122 122),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z722,Z4074,Z722,Z722⟩,Z1546,(R Z2353 u48 48),Z3489⟩⟩,⟨⟨⟨Z148,Z3710,Z148,Z148⟩,(R Z1014 u28 28),Z1801,(R u120 Z2678 120)⟩,⟨⟨Z465,Z3903,Z465,Z465⟩,Z1188,(R u37 Z1959 37),(R u121 Z2938 121)⟩,⟨⟨Z565,Z3995,Z565,Z565⟩,Z1393,Z2216,Z3322⟩,⟨⟨(R u80 Z806 80),Z4099,(R u80 Z806 80),(R u80 Z806 80)⟩,(R Z1577 u63 63),Z2380,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z4148,Z883,Z883⟩,(R (R Z1627 u16 16) u28 28),(R u112 (R u80 Z2465 80) 112)⟩,⟨⟨Z188,Z3767,Z188,Z188⟩,(R u85 Z1060 85),Z1846,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z499,Z3929,Z499,Z499⟩,(R u57 Z1239 57),(R u112 Z2048 112),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z645,Z4035,Z645,Z645⟩,Z1503,Z2264,Z3399⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R u65 Z64 65),(R u65 Z64 65)⟩,Z941,Z1727,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z308,Z3833,Z308,Z308⟩,(R u85 Z1104 85),(R u37 Z1885 37),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z519,Z3950,Z519,Z519⟩,Z1296,(R u121 Z2100 121),Z3158⟩,⟨⟨Z681,Z4058,Z681,Z681⟩,Z1530,(R u101 Z2311 101),Z3439⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3660,(R u1 Z104 1),(R u1 Z104 1)⟩,Z972,Z1771,Z2644⟩,⟨⟨(R u65 Z434 65),Z3875,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1145 21),(R u37 Z1911 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z546,Z3974,Z546,Z546⟩,(R (R Z1363 u28 28) u59 59),(R Z2169 u122 122),(R (R u127 Z3259 127) u128 128)⟩,⟨⟨Z737,Z4080,Z737,Z737⟩,Z1551,Z2361,Z3496⟩⟩,⟨⟨⟨Z155,Z3716,Z155,Z155⟩,Z1022,Z1813,(R u120 (R u114 Z2685 114) 120)⟩,⟨⟨Z471,Z3907,Z471,Z471⟩,Z1196,(R u37 Z1971 37),(R u121 Z2942 121)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4011,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u21 Z1461 21),Z2220,Z3327⟩,⟨⟨(R u112 (R u80 Z812 80) 112),Z4107,(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,(R u127 Z1583 127),(R (R Z2406 u48 48) u63 63),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3601,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z908 u50 50),Z4156,(R Z908 u50 50),(R Z908 u50 50)⟩,(R (R Z1654 u92 92) u128 128),(R u112 (R u80 Z2474 80) 112)⟩,⟨⟨Z262,Z3784,Z262,Z262⟩,(R u85 Z1068 85),Z1857,(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨Z503,Z3935,Z503,Z503⟩,(R u57 Z1251 57),(R u120 (R u112 Z2054 112) 120),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z654,Z4039,Z654,Z654⟩,Z1510,(R u112 Z2268 112),Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R u65 Z68 65),(R u65 Z68 65)⟩,Z945,(R u114 Z1750 114),Z2594⟩,⟨⟨(R Z347 u69 69),Z3859,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1109 85),(R u101 Z1891 101),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z524,Z3958,Z524,Z524⟩,(R (R Z1312 u28 28) u58 58),Z2112,(R u64 Z3173 64)⟩,⟨⟨(R Z694 u16 16),Z4063,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1537,Z2325,Z3452⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3666,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z985 u81 81),Z1782,Z2655⟩,⟨⟨(R u65 Z447 65),Z3888,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1159 85),(R u101 Z1933 101),(R u57 Z2925 57)⟩,⟨⟨Z551,Z3979,Z551,Z551⟩,(R Z1367 u59 59),(R (R Z2193 u44 44) u59 59),(R u127 Z3263 127)⟩,⟨⟨Z743,Z4084,Z743,Z743⟩,Z1556,(R u112 Z2367 112),Z3503⟩⟩,⟨⟨⟨Z159,Z3724,Z159,Z159⟩,(R Z1037 u92 92),Z1818,(R u114 Z2689 114)⟩,⟨⟨Z475,Z3915,Z475,Z475⟩,(R u120 Z1215 120),(R u101 Z1986 101),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨(R u80 Z592 80),Z4019,(R u80 Z592 80),(R u80 Z592 80)⟩,Z1470,Z2251,Z3337⟩,⟨⟨(R u80 Z817 80),Z4112,(R u80 Z817 80),(R u80 Z817 80)⟩,(R u127 Z1589 127),(R u127 (R u112 Z2414 112) 127),Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3610,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z923,Z4165,Z923,Z923⟩,(R u37 (R u1 Z1677 1) 37),Z2488⟩,⟨⟨Z288,Z3792,Z288,Z288⟩,(R u21 Z1077 21),Z1868,(R u120 Z2795 120)⟩,⟨⟨Z507,Z3941,Z507,Z507⟩,(R u121 Z1271 121),Z2064,(R u57 Z3124 57)⟩,⟨⟨(R Z665 u69 69),Z4047,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1514,(R u37 Z2278 37),Z3424⟩⟩,⟨⟨⟨Z87,Z3645,Z87,Z87⟩,Z957,(R u114 Z1754 114),(R Z2616 u59 59)⟩,⟨⟨(R Z375 u16 16),Z3864,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1129,(R u101 Z1896 101),(R u120 Z2888 120)⟩,⟨⟨Z531,Z3964,Z531,Z531⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2140 u44 44) u58 58),Z3194⟩,⟨⟨(R u80 Z700 80),Z4068,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1542,Z2339,Z3460⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3689,(R u65 Z130 65),(R u65 Z130 65)⟩,Z996,Z1797,(R u120 (R u114 Z2674 114) 120)⟩,⟨⟨Z459,Z3898,Z459,Z459⟩,(R u85 Z1169 85),(R u101 Z1938 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z557,Z3987,Z557,Z557⟩,(R Z1389 u92 92),Z2200,Z3317⟩,⟨⟨(R Z748 u16 16),Z4092,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1565,(R u112 Z2371 112),Z3510⟩⟩,⟨⟨⟨Z175,Z3746,Z175,Z175⟩,(R Z1041 u92 92),Z1834,Z2693⟩,⟨⟨Z480,Z3920,Z480,Z480⟩,(R u120 Z1221 120),(R u101 Z1998 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨(R Z615 u92 92),Z4023,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u85 Z1484 85),(R u112 Z2255 112),Z3351⟩,⟨⟨(R u112 (R u80 Z821 80) 112),Z4119,(R u112 (R u80 Z821 80) 112),(R u112 (R u80 Z821 80) 112)⟩,Z1596,(R u127 Z2420 127),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4128,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1606,(R u127 Z2427 127)⟩,⟨⟨Z183,Z3757,Z183,Z183⟩,(R u21 Z1052 21),(R Z1843 u44 44),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z495,Z3926,Z495,Z495⟩,(R u120 Z1228 120),(R u112 Z2042 112),(R u121 Z3041 121)⟩,⟨⟨(R Z642 u5 5),Z4031,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1496,(R u112 Z2261 112),Z3384⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u114 Z929 114),(R u101 (R u65 Z1704 65) 101),(R u114 Z2583 114)⟩,⟨⟨(R Z297 u69 69),Z3823,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1083 21),(R u37 Z1876 37),Z2806⟩,⟨⟨Z515,Z3947,Z515,Z515⟩,Z1288,(R u57 Z2080 57),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z671,Z4053,Z671,Z671⟩,Z1520,(R u37 Z2296 37),Z3433⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3654,(R u1 Z101 1),(R u1 Z101 1)⟩,Z969,Z1760,Z2639⟩,⟨⟨(R u1 Z414 1),Z3871,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1142 21),(R u37 Z1906 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z542,Z3969,Z542,Z542⟩,Z1353,(R Z2166 u122 122),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z724,Z4076,Z724,Z724⟩,Z1547,(R u112 Z2356 112),Z3491⟩⟩,⟨⟨⟨Z149,Z3712,Z149,Z149⟩,(R Z1015 u28 28),Z1808,(R u120 Z2679 120)⟩,⟨⟨Z466,Z3904,Z466,Z466⟩,Z1190,(R u37 Z1960 37),(R u121 Z2939 121)⟩,⟨⟨Z567,Z3997,Z567,Z567⟩,(R u21 Z1449 21),Z2217,Z3323⟩,⟨⟨(R u112 (R u80 Z807 80) 112),Z4100,(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,(R Z1578 u63 63),Z2382,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z4149,Z894,Z894⟩,(R u80 Z1635 80),(R u112 (R u80 Z2468 80) 112)⟩,⟨⟨Z189,Z3769,Z189,Z189⟩,(R u85 Z1062 85),Z1848,Z2753⟩,⟨⟨Z500,Z3930,Z500,Z500⟩,(R u57 Z1242 57),(R u120 Z2049 120),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z647,Z4036,Z647,Z647⟩,Z1504,Z2265,Z3401⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,Z942,(R Z1735 u50 50),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z309,Z3835,Z309,Z309⟩,(R u85 Z1106 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2838 120)⟩,⟨⟨Z520,Z3951,Z520,Z520⟩,Z1305,(R u121 Z2102 121),(R u64 Z3161 64)⟩,⟨⟨Z689,Z4059,Z689,Z689⟩,Z1532,(R u101 Z2317 101),Z3445⟩⟩,⟨⟨⟨Z113,Z3661,Z113,Z113⟩,Z980,Z1773,Z2645⟩,⟨⟨(R u65 Z437 65),Z3876,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1154,(R u37 Z1912 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z547,Z3975,Z547,Z547⟩,(R (R Z1364 u28 28) u59 59),Z2170,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨Z740,Z4081,Z740,Z740⟩,Z1552,Z2362,Z3498⟩⟩,⟨⟨⟨Z156,Z3718,Z156,Z156⟩,Z1025,Z1814,(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨Z472,Z3908,Z472,Z472⟩,Z1199,(R u37 Z1972 37),(R u121 Z2943 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4013,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u21 Z1462 21),Z2221,Z3328⟩,⟨⟨(R u112 (R u80 Z813 80) 112),Z4108,(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,Z1584,(R u112 Z2409 112),Z3525⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3606,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z920,Z4157,Z920,Z920⟩,Z1659,(R u112 (R u80 Z2476 80) 112)⟩,⟨⟨(R Z270 u5 5),Z3786,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1073 85),Z1865,(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨Z504,Z3937,Z504,Z504⟩,Z1256,(R u112 Z2055 112),Z3105⟩,⟨⟨Z656,Z4040,Z656,Z656⟩,Z1511,Z2269,Z3415⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R u65 Z69 65),(R u65 Z69 65)⟩,Z946,Z1751,Z2604⟩,⟨⟨(R Z350 u69 69),Z3861,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1110 85),(R u101 Z1892 101),(R u120 Z2842 120)⟩,⟨⟨Z525,Z3959,Z525,Z525⟩,(R (R Z1314 u28 28) u58 58),Z2117,(R u64 Z3174 64)⟩,⟨⟨(R Z695 u16 16),Z4065,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1538,Z2329,Z3454⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z988 u81 81),Z1785,Z2656⟩,⟨⟨(R u65 Z449 65),Z3892,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1166 85),(R u101 Z1934 101),(R u57 Z2926 57)⟩,⟨⟨Z554,Z3981,Z554,Z554⟩,Z1379,(R (R Z2194 u44 44) u59 59),(R u64 Z3277 64)⟩,⟨⟨Z744,Z4089,Z744,Z744⟩,Z1558,(R u112 Z2368 112),Z3505⟩⟩,⟨⟨⟨Z160,Z3742,Z160,Z160⟩,Z1038,Z1819,(R u120 Z2690 120)⟩,⟨⟨Z477,Z3916,Z477,Z477⟩,(R u120 Z1217 120),(R u101 Z1987 101),(R u121 Z3027 121)⟩,⟨⟨(R u80 Z596 80),Z4020,(R u80 Z596 80),(R u80 Z596 80)⟩,(R u85 Z1475 85),Z2252,Z3339⟩,⟨⟨(R u112 (R u80 Z818 80) 112),Z4114,(R u112 (R u80 Z818 80) 112),(R u112 (R u80 Z818 80) 112)⟩,Z1591,(R u112 Z2415 112),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3612,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u114 Z924 114),(R u37 (R u1 Z1678 1) 37),(R Z2511 u50 50)⟩,⟨⟨Z289,Z3810,Z289,Z289⟩,(R u21 Z1078 21),Z1869,(R u114 Z2796 114)⟩,⟨⟨Z509,Z3943,Z509,Z509⟩,(R u121 Z1274 121),(R u57 Z2067 57),(R Z3129 u63 63)⟩,⟨⟨(R Z666 u69 69),Z4048,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1516,(R u37 Z2284 37),Z3425⟩⟩,⟨⟨⟨Z88,Z3647,Z88,Z88⟩,Z959,(R u114 Z1755 114),(R Z2618 u59 59)⟩,⟨⟨(R Z377 u16 16),Z3865,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u21 Z1130 21),(R u101 Z1898 101),(R u120 Z2889 120)⟩,⟨⟨Z532,Z3965,Z532,Z532⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2141 u44 44) u58 58),Z3204⟩,⟨⟨(R u80 Z709 80),Z4069,(R u80 Z709 80),(R u80 Z709 80)⟩,Z1543,Z2346,Z3465⟩⟩,⟨⟨⟨Z139,Z3690,Z139,Z139⟩,Z1001,Z1798,(R u114 Z2675 114)⟩,⟨⟨Z460,Z3900,Z460,Z460⟩,(R u85 Z1170 85),(R u101 Z1939 101),(R u121 Z2935 121)⟩,⟨⟨Z558,Z3989,Z558,Z558⟩,(R Z1390 u92 92),Z2205,Z3318⟩,⟨⟨(R u80 Z751 80),Z4093,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1570,Z2372,Z3512⟩⟩,⟨⟨⟨Z176,Z3749,Z176,Z176⟩,(R u21 Z1044 21),(R Z1839 u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z488,Z3922,Z488,Z488⟩,(R u120 Z1223 120),Z2009,(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z618,Z4024,Z618,Z618⟩,(R u85 Z1487 85),(R u112 Z2256 112),Z3352⟩,⟨⟨(R u112 (R u80 Z822 80) 112),Z4121,(R u112 (R u80 Z822 80) 112),(R u112 (R u80 Z822 80) 112)⟩,(R u127 Z1597 127),Z2421,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4130,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u64 Z1610 64),(R u127 Z2428 127)⟩,⟨⟨Z184,Z3763,Z184,Z184⟩,(R u21 Z1057 21),(R Z1844 u44 44),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z497,Z3927,Z497,Z497⟩,Z1229,(R u120 Z2043 120),Z3052⟩,⟨⟨(R Z643 u5 5),Z4032,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1500,(R u112 Z2262 112),Z3385⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z930 u81 81),Z1712,(R u114 Z2586 114)⟩,⟨⟨Z300,Z3825,Z300,Z300⟩,Z1102,(R u37 Z1879 37),(R (R Z2827 u56 56) u63 63)⟩,⟨⟨Z516,Z3948,Z516,Z516⟩,Z1293,(R u121 Z2093 121),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z677,Z4054,Z677,Z677⟩,Z1524,(R u101 Z2304 101),Z3436⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3656,(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,Z1765,Z2641⟩,⟨⟨(R u1 Z420 1),Z3872,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1143 21),(R u37 Z1907 37),(R u120 Z2908 120)⟩,⟨⟨Z544,Z3970,Z544,Z544⟩,Z1355,(R Z2167 u122 122),(R u127 Z3255 127)⟩,⟨⟨Z735,Z4077,Z735,Z735⟩,Z1549,(R u112 Z2358 112),Z3493⟩⟩,⟨⟨⟨Z150,Z3713,Z150,Z150⟩,Z1016,Z1809,(R u120 Z2680 120)⟩,⟨⟨Z469,Z3905,Z469,Z469⟩,Z1193,(R u37 Z1961 37),(R u121 Z2940 121)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4003,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u21 Z1452 21),Z2218,Z3325⟩,⟨⟨(R u112 (R u80 Z810 80) 112),Z4103,(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,(R Z1579 u63 63),Z2395,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z4151,Z897,Z897⟩,(R u80 Z1640 80),(R u112 (R u80 Z2470 80) 112)⟩,⟨⟨Z247,Z3773,Z247,Z247⟩,(R u85 Z1064 85),Z1854,(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z501,Z3933,Z501,Z501⟩,(R u57 Z1245 57),(R u120 (R u112 Z2051 112) 120),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z648,Z4037,Z648,Z648⟩,Z1506,(R u112 Z2266 112),Z3408⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R u65 Z66 65),(R u65 Z66 65)⟩,Z943,(R Z1737 u50 50),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R Z323 u5 5),Z3854,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1107 85),(R u101 Z1889 101),(R u120 Z2839 120)⟩,⟨⟨Z521,Z3954,Z521,Z521⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2106 121),(R u64 Z3162 64)⟩,⟨⟨Z690,Z4060,Z690,Z690⟩,Z1533,(R u101 Z2320 101),Z3447⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,(R u65 Z116 65),(R u65 Z116 65)⟩,Z982,Z1774,Z2646⟩,⟨⟨(R u65 Z441 65),Z3879,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1156 85),Z1931,(R u57 Z2923 57)⟩,⟨⟨Z548,Z3976,Z548,Z548⟩,(R (R Z1365 u28 28) u59 59),Z2188,(R (R u127 Z3261 127) u128 128)⟩,⟨⟨Z741,Z4082,Z741,Z741⟩,Z1553,Z2365,Z3500⟩⟩,⟨⟨⟨Z157,Z3721,Z157,Z157⟩,Z1027,Z1815,(R u114 Z2687 114)⟩,⟨⟨Z473,Z3911,Z473,Z473⟩,(R Z1206 u56 56),(R u37 Z1973 37),(R u121 Z2944 121)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4017,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u21 Z1464 21),Z2222,Z3331⟩,⟨⟨(R u80 Z815 80),Z4109,(R u80 Z815 80),(R u80 Z815 80)⟩,(R u127 Z1586 127),(R u127 (R u112 Z2411 112) 127),Z3528⟩⟩⟩,⟨⟨⟨⟨Z35,Z3608,Z35,Z35⟩,⟨Z921,Z4158,Z921,Z921⟩,(R u37 (R u1 Z1666 1) 37),(R u112 (R u80 Z2479 80) 112)⟩,⟨⟨(R Z272 u5 5),Z3789,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1866,(R u120 Z2793 120)⟩,⟨⟨Z505,Z3938,Z505,Z505⟩,(R u121 Z1265 121),(R u120 Z2056 120),(R u57 Z3111 57)⟩,⟨⟨Z660,Z4043,Z660,Z660⟩,Z1512,Z2273,Z3417⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R u65 Z70 65),(R u65 Z70 65)⟩,Z954,(R u114 Z1752 114),Z2610⟩,⟨⟨Z353,Z3862,Z353,Z353⟩,(R u85 Z1111 85),(R u101 Z1894 101),(R u127 Z2849 127)⟩,⟨⟨Z528,Z3961,Z528,Z528⟩,Z1331,Z2135,(R Z3183 u58 58)⟩,⟨⟨(R Z697 u16 16),Z4066,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1539,Z2335,Z3456⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,(R u65 Z128 65),(R u65 Z128 65)⟩,Z989,Z1788,Z2657⟩,⟨⟨(R u65 Z450 65),Z3895,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1167 85),(R u101 Z1936 101),(R u57 Z2927 57)⟩,⟨⟨Z555,Z3983,Z555,Z555⟩,Z1384,(R (R Z2195 u44 44) u59 59),(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64)⟩,⟨⟨(R Z745 u16 16),Z4090,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1559,(R u112 Z2369 112),Z3506⟩⟩,⟨⟨⟨Z161,Z3743,Z161,Z161⟩,(R Z1039 u92 92),Z1822,(R u120 Z2691 120)⟩,⟨⟨Z478,Z3918,Z478,Z478⟩,(R u120 Z1218 120),(R u101 Z1995 101),(R u121 Z3028 121)⟩,⟨⟨(R u80 Z602 80),Z4021,(R u80 Z602 80),(R u80 Z602 80)⟩,(R u85 Z1481 85),Z2253,Z3341⟩,⟨⟨(R u112 (R u80 Z819 80) 112),Z4117,(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,(R u127 Z1592 127),(R u127 (R u112 Z2416 112) 127),Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u114 Z925 114),(R u101 (R u65 Z1692 65) 101),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z293,Z3811,Z293,Z293⟩,(R u21 Z1080 21),Z1870,(R u114 Z2797 114)⟩,⟨⟨Z510,Z3944,Z510,Z510⟩,(R u121 Z1277 121),(R u57 Z2070 57),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R Z668 u69 69),Z4050,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1517,(R u37 Z2287 37),Z3427⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R u1 Z90 1),(R u1 Z90 1)⟩,Z962,Z1756,(R Z2619 u59 59)⟩,⟨⟨(R u80 Z396 80),Z3866,(R u80 Z396 80),(R u80 Z396 80)⟩,(R u21 Z1131 21),(R u101 Z1901 101),(R u120 Z2891 120)⟩,⟨⟨Z533,Z3966,Z533,Z533⟩,(R Z1339 u122 122),(R Z2142 u58 58),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u80 Z710 80),Z4072,(R u80 Z710 80),(R u80 Z710 80)⟩,Z1544,Z2347,Z3467⟩⟩,⟨⟨⟨Z141,Z3707,Z141,Z141⟩,(R Z1011 u28 28),Z1799,(R u114 Z2676 114)⟩,⟨⟨Z462,Z3901,Z462,Z462⟩,Z1182,Z1957,(R u121 Z2936 121)⟩,⟨⟨Z559,Z3990,Z559,Z559⟩,(R Z1391 u92 92),Z2211,Z3319⟩,⟨⟨(R u80 Z756 80),Z4097,(R u80 Z756 80),(R u80 Z756 80)⟩,(R Z1575 u63 63),Z2374,Z3514⟩⟩,⟨⟨⟨Z177,Z3752,Z177,Z177⟩,(R u21 Z1046 21),(R Z1840 u44 44),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z489,Z3923,Z489,Z489⟩,(R u120 Z1224 120),Z2011,(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z619,Z4027,Z619,Z619⟩,(R u85 Z1488 85),Z2258,Z3359⟩,⟨⟨(R u112 (R u80 Z823 80) 112),Z4122,(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,(R u127 Z1598 127),(R u127 Z2424 127),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3577,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4131,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u64 Z1621 64),(R u112 Z2462 112)⟩,⟨⟨Z187,Z3765,Z187,Z187⟩,(R u21 (R Z1059 u5 5) 21),Z1845,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z498,Z3928,Z498,Z498⟩,Z1235,(R u120 (R u112 Z2045 112) 120),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R Z644 u5 5),Z4034,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1501,Z2263,Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R u65 Z63 65),(R u65 Z63 65)⟩,Z936,Z1723,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z305,Z3830,Z305,Z305⟩,(R u85 Z1103 85),(R u37 Z1882 37),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z518,Z3949,Z518,Z518⟩,Z1294,(R u121 Z2096 121),(R u121 Z3150 121)⟩,⟨⟨Z678,Z4055,Z678,Z678⟩,Z1527,(R u101 Z2310 101),Z3437⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3658,(R u1 Z103 1),(R u1 Z103 1)⟩,Z971,Z1770,Z2642⟩,⟨⟨Z429,Z3874,Z429,Z429⟩,(R u21 Z1144 21),(R u37 Z1910 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z545,Z3971,Z545,Z545⟩,Z1358,(R Z2168 u122 122),(R (R u127 Z3258 127) u128 128)⟩,⟨⟨Z736,Z4079,Z736,Z736⟩,Z1550,(R u112 Z2359 112),Z3495⟩⟩,⟨⟨⟨Z151,Z3715,Z151,Z151⟩,Z1019,Z1811,(R u120 (R u114 Z2684 114) 120)⟩,⟨⟨Z470,Z3906,Z470,Z470⟩,Z1194,(R u37 Z1969 37),(R u121 Z2941 121)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4006,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u21 Z1456 21),Z2219,Z3326⟩,⟨⟨(R u80 Z811 80),Z4104,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1580,Z2400,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3598,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z906 u50 50),Z4152,(R Z906 u50 50),(R Z906 u50 50)⟩,(R u80 Z1646 80),(R u112 Z2472 112)⟩,⟨⟨Z258,Z3774,Z258,Z258⟩,(R u85 Z1066 85),Z1855,(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨Z502,Z3934,Z502,Z502⟩,(R u57 Z1248 57),(R u112 Z2052 112),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z651,Z4038,Z651,Z651⟩,Z1507,(R u112 Z2267 112),Z3410⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,(R u65 Z67 65),(R u65 Z67 65)⟩,Z944,Z1749,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R Z326 u5 5),Z3858,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1108 85),(R u101 Z1890 101),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z522,Z3955,Z522,Z522⟩,(R (R Z1311 u28 28) u58 58),(R u121 Z2109 121),Z3168⟩,⟨⟨(R Z692 u16 16),Z4062,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1536,(R u101 Z2322 101),Z3449⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z983 u81 81),Z1775,Z2647⟩,⟨⟨(R u65 Z443 65),Z3881,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1157 85),(R u101 Z1932 101),(R u57 Z2924 57)⟩,⟨⟨Z550,Z3978,Z550,Z550⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2191 u44 44) u59 59),(R (R u127 Z3262 127) u128 128)⟩,⟨⟨Z742,Z4083,Z742,Z742⟩,Z1554,(R u112 Z2366 112),Z3501⟩⟩,⟨⟨⟨Z158,Z3722,Z158,Z158⟩,(R Z1036 u92 92),Z1817,(R u114 Z2688 114)⟩,⟨⟨Z474,Z3913,Z474,Z474⟩,Z1213,(R u101 Z1985 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4018,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u21 Z1467 21),(R u112 Z2250 112),Z3335⟩,⟨⟨(R u112 (R u80 Z816 80) 112),Z4111,(R u112 (R u80 Z816 80) 112),(R u112 (R u80 Z816 80) 112)⟩,(R u127 Z1588 127),(R u112 Z2413 112),Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3609,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u114 Z922 114),Z4159,(R u114 Z922 114),(R u114 Z922 114)⟩,(R u37 (R u1 Z1672 1) 37),(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z286,Z3791,Z286,Z286⟩,Z1076,Z1867,(R u120 Z2794 120)⟩,⟨⟨Z506,Z3940,Z506,Z506⟩,(R u121 Z1268 121),(R u120 (R u112 Z2057 112) 120),(R u57 Z3112 57)⟩,⟨⟨Z663,Z4044,Z663,Z663⟩,Z1513,Z2276,Z3418⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R u65 Z71 65),(R u65 Z71 65)⟩,Z956,Z1753,(R Z2615 u59 59)⟩,⟨⟨Z354,Z3863,Z354,Z354⟩,Z1128,(R u101 Z1895 101),(R u127 Z2850 127)⟩,⟨⟨Z530,Z3963,Z530,Z530⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2138 u44 44) u58 58),Z3193⟩,⟨⟨(R u80 Z698 80),Z4067,(R u80 Z698 80),(R u80 Z698 80)⟩,Z1541,Z2336,Z3458⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3679,(R u65 Z129 65),(R u65 Z129 65)⟩,Z992,Z1796,Z2667⟩,⟨⟨Z455,Z3897,Z455,Z455⟩,(R u85 Z1168 85),(R u101 Z1937 101),(R u57 Z2928 57)⟩,⟨⟨Z556,Z3985,Z556,Z556⟩,(R Z1388 u92 92),(R Z2196 u59 59),(R u64 (R (R (R Z3289 u48 48) u56 56) u63 63) 64)⟩,⟨⟨(R Z747 u16 16),Z4091,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1561,(R u112 Z2370 112),Z3508⟩⟩,⟨⟨⟨Z163,Z3745,Z163,Z163⟩,(R Z1040 u92 92),Z1828,(R u120 Z2692 120)⟩,⟨⟨Z479,Z3919,Z479,Z479⟩,Z1219,(R u101 Z1996 101),(R u121 Z3029 121)⟩,⟨⟨(R u80 Z604 80),Z4022,(R u80 Z604 80),(R u80 Z604 80)⟩,(R u85 Z1482 85),(R u112 Z2254 112),Z3345⟩,⟨⟨(R u80 Z820 80),Z4118,(R u80 Z820 80),(R u80 Z820 80)⟩,(R u127 Z1595 127),(R u127 (R u112 Z2418 112) 127),Z3560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3614,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u114 Z927 114),(R u101 (R u65 Z1698 65) 101),(R u114 Z2573 114)⟩,⟨⟨(R Z294 u69 69),Z3813,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1081 21),(R u37 Z1873 37),(R u114 Z2798 114)⟩,⟨⟨Z512,Z3945,Z512,Z512⟩,(R u121 Z1280 121),(R u57 Z2074 57),(R u121 Z3137 121)⟩,⟨⟨(R Z669 u69 69),Z4051,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1518,(R u37 Z2290 37),Z3428⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3652,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,(R u114 Z1757 114),(R Z2620 u59 59)⟩,⟨⟨Z402,Z3868,Z402,Z402⟩,(R u21 Z1140 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2895 120)⟩,⟨⟨Z534,Z3967,Z534,Z534⟩,(R (R Z1340 u92 92) u122 122),(R (R Z2143 u44 44) u58 58),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u80 Z711 80),Z4073,(R u80 Z711 80),(R u80 Z711 80)⟩,Z1545,Z2348,Z3488⟩⟩,⟨⟨⟨Z146,Z3708,Z146,Z146⟩,(R Z1013 u28 28),Z1800,(R u114 Z2677 114)⟩,⟨⟨Z463,Z3902,Z463,Z463⟩,Z1187,Z1958,(R u121 Z2937 121)⟩,⟨⟨Z560,Z3993,Z560,Z560⟩,(R Z1392 u92 92),Z2214,Z3321⟩,⟨⟨(R u80 Z804 80),Z4098,(R u80 Z804 80),(R u80 Z804 80)⟩,(R Z1576 u63 63),Z2375,Z3515⟩⟩,⟨⟨⟨Z181,Z3754,Z181,Z181⟩,(R u21 Z1048 21),Z1841,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z491,Z3924,Z491,Z491⟩,(R u120 Z1226 120),Z2024,(R u121 Z3039 121)⟩,⟨⟨Z621,Z4028,Z621,Z621⟩,(R u85 Z1490 85),Z2259,Z3372⟩,⟨⟨(R u80 Z824 80),Z4126,(R u80 Z824 80),(R u80 Z824 80)⟩,(R u127 Z1599 127),(R u127 Z2425 127),Z3569⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
