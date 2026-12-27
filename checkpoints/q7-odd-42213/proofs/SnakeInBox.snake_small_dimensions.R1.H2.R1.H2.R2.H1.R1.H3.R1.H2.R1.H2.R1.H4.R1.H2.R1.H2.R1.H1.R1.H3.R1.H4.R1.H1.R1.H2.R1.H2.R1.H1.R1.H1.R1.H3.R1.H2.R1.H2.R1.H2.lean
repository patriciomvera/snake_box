import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2756097 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126458199326806) (lf 57349) (lf 57349)) (lf 11289668610479358230546) (lf 6241869851) (lf 3522857)) (node (lf 44531361898505) (lf 17114325151) (lf 1585337444088922204) (lf 3440993)) (node (lf 1286173) (lf 1695949) (lf 13429720636300764741676) (lf 126453501706256)) (node (lf 15503532199) (lf 14430150867) (lf 8657936445) (lf 98967321215016))) (node (node (node (lf 78582687194285503361908741) (lf 15435915366) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1098977826827436180) (lf 53332555767837) (lf 3326265)) (node (lf 29138736029701) (lf 1859779) (lf 1603340847750594628) (lf 3506535)) (node (lf 999903581552459918) (lf 7315497029) (lf 1958097) (lf 126454038577176)) (node (lf 876589) (lf 134705007206597) (lf 140204511707326) (lf 116560312827956))) (node (node (lf 13355786375) (lf 4228341787) (lf 53332690001999) (lf 3424585)) (node (lf 99516071190661) (lf 125908377182341) (lf 127008828350631) (lf 3424633)) (node (lf 1843345) (lf 7449731087) (lf 2007219) (lf 126454307012636)) (node (lf 11879686309) (lf 122609976631495) (lf 3391749) (lf 15033983072))) (node (node (lf 92918464454789) (lf 12685058205) (lf 123710025162959) (lf 3490133)) (node (lf 47830836371463) (lf 127008023109831) (lf 2040009) (lf 3408255)) (node (lf 99517145063557) (lf 123709085573321) (lf 8523800663) (lf 10604077086)) (node (lf 11745419407) (lf 123709622493385) (lf 3473689) (lf 125357748158536)))) (node (node (node (node (lf 9518817198302440767492) (lf 139652339056726) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532083) (lf 14832853147) (lf 3309867)) (node (lf 1204243) (lf 1564861) (lf 15101321437) (lf 3539297)) (node (lf 10478164980977407000588) (lf 1695939) (lf 69826438291535) (lf 85772107743256)) (node (lf 1035923583082487942) (lf 8043744303020015894674) (lf 1711438235333001276) (lf 116559507521576))) (node (node (node (lf 11074183301) (lf 16643981419) (lf 11074183301) (lf 11074183301)) (lf 1556658) (lf 51132995575837) (lf 3178813)) (node (lf 46731190509573) (lf 55531042054213) (lf 15369543845) (lf 3342701)) (node (lf 1302681) (lf 14832738501) (lf 974947) (lf 139648178307096)) (node (lf 10994736881380318609442) (lf 9003002018649834406036) (lf 8658083961) (lf 126455917625396))) (node (node (lf 1122313) (lf 9224227824150620029082) (lf 53332689936415) (lf 3195211)) (node (lf 117108525670533) (lf 1630279) (lf 16711999717) (lf 3539321)) (node (lf 417827) (lf 14966972615) (lf 1728691) (lf 139648446742556)) (node (lf 12684992653) (lf 122060287959238) (lf 3547567) (lf 15436636262))) (node (node (lf 110512261243017) (lf 1564735) (lf 140202833862815) (lf 3424599)) (node (lf 1677910025) (lf 44535120453701) (lf 893035) (lf 83572547584016)) (node (lf 125906229436549) (lf 15101206733) (lf 16712106200) (lf 11274616867)) (node (lf 26941189333009) (lf 119311307448473) (lf 3440927) (lf 136352864600136)))) (node (node (node (node (lf 1204359) (lf 15772418144) (lf 1204359) (lf 1204359)) (lf 4094074901) (lf 1810525) (lf 3309875)) (node (lf 14161191059) (lf 1597507) (lf 15101272273) (lf 3424613)) (node (lf 1302559) (lf 1925339) (lf 13503516619794991923246) (lf 98966247473176)) (node (lf 3288670247) (lf 12544200348022960848916) (lf 115457138711704186634747998) (lf 126455112319016))) (node (node (node (lf 1105927) (lf 139654620758136) (lf 1105927) (lf 1105927)) (lf 3557105689) (lf 123709890928845) (lf 3326271)) (node (lf 99516071190675) (lf 55531042021381) (lf 13208400242012121219142) (lf 3309935)) (node (lf 10537345169) (lf 5436465223) (lf 1007699) (lf 98966515908636)) (node (lf 1532079) (lf 1761367) (lf 3162371) (lf 139650057355316))) (node (node (lf 40133852209157) (lf 4094074925) (lf 69825364451359) (lf 3490125)) (node (lf 7822122132367603810436) (lf 47833655336967) (lf 1892521) (lf 3391869)) (node (lf 29139809902597) (lf 1712209) (lf 16712114357) (lf 10603749406)) (node (lf 7449485359) (lf 136903762043093) (lf 3522833) (lf 1925315))) (node (node (lf 42333143965709) (lf 1432213954964701214) (lf 122609976598687) (lf 3359067)) (node (lf 14563877013) (lf 1477220814650114056) (lf 1941739) (lf 98965710602256)) (node (lf 1368103) (lf 15101206673) (lf 1007675) (lf 14227767331)) (node (lf 11879686313) (lf 136904298930329) (lf 3211559) (lf 125358553464916)))) (node (node (node (node (lf 1089541) (lf 15301697636) (lf 1089541) (lf 1089541)) (lf 103915996881045) (lf 6241869909) (lf 3506485)) (node (lf 46731190509587) (lf 811075) (lf 1053968771944571074) (lf 3359079)) (node (lf 10551960982613777367054) (lf 6241787981) (lf 17114718383) (lf 116558433779736)) (node (lf 3288670217) (lf 1531274456545656852) (lf 115457138711701987074490430) (lf 139649252048936))) (node (node (lf 4764852231) (lf 171527303921688) (lf 1826911) (lf 3227973)) (node (lf 117110136283283) (lf 125908377215173) (lf 108203214782563297027211302) (lf 3391859)) (node (lf 1843357) (lf 6375989319) (lf 679987) (lf 116558702215196)) (node (lf 4094009381) (lf 12618104419007622332438) (lf 3252619) (lf 14228676692))) (node (node (lf 40134926082057) (lf 12685107381) (lf 69825364353055) (lf 3375445)) (node (lf 17044108140551) (lf 98531217785703672605851654) (lf 1876169) (lf 3506557)) (node (lf 55528894275589) (lf 44535388905489) (lf 8523817079) (lf 117658348077086)) (node (lf 91277957943850287122137102) (lf 123709622509721) (lf 3326229) (lf 17047249022))) (node (node (lf 25840603766799) (lf 1564847) (lf 1843297) (lf 3211615)) (node (lf 32437673631771) (lf 13490512009) (lf 1941613) (lf 116557896908816)) (node (lf 10846892702916925472774) (lf 6107603027) (lf 17114816699) (lf 15435874339)) (node (lf 11879653521) (lf 9150593986187843141784) (lf 3326247) (lf 136353669906516))))) (node (node (node (node (node (lf 155655) (lf 14362173526) (lf 155655) (lf 155655)) (lf 1482931) (lf 6376087579) (lf 3162411)) (node (lf 44533509398537) (lf 17114325167) (lf 12987084341976450695248) (lf 3473761)) (node (lf 33537051025429) (lf 1679555) (lf 15906676909) (lf 15771762704)) (node (lf 11745419399) (lf 14295916691) (lf 7315628093) (lf 11274838056))) (node (node (node (lf 10000343173) (lf 15772467302) (lf 10000343173) (lf 10000343173)) (lf 1098981675319459988) (lf 6510321741) (lf 3359035)) (node (lf 46730922074117) (lf 1613893) (lf 1603340847750594596) (lf 3539303)) (node (lf 10671595673) (lf 7315496973) (lf 1958065) (lf 10201423896)) (node (lf 483375) (lf 134704470204565) (lf 140204511576254) (lf 117659824472116))) (node (node (lf 11208351879) (lf 94905178124558541550665754) (lf 69825498701911) (lf 3457353)) (node (lf 117108257235077) (lf 8412634141899923931268) (lf 131407143297191) (lf 3449251)) (node (lf 1008893188419813520) (lf 100949364644900102929432590) (lf 2056403) (lf 10469859356)) (node (lf 12684992677) (lf 999917878962176198) (lf 3416479) (lf 15301640259))) (node (node (lf 92919001325701) (lf 12684992669) (lf 140202833862871) (lf 3539285)) (node (lf 10256524826167014998022) (lf 127008023044231) (lf 2039977) (lf 3441023)) (node (lf 125906229469349) (lf 14027448521) (lf 7986798679) (lf 15771877406)) (node (lf 16040452263) (lf 136904298930389) (lf 3522841) (lf 126457259802696)))) (node (node (node (node (lf 1106053) (lf 125359358771296) (lf 1106053) (lf 1106053)) (lf 1466515) (lf 14967070931) (lf 3326251)) (node (lf 1543675923) (lf 1564849) (lf 15101321433) (lf 3309923)) (node (lf 10478164998020038606868) (lf 1794255) (lf 69826438291503) (lf 86871619387416)) (node (lf 1384489) (lf 1744981) (lf 1711434935858593852) (lf 117659019165736))) (node (node (node (lf 13221666949) (lf 16644923512) (lf 13221666949) (lf 13221666949)) (lf 1458342) (lf 6241820701) (lf 3326269)) (node (lf 46732801187861) (lf 46734143692805) (lf 9003074083391570215076) (lf 3211631)) (node (lf 15100797081) (lf 13758931085) (lf 974931) (lf 86871887822876)) (node (lf 1433773) (lf 9002984002601856041108) (lf 8658083937) (lf 12080472116))) (node (node (lf 40133852209159) (lf 1548349) (lf 69825498701855) (lf 3244363)) (node (lf 117110136348821) (lf 47834058006599) (lf 15504023721) (lf 3187075)) (node (lf 811043) (lf 16040714439) (lf 1126034062429536434) (lf 10603487262)) (node (lf 15906349229) (lf 122060220809414) (lf 3383707) (lf 876611))) (node (node (lf 7379454313395251101828) (lf 69823216705567) (lf 140202699612375) (lf 3473751)) (node (lf 1677893641) (lf 44535120453641) (lf 909419) (lf 85771570872336)) (node (lf 1026915284316102788) (lf 14027432081) (lf 2056315) (lf 12080021539)) (node (lf 26941055115281) (lf 136903762026649) (lf 3522847) (lf 139651399532616)))) (node (node (node (node (lf 1597575) (lf 136354475212896) (lf 1597575) (lf 1597575)) (lf 3557072917) (lf 53332555817045) (lf 3326259)) (node (lf 945853788618653843) (lf 565315) (lf 1013431976714764496) (lf 3457381)) (node (lf 34636696870935) (lf 1053962173398220994) (lf 13503584176538449985582) (lf 10201096216)) (node (lf 2751782921) (lf 1531274456545771540) (lf 115457138711704186634747966) (lf 11275165736))) (node (node (lf 1543577607) (lf 8120606761) (lf 121510330736797) (lf 3350935)) (node (lf 117108257235091) (lf 97926681079912863791333380) (lf 13208400242012121219110) (lf 3342703)) (node (lf 1286297) (lf 6376005711) (lf 1007667) (lf 10469531676)) (node (lf 1925295) (lf 12618104422856248672326) (lf 3187075) (lf 13422362691))) (node (node (lf 22541666230281) (lf 4094074909) (lf 69825364418639) (lf 3359055)) (node (lf 7822230220957683957892) (lf 56629748359175) (lf 16711999689) (lf 3416479)) (node (lf 55528894308389) (lf 53331750412361) (lf 16443547861) (lf 13087522846)) (node (lf 4228243495) (lf 119311441764505) (lf 3358995) (lf 16643981379))) (node (node (lf 9887797121270329483268) (lf 1432213954964602910) (lf 140202699579551) (lf 3391835)) (node (lf 14563877001) (lf 1477224663142154248) (lf 1958123) (lf 9664225296)) (node (lf 25841275035655) (lf 8265082710607389065360) (lf 8523833435) (lf 14362001443)) (node (lf 1450157) (lf 136903761928345) (lf 3227943) (lf 126458065109076)))) (node (node (node (node (lf 2483101701) (lf 15772450916) (lf 2483101701) (lf 2483101701)) (lf 846776247694688404) (lf 51133398294557) (lf 3522869)) (node (lf 46732801122323) (lf 1614019) (lf 1876069) (lf 3408231)) (node (lf 14966579355) (lf 7315529805) (lf 140203773452463) (lf 117657945423896)) (node (lf 10920688686960707141640) (lf 117112149942421) (lf 115457101795695841518534718) (lf 12080144436))) (node (node (lf 2617434119) (lf 171531867422760) (lf 53332690034775) (lf 3227975)) (node (lf 86321931657349) (lf 117111478853765) (lf 15504007335) (lf 3252619)) (node (lf 1253521) (lf 7449731143) (lf 13651140118577370775602) (lf 117658213859356)) (node (lf 7315234853) (lf 12618104422856248573974) (lf 3293443) (lf 14362001475))) (node (node (lf 92919001325703) (lf 12685107357) (lf 105784551419033653416149022) (lf 3391829)) (node (lf 47830836387863) (lf 118211393167559) (lf 1876137) (lf 3539325)) (node (lf 88253503491431971867082756) (lf 53331750363153) (lf 8121147495) (lf 123155906297886)) (node (lf 11879702695) (lf 136903762043081) (lf 3277079) (lf 116561655005256))) (node (node (lf 43432789811215) (lf 1564831) (lf 53332690051153) (lf 3318163)) (node (lf 50029859676187) (lf 7969930299079227113608) (lf 7315693645) (lf 117657408552976)) (node (lf 11745435815) (lf 5704933395) (lf 1144052309766652090) (lf 1925155)) (node (lf 1450129) (lf 9150593986187708924056) (lf 3408169) (lf 139652204838996))))) (node (node (node (node (node (lf 548871) (lf 15772336214) (lf 548871) (lf 548871)) (lf 12550840499) (lf 104576584825608357357961242) (lf 3195179)) (node (lf 10035389090457605750792) (lf 17114325151) (lf 1585337444088922192) (lf 3490145)) (node (lf 33537050976269) (lf 1794253) (lf 15906480301) (lf 136349106503696)) (node (lf 15503581351) (lf 14698602707) (lf 1711438235333132380) (lf 13087604776))) (node (node (node (lf 11074084997) (lf 136354877866086) (lf 11074084997) (lf 11074084997)) (lf 12819259559) (lf 6510321693) (lf 3473723)) (node (lf 46732801155093) (lf 46734412161093) (lf 1603336999258325028) (lf 3178861)) (node (lf 1302685) (lf 100344827939109294114897932) (lf 130857723101360) (lf 15771828248)) (node (lf 876591) (lf 9003002018649834406084) (lf 140203706269886) (lf 123157382692916))) (node (node (lf 13355835527) (lf 16845873339) (lf 53332690001951) (lf 3490121)) (node (lf 117110136316053) (lf 8412670170696942895236) (lf 1071983720075411622) (lf 3473785)) (node (lf 303139) (lf 14027448519) (lf 2056371) (lf 15771861020)) (node (lf 11611185293) (lf 122060287959250) (lf 3449251) (lf 15302418532))) (node (node (lf 110511187370117) (lf 103915996946589) (lf 123710025162911) (lf 3359063)) (node (lf 1253401) (lf 8486430125394151096454) (lf 1646761) (lf 3506559)) (node (lf 99517413499013) (lf 15101206735) (lf 2039929) (lf 136350046027806)) (node (lf 16040583343) (lf 123709622493337) (lf 3440925) (lf 13422649416)))) (node (node (node (node (lf 1204357) (lf 126458870415456) (lf 1204357) (lf 1204357)) (lf 1482805) (lf 16846151899) (lf 3522863)) (node (lf 3422724115) (lf 1548465) (lf 15101321425) (lf 3375461)) (node (lf 10478164998020038557708) (lf 1925327) (lf 69826438094895) (lf 10200834072)) (node (lf 2751782949) (lf 51132995510293) (lf 1711438234393477180) (lf 123156577386536))) (node (node (node (lf 13221798021) (lf 17046683755) (lf 13221798021) (lf 13221798021)) (lf 1556646) (lf 105180088500219139439820828) (lf 3211583)) (node (lf 46732801122309) (lf 55530236715013) (lf 1892455) (lf 3260783)) (node (lf 1302673) (lf 8707854109071898083468) (lf 974899) (lf 10469269532)) (node (lf 1532077) (lf 9003002017000365523092) (lf 70927023808609) (lf 15772057652))) (node (node (lf 40134925950983) (lf 33539064504349) (lf 69825364451415) (lf 3293515)) (node (lf 117110136283269) (lf 56630151028807) (lf 2040039) (lf 3219847)) (node (lf 1351717) (lf 13893165199) (lf 16712114405) (lf 92369580261406)) (node (lf 8707709976289488437388) (lf 123709622509781) (lf 3178765) (lf 1925187))) (node (node (lf 15944059559941) (lf 69823216607263) (lf 122610245099679) (lf 3490135)) (node (lf 1261021641035644936) (lf 1477224663142154308) (lf 876643) (lf 86871082516496)) (node (lf 1026919682362613892) (lf 15101206729) (lf 1040507) (lf 1597475)) (node (lf 11879702697) (lf 136904298930377) (lf 3227941) (lf 117661971955796)))) (node (node (node (node (lf 1597587) (lf 139653010145376) (lf 1597587) (lf 1597587)) (lf 33538661720085) (lf 6510321755) (lf 3424565)) (node (lf 1220629) (lf 581699) (lf 6913040483) (lf 3506533)) (node (lf 52228882915351) (lf 1679437) (lf 17114718439) (lf 13087473688)) (node (lf 3288670245) (lf 1531270608053633044) (lf 115457138711704186634616894) (lf 15771959336))) (node (node (lf 4764803079) (lf 8120606745) (lf 1008927827197264028) (lf 3547567)) (node (lf 99516339626131) (lf 117111747322053) (lf 13208400238163494748198) (lf 3482023)) (node (lf 15100780697) (lf 7449747535) (lf 811091) (lf 13087506460)) (node (lf 128655344124076) (lf 12617996332616565440534) (lf 3195139) (lf 13423370312))) (node (node (lf 40133852274697) (lf 4094009373) (lf 52232641437727) (lf 3178833)) (node (lf 17044108140563) (lf 56630687948871) (lf 16711999657) (lf 3441021)) (node (lf 55528088969221) (lf 44535523123217) (lf 16443547829) (lf 109961766567966)) (node (lf 7449468967) (lf 123709622509769) (lf 3178773) (lf 16644595832))) (node (node (lf 95118293049477) (lf 1564859) (lf 8265145767599913156766) (lf 3490139)) (node (lf 118757524668552) (lf 1477224663142137864) (lf 1925347) (lf 13087408144)) (node (lf 56628003282983) (lf 1728595) (lf 8523833403) (lf 15033172003)) (node (lf 11879653521) (lf 9150593986187843240136) (lf 3260711) (lf 14227955796)))) (node (node (node (node (lf 2483134469) (lf 136354743648356) (lf 2483134469) (lf 2483134469)) (lf 1098981675319574692) (lf 53332555767885) (lf 3211577)) (node (lf 29139004497941) (lf 1630403) (lf 59930162520133) (lf 3424615)) (node (lf 14966579343) (lf 5436448781) (lf 140203773255855) (lf 123155503644696)) (node (lf 11342766217) (lf 134704738771141) (lf 140204578693311) (lf 13087703092))) (node (node (lf 4764917767) (lf 4228358203) (lf 69825498701915) (lf 3375433)) (node (lf 99516339658901) (lf 125908377247941) (lf 16040911015) (lf 3375481)) (node (lf 15100747921) (lf 5302181903) (lf 2056437) (lf 123155772080156)) (node (lf 7315365933) (lf 122610110882003) (lf 3326211) (lf 14362894422))) (node (node (lf 110511187370119) (lf 103916399665309) (lf 123710025195735) (lf 3424597)) (node (lf 47830433718279) (lf 127008023060679) (lf 16711983305) (lf 3359103)) (node (lf 99517413531813) (lf 12396576851988690042896) (lf 8121147479) (lf 125354929586206)) (node (lf 12819243183) (lf 119311441666201) (lf 3375385) (lf 117661166649416))) (node (node (lf 927837191354310790) (lf 2089151) (lf 12987084341976450695248) (lf 3375457)) (node (lf 981886983952629915) (lf 647235) (lf 7315693613) (lf 123154966773776)) (node (lf 96218610196615) (lf 6107619411) (lf 8255283293) (lf 16643981347)) (node (lf 1466419) (lf 1794139) (lf 3457321) (lf 123159664394326))))) (node (node (node (node (node (lf 548883) (lf 136353804124246) (lf 548883) (lf 548883)) (lf 12148170899) (lf 14967087323) (lf 3244331)) (node (lf 7674638247921714299016) (lf 12819341489) (lf 1585337444088905808) (lf 3514795)) (node (lf 10478020865789331144716) (lf 1925325) (lf 1957999) (lf 139647641436176)) (node (lf 15503515783) (lf 14430134419) (lf 1711438235333132348) (lf 109962437656616))) (node (node (node (lf 13221568645) (lf 139653412798566) (lf 13221568645) (lf 13221568645)) (lf 12752142502) (lf 6241820749) (lf 3522875)) (node (lf 29139004465157) (lf 55530505183301) (lf 1603340847750348836) (lf 3309933)) (node (lf 10671562897) (lf 14027432133) (lf 1007735) (lf 136349643374616)) (node (lf 876603) (lf 8117540287063797563540) (lf 1148555359906676926) (lf 125356405981236))) (node (node (lf 13356032135) (lf 16845889723) (lf 69825498701903) (lf 3162443)) (node (lf 99516339626117) (lf 8412670172895966150788) (lf 1892581) (lf 3506553)) (node (lf 319523) (lf 14966989007) (lf 1859763) (lf 136349911810076)) (node (lf 15906218149) (lf 118761685926086) (lf 3514795) (lf 15435874371))) (node (node (lf 92919001391241) (lf 851282596235411612) (lf 140202833862863) (lf 3408215)) (node (lf 1677910037) (lf 1646665) (lf 16711753897) (lf 3539327)) (node (lf 125906229502117) (lf 123709085556937) (lf 206716776947830) (lf 139648580960286)) (node (lf 1450033) (lf 136903762026697) (lf 3522845) (lf 15772221512)))) (node (node (node (node (lf 1597573) (lf 15033262176) (lf 1597573) (lf 1597573)) (lf 29140480991253) (lf 14967070875) (lf 3277107)) (node (lf 82814444134824463330082835) (lf 12752224432) (lf 15101305049) (lf 3391845)) (node (lf 8117414155484147122316) (lf 1794243) (lf 13503584176538450182222) (lf 92369177608216)) (node (lf 22542605918217) (lf 1531274456545771588) (lf 2089087) (lf 125355600674856))) (node (node (node (lf 7231862348606289805445) (lf 17047576702) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12752142502) (lf 123709890978005) (lf 3309887)) (node (lf 83417800140907063963435012) (lf 55531042086981) (lf 61029808365639) (lf 3285391)) (node (lf 1843359) (lf 1695823) (lf 1007715) (lf 92369446043676)) (node (lf 1925293) (lf 9003002018649834291348) (lf 8658034785) (lf 136351522422836))) (node (node (lf 40133315338245) (lf 4094124061) (lf 52232909938719) (lf 3342667)) (node (lf 6641530511650192507012) (lf 56630687899719) (lf 1892553) (lf 3375485)) (node (lf 55528357437477) (lf 16040845519) (lf 16712114389) (lf 98966650126366)) (node (lf 1433647) (lf 119311441764553) (lf 3195149) (lf 1597547))) (node (node (lf 24740957921293) (lf 1432179320012783646) (lf 140202699579599) (lf 3539287)) (node (lf 10268876937) (lf 12101424440460528091144) (lf 1007723) (lf 92368640737296)) (node (lf 1026919682631049348) (lf 123709085524113) (lf 1007707) (lf 13422362659)) (node (lf 1450159) (lf 123709622395033) (lf 3260709) (lf 123159530176596)))) (node (node (node (node (lf 106662426886276) (lf 126459138850916) (lf 106662426886276) (lf 106662426886276)) (lf 11363464594523139899412) (lf 53332555816989) (lf 3473717)) (node (lf 46730922074131) (lf 680003) (lf 106993846205060452603936802) (lf 3539301)) (node (lf 10551960982613777399830) (lf 5436448837) (lf 17114718415) (lf 109961363914776)) (node (lf 2751766537) (lf 12544200348022960848916) (lf 115457138711704186097745982) (lf 136350717116456))) (node (node (lf 1543626759) (lf 8120508441) (lf 995415378645057692) (lf 3178821)) (node (lf 117108525670547) (lf 112713432342661) (lf 13208400242012120989734) (lf 3359091)) (node (lf 1286289) (lf 5436465167) (lf 811059) (lf 109961632350236)) (node (lf 1417261) (lf 12618104422856248672278) (lf 3227907) (lf 14227767363))) (node (node (lf 40134926016521) (lf 11658617006051033448476) (lf 69825364418591) (lf 3244369)) (node (lf 47830433718291) (lf 56630687883271) (lf 2040037) (lf 3473789)) (node (lf 55528894341157) (lf 53331750395977) (lf 16443416757) (lf 116558836432926)) (node (lf 7449600047) (lf 136904298930391) (lf 3227925) (lf 17046683715))) (node (node (lf 1171471) (lf 17114325179) (lf 9371954918371161129118) (lf 3178845)) (node (lf 17044376608787) (lf 110514274869385) (lf 2056427) (lf 109960827043856)) (node (lf 56627600613383) (lf 5839167571) (lf 17114816731) (lf 15301640227)) (node (lf 1450153) (lf 8265118743802991411352) (lf 3309863) (lf 15772319828)))) (node (node (node (node (lf 4630683653) (lf 139653278580836) (lf 4630683653) (lf 4630683653)) (lf 1098981675319574676) (lf 6510321749) (lf 3309881)) (node (lf 46731190542357) (lf 1728707) (lf 59930162274341) (lf 3457383)) (node (lf 14966841503) (lf 6241755205) (lf 9372022478413690945710) (lf 125354526933016)) (node (lf 792726454291169416) (lf 119311307415701) (lf 140204511707358) (lf 109963242962996))) (node (node (lf 11208302727) (lf 4094124059) (lf 53332690034719) (lf 3408201)) (node (lf 117108525703317) (lf 117111747289221) (lf 15503777959) (lf 3408249)) (node (lf 1843353) (lf 7449862223) (lf 2007251) (lf 125354795368476)) (node (lf 7315234829) (lf 122610110881991) (lf 3350935) (lf 15033172035))) (node (node (lf 84122371432581) (lf 12685058221) (lf 140202833862875) (lf 3473749)) (node (lf 47830836371475) (lf 118210990497927) (lf 15369576617) (lf 3383707)) (node (lf 95119098552453) (lf 12396644407632502292496) (lf 8523800679) (lf 126454441230366)) (node (lf 12819226791) (lf 136903762043033) (lf 3408153) (lf 123158724870216))) (node (node (lf 1187857) (lf 17114325167) (lf 1585320401457348688) (lf 3408225)) (node (lf 981886983818403986) (lf 12175328519692063703106) (lf 7315497005) (lf 125353990062096)) (node (lf 11342766215) (lf 5839151123) (lf 8657936477) (lf 17046683683)) (node (lf 3557187603) (lf 6376104027) (lf 3506473) (lf 125358687682646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeca419c2cf0765 0x88a41ac2d50882 0x99410dc21b0a82 0x8a2111c0c702ca) (w 0x58410d48378406 0x15b42ca4839818e 0x20f61bb83b69077 0x20fe2c28531071d)) (q (w 0x210613b827f0369 0x210e29585310b29 0xed2422c6d30d1d 0x11141dac3bb0a56) (w 0x211e36f86648777 0x19fc424c6d30da1 0x1204426c5851097 0x214627d8423109f))) (q (q (w 0xe9a429c1e3045d 0xe4a1d3c3af0a7e 0x1b7c36e43af86ee 0x118416d83c890ab) (w 0x33415d83aa90af 0xeee06d83ba90b3 0x12c22fac6af0be9 0xfcc3ed485b892a)) (q (w 0xfa43fc485d87d6 0x1c6242fc85d0fd2 0x217c393871707ce 0xfcc1f887de90c3) (w 0x204c1f787e890c7 0xfb438e486390c6 0x219643187270e2e 0x219e36e86df0d79)))) (q (q (q (w 0x1962434c0c50751 0x1d92435c6650dbe 0x1922436c813025e 0x4a43ad486f8d9a) (w 0x1b7c33e4871827e 0x121443ac6dd10e7 0x21e6435839490ef 0x172e2e586b70a75)) (q (w 0x1ff235bc4730789 0x1f7243dc7df07ba 0x21ee43d83d907de 0x21f634f86b50cd5) (w 0x8b243fc5150b41 0x14d42524881850a 0x221614282289107 0x19fc443c6d30cb5))) (q (q (w 0xddc23f83911113 0x21ce43986648723 0x1a1c342488b8766 0x223616e83c68d0b) (w 0x179432ec6c30cb9 0x16422f2c10d072e 0x22461d9888f8a62 0xe92449c88908fd)) (q (w 0xb7c1e44895856a 0x21a62ab8868912f 0x1b3a44cc1330e55 0x100423f489b8dbe) (w 0x5740da44018806 0x1cc406287388807 0x227e0f881b4913b 0x22863ed80c50f3d))))) (q (q (q (q (w 0x228e3d780c50ff1 0x22963d880c50ff5 0xbfc304867b0c99 0x14640da48a78352) (w 0x5fc11548a989e6 0x1fa42a8879e9157 0x22be103821e915b 0x2e400b48b18172)) (q (w 0xcf41a088909167 0xd060fb828e867b 0x86a448c2df002d 0x9a411448b582ba) (w 0x6a42df860a916f 0x22e61c083a88c17 0x8b245dc27d0451 0x22fe13d88bd82fe))) (q (q (w 0x20c2460c20b0451 0x2fc3d048c38ac2 0x8aa44ec89d017a 0x80c10f48c58a82) (w 0x23260e081b4918f 0x201a465c7d5002d 0x1f72466c3dd07e6 0x233646687e907be)) (q (w 0x233e34986b50cbd 0x121a468c4a5072a 0x103c23b48d39112 0x235e0bd822c91ab) (w 0xe5e10b8539072d 0x1982469c8d30731 0x4fc3d248d98d0e 0x224614e889091b7)))) (q (q (q (w 0x1ff246ec13f0fdd 0x1b0c36048df827e 0x238e44386be91c3 0x1a34472c6df0d31) (w 0x23a62a4822a91cf 0x147a304c6090351 0x238c2b3434b8696 0x1d4e3a9801691d7)) (q (w 0x22ca476c6c30da9 0x10942c448b3819a 0x23c6293858891df 0x1aaa479c09501e9) (w 0x23d628882ff10de 0x190247bc6c30cd1 0x23e634086418d86 0x23f624288fb85e6))) (q (q (w 0x16da47fc0570dd1 0x2430389018d76 0x24480864a9207 0x91c2bd490185fe) (w 0x2416105854b0452 0x169a426c84d08f9 0x1b442c449078a8a 0x212c2c449098b86)) (q (w 0x882486c4871217 0x1aec32544038806 0x24461018220921f 0x244e2b084430765) (w 0x245632d86d30c7d 0x165248bc1530949 0x16fc2de491990ea 0x16fe10380928b7b)))))) (q (q (q (q (q (w 0xbfc2e686cb0c8d 0xe3c29a84a09237 0x24762e1865b0d1e 0x22ba336c6870cd9) (w 0x8240da48af816a 0x10840558392923f 0x248e13e85a09243 0x1202445c88b0901)) (q (w 0x21cc240490b9216 0x15e62bc81b4924b 0x17fc493c6870c89 0x178e2e485e29253) (w 0x1cc2495c2a9071d 0x197436a492d813e 0x162429883928cbb 0x171c36a8661125f))) (q (q (w 0x171630a86190b8a 0x16de2dc85b70011 0x76e0ef81db051d 0xbc22dcc67d0901) (w 0xaa43d345c780b2 0xc842c246158f3e 0x61448f82289263 0x24d601682c49267)) (q (w 0x1bc249bc2030439 0x1724300493986b6 0x17262e4861a8c03 0x186e15882ab0fc1) (w 0x24da481c9030351 0x23e4243493b82ce 0x181e30381a8927b 0x6d2325c64b05fd)))) (q (q (q (w 0x53410d493f84b2 0x6d24a1c4a51283 0x100a12ec26504ba 0x91627b8545048a) (w 0x1b441c785310b11 0x250a132c5c30cb6 0x27c39b44038a6a 0x250e014821e8da3)) (q (w 0x190a4a2c1c3043d 0x25262f089478d6a 0xe62496c0a51259 0x16522e1c5c30cb6) (w 0x221c2ef45338a66 0x16cc2d880089297 0x178435a85fc8b63 0x253621084808b67))) (q (q (w 0x15e24a7c269106d 0x252c1c9457989ee 0x254e21c848092a3 0x1d344aac285106d) (w 0x25662a0822892af 0x1e624adc4390789 0x152a4aec78b0886 0x171410b495f8712)) (q (w 0x2586129890a8b8b 0x19e24b1c3810789 0x221233cc2ff10de 0x24fa437c285120e) (w 0x24a4178490784be 0x24fe1c083aa9253 0x12d24b2c1e100f9 0x1a5435084a5031a))))) (q (q (q (q (w 0xbc424a86450d0e 0x259e3cf86150f4e 0x158c4b4c2cf09ae 0xf5c1f187a30f42) (w 0x1ea43cf80590ad2 0x4e4068496b8462 0xb3c22b83b492db 0xee429a84b092df)) (q (w 0x25ce101822a92e3 0x231627088c512d6 0x27c4bac42b075d 0x25e62a8856892ef) (w 0x89a4bdc3d70ad1 0x10ac1c9497d84f6 0x4e43a3809f12ff 0x1c141b780869303))) (q (q (w 0x16402980770fd2 0x17a407681190092 0x19a436f86c30bba 0xdb429240778cca) (w 0x17a6298859b0a0e 0xa8c382836f05f5 0x3b4252804900a6 0x1b7436f85dd0d1a)) (q (w 0xedc3f483e10bd2 0x36c2b1807712de 0x229a1b7c49508ae 0x20722f4c0f901f6) (w 0x7040b381c506de 0x9f40da8831038e 0x20ac134827504f2 0x25449b814d104a)))) (q (q (q (w 0x1ebc2ab8203043e 0x1eba334c2370462 0x231411886dd92e6 0x252c07648c5846e) (w 0x1de03b883c9297 0x260e2a783e30ad1 0xe524c2c91505e9 0x25ea4c3c09f1296)) (q (w 0x23b434849898aa2 0x1b724c6c5871317 0x8dc11888c5099a 0x231609c82668dbb) (w 0x15443d183d7078d 0x25ec3d1498f8a7e 0x197c21583989323 0x1cec15485fd0d6a))) (q (q (w 0x25409c87ff0336 0x24dc10f8167029a 0x77c13a8907036a 0x1fb43ee8059106e) (w 0x15a440283e307da 0x264e101817112f6 0x24da4cac6010335 0x265e10189439286)) (q (w 0x8c44c789931321 0x77c114498f8dba 0x87c4cdc9071333 0xf0a4cec2031056) (w 0xd9c189838508ba 0xd861ea82fb06c2 0x20ac014899b126d 0xd9e3d7899d0406))))))) (q (q (q (q (q (q (w 0x25b24cdc387078d 0xfc1b083c70736 0x20ac1ea899b1196 0xe044b643618faa) (w 0xe521cdc99b078e 0x1fe44cfc2a91106 0x197c347839b079a 0x17f42fd86b50da6)) (q (w 0x59c0a6881d0336 0x9d448381b5126e 0x20ac0b8883703be 0x1641b087e9012a) (w 0x26741b383610fd2 0xf1a1b3c7af01ca 0x14fc2fdc3cb0916 0x268609c8746933b))) (q (q (w 0x129429a8395013e 0x269625e85249347 0x7cc0da82750451 0x13e40ed8189134a) (w 0x118c2d149a79056 0x26741b349a984fa 0x8dc118898f100e 0x19644c043678dba)) (q (w 0x20f44c0c6650dbe 0x155c3fc898f86ee 0x61c45949ab8ac2 0x26ac10f87d50cd2) (w 0x9ec3b280db08ae 0x241c101827d1062 0x20ac11887af03be 0x1dc3fc4669846e)))) (q (q (q (w 0x7140e080950cd2 0x115c4d58937043e 0x20c40da80db0ac2 0x9f413a89070eca) (w 0x20ac13481df04f6 0x8dc11887af0406 0x20f4435839280ef 0x1ebc03b88368cd3)) (q (w 0xd9c36e82370462 0x16402986f680ef 0x266610189988def 0x1f442a580910711) (w 0x244448384f70622 0xe261018551126e 0x241c1ca8095043d 0x25dc39f87450552))) (q (q (w 0x66c2fe86b50cbe 0x132409c817100b2 0x12ec1c4814d0406 0xf8c4cc818b0312) (w 0xddc1d885510ad2 0x66c2d980ec935b 0x5043aa86f701b6 0x1cdc04f883704f6)) (q (w 0x4e41f68171135a 0x62425d8389029a 0x15a41f189990316 0x1d5a2d9c3b10aa2) (w 0x178413d80ed01b6 0x2542fe86b5106e 0x241c02c821f0336 0x5342d987f70fb6))))) (q (q (q (q (w 0x26640c484bb0712 0x80c1d881710316 0x15442b483ed07c6 0x80c4b6821e8713) (w 0x12ee2a8856907c6 0x13dc18884f512bd 0x4c0c184bb120e 0xf8c1c480110016)) (q (w 0x3942a882030ad2 0x1a1c35041838762 0x1e7c02c89688713 0x15a41f183ed0f42) (w 0x61c3d485630977 0x19641c945b38462 0x24b4332842b0dbe 0x98c1db87310bc3))) (q (q (w 0x1ec40da80db08ae 0x9f413a83770e9e 0x153c11487a104f6 0x1ea42b185b30a82) (w 0x16ce11887ad030e 0x1e841bb85e11079 0x6d22f0c7310a9e 0x168a12dc25b04c6)) (q (w 0x13340c4446988d2 0x60c2d9818b0bfb 0x6ac0d888c48b67 0x6d22d9c1830b66) (w 0xa3c114820903e6 0x8c425d46658f5a 0x115c3d844bb8ac6 0x12ec09c827d0bc2)))) (q (q (q (w 0x199413d874f01b6 0x76c11887a90ac6 0xaa41bb89868977 0xf8c3cf87a70f42) (w 0x36c2b484d30992 0x17864a880ec89a7 0x1e842158377125a 0x36c02984d30a9e)) (q (w 0x504398874f0de2 0x16cc25d8139025e 0x1a62029c2310306 0xe2432244bb9136) (w 0xd9c02980768713 0x9f441b40778dba 0x26a2269c83106cf 0x16ce3d189910a7a))) (q (q (w 0x9f42d980530459 0x8dc11887af0f62 0x25cc0c1899280a7 0x14c26981838aa2) (w 0x25240764053846e 0x22cc10f466585e6 0xaa4494819a8dbb 0x6d43fc8167103a)) (q (w 0x87c13a814d1166 0x6144838837043a 0xb244b98171008e 0x60c4158203053a) (w 0x31c465489b80b2 0xe642158747016a 0x5344d148c5812a 0x2526023822a9253)))))) (q (q (q (q (q (w 0x9e448389290435 0x241c4a049519056 0x89c0b881850336 0x1a5432f88c512a2) (w 0x190c34386b50bfe 0x1fe415482f10c8a 0x226c2aa8557103a 0x25240c1882b0592)) (q (w 0x20da2ffc0590406 0x25060c4889b84f2 0x17fc101894912e6 0x26aa2ffc2370316) (w 0x142c453495188ae 0x26041dc495f8a12 0xddc13d876501b6 0x1b724b4c561106e))) (q (q (w 0x201c4b487f90aae 0xb240c282dd120e 0x80c4a4882b053a 0x25a629a84b48dbb) (w 0x25240c586dd1281 0x60c2ff87e90406 0x1dc0298973046e 0x153c4b387a08307)) (q (w 0x16411b87af0a9a 0x13844b582310f3e 0x14c16487a90abe 0x8c40c187af00ee) (w 0x60c3d784cd046e 0x622029c2370462 0x23a4114807783be 0x252403b41838a92)))) (q (q (q (w 0x1de1e3822b0452 0xfc07a813501a5 0x77c0c480110016 0x12d2069c22b0452) (w 0x18fc34d82f10326 0xaa448b868f0da6 0x1c5a0c9c563092a 0x129415485ff89c2)) (q (w 0x94c21583968dbb 0x4e438443978156 0x1c5c15483971283 0x1ad432f861709c2) (w 0x12540a986dd0d26 0x154438f87190e22 0x129236ec54d0a9e 0x18f434682f1032e))) (q (q (w 0x12d40cbc6990dbe 0x64c388897302e2 0x158c16784950552 0x64c26b871e8327) (w 0x1c6c23c856510ca 0x15a41f1871912f6 0x19742c541938dba 0x1a4636186908cbb)) (q (w 0x53c2c5898b0945 0x13843f3414f89fa 0x1b7646784a08d33 0x1a7a432c0fb0215) (w 0x16cc3d8469f8d6a 0x53a2d9c5630abe 0x62c069414f84aa 0x15a42a8854f0a82))))) (q (q (q (q (w 0x14c0c988cf87e2 0x25ae27087da8327 0xe3a4c0c54f0ad1 0x25642b4498790d6) (w 0x64c467872092b3 0xb24262419380a6 0x185c1cb48cf8a0e 0x12fc11543978cbe)) (q (w 0x5c41154617878e 0x264e35a86929317 0x64a4ccc411074d 0x186410b4193899a) (w 0x198448b86870a6e 0x2ac35a838f0d26 0x54c15483970856 0x1a4e0c282268c33))) (q (q (w 0x1624360c8ed0d81 0x16a44d1c56711db 0x122c2d249ab8ada 0x26b613c822703c6) (w 0x1c944d7c89b120d 0x1c9c11987111363 0x26d642386bc9367 0xeda433c8670acd)) (q (w 0x26d61bb8567136a 0x80c13c81db044d 0x1c420edc2330e22 0x89a4dbc23312e6) (w 0x219c41d49b984fa 0x1ba24ddc5590b52 0x191417880570282 0x1c5c36382a90d0e)))) (q (q (q (w 0xf5416485a90ace 0xf141e5871f0e32 0x156429f85550aae 0x1ca422b871b0872) (w 0x26f613d870b04fa 0x5c1c384bf0795 0x25b24dfc7150312 0x62c4df89c18022)) (q (w 0x1ca422b871b0872 0x87c13d870b04fa 0x26f449b81650406 0x1c9413a81b5136e) (w 0xe2c119871103b6 0x26de1e6896283b7 0x115c38d81db0e32 0x1ca413d870b0872))) (q (q (w 0x252400b41db84fa 0x26fe1e283c90122 0x24124e1c2a30949 0x62400b84c18982) (w 0x26fc4a4845d0782 0x1ca21cdc71b0736 0x6221e0c7271376 0xf02482c94905ba)) (q (w 0x26cc134827d03b6 0x9410d41db8e4e 0x20dc38840238046 0x14c0ed87270466) (w 0x238c1c941db8326 0x77446443c18ace 0x23262ae89b483bb 0xe04471c0c50755)))))))) (q (q (q (q (q (q (q (w 0x16f400449b38aae 0x43403785e88b7b 0x118c1e449b58216 0x271602b82f4937f) (w 0x8aa0eec27503b9 0xb3c25b49c7830e 0x272e21585889393 0x12ca4e6c5070b41)) (q (w 0x23ac4bf49cf892a 0x251411049d186ee 0x274e23183c4928b 0x27560b882690459) (w 0x20da4e8c55d13a1 0x125425a49d79082 0x276e2b182cf13b3 0x80c39289af043d))) (q (q (w 0x9a44de89ba93bb 0x115c4dd49df906e 0x6d410e81650736 0x9ec13a89070e16) (w 0x20dc115889b04d2 0x163c10187250e2a 0x79c147439b93ba 0x62c4ef839a93bb)) (q (w 0xe6c1b387288737 0x26b4483828e8737 0x1c7a4d6c20304fa 0x87404a8167133e) (w 0x1c5c38c89bd128a 0x115c38d83d5079a 0x9e44dd870b036a 0x2774134827b04ea)))) (q (q (q (w 0x1b4c32d868f1362 0x15642d485670d7e 0x80c1cd89ad0e52 0x6540f382370e4a) (w 0x16821cdc13f03b6 0xae40b5468f8af2 0x152a4cfc2210756 0x20ac4d749ad8122)) (q (w 0x115c2b0898e9363 0xdbc412498f81b6 0x1fe44598949030e 0x71c0b3881d131e) (w 0x87c10e8095038a 0x80c0f380db12a2 0x9ec3b282690faa 0x277413c8275036a))) (q (q (w 0xa41b041c59056 0xf1c29f821f043a 0x80c11583d5120a 0x129c1a889a686c3) (w 0x1a1c31f869505ea 0x231432d86610da6 0x20744e082a90406 0x87c10e802902ce)) (q (w 0x8ac4158275036a 0x9e41b087e90406 0xdbe1c5818b13ba 0x1ad434a865f1251) (w 0xbc432286430d0e 0xaa4393899d0592 0x2312321c555103a 0xb244a482f1122a))))) (q (q (q (q (w 0x190c10d85fb0406 0x14fc2aa881d0552 0x9e41b087e906de 0x22ca1b0c18b13ba) (w 0xe0410f83c71292 0xd843fc8557079a 0x80c11581c5100e 0x20c44d887d50e4e)) (q (w 0x36c4a541c586ce 0x1fdc3b18977013e 0x241c3928745100a 0x442fe436184c2) (w 0x265c10f813901a2 0x226c1f1827b06c2 0x25cc4bc897b106e 0x62c10181c50aa2))) (q (q (w 0x4fc0ed81950332 0xaa40cb41c58736 0x1c7c167849513b6 0x65e26684d70e42) (w 0x8a20edc6c30d39 0x2ac4bf43618412 0x6ac0d8826686df 0x99e2a285a08363)) (q (w 0xeaa1cdc3770cd1 0x9ec11645fd804e 0x186612986188c87 0x1da2f5c6350bd5) (w 0x15b42c946458c2e 0x1c4411b87ae8cc3 0x8cc11887268cd3 0x25da334c6690d3b)))) (q (q (q (w 0x3b42ef86d30cb6 0x1d3c398892d01b6 0x14c0cc812f0272 0x1c444c187a1038a) (w 0x196e0e2813f0cd2 0x16cc4b382c9078d 0x66427084cd0f52 0xf5c4c187a100a6)) (q (w 0x11c0c44053838a 0x15340294199878e 0x196c3d189910a7e 0x71409f86690e22) (w 0x64c0c8819680a7 0x260c38c84e10e2e 0x14c11881c50cd2 0x264c48b4191827e))) (q (q (w 0x1c841548495072e 0x1c2427084cd0e2e 0x25ec2a6871f0272 0x260c38c81910e36) (w 0x14c1188193032a 0x14e0e2813f0cd2 0x15e20c8c55d1185 0x64e2d285a30a32)) (q (w 0xacc17f890f0c71 0x65e22b883a832b 0x15ea0e2c04312c9 0x13cc28f439789ee) (w 0xb9614e82e48a3f 0xb1a24cc2a10931 0xa6c16142c78536 0xb1614d82c48587)))))) (q (q (q (q (q (w 0xd2a2bdc3d510ad 0x154449b434b89e6 0x18e614d89348b67 0x26ca32dc5511221) (w 0x13a428046b587a6 0x5e60a381788a03 0xaca100c1490401 0xa5416c42b38526)) (q (w 0x56e0a2815a85b3 0x143a289c4eb0a25 0x13ac288450f89d6 0x125e27684968a23) (w 0x20ca361c55711c5 0x158c41a47d58ac6 0x20d606d896e9067 0x65a42bc5591355))) (q (q (w 0x14f412241978ac2 0xcf6229833c848b 0x257a459c42512c1 0x16ec00448c389d6) (w 0x262da80088b77 0x23a010c5c10041 0x180c0d4408f8ba6 0x6a630281a88b6b)) (q (w 0x8020ecc60d03b1 0x184410045c18c1e 0x80630982008ba7 0x90a301c6230485) (w 0x189c12146058c4a 0x183632382fe8487 0xbfa307c64905fd 0x193c17f46118c9a)))) (q (q (q (w 0xc96328832485ff 0x10121a1c6530685 0x19cc20246138ce2 0x101633a84048c47) (w 0x14ea24bc68b092d 0x1b7c047453b8d72 0x180e36f8602811f 0x184a1a1c6df0685)) (q (w 0x1b4c01046138dbe 0x188e36986228043 0xc9229dc6d30a75 0x1a1c20243258d0e) (w 0x179e31a85e6880b 0x7622e8c6350ba1 0x18d412141d98c6a 0x16d636585b48487))) (q (q (w 0x173a306c6cb0c19 0x1b3400445cf8d9a 0x6a636681a88013 0x175a307c6cd0c1d) (w 0x1aec2f645d78d76 0x17ce35d85f28bdb 0x17ba312c6bb0c75 0x1abc35645ef8d5e)) (q (w 0x16ee33d85ba8c4f 0x18c2308c67b0c21 0x18cc2fc46318c66 0x176631985d88bf3) (w 0x1882315c6330c55 0x18cc10046218c66 0x18ce3e880168403 0x5a184c309002d))))) (q (q (q (q (w 0xa6c00b429f853e 0x18d63b680168537 0x5a31dc7cf002d 0xa7400b42918522) (w 0xa861508016853b 0x5a181c303002d 0x1e1400b430f861e 0x19263e280168c8f)) (q (w 0x5a326c7b5002d 0x1f6400b464f8f72 0x194e3de80168ca3 0x5a338c7c9002d) (w 0x1f0400b46738e2a 0x19ee3ce80168ceb 0x5a343c6f5002d 0x5418940178e6a))) (q (q (w 0x3e0078312802b 0x265a009c0130625 0x52c24b43138aa2 0x1a2e499822c892f) (w 0x232a19ec5610679 0x20ac0078013002a 0x58c10382208d5b 0x1ae642082288d5f)) (q (w 0x1aee3cf82cf0f51 0xed41bf82d10b6d 0xaa43f546cb876e 0x58411046cd903e) (w 0x23a40bf829e8da7 0x1bd61b284928dbf 0x1796158806d0bc9 0x161238ac2a30759)))) (q (q (q (w 0x211442484a30a5e 0xdec1bc89008e6b 0x1e1604f83988edb 0x1e76210809f11a5) (w 0x100a3dac93d05e9 0x21141cc838f012a 0xf442b44403910e 0x5dc48147b98a9e)) (q (w 0x2d432747bd82ea 0x81c1c380928f83 0x1f2643a84808f8b 0x80c3e7c27b0451) (w 0xe3a3ecc7650fa3 0x10f424048c58826 0x9ca209c41311c7 0x1d9a0d1c2710346))) (q (q (w 0xe4a138c27b04fa 0x19f444388551086 0x1ab2139c4810cfe 0x12742e5490188d6) (w 0x238e20b88e29207 0x241602c82a905e9 0x20bc00780130ca1 0x24461358594921f)) (q (w 0x169a314c62904ad 0x13bc2c2491584fa 0x93c2b885889253 0x21662ab88589267) (w 0x24d614b8293071d 0x252e2c985070a49 0xd7432ac60d0ca9 0xe041e783c486bb))))))) (q (q (q (q (q (q (w 0x257e27684a292a3 0x9f4147825f0325 0x24a6274892892cb 0x259e27d82af1239) (w 0x1b124b7c03d0969 0xcfc258498f9326 0xec4b749918672 0x265e24a84a092df)) (q (w 0x16424cec27d051d 0x16924d3c4ef09d6 0x12544b749ab8a2a 0x26ce2ad89d89363) (w 0x16424dec05905e5 0x27062238485066a 0xa6a4afc4e912bd 0xd6c17a49d9805a))) (q (q (w 0x277e2ad89ce93bb 0xeb24f0c9270d8d 0x12824f1c3810196 0x10d24f2c4e909da) (w 0x1b124f3c3ab0652 0x5414e46c58d3e 0x1844353850093d3 0x27ae35985108d4f)) (q (w 0x9f44b281f30325 0x3c009865292cb 0xa3a4f6c805002a 0x23e417a49ef84f2) (w 0x267a4f8c48511f3 0x81c05c899f928a 0xf1a4f9c8590aae 0x23ec24349f585be)))) (q (q (q (w 0x27e61bc838e93ef 0x165e2cc85270b2d 0x1a3a2ccc8410325 0x1a3e0f981ef1082) (w 0x231a4fdc2ad05e1 0x155c4fec2610196 0x92c134828e93ff 0xe041e883c49403)) (q (w 0xeac19482c29407 0x3405c8a058752 0x281e3e4883a801b 0x154449b831302d5) (w 0x282e15182f09413 0x16ac506c56d1215 0x16742a54a0f8896 0x13341de8499106e))) (q (q (w 0x284610185510ad2 0x13dc27a83bd0a95 0x80c2a88a110ad2 0x284600989d8877b) (w 0x284e210809f04e5 0x243a462c3791189 0xea2487c82f002a 0x20ea50ac38107a2)) (q (w 0x107c2404a1790aa 0x286e20f82729433 0x6d250ec261051d 0x27c250fc1f303de) (w 0x167c41749f186b6 0x1be2510c4f309ee 0x15141104a2386b6 0x289e16483ca944b))))) (q (q (q (q (w 0x11fa514c2e3078d 0x23e423e4a2b8cfe 0x100c125826491f3 0x32c0668016945b) (w 0x19f41348a16945f 0xb6c16f89e8942f 0x28c605c829c93d3 0x28ba519c38110b1)) (q (w 0x13d424c4a2f8172 0x28d605c83aa8933 0x28de24088890725 0x164251cc24b1215) (w 0x164243ac48110ea 0x14642d04a3b8ada 0x277602a89dc947b 0xa9e15384fb0941))) (q (q (w 0x121251fc9350f6d 0xabc41f49919322 0x20fe424888709f6 0x290619a83310961) (w 0x1aac28949919322 0xa4c17687b29487 0x11242424a45852a 0x291e0bd82268893)) (q (w 0xe620ddc1bb02b5 0x268a524c2b10146 0x159a4d1c52b0a62 0x1a042938a4b91c2) (w 0x15a2526c4811216 0x1a143634a4f87be 0x267a529c48114a3 0xd6c242499f90b2)))) (q (q (q (w 0x295e0b8822c94ab 0xf0252cc54f0755 0xb744cd4a5b86ee 0x297e266879094bb) (w 0x23642b386d911e1 0x15a2478c8870d7e 0x14543474a6187e2 0x118402082e494c7)) (q (w 0x15a2532c3c5078e 0x299e1f8854d8a9a 0x85a534c2a30d85 0x212c2414a6b8b92) (w 0x8ac01f80f48907 0x120443983b69097 0x29b6270878690e7 0x23842b385271165))) (q (q (w 0x1e2a537c4810d02 0x29c621c8445078a 0x29c4537c42514dd 0x4a43a681330e5e) (w 0x29d6212848094e7 0x11142b386c70d0a 0x29cc1c0878b0aba 0x1cbc094874d0b5e)) (q (w 0x15241144a738266 0x112c2b688b294ef 0x15b448486e094f3 0x242621282531076) (w 0x1e344c08a730f2d 0x29442b34a73827e 0xdbc29888b294f7 0x242a53ec1330e5e)))))) (q (q (q (q (q (w 0x221c1b782530a62 0x29fe20f84810cfe 0x19fc53ec88714f9 0x29c2540c41f0902) (w 0x1cbc3a6836f06ea 0x60a541c1330252 0x1e2c5388897099e 0x10e4094874d088a)) (q (w 0x19fc243835b0f0e 0x107c5408a83110e 0x29cc3c4813f0f1a 0x78c26181888307) (w 0x4ec37744c3808e 0x1e342d781831503 0x25643cb4183827e 0x9ca0c1c18312b3))) (q (q (w 0x16ac20f890b0422 0x9a453987890ada 0x1e3413d874d0896 0x60c13e8799027e) (w 0x29ce47483c68307 0xf14541c34905c9 0x25e42d78796950b 0x2a2653d894c950f)) (q (w 0x60c545c3670f01 0x2a3e094874c951b 0x253c41d4a918896 0x2a444a6867d10aa) (w 0x2a343cc8559150e 0x1e04099872f0f12 0x2a1e09f878d0306 0x1e0454389790f2d)))) (q (q (q (w 0x3144634a878306 0x1e045438a8d8aae 0x212c4ec4a938306 0xe9c2a483830442) (w 0x14c4439486990d2 0x16bc5264a959216 0x29c454cc24b152f 0x1e5c1c086b70e9a)) (q (w 0x1e0454385570ad2 0x1ade09f878d0306 0x4fc3c6844512ad 0x1e2c52681830f02) (w 0x15a43cb85af0d6e 0x60c3c08a870aae 0x1ade125813f0f1a 0x255e2b6844b1215))) (q (q (w 0x49c377835b090d 0x1b6434289570e9a 0x1adc3cc856d0b12 0x15a43cb85af0496) (w 0x60c3c08a870aae 0x21a235bc13f0f1a 0x2a1c2ab80c50822 0x2a4a434c1830f02)) (q (w 0x3d235bc8690d6e 0x27cc323886980ba 0x1e0454380c510b2 0x216635b87870306) (w 0x21a4323802501e9 0x21642a483830442 0x3142ab86b70f0e 0x60e0c18781150e))))) (q (q (q (q (w 0x60c1f4841f0f11 0xaca35bc13f0f1a 0x5aa159c5b10c6e 0x21661108637928a) (w 0xe3c1c9801f0011 0x19fc11c88870c3a 0x21cc24080df01c2 0x1da4094874d088a)) (q (w 0x1e241bb80e50f06 0xf743c5855d07d2 0xfcc3cb85af041a 0x1adc09f878d0306) (w 0x1ade2228a8e8473 0x21a61ee878b0f1a 0x1cbc33f88871241 0x1e3443481330902))) (q (q (w 0x1e241ee878b06ee 0x16bc20f878107d2 0xfcc3c487970472 0x60c09f878d07d2) (w 0x21a61c987888473 0x1f5235bc6b70f15 0x1e444abc2a9130e 0x135c266841f0f1e)) (q (w 0xd6c540498786ee 0x1e2435b898693e7 0x1ade1ef83eb0f16 0x1e5c2d78a7b0909) (w 0x1e2c2ae89f30d6e 0x8e43c386b70f2e 0x261e09f878d0306 0x1f524f9c557043d)))) (q (q (q (w 0x23940b8896992d2 0x9a435e822d108e 0xb3c2ae89bb0ace 0x287c51c828e94e3) (w 0x26ea51cc2290412 0x29f435f4a8184d2 0x2a0441b87810ace 0x1e5c1e987890b5e)) (q (w 0x92c5264a7d8d6e 0x82450f841f051e 0x16bc3ca827d0452 0x1e642ac8a7c949b) (w 0x261c1e98789149a 0x8e43c386b70f2e 0x60e09f878d0306 0x8a211cc24b10ad))) (q (q (w 0x9f42d186b78a8a 0x10e45488799130f 0x60e09f878d0306 0x1292526c0ab0735) (w 0x221c42283950426 0x2a1e35e856694fb 0x20ea529ca530acd 0x7944294a918ac2)) (q (w 0x214e1c083c683cb 0x191e06680b90c8d 0x1e2c33e88e513b5 0x50c1ad847308fe) (w 0xfc02180870dde 0x109411681710312 0x96c0da872f0392 0x287c28c8521051e))))))))) (q (q (q (q (q (q (q (q (w 0x151410485a10b46 0x13843c787871176 0x9f423c879509ae 0x1c3c3c082350f2e) (w 0x1492021c7910306 0x1ee43c54a9386a2 0x1e1615487849537 0x1e0254ec2cf0769)) (q (w 0x60c387823513fe 0x99e13389b8953f 0x10a0c2c1850a36 0x2a2a021c367099a) (w 0x1c3c0218797046a 0x2a6c3c440438306 0x1e2454f872e9517 0x120254dc41f084a))) (q (q (w 0x9a45034a9f9232 0x156454d8a529543 0x1e5c02187990b5a 0x6a430e823a9537) (w 0x1da443a883b03ae 0x19f442a85650f26 0x242c42781bd0902 0x2a6c02187990ada)) (q (w 0x25fc3dc87889547 0x15843c588c7012a 0x221c1278aa30a56 0x242c12584810cfe) (w 0x154402187990ada 0x21a2552ca9b0f02 0x14ac46389fd012a 0x20ec11e8aa290d3)))) (q (q (q (w 0x1544552872f10d2 0x19fc4438a9b0f02 0x92c240867d10aa 0x10c3cc856d1216) (w 0x15b43ca8a3890d3 0x27f602187991542 0x14ac2b083931515 0x242c434821113fa)) (q (w 0x120433f88871536 0x84602187990ada 0xf9c3c38a5713b5 0x210c1bb82690f12) (w 0x21a43ea8a6c90d3 0x21a602187991536 0x21a24fec2790369 0x21a642388e510aa))) (q (q (w 0x21a4377867d14a9 0x13343c88569026e 0x1e2c212872f1536 0x107c3c4854f0f72) (w 0xd0a108c2111536 0x21f4258433d867a 0x135c3c74343876a 0x84654d82110ddf)) (q (w 0x8443c384e11535 0x17b62f6864a8423 0x19b417980e90769 0x16ac1084869924e) (w 0xe6a021c0430f32 0x151445d42118ac2 0x168c0f285789473 0x62252bc8410b4a))))) (q (q (q (q (w 0xaa446844bd897a 0x7bc14748d1892a 0x112c3e8874c9517 0x168c4ae4a9b8f32) (w 0x15142a480470796 0x2a8621c8229045a 0x9ec3cc844b0e99 0x12f44dc4aa384fa)) (q (w 0x168c2d2854503ca 0x48409280fe897b 0xb940f0830b154b 0xf1425f83db0312) (w 0x1524104820b0796 0x112c3a68229045a 0x2a8425e879912ba 0x78602184391546))) (q (q (w 0x8d43c089651535 0x10c21c81e10f2e 0x252a021c1830e1e 0xdb411482690516) (w 0x1e142c2878709f2 0x1af4443884910aa 0x15543c785410d7e 0x1e2409c872f0856)) (q (w 0x15b42ac85a90aae 0x10c3c689a90f32 0x1c3c2a887970a7a 0x16a42ac85670306) (w 0x1e5c29e89a90f32 0x786021878d0aa2 0x10e422b89650f31 0x1e2c2ae80db0736)))) (q (q (q (w 0x1d34215809f03c2 0x1e3409c812f0e5e 0x1e5c2ab87890086 0x7860c1870f0aa2) (w 0x25c21edc795135d 0x25e225ec84711ca 0x71c4d2494b87c6 0x9d41458189036a)) (q (w 0x80c41b889b0456 0x7841ed8491126e 0x1246021878d0f2a 0x257606d84570735) (w 0x4424849718f16 0x10c3c6813901a2 0x60c46382031286 0x1302248c3db03c2))) (q (q (w 0x8ac1e2818908ba 0x10ac4b880111336 0x1e340c1870f0f2a 0x34404887990086) (w 0x9ec3a681390e5e 0x254101894304f2 0x60c1ed81e1118e 0x25e43cb85590f12)) (q (w 0x1e6424880430f1a 0x24da048c83706ce 0x18f417941dd83ba 0xe044a483c28923) (w 0x10e422b878b079a 0x27d2260c0430f1a 0x13044dd49718702 0x231c323894b0f2e)))))) (q (q (q (q (q (w 0xf6c0f082690406 0x1d3404883670f32 0x20dc021878d025e 0x3e44618a5e8123) (w 0x166c2c5832301f6 0x215436c810d0216 0x198c32c88d90bce 0x1da421582530f0a)) (q (w 0x7862b680a50f06 0x1e240f081390e5d 0x1e5c021878d1306 0x9f43cc8269046a) (w 0x6d40db827b0e9a 0x1e0413c879504ea 0x29b40c1870f0122 0x2443c082350f2e))) (q (q (w 0x1e5c37781830e1e 0x1c3c0488781046a 0x14fc1e241e18306 0x115c3c583d712f6) (w 0x10c3c681e10872 0x9f43cc82350f2e 0x2443c0827b0e9a 0x297a0f0c1830e1e)) (q (w 0x9f43cc81e10abe 0x60c38782350f2e 0x25620f0c0910f02 0x1c3c0488781046a) (w 0xee20f0c1e10306 0x18fc33382f101d2 0x12542b182cf14fa 0x13343c787910552)))) (q (q (q (w 0xddc1f6878709ae 0x260c3c483d70f16 0x8d43cb80430f1a 0x60c38780910f02) (w 0x10ac3c2404383c2 0x3a615483988123 0x10ec0c1c37d10e5 0x4e439941e1882a)) (q (w 0xf6e20f842b0f7e 0x159a1f6c1810455 0x23ac1c744c18d7e 0xa4c14b83db0b37) (w 0xe9401583a887b7 0x7d60fa86f28c8f 0x135627384d505c9 0x2762377c41f1269))) (q (q (w 0x1d3610d821f040e 0x1e3e04f84210731 0x86a2e6c5cd00e5 0x2784178479182c6) (w 0x145c23385a492b3 0x540078290934b 0x27661ad87b4935f 0x27862b2813f07e9)) (q (w 0x28fa52fc06901e9 0x4cc3df87330842 0xeaa51fc7b7027e 0x26cc3e34a6d8572) (w 0xa64149891694fb 0x2a8426b87c29543 0xa5c1c7865f1326 0xd241e34aa38526))))) (q (q (q (q (w 0xca41d54aa7878a 0x279c1d44aa98752 0x2aae28b85a493cf 0x29b2556c551043d) (w 0x150c1e24a6d8aa6 0x31415c83a6955f 0x1f1605887c49563 0x1f363e68013135d)) (q (w 0x159a4d7c38314d9 0x2ace149829512b2 0xa421c2c3850789 0xbea55ac0c30166) (w 0x2ade1e4805d068e 0x2ae602d80630521 0x2ac255dc4450901 0xf4c45c4ab187d2))) (q (q (w 0x221c37748b9818a 0x2afe2d78a6e957b 0x1ccc21c84310f7e 0x2fc1e2879b074a) (w 0xe0435a85530756 0x221c47983949583 0x1bcc1ad82ec91e7 0xe5432f813b128e)) (q (w 0xa5c14a80f5012a 0x1e0a561c7b70526 0x1e6c10582331572 0x1aba55cc8370452) (w 0x8aa357c5550162 0x11143a84ac58416 0x8cc3c14ac78f7e 0x26be05989ae9593)))) (q (q (q (w 0x23ca49ec93d1489 0x159c55986bf0092 0x1f32479c293052e 0xf1c1e284070692) (w 0x2b061c08ac1074a 0x2b2e2d780530f7d 0x1e0c3e3855b11e6 0x2b043db84db098e)) (q (w 0x1eca479c4d70fa6 0xeca479c8f309b2 0x211c09e8127158e 0x159c02b86bd0de6) (w 0x157414b82951566 0x136c3c18acb0f06 0x135c3e984d90f66 0x1e0a09ec8f30f76))) (q (q (w 0x15543cd823309b6 0x4f626b87d3027a 0x1f1a479c4c70f8d 0xf7c3dd85630992) (w 0x8cc3cd4ab3827a 0x1f4c2ad88f29583 0x221c51f4ab39566 0x2b3609f87be958f)) (q (w 0xf644f04acf8b5e 0x1afc44386ef0f7e 0xb9c1c58acf0ace 0x2b464238a8693c3) (w 0x12c4569c1d50a25 0x189c35e88e5096a 0x111407185db0ace 0xa5456883b90766))))))) (q (q (q (q (q (q (w 0x1c002829705fa 0x244a002c0e50532 0x1eec2d7800515a2 0x1edc1f283d30f7e) (w 0x1614b829513c2 0xa1444285450b45 0x10e42228751000f 0xa5448983b30fae)) (q (w 0x2b1c33340e3852e 0xfa43df87bb01c6 0x143d983ef07ba 0x131c3e38ab3027a) (w 0x1426b87d2800b 0x5c40c08a7c800b 0x1d4428a886e81c7 0x10e422184450fae))) (q (q (w 0xa162d78566827b 0xecc42382fd8d7a 0xa5c14a87c7027a 0x22043a8413d8aba) (w 0xfbe3eb844502e2 0x239448983b31366 0x157414b8295108e 0x4f62ae813d05fa)) (q (w 0xbf62a783eb0ad1 0x196417e86ef0f6d 0x83e107853a8bb7 0x189e29d81fd0451) (w 0x244c1d983ef0969 0xa542ed884711ca 0xfbe2b18299052e 0x1f4c1f784cd0f8d)))) (q (q (q (w 0x1600287c3027a 0x16bc53784330e65 0x1e6c1d384070f9a 0xf1c1a484390d6a) (w 0x1eec1e98381078a 0x9f423b4433800a 0x8b41d2811f080e 0x2ad44a480470a82)) (q (w 0xf141e383490866 0x1eec23c83d30702 0x9f4116411f800a 0x1f1c2edc1810867) (w 0x159c2ac855b0fae 0x9f455c8ac28f9b 0x1f5c3e382dd0f66 0x16bc2b385590ab6))) (q (q (w 0xf1c51f88870d7e 0x220655e87b690df 0x159c2ac827d0fad 0x244e2d788810d7e) (w 0x21be43785490452 0x1afa4f0c6c50acd 0x16bc56487cd1102 0x1f3648988370f36)) (q (w 0x1084399411f823e 0x1e0c07a8aa30176 0xb9426a829105f2 0xf1c1a484bf008e) (w 0x1524105879b078a 0xf7c1168229106e 0x1e0c20f8aa285f3 0x139c0c4488189c6))))) (q (q (q (q (w 0xd244a484bf05ca 0xf7c29f83c5078e 0x1f4c17c81df044a 0x15a400287bb023e) (w 0x47c3e987b707be 0x1e6a17cc0050f76 0xbe411582031102 0xbe608f87d30f6e)) (q (w 0x1eec08f87b90fa5 0x1656682f9000a 0x47e13e8a7713a5 0xbe606285570441) (w 0x2206013802b01e9 0x244e01f804114e5 0x38a51fc30508ed 0x29bc39940e3852a))) (q (q (w 0x29be06280bf0f36 0x19c3d989f10de5 0x29bc07a804900d2 0xf4c1c083c50872) (w 0x4fc3df813d0f76 0x27c614984e30fa6 0x1efc537c13d0f75 0x1aa1f2c3e507a6)) (q (w 0x3d448982f70276 0x3145604a739102 0x144f8878314e6 0x1eec1f28381078e) (w 0xbf43df87d3027a 0x2b3c3e9413d827e 0x4f609e83e585fa 0x1bcc212835b1279)))) (q (q (q (w 0x4cc09d87bf0e66 0x1415c87b3027e 0x4f61f2813d0f86 0xae6440854d0589) (w 0x1efa1f2c13d000a 0x23641f283f10dde 0x1e0a2a6c13d0f6e 0xfbc55087c709a2)) (q (w 0x18e4015865b0f36 0x4f400287c3058a 0xfbe2a6869509ae 0xfbc3df83f107c9) (w 0x1eec1ef82b887cb 0x138409e800507ca 0x80c2aa82208573 0xfbe565856687cb))) (q (q (w 0x4f41f78ac70d7d 0x23cc15c87d30ab6 0x1efa1f7c4db0f06 0xb1444083d90f9a) (w 0xfbc09e800505ce 0xae43e9855d0f76 0x21bc4df87be8a9b 0x15343d983dd05ba)) (q (w 0x156c3dd87d70f8e 0x1f4c09e855d0ab2 0xf74437454d8572 0x29bc15c87d3027a) (w 0xfbc3e182b90fa6 0xd6c0fa46f3959a 0x249c0718a45033e 0x1ecc35e86c711ca)))))) (q (q (q (q (q (w 0x15341198783050a 0x1f0c15c87d30c72 0xfbc37982c5004e 0x4fc3df8005027a) (w 0x107c2d788f081c7 0x1e6c10d824b0dde 0xac09f87bf01c6 0xfbc37982c50c72)) (q (w 0x1edc00282b90fa6 0x5c425c4005827a 0x4f60b183e481c7 0x14540fac6b70b41) (w 0x3c00a864e850b 0x193a15cc7f70026 0x227a162c0b10182 0x63c17843e583da))) (q (q (w 0x213a0c7c9db059e 0xfbe2d5841f0ada 0x5e22a6c5ab1431 0x18e625884b503aa) (w 0x1ade20f856d10e9 0x19ca132c41f04c9 0x1c940078013002a 0xe0c05c85be8ddf)) (q (w 0x15b412988ee8b7f 0x1e0e12885888de7 0xed23ddc4311129 0x1f3616789db10fa) (w 0x26b2427c181044d 0x6d431a8499048e 0x1dec0ae817f0302 0x291a123c5510406)))) (q (q (q (w 0x1dec483486f84f2 0x58c12348819136 0x22562258480848f 0x129425a82e90909) (w 0x1b9442281db0d0a 0x112c2ca86e10dc6 0x157c0a58145028e 0x1dd44a5896c913f)) (q (w 0x6243b78011113e 0x39426684e10ef2 0xc4c115824704d2 0x15b413d874b043e) (w 0x59c3bb83670efe 0x87444d8275036a 0x22042a888370406 0x14c3ba477b8ef6))) (q (q (w 0xd9c3bf877b0b56 0x87c10e82470ed2 0x226c11588810626 0x91e2a88203106e) (w 0x16ac3bdc3670efd 0x15442b483f10eea 0x199a440c2470e1a 0x1ddc3ea82a9145a)) (q (w 0x107c26684d70ef2 0x1dcc3b7844506ee 0xbf452783f30ee2 0x1d2c44085510ad2) (w 0x2206123870d12aa 0x51c2b182cf0969 0x29843ba489f8296 0x91c38685511102))))) (q (q (q (q (w 0x1dc41f586c29103 0x12941ba82a30552 0x5140a488450a76 0x293c3b948ef8296) (w 0x1dbc477869b113e 0x154426b84e10eee 0x157c2b682470e1a 0x1334440877f0ef2)) (q (w 0x1dc453484a4848f 0x267a440c3770eee 0x1dc42728557018a 0x110c53883770ede) (w 0x1afc29d83750406 0x52c2b685a90ace 0x524123877d0ab2 0x23bc1e3877291df))) (q (q (w 0x23940a384b50592 0x1afc29d83750d7a 0x52c2b685a90ace 0x524123877d0ab2) (w 0x131c440877291df 0xdd447787790c2e 0x159c35f88450a76 0x80c0a581450292)) (q (w 0x91c3be85a90ab2 0xddc3b948818ada 0x1394267877100ee 0x1ddc25282a30d86) (w 0x2114101814509b2 0x159c35f853b06ea 0x15640a5856d0b52 0x23be0a482470efa)))) (q (q (q (w 0xa8c15486c30ee1 0x23ce0a58145094a 0x24f617c84a90d85 0x8ac0bf846105c9) (w 0x185c03b83c5078e 0x24f43b883770ee6 0x23bc3b788f30eee 0x1afc422853b06ea)) (q (w 0x52444087750ace 0x16a42ac82030296 0x185e2b682470efa 0x131c26d89490311) (w 0x9a44dd84390796 0x1dcc41b889b0456 0x14ec1ba820306ee 0x15b42d485670d7e))) (q (q (w 0x91c3be85590296 0x104442b48818292 0x12a4477c24b075a 0x1dc406282f9043e) (w 0xdd410185551102 0x16a42b386bf0a76 0x1df42ac814b0ada 0x87a440c149048e)) (q (w 0x23be2ab80c511de 0xaa43b983dd0edd 0xa8c477877106ee 0xdd44408777094a) (w 0x159c35f88450a76 0x52c0a281490c2e 0x1df42d485590406 0x1da230bc56d048e)))))))) (q (q (q (q (q (q (q (w 0x1da2440c23709b6 0xaa43b784e5046e 0x21144408777094a 0x52c0a285670d7e) (w 0x23be3be85a90ab2 0x1b4e2ab80cd0da5 0x2e444d8245043d 0x18d2122c5570406)) (q (w 0x152c36982451156 0xdd43b484d10932 0x1afc440853b046e 0x23bc3b885570ace) (w 0x16a42b686170e1a 0x80c0a581490ab2 0x28ca122c2470efa 0xaa42524247879e))) (q (q (w 0x52e0a581450c2f 0x235a122c2450ef5 0x112c4dd477b84f2 0x223e44783b69103) (w 0x29b2477c5490441 0xbb2479c381079e 0x1544527493d8642 0x141c21c85a49297)) (q (w 0x15b4221859092db 0xebe20f83ae933f 0x13061548a2d0981 0x1dd24d6c2e908f9) (w 0x227a4dfc13f0b5e 0x8d43be489f93c2 0x27c611a870c93c3 0x1dac17e82310e19)))) (q (q (q (w 0x28b62718769048a 0x1de444f84e50edd 0x1da438684d1137e 0x9143b58233046a) (w 0x227e3b88a2d0efa 0x1dd43a58a790e59 0x1dac09f81290266 0x13343bc4a2d848a)) (q (w 0x914118876a9467 0x276c473814a948b 0x13343b787770ef2 0x51e0a384e109ae) (w 0x1d2c396844514fd 0x4fc09481330eea 0x227c122876b137e 0x2ac21585c48297))) (q (q (w 0x1dac0a2814904a6 0x51c44f4145848a 0x5260a5877d028f 0x524386814713c1) (w 0xa3a0a3c2450ed6 0x158c51941498496 0x51e0a3855d0efa 0x293c29f854100ed)) (q (w 0x1c342e2c3df0297 0x51c3b984cd148a 0x22323a5c4e30ed2 0x28b4386476987ba) (w 0x16a4122876b046a 0x279a386c74b0efa 0x11ac02386350186 0xf141e385410416))))) (q (q (q (q (w 0xe0413e822d0452 0x1dc40a3877307a6 0x4fc099872d028a 0x1df44df870d0efe) (w 0x1d2c3be89f10e96 0x1c4a0a2c2450ed6 0xa6424b4005800a 0x9162a78a14828f)) (q (w 0x26ba14cc0c50589 0x155c45c42c587d2 0x18d61ee8a5c892f 0x12386c55713c5) (w 0x155c0064713846a 0x1cb6213883e801b 0x267a3a5c5ab14f1 0x157452d476b8b56))) (q (q (w 0xe6e2ae839a8edf 0x179225ec5630979 0x16ac48445e58152 0x1dce2b0888e8ee3) (w 0x1bca006c3830019 0x15843b546f38b56 0x1dd621389668ed7 0x29c20c2c2830309)) (q (w 0x16ac50d47778b5e 0x1df624a89168ef3 0x1c5a3bfc0151421 0xe3a37bc6f711fe) (w 0xddc154883f930a 0xace0a282b2911f 0x251c4c9818f0949 0x24ac32c865f11ca)))) (q (q (q (w 0xee244fc49506ee 0x158c167837f01ae 0x15742b188249173 0x23fe16784b091cf) (w 0xdd438a4909892a 0x1af442383b305da 0x124a38ac6c7124e 0xf021f0c36d07c2)) (q (w 0xeda1e0c5350a52 0xd2446a452981ae 0x121a46ac3c7078a 0x12d248bc56714a2) (w 0xf2c1e08439135a 0x23942b282e707ea 0xe6436386850d7a 0x259e2b386bf110e))) (q (q (w 0x267e2b182cf0771 0xe3a4d6c0cd1461 0x212444384271262 0x16c42ea80ae935f) (w 0x18dc17c45b1828a 0x1b4a2eac0c50aae 0x109450746378406 0x26fe1ad89168da7)) (q (w 0x241c1f281e3033d 0x10d41d649e189e6 0x278e181830f0536 0x20224f8c2c30759) (w 0x1d9a508c44b088a 0x284650887590886 0x20ac50ac425152d 0x28440be89070e8a)))))) (q (q (q (q (q (w 0xa2414685a1033e 0x278c02d89e10252 0x58c11085450a92 0x18dc06285570d5e) (w 0x96412583eb07a6 0xa242d046af84c2 0x20ac2128857105e 0xfac27b84f30e8a)) (q (w 0x8b24f0c2610496 0x155c36f89e302fa 0x18dc4f0890704c2 0x27c236fc0c50512) (w 0x16fc07e83050812 0x155c09486df0706 0x9641f48637018a 0x155c46386af04c2))) (q (q (w 0x5f40cf45bf818a 0x2a343bd890682fb 0x3d22dfc5bf1022 0x1abe2df80c500b6) (w 0x16c1f2817d0369 0x81c4f389e30622 0x97c12c82610a92 0x3142ab821b0442)) (q (w 0x278a0bec5bf0c6e 0x139416143e5853e 0x87c2a48aa90756 0x16fc31b80c50aae) (w 0x1cea36fc17d02c6 0x139400649e1942a 0x1b7c13086af07ca 0x18dc2df817d02c6)))) (q (q (q (w 0xfb20bec0c50aae 0x5434343e58a82 0x16fe3818013001e 0x1dca357c1811371) (w 0xeda36fc0db08ae 0x229a4f1c0db089e 0x27c60a2844d08a6 0x285624283190901)) (q (w 0x26d22f4c1450bd1 0x51446149b5828a 0x1ef60a287bc9187 0x1db2004c1450011) (w 0x5142de476d828a 0x16de0a285b68b7b 0x18222ddc1450b75 0x5143054609828a))) (q (q (w 0x181e0a286068c17 0x6a22dac1450b69 0x51436541a9828a 0x5160a288a68d97) (w 0x512453c40708e9 0x14b42994a1b86a6 0x1c9c1e988068a5b 0xf441f5871a8a67)) (q (w 0xf7c38c43eb8a66 0x138c02145338fda 0x28c62038476945b 0x14ca519c5bb0c11) (w 0x19d2299c56507d6 0x204400a800f0026 0x291e2de82fe948b 0x43a528c3870789))))) (q (q (q (q (w 0x19a4021410f8236 0x15642ad88268237 0x183433b842c94b7 0x19de04585b0885b) (w 0x2976220843b0c95 0x8b435c817b123d 0x29861528a46923f 0xaec06183e9074d)) (q (w 0x115c06d83b68577 0x8cc3ca4a698ac2 0x29be13e882e94db 0xb62538c0531021) (w 0x1dba539c64b0c4a 0xa0423a4a798b5e 0x16ac41d42819442 0x29f6119882a9443))) (q (q (w 0x1e52546c2370ddd 0x8d43d64aa1846e 0x20ec22888c29547 0x107c48b4ab38b26) (w 0x156c3fb8ab58b5e 0xc1c1868a4506b6 0x109448b4ab98622 0x1eb44ff87450b5e)) (q (w 0x2ae4415835b0466 0xc441868307148a 0x1f9c029882b0ab6 0x7ec2df879509b2) (w 0x135c1838311061a 0xa2c2d04a459036 0x29d255cc4f709e6 0x4cc3b187450896)))) (q (q (q (w 0x159c36386850252 0x2ae441785ad0abe 0x2af641b87ac9573 0xc443ca8ab91519) (w 0x1e545388307061a 0x29dc0cc822c94e3 0x6cc118872507be 0x29c44158abd0f2a)) (q (w 0xc44186830713da 0x20da0ccc4ad0516 0x29b43d641b38516 0x2652538c1b314db) (w 0x276c2df86a300ae 0xc1c0f3869903f6 0x1e545228311061a 0x20ac11681710332))) (q (q (w 0x1eb40a9828b14e2 0x66652287950366 0x152a0f3c139086d 0x80c27a84f70702) (w 0x7dc0cc44378aae 0x66426688228333 0x15b42d485848333 0x1a6630589ea8b7f)) (q (w 0x26563ca82331579 0x29f2319c8c10c65 0x6660fb87950332 0x6660cc81b30f59) (w 0x3d20d9c0530085 0x80c2ea48c18166 0x23a647483c48bab 0x128a4e1c9c30759))))))) (q (q (q (q (q (q (w 0x5124f5c1b9037a 0xaa43be4a4583ae 0x25a616789688efb 0x29c62b784190b09) (w 0xf1a53ec047078d 0x23944b44a8d85ca 0x11c1724969908e 0x2af62b685869573)) (q (w 0x17de31c85bb0bed 0x76c3ea853511fd 0x110c3b586e311ee 0x4ec1b94ac18abe) (w 0xc3427884f30a4a 0x138418384e30366 0x1b4c3a24ac38332 0x92c130882f0ec6))) (q (q (w 0x20dc504827d04f6 0x2b0c39282310f5a 0x135c3ca81b31022 0x11f20d7c1af09c6) (w 0xa8c4cc47958886 0x1141724999812a 0x109409b8744808b 0x20441b985af122e)) (q (w 0x20ac1a8830d060e 0x13dc4914307835e 0x1344550492389e6 0x2b0e0d7882b0e4a) (w 0x6bc41584e51541 0x6bc4158559060e 0x13cc2928923105e 0x6ca183c19909e2)))) (q (q (q (w 0xaa440d8aa189b6 0xb3c40284370fee 0x1b1c49382f305ea 0x20bc2ac85a90ace) (w 0x6bc41583511246 0x1f9c1b8870300aa 0x13c4279852506da 0x208c1838aa30332)) (q (w 0x6bc41587251586 0xdb620f84c0860f 0x12821b8c4430eed 0x16420ddc4a50376) (w 0x27e221bc4470a12 0x1a92392c2a90832 0x19541af46a58b6a 0x55415884a48cab))) (q (q (w 0x5dc16b89b28eef 0x514127842c82ef 0x27e61bf85b6885b 0xffe2b783ff0b09) (w 0x2a8e06b80dd0b79 0x2b0e27984f70b41 0x13cc27b82810b41 0xa064178311061a)) (q (w 0x245220ec41d090d 0x26ba27bc4f309ee 0x9c1d3491586ee 0x204409f8306804f) (w 0x248e491882e9023 0x1212563c05705e5 0x66427884f31526 0x159c36386850886))))) (q (q (q (q (w 0x204441785ad0aba 0xa020ccc1af1056 0x163c40883b108f2 0x75c25941998332) (w 0x30c07a428183a6 0x20ac2d6892289e7 0x20ba491c811035e 0x6bc41585ad1586)) (q (w 0x26544154a939022 0x297a4cac269035e 0x4ec3814a5f87ba 0x297c3f3835b0e07) (w 0x2a4c4088ac3890a 0x26ca564c095060e 0x137c1e3881b0592 0xc1c0d7882b07ba))) (q (q (w 0x1fdc20f896689bf 0x1f9c55c83c707a6 0x23943428ac909be 0xc342b386bd0d8e) (w 0x29dc549881108f2 0x604411855b02e2 0x9a40cc8805045a 0x6bc4158995060e)) (q (w 0x9f44dd882e92cf 0x20dc4b381af1056 0x4cc4a68744932b 0x29b2549c811060e) (w 0x29b60d7882b132a 0x7f42968a6f0451 0x1f9c52a870294df 0x204404a8ac28e07)))) (q (q (q (w 0x3a43f34ac9860e 0x1fdc26f881b0842 0x2ec06184ab0e8a 0x150431988230056) (w 0x29dc0b8817f0302 0x13d4278822d0452 0x1afc44383071022 0x1fda05dc6bd11ca)) (q (w 0x11dc38189511526 0xc3405d827d04f6 0xc1c40884790622 0x53456186c70d0a) (w 0xc1c4088ac9042e 0x1b1c34286c90b92 0x201435e885514de 0x26543d689670332))) (q (q (w 0x176c41140bb94da 0x20ac2ac855b105e 0x6bc4158567035e 0x2ee4918a6d0176) (w 0x2ec09982530e89 0x2ee18389950f5a 0x1d8a0ccc2a91105 0x13dc417844b0252)) (q (w 0xc1c40880bb0872 0x6be1e989628177 0xee2183c03d0ced 0xc3655185bd05ae) (w 0x13bc0d385c10b95 0xd9c3a4431189da 0x137e2d48a3a8957 0x1d6a278c2370085)))))) (q (q (q (w 0x1d2227ac1250272 0x22143d844f792ca 0x16ec2e945c18e9e 0x15b448a82fe8b77) (w 0xbfa2e9c44d08a6 0x35c55182b30596 0x275a06bc29501ba 0xb2c52342b38176)) (q (w 0x5d40a246338556 0x10ac39e417585aa 0x19de278871d0266 0xd9c381c5a91029) (w 0x19de3d286770ede 0x19dc53c8053083e 0x9d44fe467780a6 0x291a3a2c0bb0452))) (q (q (w 0x10a6054841b0852 0x181a3b1c2a505fd 0x13a42df47ad83d2 0x1fde4a789ba8fcf) (w 0x1e92402c5751221 0x20463fb80530466 0x15d62ba823d0b29 0x16c400f841f071d)) (q (w 0x8cc33b894d0116 0x211c34283b3007a 0x1afc35e86c7110e 0x20442d685671192) (w 0x13c400283770aba 0xb3c30881468b63 0x1478596 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,548888),(3,17114579103),(4,1769950938648330244),(6,8412688192242479177875),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(16,126033025614159698469126149),(17,103366240837765),(19,8117540287059636330629),(33,1376296),(34,1035941177416278159),(41,1843241),(59,8486475169637500076200),(71,124824616366432827151122451),(72,12544240880419002884121),(93,235),(105,569520428118576551276196462745),(107,17614299407966004495187798652459606020),(113,108205022599515166208704582),(116,12544240884268099248148),(135,67405731857672160349945996),(141,136351522816152),(143,140202833805527),(158,125906229469332),(162,262470492037476332793191841836),(163,2150183035919168982243682177048642),(164,12752126013),(165,9187514495383337500825),(167,36875964181952423195385885),(173,10773132750418941878276),(186,144296839210555928168030771995941166981159),(187,108203325431501441642864647),(188,1324083581899038726),(190,1008923426667438233),(193,316948316947827721183097970710),(194,17114652847),(199,7261914757906635710466344683380773),(200,139654620700759),(201,140202632265900),(202,2150183033198643116711202311913476),(203,14093889002891228200991),(204,13134536690778379984932),(209,174830805049374),(212,1769972931565568044),(215,122060220833945),(216,103915929854108),(217,1843368),(221,881501563282706316697627066372),(226,113260906135695),(236,130870278536229392593764366),(237,3449191),(238,9003065055299044286641),(240,4722897960958096498710),(242,16040476847),(243,1013431426824700108),(250,17114710206),(256,1842004136921817106),(263,1032478869355378394698168442901),(264,38386863175029333870952468),(269,103366241058964),(273,99517413433477),(284,103912372641884),(289,130870721258093759498174490),(290,1121517267924459668),(291,968391031363379333),(301,128655545450653),(302,1053946228801650845),(306,15385161071558088228924),(307,140203706007718),(312,12818825246),(313,316951037030921854098338201620),(320,13208400238163494690863),(322,17114652862),(328,80273342496835),(332,815235655193903188),(333,108311694327940),(334,109411205955716),(335,116008275722372),(336,124804368744580),(339,1603336999258398793),(345,17114243244),(348,981901280825409620),(349,990909029500002437),(353,1026932878649892996),(354,1031441426146336915),(355,1026937276964839556),(364,12027736546106405347334),(370,1035941177416278150),(380,959366238378950809),(382,16711852185),(383,15053020595190753755202),(385,112709740839044),(387,175807434773135138068101242884),(388,113809252466820),(390,67963718160773255194799747774682382340),(391,120406322233476),(392,124836348801953015334862866),(393,136901815607429),(402,129661279064764051601522700),(414,562209947727090106860807830451635083665478),(416,12752224425),(417,292187098531859830809033228310),(421,1144045712428294318),(430,262470492148165809933201719312),(432,1556667),(435,2089141),(438,448172984312178873772662235209),(439,1531270608053510173),(440,4686017986908497043529),(450,122060489294039),(452,2941257),(456,240188780772717486580787871764),(459,139654822838458),(461,36573474445607390108893204),(467,990910679573102740),(471,1531277205459083284),(474,1540282755446259734),(477,12618009843414641926169),(478,9408960999258379182261),(480,4722911472856557330452),(493,576527280676446275),(496,1013431976714739913),(498,16443564201),(501,977398225181523992),(502,15503605929),(503,572016532814282837),(511,1711438234393501787),(512,1585320401255923739),(513,126037453485803870320500804),(514,129661795582611912733114394),(521,12987084358469326430293),(526,12987084341975846617165),(532,2150165700526935801809428260470790),(534,144295676196914275235942643404940314525740),(537,2089126),(539,945824880326280696911385862223),(548,12987084341975511064607),(564,1148555359033999519),(577,14056995498251604688976),(584,1855527031841275912),(587,990910129817165977),(588,15436906723),(597,99516272328732),(605,3121511),(606,15237506057473788264470),(608,448172984312178873772326690889),(609,131404995559591),(617,136351589580920),(618,1121509570268962950),(623,14093884495995146715230),(632,11275280409),(633,972894627769155717),(634,10536878110),(635,999898633548578844),(640,1639370194458083372),(647,1648386740300070990),(648,1648378493358686254),(649,1648386740299874350),(655,1144045712428351662),(660,103367511432038389123325971),(662,14093889002891697963059),(665,1121515609998917656),(669,15385134061506068627506),(678,1585336894333108309),(698,115457138711701986000478267),(700,140204578291884),(701,123709488226505),(715,14093889002892771967038),(716,140203437834412),(717,38690090871209310571610180),(728,50779570441796385361272873),(729,136901815607460),(730,1751958533056086060),(731,1787965337157812228),(732,1855553421731151964),(733,19949416080169151068422148),(734,1842008532686258180),(735,1711437685510209628),(736,810745797917704222),(737,1878051627853185044),(738,1121522765482229913),(739,12101392913613734617113),(740,3547445),(741,15237560108916392214578),(742,14315015698960621871108),(743,3219725),(744,3547409),(745,8458775002485115615186970431103042),(746,8412674663849263308932),(747,3252501),(748,3350805),(749,17114652841),(752,27808430166937916458303496),(753,3547417),(754,250091696365813772688004620293),(755,3547421),(756,2150128559605231334346751075393563),(757,3547423),(758,10810269458237556883522),(759,3285285),(761,3252519),(762,3285287),(763,59485346390753485567765716653381304324),(764,3350823),(765,123709488251078),(766,73752444949314401467441285),(767,136899398795288),(768,3547433),(769,124826092160020613624643610),(770,128150638163960843855085594),(771,1783483730447679532),(772,1819512527466643500),(773,1842030525603495980),(774,14352044320389790793794),(775,14499618272979467206722),(776,14942340130748496445506),(777,124826092304153396034289690),(778,8412616116498780954676),(779,13134536697925339783204),(780,30528513261097222461005853),(781,1026930671908069381),(784,3350841),(785,126035018123768025208995866),(786,3252551),(787,15385440308481095385170),(788,14314948152665208881180),(789,3350845),(792,3350847),(793,144294679154210597108698960016868626284550),(794,1040449724912705683),(795,117110136447109),(796,886453928529969478109954899974),(797,80273342496875),(800,3449161),(801,1360031),(802,972895731106332840),(803,9003002018649834406021),(804,1026900988382969956),(805,14610298737421724516418),(806,900800198816596040),(807,954843394345042004),(808,1143994578694602878),(809,963850593599782998),(810,262472305868950137102397882384),(813,136901345706132),(814,1535794550391144508),(816,14093889002893308969022),(818,24181209932193064376500232),(820,136351522684969),(822,3514711),(824,1035908187637710950),(825,684627416702812184),(826,1008886589873487968),(827,50779348927740163364560916),(828,12950091770787864870978),(829,810728206269186100),(834,3514721),(835,657604719426961424),(837,128658364154028),(839,140203706368177),(840,3449189),(841,127006345150639),(844,33551602663459632861003820),(846,136349642825769),(847,3481959),(850,1643872141999194156),(851,269902968788186869195566759980),(854,1117012568181407864),(855,140203236147369),(858,968391031027835033),(859,38690312232148091496284245),(860,140203437473964),(861,8486403092793753395252),(864,3121529),(865,7969952822025031950489),(866,3088743),(869,8052963399303364416785811996065796),(870,9371972920119111884869),(872,7379400237759766667285),(873,572010483016785949),(878,1535786853340037188),(879,945889557894546081318667804697),(887,981897982155882520),(889,1711437683899146269),(890,1013431976714764495),(891,900803498021822473),(897,1144037459312451680),(902,8117535783463230546077),(905,8120721461),(906,513186355233304162831604720116821339480134),(914,1531279404750774345),(918,1878071420136366157),(922,15385161077606476120100),(930,1458348),(933,572010482547023901),(934,9002898420463094104198),(937,711649014467035166),(945,1010191111911886874112713859138),(948,1040449725517078681),(949,1720444884026662999),(950,262468981064678267941168398340),(951,4722911469007931088916),(952,38387748641266716813729821),(953,945889557894546081319138025494),(954,229254953082957),(955,13134536697925339521029),(956,4685909895568832315412),(957,1433769),(958,107598198429891477224464425),(959,8634058124478226407589),(961,14020102023847946395693),(962,102762421323924269040902169),(967,12544222866020157857817),(968,1031427680908943508),(970,106390195064580722184085584),(974,38689205278868386598854681),(982,119687567112827634096349201),(986,38689205310393584326311944),(988,16711868629),(989,73752777004220180550230217),(990,2150190453584585897409895756611588),(992,64079746868077093224218708),(994,968373436022988947),(996,1724949032537407580),(998,31133566520765789206003734),(999,1458335),(1000,1482911),(1002,12618036868861838114889),(1004,136351589531678),(1011,1711437685510201436),(1019,99514326130782),(1026,115457138711701986000461855),(1049,12618036870511105556559),(1050,103367843513964111937658905),(1051,1556661),(1052,846776247090651269),(1053,14093889002893308837950),(1054,12618104422856248696854),(1055,27808430166968156451012616),(1056,140203437580460),(1057,14093889002891698135102),(1058,3416421),(1059,3383639),(1060,3416445),(1061,972875386315767943),(1062,38690127719664211100139600),(1063,127006345150633),(1064,4722915977556031946829),(1065,118761685950662),(1066,3383679),(1067,69827109290044),(1068,73752887527039391577047172),(1069,13208400242012121243718),(1070,1121515614495211592),(1071,977365239832674376),(1072,977347095474798616),(1073,977365239832772680),(1074,85837127803408787481796628),(1075,210565067645046),(1076,129660762533411989328805913),(1077,2810197),(1078,136347495694366),(1079,11946811561),(1080,10268442654),(1081,316948316947827721182829494294),(1082,316951037953367154071282892892),(1083,1724949032537407568),(1084,1544781406935744532),(1085,977365238222078024),(1086,2941271),(1087,140204511649982),(1088,572023679639601183),(1091,3416405),(1092,2892117),(1093,316948316947827721182829494342),(1094,1040450275608510665),(1095,30528771538038851413549064),(1096,968384434159108228),(1097,1535780805556273232),(1098,12987084358469326438431),(1099,999917878962102407),(1100,86871686496284),(1101,1482927),(1102,689132662241525788),(1103,255046176864326375480163336233),(1104,7379386762146062336052),(1105,9150274193224595308596),(1106,9371635122109512581172),(1107,8265145769249180598430),(1108,140203773083820),(1109,11946762375),(1110,1103491867922202676),(1111,1098981675319402643),(1112,1098995419684708499),(1113,4722915975356807028765),(1114,846776247359185044),(1115,1458239),(1116,12618036865012607426579),(1117,2089138),(1118,12752068743),(1119,11342700679),(1120,972894627769245832),(1121,314470321470415540720478142508),(1122,1531277205727518788),(1123,134153036538004),(1124,4722911470107442716694),(1125,1116972980930379896),(1126,977365239832690760),(1127,1040455769877504071),(1128,31133566480230643780583444),(1129,38689205310396333575143444),(1130,76775054659769705579135131),(1131,12752117929),(1132,3514709),(1133,98966314942516),(1134,116558500986964),(1135,117658012614742),(1136,3449209),(1137,12987084358469326430237),(1138,3383655),(1139,136354877857879),(1140,122060287959206),(1141,187475323461750),(1142,1697927436450889788),(1143,1098994319703179412),(1144,1535797849798443068),(1145,1031442526463664276),(1146,274854729019115366590001463342),(1147,3449175),(1148,316941969976585266140140830728),(1149,1589814653826416648),(1150,38689205319400783581069320),(1151,108203214782563297027350601),(1152,77078171589914098054824056),(1153,1022575349041144902542183407666),(1154,99135643833552435346219033),(1155,128655545508014),(1156,108203214782563297228677193),(1157,4722915975356807348284),(1158,4722915975356673032252),(1159,1144034165945630846),(1161,118761685328007),(1162,15385161085302117933133),(1163,4722911483302253396048),(1164,106692426519498125117997118),(1165,9924825742699498405954),(1166,15385071001765033975876),(1167,1148546560592019625),(1168,12544222866021097578525),(1170,1544805047442587740),(1171,3514697),(1172,208915800088668),(1173,12544240884268099321929),(1174,810733700538114069),(1175,114860497225871229635231764),(1176,14020102023847946592325),(1177,1711438233319464989),(1178,186923151433795),(1179,134153036538020),(1180,6641476438213530296372),(1181,1099004215777730733),(1182,12101555048698482335814),(1183,9002984003701568995476),(1184,123705258901528),(1185,1098981675319574661),(1186,1098977826827509908),(1187,3481929),(1188,13356122247),(1189,136903627546777),(1191,1482815),(1192,122060220833993),(1193,1585389672971640924),(1194,17114243231),(1195,255046176938135870873455444041),(1196,1697897196391268360),(1197,118761685925983),(1198,314472436684757990846494875668),(1199,195720251220004),(1200,38690127670122965797085213),(1201,122060287959253),(1202,17114579125),(1204,124825944770734302247329830),(1205,136903425425480),(1206,140200484135007),(1207,13208400238163494363143),(1208,972895731307847815),(1209,1482918),(1210,1531271707766267924),(1211,1531271707766267929),(1212,16711876789),(1213,136905574064343),(1214,11946737823),(1215,1531270608053313556),(1216,16711876821),(1217,16711950549),(1218,1535771458297954312),(1219,2089182),(1220,136904298913973),(1221,1458215),(1222,1607855443903610940),(1223,3088741),(1224,886471458323356328452248313935),(1225,3481957),(1227,1603340847884836932),(1228,972894623742074901),(1229,118761685827731),(1230,17114300592),(1231,12618036865013211799574),(1232,136354542321692),(1233,576527278931599420),(1234,140202833731774),(1235,14093889002893308944478),(1236,140204511600855),(1237,140203236507838),(1238,959376134184804486),(1239,15385161085301983690829),(1240,13208400238163695689735),(1241,13208413748962578186278),(1242,3166850113202627131669033295454382120826470417),(1243,123709958054101),(1244,17114218662),(1245,69827109306430),(1246,12101424440460527869977),(1247,38690090871212059820367889),(1248,945892580209095124490755252303),(1249,7221142000137945274116669495328804),(1250,12101424440460393652241),(1251,15503605895),(1252,108203214782563296289038374),(1253,14020102023847476690973),(1254,140204511314031),(1255,13208400242012121243686),(1256,4722911466259017342996),(1257,1148541614534877394),(1258,516135),(1260,38689205310389735699652616),(1261,13208332683068834390054),(1262,12101501001654058819601),(1263,13208413752811003355174),(1264,64683287278522545761599548),(1265,103367511418527590241263641),(1266,195720251220036),(1267,604182447060917304153515196564),(1268,70730204196258027646017668),(1269,1603336999258267693),(1270,981902380337037398),(1271,12617908399),(1272,2576128491667288936085707345477676),(1273,959370086871089300),(1274,972895731106521223),(1275,38689205310393584326328328),(1276,14647106653327127003140),(1277,12101519016052702380037),(1279,14295670941),(1280,11811676221),(1281,136904097587413),(1282,604183655912936430039030988932),(1283,38690312232140944469360702),(1284,9187505472788638302376),(1285,1477288984572379144),(1286,4722938493354944200764),(1287,572010485164507167),(1288,1144031963700273247),(1289,316951037030921850248503730201),(1290,1585337444088922189),(1291,13024261573945039175774),(1292,1585337444088922197),(1293,17614238560735380151456110419145769004),(1294,104465752785053),(1295,15704998065),(1296,14093884494344469856318),(1297,7822068058931142991945),(1298,1130537659036631188),(1299,122060220809287),(1300,1040450275608510599),(1301,1873550777609060432),(1302,2039848),(1303,959366236432547868),(1304,9371954918371362455710),(1305,262463237744553761983627837444),(1306,73752444949314404689027219),(1307,38689205319407381456240660),(1308,2089211),(1309,14093889002893308969054),(1310,140204511314095),(1311,9371954918370355814558),(1312,13208400238163494838351),(1313,1765480330611507246),(1314,2251609936497372893390938420232236),(1315,262470492037476332790507159556),(1316,12544240884268098854917),(1317,231455788572790),(1318,292182262422703458124738830358),(1319,136905573982361),(1320,122060287959187),(1321,4722911483302253412444),(1322,12987084341976450539537),(1323,1148546562739552428),(1324,9187451443338951557268),(1325,139653412757623),(1326,119687567288493311217205314),(1327,968384432145899668),(1328,17614096571487847391846150224063021060),(1329,140203437908145),(1330,69521536635570077950345353),(1331,136904567431321),(1332,12618144951404268347417),(1333,15975150612950527803412),(1336,1711438234393469013),(1337,2150187984958800258232302042628102),(1338,1585337444088922141),(1339,1728702),(1340,4464548965584940474388),(1341,194072393228406),(1342,972895731106242695),(1343,4722803383716251344925),(1344,105011884269662),(1345,1035950523265114246),(1346,69521204589670402100879494),(1347,226507986247798),(1348,38690090871212059954683933),(1349,12752224431),(1350,69521204589670402503540870),(1351,92369244717086),(1352,14093889002891698167870),(1354,316948316947827721182829314070),(1355,544988887534764092),(1356,851246856536834140),(1357,9371761233342493351976),(1358,12618036868861838041110),(1359,316951037953367146924255969342),(1360,1876193),(1361,15089828501747556081668),(1362,67103426624814251013980302),(1363,118761685926095),(1364,9002984002601856114836),(1365,140202632405182),(1366,1121499673456427156),(1367,138003609223383),(1368,8449599694788474871961),(1369,4259616578595181719768782339421693205027323935),(1370,545000432608125008),(1371,534855084371945943980223701127),(1372,1035941177416278183),(1373,12987084341976316436511),(1374,1711438235668676668),(1375,544988887534444573),(1376,4685968447312595968073),(1378,1360019),(1379,12101424440460527869969),(1385,1648386740299874343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756097,get4 s2756097 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756097 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192a408c0bb1081 0x1eb240dc4270832 0xd9c3d241eb83d6 0x8cc02987ad902a) (w 0x1d8c1c745b18b62 0x12ae25587308ec7 0xe3c1d9801f060d 0x1afc35e8887108e)) (q (w 0xddc2ae85671192 0x15745444307800a 0x1ca409987489047 0x16bc41183069057) (w 0x16c41198677083e 0xb44319430789e2 0x9f42d145b1854a 0x10a604c84288c67))) (q (q (w 0x1a2a0dac0bb0369 0x2ec12e46778176 0x1a2e05d890684bb 0x1ae212dc0bb04b5) (w 0x2ec00746b98176 0x4e05d8012801f 0x1a3a00ac0bb0029 0x2ec2cc468f8176)) (q (w 0x20be05d8a1e8b33 0x27a2420c0bb14c5 0x2ec52b48838176 0x77605d81dc910b) (w 0x247a3bfc0bb0efd 0x16bc49440bb8176 0xe3418b8486920f 0x16bc2b386c70d0a)))) (q (q (q (w 0xba424343178aba 0xddc2de808b0772 0x1b1c34286bd108e 0xc5c17f801f032a) (w 0x159c35f8849120e 0x10ec1c6855d0b5e 0x13c400283070882 0x4ec37842e98316)) (q (w 0x20da48fc7111223 0xd6c48f892384e2 0xba4168804d05e6 0x249c4838317032a) (w 0x159c35f86c71092 0x15741c6801f0b5e 0x111427880050466 0xc1c21d84430882))) (q (q (w 0x16bc2cd401f8316 0xddc00f8195883e 0x25143a2401f8aba 0x1e94101855505a3) (w 0x86a174c0531016 0x8cc17443178d16 0x205200fc01f012a 0x4bc38542e986ce)) (q (w 0x231a1c6c8710e3a 0x247e3a4859b84c2 0x24a6099813f0e79 0x29e22cdc59b0e79) (w 0x259440a494d883e 0x10e411989678f4a 0x7c4a6818b060e 0x19ea00fc18b0366))))) (q (q (q (q (w 0x13c41c64995801e 0xc1c00f84570886 0x7a41ae401f8316 0x275e094874e83d3) (w 0x66c0a6821b0e22 0x27f6300803313d3 0x27f41dc803513d1 0x514243817303d2)) (q (w 0x254002824b04aa 0x7a424349e98c02 0x68c01b81d903d3 0x1ac428782ff0c62) (w 0xde0b980050c22 0x66a0d1c6330f61 0xdc1dc803503d2 0x127c27e814502e6))) (q (q (w 0x180400289e90b1a 0x29742db81771266 0x1422284410876 0x1af447288470d92) (w 0x1afc42486c70d0a 0x259a01ac55d0ace 0x8cc01a803780a6 0x62c183843909e2)) (q (w 0x24ac3ba80a90132 0xddc443838f003e 0xd62ae85670d7e 0x174c2df82011205) (w 0xe3c49980350ada 0x1afc35e88871092 0xc1c2ae83770ace 0x62c27880050466)))) (q (q (q (w 0x259a01ac099003e 0x16bc0b9c5a90366 0xc1c21c8233006a 0x27ac12b40358316) (w 0x9c42d2882a82ef 0x5d44e785070872 0x15c40bb858d09fa 0xee453984950b96)) (q (w 0x2bc001808b011a 0x211c47285d70c56 0x297417f88451092 0xaa415786bf0d7a) (w 0x16bc0ca85670562 0x111422084430876 0x14119855d06ee 0x7c0c5830709e2))) (q (q (w 0x8cc01b408b806a 0x22c0c583070872 0x2bc04685ca806f 0x174c2df85d9093a) (w 0xe3c15880370ada 0x1afc35e88871092 0xc1c2ae83770ace 0x62c27880050466)) (q (w 0x22c0b98035003e 0x62c18384390466 0x25340b9876e803f 0xc1c21c8233003e) (w 0x4cc39e401f8316 0x16d431440358e3a 0x10ac0d98034806f 0x62c278801f083e)))))) (q (q (q (q (q (w 0x1d844aa882c803f 0x203a045c4450886 0x7c3d5808b0366 0x7e0c583070466) (w 0x22e00f84f10e1d 0x25c157830d05fd 0x29241c9838f126a 0x1aba046c55d06ee)) (q (w 0x10e44b240af8406 0x211c046882682e7 0x1afc35e8181110e 0x80c13d8567044e) (w 0xd9c3948a110b5e 0x1104045855d0762 0x4bc3b3408d8876 0x2360468173102a))) (q (q (w 0x57412f853d126d 0x5d610188850c66 0x1c1c02a84e50fd5 0x13dc0a0809f0bc2) (w 0x36c39483770272 0x11140b98729102a 0x2360458439011a 0x2ac0b9c1250e11)) (q (w 0x5de3858711129a 0x29449681250e9d 0x5de0468177129a 0x6563a7812f0f49) (w 0x5dc046838d046a 0x7a611a872882ef 0x221c1b742018f62 0x4e44e787090d36)))) (q (q (q (w 0x1abc4dc872102e2 0x18cc2d285450a0e 0x22c38e871104fa 0x1e92183c3770aba) (w 0x294496849d8272 0x1ea40b889ce89e3 0x151428a85071372 0x8d413e86330b4a)) (q (w 0x13c41c9865911ca 0x8040bb8445060e 0x10e42ae8377011a 0x5de00f8a8e811b) (w 0xdb409484e50ea9 0x2340bb855d0b5e 0x22620bbc08d10e2 0x4a4183c74f0156))) (q (q (w 0xe344a68177011a 0x10a0bbc08d01ca 0x4fc4b344f1803e 0xb5c40644f7841a) (w 0xee417f85bd09a2 0x43408a80f700e2 0x17942f388470216 0x94c37e86630cb2)) (q (w 0x24a409d80ab06de 0x15741bb88db027e 0x115422280e5000a 0x21ac4cf444f889e) (w 0x13dc22784f088ab 0x2340bb84450872 0x5de09f8814811b 0x13d439e812f0e55))))) (q (q (q (q (w 0x1e4412f8598889f 0x143e0bd868a89ef 0x10e40ba84db103d 0x26522b8c08b011a) (w 0x1c7a2dac0150026 0x1e9a2ebc08b09b6 0x15c42eb823509b6 0x1d722b8c08d0116)) (q (w 0x202a2ebc44509b6 0x175a27bc13f09ee 0x25421c84f70252 0x4a4222830689ef) (w 0x236c0558928860f 0x15c427884f7060e 0x4a45084307811a 0xbca0bbc1770762))) (q (q (w 0xc1c0bb40338066 0x136c40541778ae2 0x13c40bb894d027e 0x2262046c08d0ae2) (w 0x22a42d341778252 0x18e2102c545040a 0x2b4c4d9430792de 0x125425244f790b6)) (q (w 0x1c2405587108ae3 0x49c37545d7925a 0x4c437641278246 0x232093c1270e56) (w 0x10e44b345d9883e 0x4d439745e58bb2 0x2ea314c01f0116 0x5d431446319022)))) (q (q (q (w 0x10e404685e50856 0x204412e88b482eb 0x176424e42838506 0x5d4046842b0e62) (w 0x176611a871c82eb 0x4cc046841f02ea 0x23420f842b0e7a 0x250411a81748bcb)) (q (w 0x4fc046842b0bca 0x58c49b41758bca 0x4e440a45e58aaa 0x2342158749083e) (w 0x5743a2408d82ea 0x80c1f641758436 0x16bc53d8a188c53 0x1abe04686398aba))) (q (q (w 0x9f414781f10175 0xa3c28789b88177 0x143e101827d03ee 0x7dc50e46b18bae) (w 0x4e43d282830e1f 0x22c35786b1012a 0x1272141c08d0736 0x1514234439b86ce)) (q (w 0x36c13e85c10e9e 0xa0c1b387110f4a 0x10ac25542838d5e 0xa0e35782830736) (w 0x1abc141836711b5 0xe6e2b786228507 0x11a635785d90505 0x13941d982cf0fbd))))))) (q (q (q (q (q (q (w 0xddc1b78659108e 0x24a400f878d0aba 0x9f41168181101a 0x234234801f0f1a) (w 0xcb2234c2830d5e 0xb3c3778717056e 0x1234233845f0912 0x19cc39081cb0392)) (q (w 0x5fc0c0828f0c66 0x8b40f885450416 0x8d413e86310452 0x36c138822883e3) (w 0x11a40f8808a84e3 0xdbc4a0408b8506 0xecc3338887046a 0x2342ae83770116))) (q (q (w 0x11a2045c4690506 0x6d2045c08b027e 0xa3c4f781f184ea 0x23431c881484eb) (w 0x25dc3a442838116 0x20f433388870272 0x248a15bc7290aba 0x1ca43d882b701b6)) (q (w 0x2343948283046a 0x4fc141408b8116 0x110c31c408b8116 0x2a8c19882fe811b) (w 0x28c2428413142a 0x22a141c2950886 0x13e4251408d811a 0x80c1308174856f)))) (q (q (q (w 0x1d0413d884e82eb 0xc3410181750e56 0x211c1bb82950ba6 0x28c04b80950d7a) (w 0x221c278838d12ee 0x15742d485670d7e 0x5d60458457011a 0xf6c2d48aa30ba5)) (q (w 0xe3405181750772 0x1afc22b808d06ee 0x16a42b386bd108e 0x113a0bac55d0116) (w 0x5d44e88457011a 0x89a0bac08b0b52 0x4bc3a744138a8e 0x2340ba8194889f))) (q (q (w 0x1d120bac08b08ae 0x86c0ae81958406 0x5d43fb808a88d3 0x232406d844e891b) (w 0x12343d287110b52 0x236045808d02ea 0x110c227c45710e1 0x16f43b1449d8116)) (q (w 0x51c2e544298852 0x2a404c8428828f 0x7c613c81f08133 0x4cc39885ad1045) (w 0x22c046817511b6 0xaac530408d891a 0x10a60eb851082eb 0xddc2b68419028d))))) (q (q (q (q (w 0x190a0a3c2950aba 0x7fc0a3448d8302 0x51e15482930b62 0xdbc0b982350119) (w 0x16a42b386bf110e 0xddc046855d0116 0x7fe11a867282e7 0x1caa0b9c49d02e5)) (q (w 0xdbc22b81730272 0x159c35f8377110e 0x23404585a90aba 0x23424e84430bb2) (w 0x16dc40d41738116 0xe541c7809b015a 0xb642578626893b 0x106440d81470c4a))) (q (q (w 0x12742b6891504d2 0xf442a84df0676 0x1c4c44388470766 0x51e1bb855d0b52) (w 0x15d404d80ad1465 0x51c42b83930f06 0xecc26f803d03ae 0x221c424884710aa)) (q (w 0x1c4c46486bf0d7a 0x16a42b689bb0ace 0x234045855d06ee 0x17cc325408b82e6) (w 0x26e18c82ec811b 0x22425082b10b75 0x20e42f2863b1032 0x10ac2c387430496)))) (q (q (q (w 0x13b40d384ef09d2 0x2082044c7ab0f96 0x17d40bc84b30c52 0x13b427581a50622) (w 0x2b647287ab0f26 0xb5c40c84cb1041 0x3740ad83b912be 0xc4405685ef0002)) (q (w 0x642387930342 0xc04b80890edd 0x22f409587230002 0x115c134880f0ec2) (w 0x21542c885930886 0x1af442288490a76 0x15741bb85670d7e 0x1e4c27684eb09de))) (q (q (w 0x62d4808b003e 0x5c40c084b31041 0x1eaa001c4ed09d6 0x4416808986ce) (w 0x7f411540018116 0x13bc35f853b0006 0x1af447284ed06ee 0x22c00f87930ace)) (q (w 0x8d439140038aba 0x10ac129865c803f 0x203c09c874306de 0x41bb84ef09d2) (w 0x600185af0116 0xe3a3809f0e4d 0x22e3a4809f0e51 0x25e39e809f0e39)))))) (q (q (q (q (q (w 0x1a1441e82830765 0x2b62b083770cda 0x1c2a06ec4cd0f51 0xc5a095c72b013e) (w 0x80c3a2889b02ba 0x80c1684147812a 0x13d20b9c55102b7 0xda0bcc44308ae)) (q (w 0x6960eb81a1837a 0x28ec2c48585047a 0x1b942b6841f1076 0x4e43d280ad0db2) (w 0x4040bc81330e22 0x110c46d40ad8ac2 0x221c1cd809882f3 0x19fc081803d0596))) (q (q (w 0x1204485888b10e6 0x1584210879b0ada 0x1e94273879f06ee 0x1cc42eb8179027e) (w 0xf60a387af015a 0x154410f886f0d15 0x26604a820309a6 0x264056c4e30f5d)) (q (w 0x232a01ec001007a 0x5740f840999156 0x11a405a80988207 0x80c00082611072) (w 0x97408185b28133 0x26604c88371136 0x97c34581f111ad 0x1d9442a81968207)))) (q (q (q (w 0x25fc134827b0cb2 0xd9c4188377106e 0x16ca0a3c0010e8e 0x51c081874502ba) (w 0xf601e82030132 0xf601e80010159 0x2661bb84551255 0x24220a3c8891255)) (q (w 0x1b741c7417990fa 0x9762228872834f 0x1c9c141c13f1025 0x2682158c4e30002) (w 0x842168c0010856 0x21b4108c0db08ae 0x204c07281390006 0xc46287883085b3))) (q (q (w 0x440982d105b2 0xc42158c2b109c6 0xac427180010b56 0xaa40d3403d807a) (w 0x401e80ac834f 0xac6293890a807b 0xa720bcc1790fa9 0xddc4ab42d19292)) (q (w 0xc46352850085b3 0xc5e000813f0e4d 0x224a18cc1330e8d 0x1d1c382892106b6) (w 0x1d9422281330276 0xc5c409841f0252 0xc5e000872706ee 0x1fa21b7c74b0631))))) (q (q (q (q (w 0x418b83b989ca 0x1542f04317807a 0x5043a387050856 0x4bc3b280db0272) (w 0x1156052800106ee 0x3b444780d705e5 0x2774038806d0802 0x434085805506b6)) (q (w 0x4b43a3870504a6 0x198c2f385e3024a 0x221c33f865f128e 0x107c1bb80a50726) (w 0x401e84551026 0x1784175847e81af 0x1d9406d84450776 0x221c423867f01ae))) (q (q (w 0x204c20f83930cb2 0x294000837708aa 0xc5c00083b9007a 0x4cc39b40d789c6) (w 0xc5e45d87ea85d7 0x291a1dcc1330e7d 0xbc216bc2d705aa 0xd6c4e2401b8036)) (q (w 0x1156291868e8803 0x8aa234c2310085 0xa4c0ba449d8312 0xa4e2b188fe82eb) (w 0x19da250c18b08d1 0x8cc02144ab83e2 0x43403889b4895f 0x134e0d988128997)))) (q (q (q (w 0x1fa2273c1f1044d 0x2302278c4cd099e 0x156426f44f587a6 0x143e14b876c89bf) (w 0x278a0eec28703b9 0x158c484428786fa 0x10de2af84368a47 0xb5a293c56312d1)) (q (w 0x16ac35b42d7852a 0xd0e2b183428a77 0xc321b6c5af06d9 0xaa444f430d8ac6) (w 0x9c62c782708b63 0xe5212ec0db04b9 0x4424e45bb8552 0x87c50480d10356))) (q (q (w 0x149a24ec2030626 0x170c34d45c182e2 0x172e029871c8b87 0x174e10189450565) (w 0x1e7a2f0c6d10e2d 0x1e022f7c7370156 0xcec52245f380b2 0x9a420984c48beb)) (q (w 0x1dcc42182c90a0e 0x211c42a83b7076a 0x2de05b867a876f 0xaf400980150535) (w 0xc1423a42bd8582 0x38436542c18602 0x233c1d940e18b6e 0x19d2209c8430b2e)))))))) (q (q (q (q (q (q (q (w 0x1d1223ac0b30186 0x83408d44c58a8a 0xd6c3f1448d891a 0x14d44e146258e02) (w 0x57410e462786ea 0x1c1402a87e88c73 0x19de25787b08cbb 0x5560aa82ad0949)) (q (w 0x1c62347c3690a49 0xaec2ea46a5846a 0x120413489188d5f 0xa5c1d946b1851e) (w 0x37c0704295852a 0x269c41640e18d96 0x10a62148590852f 0x165a35bc8430fa9))) (q (q (w 0x215435b46cb84da 0x1ade29389d5108e 0x1b4627585231041 0x276c30781d51485) (w 0x1ca236ec6d10a46 0x3343394713914a 0x1db602889fa8ec7 0x17da294c37f0a51)) (q (w 0x1f522fbc2cf1172 0x23942fb476f8872 0x13c01045f7908e 0x56415680a700da) (w 0x2242ed84ae8043 0x2082027c82d1042 0x13e0278829099a 0x29e45d85410ad1)))) (q (q (q (w 0xb920acc06509e5 0x8d43d544f389c2 0x11a22edc82d06ce 0x20a4044877389c6) (w 0xf0a044c82d0bb6 0x1c8a2edc381079a 0xf6408f40898112 0x12e425d8906823f)) (q (w 0x1fd41648171083e 0x13ac0d783c911d2 0x1d0a25cc55b09da 0x1eac45984bb8266) (w 0x12e421c827d106e 0x47c40784ef0b5e 0x12e405388288973 0x159c36089068973))) (q (q (w 0x20a420f855b0b5e 0x12e41e983df0fea 0x13c044811f101e 0x1b52027c803105a) (w 0x16a42ac80899496 0x1f9c21284ba823f 0x4fc407411f823e 0x29dc1e2411f823e)) (q (w 0xd2425f84f28973 0x15241e283c714fa 0x135225dc3df0452 0xf141e38a7d0692) (w 0x894527853f0c8a 0x293a112c3df0976 0x896112822b0a82 0x47e112811f1051))))) (q (q (q (q (w 0x203c25dc4e30365 0x16a441444bf8b56 0x13940d944bf897e 0x13ce15489e489ab) (w 0x191621581390e85 0xb2417084b11041 0x1f9c32287f50bb6 0x1afc35e884911ca)) (q (w 0x156427684eb0ace 0x124c3dc81e68d83 0x14fc1e141e787ae 0xc040f38569068a) (w 0x1b0441483d70616 0x79e401804f097e 0x12c21a2c69109e5 0x1f9416e88210abe))) (q (q (w 0xb2427684eb068a 0x161436788e50daa 0xf2432284ef09d2 0x132455c434587ae) (w 0xf5c1e484dd11d2 0x26dc3fa83451032 0x10ac04485be868b 0x20e431b87430fea)) (q (w 0x80c08188ab0c76 0x294411a81b30f56 0xd14414855909d2 0x159c4c784f28113) (w 0x1eac08185e51032 0x1fd43f282350366 0x156404483cd07aa 0x12fc39183451052)))) (q (q (q (w 0x79c401804f023e 0x156443384de8113 0x13ac25d882903cf 0x13c0448439097e) (w 0x112c43389a68113 0xd162ac87d10ec2 0x92c13086d30e85 0x1b84422895e87af)) (q (w 0x9a40b385971032 0x24dc0a688370e8a 0x1f443b0844b07ae 0x20a42a8820309d6) (w 0x59e40784bf068a 0x2240b3801f0f55 0x7e0278803023e 0x20a427184690f55))) (q (q (w 0x1c8c0448167003e 0x7e401804f023e 0x192c07680a10b6d 0x121419b80390102) (w 0x1a1408c83bb0a52 0x1be42f185eb11ee 0x4dc37386e30dca 0x214439c859503c2)) (q (w 0x1d2c2b085ab0ada 0x1d5c50887fb01b6 0x8a43e7826904fa 0xe63f687b70fea) (w 0xeca027c32300e5 0x20652083330a6a 0x16f2044c4bb100d 0x28617f80d501b2)))))) (q (q (q (q (q (w 0x46638d8235100d 0x1f6a08fc45f0c65 0x265a0b3c6f900aa 0x4643d141e18552) (w 0xcde2ac88088647 0xb1a1a2c3690b69 0x102c23b43d789b2 0x2182205c3c9078e)) (q (w 0x10c41d2445f8ace 0x2aa225fc2bd0963 0xbfa264c5410a92 0xa7c1e144dd882a) (w 0x1c3400b43c3853a 0x104420f84250c9e 0x13be078815a89db 0x20ba294c55112f2))) (q (q (w 0xd6c24845bd8412 0x5c437c852700ae 0x1fec13e822d0276 0x1e8409987390e96) (w 0x13343f982cf0a52 0x18de0948757088a 0x18dc322c4e30f11 0x15a42a080d28c6f)) (q (w 0x25aa069c3f109c6 0x133406987ef0c6e 0x13340a543f18a52 0x3941f885330fda) (w 0x149c33e414b89c6 0x14a63b9871887e3 0x11e4299c3f70ad1 0x18de0a583b105ce)))) (q (q (q (w 0x15042a880390f41 0x1c641d887f10c6e 0x11343ea40398296 0x14c3f7463786fa) (w 0x7c201cc6450072 0x20dc10181030c72 0x11bc23585b48c73 0x1a4615e82c28c8b)) (q (w 0x116a04dc31f0135 0x2a0c1e3445b8cf2 0x19e61e98381035e 0x2904360c2cd05d9) (w 0x1b5619c81448da7 0xf2a373c2e50bb5 0x16942a1851705ca 0x268c1c9470d8b46))) (q (q (w 0x1d8623189b68e87 0x1b9e185845d0dcd 0x2ab23c8c3d114b1 0x152a3c9c2030d16) (w 0xffc1d947cb8406 0x11741e243ff86fa 0x14c429781a68fcf 0x1fde06289f2834f)) (q (w 0x2afa401c42b0981 0x206e09483b11422 0x221c4228199071d 0x208e17e87fa8333) (w 0x14402585630bed 0x20ae27188308bef 0x20c42a7821902b5 0x149c2ee80ec8433))))) (q (q (q (q (w 0x20243b38a1101b6 0x20dc115817104f6 0x153c101821f012a 0x1641e883e3102a) (w 0xf9e3cc83e70fd6 0x20f61ab8423090d 0x1ca41f384cd104d 0x208c41582191302)) (q (w 0x8663fd88310f62 0x20c417e84690e51 0x85c129874887cf 0xf9a411c095017e) (w 0x1e421f3c83109c6 0xa43c8482b8702 0x8623c8c381005a 0x6d210cc7fb07ce))) (q (q (w 0x243a1f3c7450412 0x118422e82bd0962 0x1942258c5530702 0xf3c1c082c513ea) (w 0x58c3cc42c58ff6 0x1ca411a82370f62 0x23cc01482c502c7 0x862014c7fb0432)) (q (w 0x2afc40a42c582c6 0x6bc21c84b11087 0x229405f874907a6 0x2fe10c87fb058a) (w 0x1fec1e984b1035d 0x1fac2d787b4858b 0x1fac383835b0092 0x1044151813b01ea)))) (q (q (q (w 0xe041e983ab0752 0x1fec01480bf0aa6 0x58c16288150432 0x175439440298432) (w 0xa43cc816d046e 0x1ca205fc7fb0432 0xb433b82370d6a 0x1fec10c8799017e)) (q (w 0x58e2bd877e817f 0x7a20b6c3810fcd 0x194404980fd026a 0x8d407a8728826b) (w 0x11940d681350082 0xf1c1e287b102de 0xe0401685410aae 0x58c502413582da))) (q (q (w 0xe040b681351552 0xb6c1e34135805a 0x7a6049865082c7 0x7a2162c4070789) (w 0xf1c1e282df081e 0x1dfc16283a90a82 0xb41c082b502c6 0x43c55f874882c7)) (q (w 0x5bc21c84770386 0xc1419583c50f62 0xb0c2ab83a10602 0x4d440a8163140a) (w 0x21a087c02d0702 0x56c3d8411d823a 0xf4c1ce8729046a 0x2cc100410f821e))))))) (q (q (q (q (q (q (w 0xf1c1718651135a 0x43c1cf802d0702 0x22ac0fe8822826b 0x1ca438980b30ca2) (w 0x2fc087802d029a 0xb63fd82190052 0xb411a86390f61 0x125425286970b92)) (q (w 0x207c0a68135104e 0x2fc08783a30546 0xa63fd82190052 0x210a016c5571469) (w 0x10e40998749027e 0x43e35a81af0f62 0x1ec409ac5570c71 0xa40878729046a))) (q (q (w 0xa610c87fb017e 0x89c458817f0ca1 0x2fe10185570206 0x2fa087ca11152d) (w 0x1ec40ae816103e2 0x1fec11b82350f32 0xe0c01640bf8432 0x58e21289be805b)) (q (w 0x2054099881b0e91 0x1fec09f817d0f62 0x1ca401488090432 0x1094087416f817e) (w 0x155c463891f0496 0x1fec0b784af0f62 0x58a014c0290432 0x1f443d8410f8b5e)))) (q (q (q (w 0x20540b78029095e 0x8cc38940298432 0x5bc3cc80bf0432 0xa60b781b30052) (w 0x214a05fc45d0709 0x110c5064163879e 0xb6c007416f8b56 0x1a1434a41e99106)) (q (w 0x866270879e8403 0x1d3a162c00b019d 0xe242e342e38896 0xd121c1c495096a) (w 0x14c3d2434586ca 0xe1616982f086cb 0x21a1c4c9390f39 0x8b40c481c5007e))) (q (q (w 0x6d40e4834f038b 0x151410485a30b42 0xa3c0d8812d0452 0x1bc40fd827d026e) (w 0x12ec3d2835106b6 0x7240e2439d899a 0x16840da834f0a42 0x8a42a282090b46)) (q (w 0x4dc14781b1025a 0x71613e84cd03f6 0x98c28c84c50b41 0x19f2131c27d04b6) (w 0x11fc3d1822d0b82 0x15142d1843908e6 0x1cc40a184250452 0x13343d4828f04c6))))) (q (q (q (q (w 0x7163d281c504fa 0x9f40e28361105d 0x1e8a0e2c39d0976 0x1e8420f85b10b8a) (w 0x1e9c3d481c505fa 0x12ec3d284d7099a 0x1f242cb41c58f02 0x9a413d874f0896)) (q (w 0x51a131c41f0b56 0x16ac29d84810a56 0x8a20a3c44b083e 0x15042a787a104c6) (w 0x7143d884bb0f4a 0xe2438842638a0e 0x494094812d0e62 0xb9c30a81470e9e))) (q (q (w 0x51e24d85070b56 0xf443d18ac101b9 0x12ec3d281470f42 0x135c3d340dd8a0e) (w 0x1ec4131856901ba 0x7ec29240dd838a 0xd441ad84f90de2 0x16ac22588f907de)) (q (w 0x242a0a3c7a1083e 0xb2412583cb0872 0x5c44178383051e 0x1f3c11685490412) (w 0x1640a3874f04f6 0x1e9c30a85c50e22 0xb9c06e85ab0ada 0x1e8425d87a5083e)))) (q (q (q (w 0x7143d8855f0f72 0x133426b87810f52 0x51e20f82d881bb 0x1ef2131c5270b71) (w 0x162427e88b90aea 0x1cd4423885502aa 0x19fc33e88451092 0x1e6c131818d0902)) (q (w 0x110c2d5856d0f56 0x23f20aac4950ac2 0x109439881371272 0xbf4388805902aa) (w 0x135c3d381470f42 0x7143d884430b56 0xb9c06e87a30d76 0x12ec3d284cd0f52))) (q (q (w 0x8643d780ad0f02 0xddc51b40ad8f5e 0x16f414740dd883e 0x1d3c13d84b8828f) (w 0x2b20aac4390896 0x107c54c418d8002 0x20bc21c87a5051e 0x151410485a31352)) (q (w 0x1ec4056827d0452 0x16d20c6c18d0f46 0x19ea0e2c553097e 0x19141e242199452) (w 0xd8608786f084c7 0x16d21c4c8f10e85 0x28fa1cec46d08e2 0x139408d439f8602)))))) (q (q (q (q (q (w 0xe8e21485948743 0xd4c2c8833b05d9 0x14ac2b343ab888e 0x221c470892b0853) (w 0x1196240867f0d02 0x11b6223835308f9 0x21542c281a509bd 0x1afc35e823d1092)) (q (w 0x15b42b389bb10ae 0x10cc3d841a58ab2 0x1cc2258c55908e3 0x157408744b98266) (w 0x13943cf44bf8f46 0x14860bf8432898b 0x13943cf8a7b14a9 0x15642d6844b0a77))) (q (q (w 0x236c05685210f62 0x4a43a7813b0de2 0x12c625880ac8a43 0x28e051850f071d) (w 0x2b42b284e507f1 0x11c21c7c4790a42 0x11c6096874f0896 0x10cc1168a810f61)) (q (w 0x11c6238857b815a 0x28643cf83cf0f41 0x289c179459194aa 0x1e7c1ad8055124e) (w 0x159c3638381079e 0x16441fd84390b5e 0x159c363868509ca 0x15942d784710de2)))) (q (q (q (w 0x11e42908711015a 0x1d3a1c7c38f0962 0x1cc2238c44b117e 0x120409b8521884a) (w 0x16b42388a550de2 0x11c62b280e50236 0x1e94056855d0a75 0xddc12e453b8272)) (q (w 0x82c3a2425d883e 0x11142d7853a8b23 0x27e4325453b8f46 0x165e22185090faa) (w 0x2544049840f03d1 0x15041d382b5078e 0x24e1c083cf0752 0x16e63cf83cf12e1))) (q (q (w 0x9a2dec0c30bf9 0xf940d940278186 0x19ec0598a0514ca 0x7142da8431004e) (w 0xe040d7846108ba 0x16c0d943e587a6 0x82c03b43e587ca 0x1a403287690cf6)) (q (w 0xf4c1c0879f0b72 0x101c45d847680ef 0x6bc105899b05c2 0x11e408883d30cf2) (w 0x2442170c07705ce 0x251c341847794aa 0xb2421c85af05e2 0xe9c15183c7078a))))) (q (q (q (q (w 0xe0433d80b305c2 0xb8603b804907a6 0xf4c2e0c04110a5 0x10e42d788fc8b8b) (w 0xd6c1e383c50592 0x1714170805f0de2 0x1241e9838100ee 0x266c21881e880bf)) (q (w 0x19ec059809302da 0x1e941f2805d00ca 0x256202fc3d300be 0xa8c1e385670592) (w 0x275a03bc381074e 0xbdc348405f80be 0x9144158aa9080e 0x2a9c020867b0166))) (q (q (w 0x153c50185bd078e 0xf4c1c0805f0f5e 0x4ec1b088da8083 0x24e21f814480bf) (w 0x6f40d489330971 0x15bc20a85890b0a 0x1e6c28986ab0c1e 0x212418a89910f56)) (q (w 0x1a1435e88e50d7e 0x26cc0ea855b0d8e 0x98c2ad849510b6 0xb244e987a50b1e) (w 0x23941c083d3078e 0x11dc3cf40b38d7a 0xf1c05987a905ba 0xf1421c89d30f4a)))) (q (q (q (w 0x1b1c342838107a6 0xe9420884808167 0x2cc3d38553057a 0x1e9455386c70d0a) (w 0xf14235843913a6 0x862059c38107a6 0x13d407a87a90186 0xf4c1c085670ab6)) (q (w 0x16e2059c0b30082 0x30c44e829d00be 0x1041c584f501ea 0x15641c083d3078e) (w 0x236a020c0b30f62 0x10605680410b5e 0x2da059c5650159 0x16b452940b78192))) (q (q (w 0x2cc3d780c98ab2 0x16d20b6c4110872 0x1e9423081e98862 0x17ca0b6c40702da) (w 0x8bc03b8ab90302 0x1e7c4dd8269078e 0x117423085b5056a 0x10e42ac80410e22)) (q (w 0xea42d48541074e 0x2cc3d7838102da 0x4740fc87808433 0x1bc403b804900b2) (w 0xcac15a879f13ba 0xe9c151839f064e 0x1e942b386c7124e 0x129a03bc0410e22))))))))) (q (q (q (q (q (q (q (q (w 0x51427e85870372 0x120442889c1082a 0x1dc1ce874f04d6 0x21543428a3b03ae) (w 0x1af436388451092 0x1e942b389bb0d7e 0x1e9c2d4856d0432 0xea41d385530546)) (q (w 0x1eac3cd843902da 0x1ebc2ac858f0702 0x120203bc9630166 0x159c363868512b6) (w 0x104421887a50b5a 0x2cc3d785590702 0x75c2ba826e823b 0x18bc2b685951476))) (q (q (w 0x11c42dc416d8c22 0x3242128731016e 0x1dc1c083c50872 0x1c442b386c70d0a) (w 0x1e942d685590082 0x266a0dcc0b30f5e 0x7e649382f10592 0x7e402a81410de1)) (q (w 0x404151802b019e 0x22dc4dd402b8e22 0xe942a083c50872 0x2cc3d780410056) (w 0xe040dc811d00ee 0x76c0b889b28057 0x156441d86e30456 0xf1421c88b70b52)))) (q (q (q (w 0x58c2a087a90592 0x7143d387bb111a 0xc141c083010372 0x159a08ec0b30f5e) (w 0x1e7c01586c70b52 0x2cc3d78559023a 0xac09c87308057 0x1094064402b8372)) (q (w 0x2cc3d78155023b 0x2dc0bf857a82c7 0x46c0aa81630e62 0x1de059804100ee) (w 0x16d20b1c0110589 0x1e944db845d08c2 0x1cc2015c02b00ee 0x112c03bc137023a))) (q (q (w 0xf443d783cd0f4a 0x23f20dcc74f0056 0x1bc402a835b144e 0xe043a7844b0372) (w 0x1e942d683cf0f3e 0xac1e887af079a 0x2a920dcc0410e22 0x82c172830b069a)) (q (w 0x22fc3e781810412 0x6e41e5864304f6 0xf3c02083810236 0x29ea0dcc02b07a2) (w 0xf343d285ad0ab2 0x71601583d10f5e 0x16b452a80770de1 0x6e421c81c50f5e))))) (q (q (q (q (w 0xf3c3cf83cd0f4a 0x274a015c02b07a2 0x1d843d84077879a 0xac0d141b98056) (w 0x16d413e8aaa8347 0x68c01587b10aee 0x11c1c7811a8347 0x15941c083c50796)) (q (w 0x19a20e2c0ad0082 0x7e605680410aca 0x7e410cc4d10f01 0x8be0c084b083f3) (w 0xf2c18081f905c9 0xe044a881a3038a 0x1bc20d1c1b90f4a 0x1b1c3428a55026e))) (q (q (w 0x71605685af0ace 0x1ea42b2822f0235 0x1e9421c81c50ab6 0x71605680410372) (w 0xf3c15a80b7074d 0x19140e2879f0b72 0x6e43d285210346 0x2de208802b0f62)) (q (w 0x7a20d1c3530891 0x16ac4b041c5885e 0x169a0f4c56d084a 0xcc404041f9877e) (w 0x8be2ad85668103 0x10b2122c191066d 0x15742df8abd07fe 0x1af442386bf1092)))) (q (q (q (w 0x12b436e42638b52 0xdf44d88596857b 0x12943ea83b5055a 0x211447b81db054e) (w 0x110c2af86e10dc6 0xb1656082cf092a 0xdf42cb82ad0035 0x148c1da82a70076)) (q (w 0xb3c16289db0faa 0x23dc37088450886 0x125437181db0c82 0x238450c845e8037) (w 0x16ac37286850dc6 0x6a01dc5610886 0x14256803b0da2 0xc1a00dc6e303b6))) (q (q (w 0x211c1da83b30a6a 0x3642db403b91ca 0x1a2c49d40d581aa 0x1e8a06cc55503e2) (w 0x76e3d087af0002 0xb161bc84190735 0x56216ec0b90ec5 0x8f40d0415987d2)) (q (w 0xb862ad84f68343 0x120424284151435 0xfb454642f7942a 0x28c1cc43019156) (w 0x140415682ec8147 0xab62758611066a 0x26c2df831b1279 0x1b1c49386bf1092)))))) (q (q (q (q (q (w 0x26e2d485590ace 0xab419a80330b6d 0xecc1be837f028a 0x27c43548a3b076a) (w 0x211c304860b0c0e 0x75c51d403390aa 0x159412242ad9522 0x13e0df804e848b)) (q (w 0xb720dfc5571161 0x15dc08f42dd818a 0xc162d48abc823f 0x1aba06cc27901b1) (w 0x13a40d043079562 0xc2e27586988343 0x20218ac5550ba5 0xaa40cc40818ac6))) (q (q (w 0x5e62b181788333 0x1272070c29501c1 0x1642fb42958aa2 0xcae2b083b6864f) (w 0xf1a0b6c9a702d9 0x107214ec29d053e 0x13443f1433186ae 0xd0413485931186)) (q (w 0x95435e88550366 0x215c2b3824b049e 0x25fc1bc87b30ada 0x13042f08399055e) (w 0x23ac08085a90ab2 0xc2a157c5a90ab2 0x11f446181d7066a 0xcde2d789bb09be)))) (q (q (q (w 0x34a1a0c0c10435 0x118437a40d3899a 0xce419d84de86c3 0xcd419984de8673) (w 0xcd631582fe8667 0xdfe1bb8879133d 0x6ba1c7c03f0459 0x1ada1cdc9e7080e)) (q (w 0x2c4168439d8886 0x28921d3c2030182 0x14fc47743a98a7a 0xefe20780fc876f) (w 0xf962ac85ad0acd 0xe4c1bc837b02e9 0x109c32a41758732 0x6cc1fb43ed8832))) (q (q (w 0x62c1c582e701ca 0x8dc4bc880687ff 0xffe25087a307fe 0xc120fcc4c303f1) (w 0x212442284fd13d6 0x1a1420a84808833 0xab220ec4430d8e 0x13443d444278886)) (q (w 0x23842b3855b0236 0x10b605685650d02 0x1afc42481490b11 0x1ea42b5855b0ace) (w 0x16bc13e89ab0b46 0xd6c37881fb015a 0x121c01587b112a6 0x52605680b70b5e))))) (q (q (q (q (w 0x254c0a489510f3d 0x10b405685af016e 0x2b605680410b5e 0x2de1a982cb11f9) (w 0x52621d837d1115 0x1aa417f850114e1 0x16fc0d085888597 0x6ca0d0c5a90ada)) (q (w 0x134408d442d89a2 0xe8a217c0b301ca 0x1bc4355812d05c6 0x1c9423684010c1e) (w 0x1e6c3d5879f0c2a 0x221c396856d095a 0x249c35e88550d7e 0x1e9c2b386c70d0a))) (q (q (w 0x1e8420f85ad0ab2 0x2cc3d787b106ca 0xf740aa848085c7 0x1b1c20f868505c6) (w 0x16b42ac856703b6 0x1ebc3d083650f62 0x131c21787110166 0x215c2ba830a82ab)) (q (w 0xb8e2d6855908da 0xeb447a82a30755 0x1e7c17184110846 0x61c33d81590186) (w 0x109c2a085490416 0x1a14114822d0ed6 0x1b1c1348855124e 0x159c20e89bb0d7a)))) (q (q (q (w 0x1e6c3d584ab036e 0x110c2d68559095a 0x1042b683650f46 0x1ec405987af02aa) (w 0x55610c842f0e22 0x1574099805f0e61 0x46c05987af0f46 0x2cc26884cf0f3e)) (q (w 0x8662d787a480bf 0x2cc3d785a508c6 0x2cc020811a85c7 0x1e842c7818c8083) (w 0x17c26881550082 0x17e1a984848083 0x1e8a0aac35b158d 0xd9616486bb0bb6))) (q (q (w 0x108c23e831b0b09 0x120421284b88637 0x14ec37843a3888a 0x2aec2128731026e) (w 0x1ebc1d883a30236 0x1ea42ad8a7b0166 0x46e05987af0082 0xe8e240844b0319)) (q (w 0xf2c1e2854503f1 0x9f453b88bb0866 0x10411787a883f3 0xe8a1d5c0b30f5e) (w 0xeac3638685083e 0x46c3d180ad0f42 0x4a405983a08237 0x1e821d0c11b0e9e))))))) (q (q (q (q (q (q (w 0x12fc24380ad0842 0x1cc41d0879f06b6 0x1ebc09681250de2 0x1a1408d874f0166) (w 0x1043d4822f0d8e 0x98a056c0b30f5e 0x1064284826b0066 0x1b1c4938855032e)) (q (w 0x75435f8845054e 0x23944ed84950526 0xce2ad85670d7a 0x1ec408dc27d04cd) (w 0x276c28381710066 0x125435e88e50526 0x1e7c35d87a70ace 0x1e6c3d584e509b6))) (q (q (w 0x402087a90ab6 0x4bc3a780b30f5e 0x1e940d980ad0f4a 0x182c1654033815a) (w 0x1c443c287a684c7 0x1afc44388db09b6 0x1043d4855b0ace 0x10ac0d980b30f5e)) (q (w 0x2b43d281390e62 0xcc3d1802b0f42 0x2b43d281b3098a 0x6340dc87a08057) (w 0x1e9401987a30056 0x36c1da402b815a 0x71455781da8067 0x123c2d286330a2e)))) (q (q (q (w 0x16a43d8827d0912 0x2b605987af0056 0x1e9c30a85c313bd 0x26e426d83d502e2) (w 0x118c28385450926 0x175c21582e31352 0x1043d487a103b6 0x2b408f834504fa)) (q (w 0x16a43d88731027e 0x4e401580b30f5e 0x18f4505832c831b 0x145c02a84bd0b6a) (w 0xd940e581c90a0e 0xf842cc85a50f3e 0xd1413e80410f52 0x26740a086f1023e))) (q (q (w 0xac2d487b103ee 0x1e8c06d80b30f5e 0x1c44056818d0372 0x2b6097874f027e) (w 0x141c1a184e50d75 0x15e20e2c7a30f52 0x71429285a10a0a 0x16d426d87a7092a)) (q (w 0x36c056843908ce 0x6c40c681b90f46 0x1043d481f7133a 0x1ec408f834504fa) (w 0x2cc3d7802b0b52 0x1d3c09f87110272 0xac10c81b3025e 0x112015c0b30f5e))))) (q (q (q (q (w 0x1a2c0154041869a 0x2b611a802a808b 0x7dc4ce81030645 0x16a440485650366) (w 0x2ce2d787fd11be 0x1fb20c6c31f1261 0x11bc48041b987fe 0x76e2ae8566838b)) (q (w 0x1faa10cc20305f1 0x13843aa429389c2 0x2540b985ee8597 0x5ce1f9813310ba) (w 0x10a171c55109dd 0x7f410b84e302a6 0x94c37982931176 0x172436c82e30056))) (q (q (w 0x5cc1c9866311b2 0x4cc26b87370fc2 0x233420f83f306ee 0x5ce42e856510c6) (w 0xb2c3a580530fbd 0x1cdc2a088ad0f9e 0x29c09985690526 0x5cc27187870aca)) (q (w 0x107c1c9417389c2 0x1d5450783168527 0x16ac22180dc8597 0x5cc3b985fe85f3) (w 0x109445b8a9e862f 0x27fc39b856d0b56 0xf8c3ef84430406 0xc7e26687e30ac6)))) (q (q (q (w 0x17843aa842b0421 0xfdc09c812f0e6e 0x17fc4bc831f0fb6 0xd9c3f542118762) (w 0xac0b984e10422 0xef44b24211862e 0x9a43bc431f89ae 0x9844638229012a)) (q (w 0x92c50743238406 0x1cdc14a84210687 0xc7c3f5844b0646 0x1f7c3ed87d10eaa) (w 0x26243dc84e309ae 0x13842a884cd0fba 0x5cc18b802b0422 0x155c3a6893e8423))) (q (q (w 0x11c01f82fa852b 0xbee2318598807f 0x20020a3c1470451 0x1fea18bc55d0ab6) (w 0x1ce218fc8090002 0xae2191c73b0002 0x216215cc9ed0002 0xaa1a2c2030aae)) (q (w 0x8d438b434d92ca 0x6cc09a80ac86cb 0x4d626a813f0e2e 0xaba1d0c1030159) (w 0x1f844ce87eb0856 0x7dc05684db0206 0x1c5c09c87370366 0x4fc26a81350fb6)))))) (q (q (q (q (q (w 0x16b42258a06815b 0x9a413e87eb0ab2 0x1084094828f0eaa 0x16bc1c441358e6e) (w 0x4d4125825f0bde 0x4d639b842103e6 0x1d5422586310fd5 0xac257812914fe)) (q (w 0xabe2d781350e6e 0xabc10181290595 0x51c12587370842 0xe2209ac13503e2) (w 0x1a1444a42af84a6 0x107c2ac85670d8e 0x1f7c09981348597 0x1d2c3aa4135815a))) (q (q (w 0xe2609987370252 0x9f44d58439157d 0x4cc39b83890fd6 0x1a2c14486928747) (w 0xaa1d5c2030fee 0x2b43ef83ab0746 0x2afa1d1c1350fb6 0x10ca1d5c7dd088a)) (q (w 0xe0433c83ad94fa 0xe243f583ab07a6 0x1cdc09487550fbe 0xa2441b43ab8266) (w 0xeac01582030fee 0x2b409a83a30fb6 0xe8e4ff802a826b 0x10943ed8737046a)))) (q (q (q (w 0x9a42b68a9f083e 0x156413d87550896 0xeae13e87eb0b5a 0x1e1a1b2c13506c9) (w 0x1f7c1d5870f046e 0x1d54225811c8757 0x1cdc1b387eb0fa2 0x1c5c1b2802b0756)) (q (w 0x47605687df026a 0x32427282371535 0x4d62c7802b023a 0x1e221b2c7d10055) (w 0xeae4ff823709ca 0xeac11b84e50e5d 0x47409a841f084a 0x1f4438541358056))) (q (q (w 0x16b40d283ab8896 0x27fc38c841f0e46 0xcda0d2c02b0e12 0x212442a86850636) (w 0x1afc35e86c7083a 0x215c2b38255049e 0x10942b685ad0ab2 0xf5606c8836866f)) (q (w 0xb740ad43e18056 0x155c1c083cf13ea 0xcdc38d8a890e32 0x156401581a50756) (w 0x6220adc0050b5a 0xa7452f81a58c6a 0xb1a16ec3dd0532 0xb7444b803f073e))))) (q (q (q (q (w 0x80c115889b07ba 0x5960b283408757 0xeac16f83630815 0x8ac44d83dd05ba) (w 0x225c1e142dd8406 0x107c54f843914a2 0x3643fb816505ba 0x20dc1f3868b04d2)) (q (w 0x80c1ee87d11136 0x15b42d685590b1e 0xac4a78a9e8683 0xeae2b685ad0ab2) (w 0x1a409983070e71 0x107c212889d01ea 0xd0450883ab0822 0xc1e2c7802b02b6))) (q (q (w 0x107c21281330e71 0xc1c1f483ab07c7 0x56c1a0858f1422 0x47401587d10056) (w 0x109439c415b815a 0x4d40ad4307883e 0x3140ac8344826b 0x13941ea80010fde)) (q (w 0x6960d2829c82b7 0xe7c1b182c7007d 0x69416f88970816 0x1a2c0b287f709ca) (w 0x25cc44d83e701b2 0x1ff443d87d1106e 0x1e3201fc20302b6 0xfc38e84e5046e)))) (q (q (q (w 0x474056858f026a 0x13fc0d4403f8056 0xcec28986ab0c1e 0x14bc2b784b3096a) (w 0x23942c685891266 0x109435f86bd1092 0x209c52d85af0ace 0xd9c41687d70e92)) (q (w 0x1a2c0f881cf0d26 0x92c174820302e2 0x97c273825f04c2 0xf740d241358406) (w 0x1e6411b872902ca 0x296c1228629138e 0x56e13c81f10406 0x69420f8953112d))) (q (q (w 0x1ca43fb83dd05ba 0x9ec1018799046e 0x1b1c34280d904f2 0x56e2d7815b0ace) (w 0x56c11b81650e51 0x56e0f884e50f32 0x1fec0148557126d 0x20240ad8836834b)) (q (w 0xba44b981a50002 0xd9c056811d026a 0x9ba01fc02b007e 0x1c6208ec1a90c5a) (w 0x10341cb41358296 0x29605283ae82b7 0xed201cc0390fb5 0x9e434941a5924a)))))))) (q (q (q (q (q (q (w 0xe601c87ec839f 0xc2a137c2e70421 0x18a401542dd8676 0x1ce406387c085bf) (w 0xd064bc802a85d3 0x18fa14ac2950055 0xaa1a2c4010332 0x92c1324363955a)) (q (w 0x60a1cbc41f0806 0xaa0c1c43b082e 0x250c015426184c2 0xb2e2d682ca8757) (w 0x2ada0a2c2c50289 0x32c01542c585b6 0xb6e07c86028197 0x5220ddc5ed0375))) (q (q (w 0x110402f4149882a 0x2f605e802a80bf 0xaa1dac8370055 0xc4c0154207840e) (w 0x1fbc0d7871c8627 0xf560c581b30ffa 0xfce33186db125d 0x10ac1f985e70219)) (q (w 0x5760ae802a87e7 0xaa10ec21d0055 0x88c01542218442 0x87e10f802a8447) (w 0xaa12cc2590055 0x314015425f84be 0x86e10d802a818b 0x33a1ffc8390055)))) (q (q (q (w 0x31c01540cf841a 0x2d605a802a818f 0xaa058c0b10055 0x30401540b98172) (w 0x336066802a8183 0xaa206c5510055 0x155401544178aae 0x5860b0802a883b)) (q (w 0xaa101c2030055 0x24dc015416982d2 0x10fe2d9802a885f 0xaa224c65b0055) (w 0x8c015436786ce 0x117e361802a8047 0xaa233c6b50055 0x226c01542b38566))) (q (q (w 0x6c610681b088e3 0xaa23bc7d90055 0x231c01544038806 0x36006802a88fb) (w 0xaa1dec3bd0055 0x1d340154493945e 0x7760ee802a893b 0xaa252c7c50055)) (q (w 0xa6401544a79296 0x91e123802a8533 0xaa09ec13d0055 0x5f40154497892e) (w 0x12c6260802a82fb 0xaa1b6c36d0055 0x81401544b992e6 0x40e081802a840b))))) (q (q (q (q (w 0x175a057c0af0055 0x179401544bd841a 0x13062cd802a897f 0xaa261c8af0055) (w 0x1fdc0154315862a 0x137e276802a898b 0xaa276c7cb0055 0xb401544ef8f26)) (q (w 0x6fe0df802a805b 0x58a06cc0d90055 0x8340694163841a 0x8361d4802a81a7) (w 0xaa1d4c3b70055 0x200c01543a7874e 0x86610c802a876f 0xaa0b2c1650055))) (q (q (w 0x65401542e985d2 0xb8e171802a832b 0x2b2015c3970055 0x2bc12243978962) (w 0x10ac1cb40af862e 0x8e611c84be848b 0xc7c11c82450ffd 0x6cc08c80af06ce)) (q (w 0x4fc09c83230856 0x2be3f680b30aca 0x116a08cc42b055d 0x15b42c9883b067e) (w 0xccc19c82f28473 0x79e2d481e6848b 0x1bca07ec40901f9 0xabe2d584250906)))) (q (q (q (w 0x1f6a18fc56d1565 0x94c4e543978faa 0x120e04a82208813 0x35a191c3230e8d) (w 0x131c41240d79052 0x221c33f8a1889ef 0x13fe20f83771256 0x61430c8045051d)) (q (w 0x4dc418874704fa 0x7ec41284ff0b56 0x197c4a384010e0a 0xaa420f83771256) (w 0x13dc40e80d70f2e 0x107423e4185888a 0x1c9c00180a504c2 0xd0c41844f7812a))) (q (q (w 0xc5620e831508fa 0x13dc18a80ab0631 0x199c44383af012a 0x6142d887d5103a) (w 0x111420f80d70f2e 0x4e4409418586ee 0x13de2158318862b 0x61440980d70365)) (q (w 0x107c18a40d78002 0x2443a382610806 0x207415485df110e 0x61620f84d28123) (w 0x18fc20081370e09 0x3b400182610806 0xaa40c280531026 0x207402c818b01ca)))))) (q (q (q (q (q (w 0x100c2ef40918122 0xc18ac42b01da 0x39415483ff0e8e 0x2d418a87468803) (w 0xf9c0ae821b012a 0x22ac15484011196 0x40e081820310de 0x1ca18ac1370005)) (q (w 0x42429b8255054e 0xdec07b808f0216 0x264c30e85cf0012 0x196432f823b0bce) (w 0x1d1c21583990cc6 0x15432e8315026e 0x1e5c08180510096 0xaa43e982e70122))) (q (q (w 0x2607283e1103a 0x17a41bc84510c25 0x1b4c153850b0c22 0x1a6c4c9861f139e) (w 0x196432f823b0c7e 0xaa421583990806 0x1ce2af84950ada 0x1d1c1ff80b51195)) (q (w 0x209410d809500e6 0x1e5c45582df02ba 0xf8440e87d3003e 0x97c0db84b902e2) (w 0x20c410180d70e8a 0x6141cc407386ce 0x23e0c5869511b2 0x107c048c5ab1129)))) (q (q (q (w 0x221c409867f0207 0x185c29a83950272 0x39c047c2a9011e 0x232c05a821b029a) (w 0x1cc1b3883104be 0x1d1411183e1103a 0xfea084c2030012 0x87429f8a7d0272)) (q (w 0xb9c1c5808f029a 0x20c43a2825f01ca 0x39c10184b906ce 0x241f0881d0212) (w 0x2603980d7100e 0x19fc0d981031025 0x243a3842b0806 0x97c41880730316))) (q (q (w 0xaa4101874506ce 0xa0a004c3e1103a 0x13dc201867f0122 0x1141f0881d0552) (w 0x1c9c45d883108e2 0x204a004c2030012 0x22ec418813f06de 0xb6a039c8cb0416)) (q (w 0x2140f5826b049a 0xdec155807b0b6e 0xe640ba85390a62 0x19f42e888871242) (w 0x112c23f86890cfe 0x15c21080ab06b6 0xbcc166817480f7 0x19fc34088870c82))))) (q (q (q (q (w 0x10e40c3847f104a 0x1ec41881f90866 0xc43e9879700ae 0x2ac09d870506b6) (w 0x204c09987470842 0x1d2c4184085827e 0x1d1c042817f0866 0x1cc09f81331026)) (q (w 0x9f40f9828e80e7 0x4cc3a3874b1062 0x2072042c13f1026 0x19fc26d888701d2) (w 0x10e428a847f0312 0x151441886330b42 0xa24114822d0e96 0xd6c00581ab010a))) (q (q (w 0x1084055813b0e0a 0x4fc40981330e8e 0x23e2d08830810b 0x1ec23f82d311f5) (w 0x1e5c02b808f0896 0x20943bd81e30a8a 0x12ac1f38745045a 0xd6c210808503e2)) (q (w 0x4cc40987050e8e 0x1f4c039813f0276 0x1ce41480d7100e 0x4cc46f810f0e75) (w 0x216271880680f7 0x1cea047c9930ae1 0xa2410241038266 0x100c110843904be)))) (q (q (q (w 0x53423f8095081a 0x66434180e90efa 0x18fc4a38887108a 0x1ffc1ad82a9138a) (w 0x133440084d70422 0xbf437d87ed060e 0x2243fe81330276 0x21640380850f16)) (q (w 0x1bec157835b0421 0x201c099813b0e76 0x4440428a111012 0xd02042c0890ffa) (w 0x201c042808985c6 0x2140948758810b 0x3a40a68482810b 0x2782084c8870332))) (w 0x10e4099828f0496 0x237c04289ab1082 0x11184fa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,9150287705672744869909),(2,548888),(3,17114579103),(4,9150125539249365614623),(6,8412688192242478899252),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,948327659004252305221149712408),(15,876630),(16,126034243265919892595023877),(17,103363288014900),(19,8117540287059971874949),(20,139649050722388),(21,126035239516224855491510324),(22,972894630654926900),(25,12617996332615759814681),(26,123151744991256),(27,32038784983802034472189980),(28,9187505487084370067540),(29,1022627332851361306150976405544),(30,761166616981053492),(31,8120762420),(32,126457260597391),(33,1376296),(34,12685000756),(39,1207024624592855044),(41,1843241),(47,12987084341975980826697),(57,74959046060272253382598687),(59,1148541614467752146),(61,64683176598069647839404049),(64,13209409044479287631951),(66,117658012811350),(68,16711360564),(69,9371648634557662142485),(70,10884056434532395089986),(71,1914086473259843620),(72,1585336894333091871),(73,17614238573113873849913672600012554271),(75,8264843990133075779605),(76,31133566511758590756855830),(77,572023678297514054),(80,2150158270771006118226982751887364),(81,6896281736338326593711902633959430),(82,12544222867120810532889),(83,17114800344),(86,15100485704),(87,1013427578130604118),(88,84122639949876),(89,117656402206806),(90,86321663205428),(91,38689205319404632274444296),(92,117107988783156),(93,17114300585),(94,86321931657268),(95,123709756735703),(96,84122639835188),(98,117108257234996),(99,86321663090740),(100,572023679639863388),(101,117108525670452),(102,117107988668468),(103,5756068780064155664437),(105,1121520016501710901),(106,14647012049144898576388),(107,1116940542048542751),(108,15369494580),(110,4722803383716385824788),(112,983027758704023976658424029188),(113,108205022599515166208704582),(116,12544240884268099248148),(126,995397782834741403),(129,117658012532764),(132,1032515743806499446031731204148),(135,4464643543924954341393),(136,1148544912935034966),(140,4722911465157358231572),(141,17114710182),(142,3910993502291873857566),(143,17114603739),(147,84114653020176),(149,5829873772402676318229),(154,136903425425432),(158,125905423990836),(162,567608602201826483319018039991449652920346),(163,1556668),(164,4722897960958096498758),(165,136903425990740),(167,36875964181952423195385885),(170,12101501001654193168401),(172,117111478493317),(173,139654822879418),(174,95119098552372),(176,92919806599220),(177,702645114753835061),(178,846771847970201652),(179,7822320286348798533641),(180,125905155432500),(182,519972726879284732752113880854493550583838),(183,572010485164728380),(185,16711360584),(187,10267901980),(188,33249260523596731722121289),(190,1008923425862000692),(193,38689980096168726517489686),(198,1711438235332878405),(199,7261914757906635710466344683380773),(200,139654620700759),(201,140202632265900),(202,1409076),(203,14093889002891228200991),(204,15385039471619370197028),(208,940872817716188205041167220764),(209,12987084341975443906591),(210,38689205319407381590360086),(211,4538385486423817625673),(212,1769972931565568044),(215,122060220833945),(216,103915594154037),(217,1843368),(218,12483674284),(220,7896161273952589914137),(221,3969676941845516742880371011539385401087426564),(223,117110606028852),(226,9408956492909435781240),(231,15503605935),(236,130870278536229392593764366),(237,206716776947799),(238,134153237831732),(240,13134568225872584286281),(242,16040476847),(243,69827109437534),(244,572010485298667549),(248,1564844),(250,17114710206),(255,5608467797629438206005),(256,2924897),(257,1466420),(259,12013690932),(262,137999716352052),(263,1032478869355378394698168442901),(264,2039880),(268,117108995465268),(269,103365100077108),(270,1098981675118133300),(271,1098981675118002228),(272,1098976176620339252),(274,16711868569),(279,206716776947815),(284,4259616578595100560417691686305458970920730654),(289,130870721258093759498174490),(290,115464517409333118082031624),(291,968391031362986036),(300,12685107252),(301,12685000861),(302,38689980096166527360032793),(303,12684992564),(304,12684861492),(305,517250467517942054805781706398868737212460),(306,15385161071558088228924),(307,140203706007718),(311,2040009),(312,1148515767353024535),(313,316951037030921854098338201620),(314,12617908396),(320,13208400238163494690863),(322,17114652862),(323,12618104421206980812825),(328,80273342496835),(329,1531277205324840980),(330,65289927318511755197464628),(331,14094456456996113440862),(332,689132665597231156),(333,108311694327940),(334,972895726811005060),(335,116008275722372),(336,124804368744580),(339,1603336999258398793),(342,115457138711701986000691247),(343,4685909895568496697373),(344,4722902464557925236796),(345,17114169396),(347,1603411766250586148),(348,8043744303019680432249),(349,990909029500002437),(350,59485508650031222213458178638443257922),(352,1008928926440464542),(353,1026932878649892996),(354,65289927291497307480203399),(355,1026937276964839556),(357,572023679639789599),(360,109413353537668),(363,262474421489161483201370275844),(364,31133566520768538924982345),(366,4095636590562067726380),(368,906280312266878369298641436742),(370,1035941177416278150),(372,7822090597270244720668),(373,109961431023644),(379,58488628225438174069524733854570889260),(380,572010484829167636),(381,140202833797292),(382,16711852185),(383,15053020595190753755202),(384,65289927305010855410024617),(385,112709740839044),(386,1711437685510209596),(387,116558702321757),(388,113809252466820),(389,4095636594410358423596),(390,8296352310013454361379438493581316),(391,120406322233476),(392,32947139744644019507281964),(393,136901815214132),(395,126458199482487),(396,136349710483484),(397,114860939947745492144472141),(399,519972726879284735471680412102452679376927),(401,1117010369560412188),(402,129661279064764051601522700),(403,1022569605905532875519182446601),(405,1022608294040702414950687760406),(408,12987084341975846592585),(409,1720444884764729423),(410,11695713173775615361090),(411,38387859321731160748867613),(412,1720444884764713031),(414,562209947727090106860807830451635083665478),(416,16711876660),(417,851250155071701023),(418,2048763558144870203021163397152785),(421,1144045712428294318),(422,17114578996),(430,262470492148165809933201719312),(432,1013430876934693071),(433,1121499673254854708),(434,1302580),(435,2089012),(438,36574359929860822372261940),(439,74959046091816693838290975),(440,4686017986908497043529),(447,31133049971391631775154196),(449,2393579379407060383555913190260761),(450,12101528023251822903303),(452,7379386750052306845749),(454,6442696728),(455,12751806599),(456,240188780772717486580787871764),(459,846815067318801235305585868882),(461,40545997678425939389197684878613880980),(462,124826313813707115968782409),(463,1144037465621373086),(464,103915191214105),(465,14295474228),(467,109411675840564),(468,116009483796532),(469,1098981675117879348),(470,1148536666665402503),(471,1531277205459083284),(474,1556532),(475,316949224416987204598672818205),(476,125354594041884),(477,12618009843414641926169),(478,9408960999258379182132),(479,1004404982089482395),(480,4722911472856557330452),(481,8191327264453851922564),(490,8190786761575905959960),(491,954875284679073924),(493,576527280676446275),(496,1876020),(497,116558500995165),(498,206716709838945),(499,1425580),(501,977398225181523992),(502,262472305979648617592566333456),(503,572016532814282837),(504,13023865238483448176678),(505,4722749321825266860044),(513,126037453125510951858634804),(514,129661795582611912733114394),(516,14020102023847476633629),(517,76775054659769705311027358),(518,16712114228),(521,520008285837809994842040350235648829612094),(523,16443416628),(524,15385156581153674379309),(526,16443547700),(531,115457138711701986202017839),(532,206716776947795),(534,1892577),(535,134153036398644),(537,2089126),(539,115457138711704185628008527),(543,136901815468084),(548,136900204724276),(551,689120568419278935),(554,2089137),(557,2150173131189928875084353894891550),(559,7969952822025031721012),(562,316949223789779896643116245065),(563,968391031027605556),(564,11274723353),(566,106390195064580722184020041),(568,1433652),(570,8265100695865148883040),(571,136347495333918),(574,134153036267572),(582,1117019711852445749),(584,1855527031841275912),(585,959348643239198748),(587,990910129816936500),(588,15436906723),(590,9002898420460879396916),(592,3557105689),(594,968358592548855860),(595,136903627317300),(597,1892524),(599,11275280437),(600,316949224416987208447768993844),(604,1359924),(605,2040033),(606,702645110458195989),(607,125906699231284),(608,9003019995657095512092),(609,1098981673708707892),(610,959370086669557812),(612,972894631259168916),(613,386578382959305066761281567924922548912145),(618,1843401),(622,123314344747336098625716290),(623,532373459644927459483718492212),(627,11946786982),(630,1126034062429536308),(631,136900875812916),(632,15503130696),(633,1603340297994674249),(634,968391028141875336),(647,32039670540121858879045636),(648,1648378493358686254),(655,1144045712428351662),(657,13208364209366677250121),(659,15237474527328594370598),(660,1121512865649033269),(662,14093889002891697963059),(665,75264635291042614890528920),(678,1585336894333108309),(696,1603338098971279396),(712,1409171),(716,17114579116),(733,12544240880419607224340),(735,1711437685510209628),(736,972895731307323527),(737,1616842849465696276),(739,12101392913613734617113),(740,3547445),(741,83569326497816),(742,14315015698960621871108),(748,1008889887535661109),(753,3547417),(755,3547421),(757,3547423),(762,2251609936497299083896645445173292),(764,3350823),(765,123709488251078),(768,3547433),(770,128150638163960843855085594),(771,1783483730447679532),(774,14352044320389790793794),(775,14499618272979467206722),(776,14942340130748496445506),(777,124826092304153396034289690),(779,13134536697925339783204),(780,30528513261097222461005853),(781,1026930671908069381),(784,3350841),(785,126035018123768025208995866),(786,8486403073003550941265),(787,881487060563713988631305281572),(793,17114808542),(795,12618144960200965808201),(797,80273342496875),(801,1360031),(803,9003002018649834406021),(804,1026900988382969956),(805,14610298737421724516418),(806,900800198816596040),(807,954843394345042004),(808,1143994578694602878),(809,963850593599782998),(814,9150485859658302169097),(816,14093889002893308969022),(818,24181209932193064376500232),(822,3514711),(824,1035908187637710950),(825,684627416702812184),(826,1008886589873487968),(828,8486470664937689784454),(834,3514721),(835,657604719426961424),(839,1071986468787429552),(846,136349642825769),(847,3481959),(850,954846692007116853),(851,269902968788186869195566759980),(854,1117012568181407864),(856,3813528799070654743725735785775196),(860,17114218668),(864,12101528027100852330564),(866,3088743),(869,115457138711697587953852447),(870,9371972920119111884869),(873,886464204399436202458544152644),(874,2150170653798176453410861072367660),(879,945889557894546081318667804697),(883,69521536649080877033783430),(887,981897982155882520),(889,1711437683899146269),(891,900803498021822473),(897,1144037459312451680),(902,77077507502623844480827526),(905,9371617095063800545304),(906,513186355233304162831604720116821339480134),(914,1531279404750774345),(918,1878071420136366157),(930,1458348),(933,572010482547023901),(937,711649014467035166),(949,1720444884026662999),(950,12101519016052702519301),(951,12618577305764924899401),(952,38387748641266716813729821),(954,229254953082957),(955,13134536697925339521029),(961,14020102023847946395693),(962,102762421323924269040902169),(967,12544222866020157857817),(968,1121514519010779269),(970,106390195064580722184085584),(982,123153758814260),(988,16711868629),(998,31133566520765789206003734),(999,1458335),(1002,12618036868861838114889),(1026,115457138711701986000461855),(1032,17114325164),(1047,1523889),(1049,12618036870511105556559),(1050,103367843513964111937658905),(1054,1585337444088782921),(1055,27808430166968156451012616),(1056,17114652849),(1058,3416421),(1059,3383639),(1060,3416445),(1061,972875386315767943),(1062,38690127719664211100139600),(1064,4722915977556031946829),(1065,118761685950662),(1066,3383679),(1067,69827109290044),(1069,13208400242012121243718),(1071,977365239832674376),(1072,977347095474798616),(1074,85837127803408787481796628),(1075,210565067645046),(1076,129660762533411989328805913),(1081,316948316947827721182829494294),(1082,316951037953367154071282892892),(1083,1724949032537407568),(1085,977365238222078024),(1087,140204511649982),(1088,572023679639601183),(1091,3416405),(1093,316948316947827721182829494342),(1096,968384434159108228),(1098,12987084358469326438431),(1099,999917878962102407),(1102,689132662241525788),(1104,7379386762146062336052),(1105,9150274193224595308596),(1107,8265145769249180598430),(1110,1103491867922202676),(1115,1458239),(1116,12618036865012607426579),(1117,2089138),(1121,314470321470415540720478142508),(1122,1531277205727518788),(1125,1116972980930379896),(1126,977365239832690760),(1128,31133566480230643780583444),(1129,38689205310396333575143444),(1130,76775054659769705579135131),(1132,3514709),(1134,116558500986964),(1135,117658012614742),(1136,3449209),(1137,12987084358469326430237),(1138,3383655),(1139,136354877857879),(1142,1697927436450889788),(1144,1535797849798443068),(1146,274854729019115366590001463342),(1150,38689205319400783581069320),(1154,99135643833552435346219033),(1155,1711434386035712092),(1157,4722915975356807348284),(1158,4722915975356673032252),(1161,118761685328007),(1163,4722911483302253396048),(1165,9924825742699498405954),(1166,15385071001765033975876),(1168,12544222866021097578525),(1171,3514697),(1172,10268442652),(1173,12544240884268099321929),(1177,1711438233319464989),(1187,3481929),(1188,13356122247),(1198,314472436684757990846494875668),(1206,140200484135007),(1210,1531271707766267924),(1213,136905574064343),(1214,11946737823),(1215,1531270608053313556),(1217,16711950549),(1218,1535771458297954312),(1219,2089182),(1221,1458215),(1222,1607855443903610940),(1225,3481957),(1227,1603340847884836932),(1228,972894623742074901),(1229,118761685827731),(1230,17114300592),(1231,12618036865013211799574),(1233,576527278931599420),(1234,140202833731774),(1236,140204511600855),(1237,140203236507838),(1239,15385161085301983690829),(1243,123709958054101),(1244,17114218662),(1245,69827109306430),(1246,12101424440460527869977),(1251,15503605895),(1252,108203214782563296289038374),(1254,140204511314031),(1255,13208400242012121243686),(1257,1148541614534877394),(1260,38689205310389735699652616),(1261,13208332683068834390054),(1263,13208413752811003355174),(1274,972895731106521223),(1275,38689205310393584326328328),(1280,11811676221),(1282,604183655912936430039030988932),(1287,572010485164507167),(1289,316951037030921850248503730201),(1290,1585337444088922189),(1291,13024261573945039175774),(1292,1585337444088922197),(1296,14093884494344469856318),(1297,7822068058931142991945),(1300,1040450275608510599),(1301,1873550777609060432),(1302,2039848),(1304,9371954918371362455710),(1308,2089211),(1309,14093889002893308969054),(1310,140204511314095),(1315,262470492037476332790507159556),(1318,292182262422703458124738830358),(1320,122060287959187),(1322,12987084341976450539537),(1325,139653412757623),(1331,136904567431321),(1332,12618144951404268347417),(1333,15975150612950527803412),(1338,1585337444088922141),(1339,1728702),(1342,972895731106242695),(1343,4722803383716251344925),(1346,69521204589670402100879494),(1347,226507986247798),(1349,12752224431),(1350,69521204589670402503540870),(1352,14093889002891698167870),(1354,316948316947827721182829314070),(1355,544988887534764092),(1358,12618036868861838041110),(1359,316951037953367146924255969342),(1360,1876193),(1363,118761685926095),(1364,9002984002601856114836),(1370,545000432608125008),(1372,1035941177416278183),(1375,544988887534444573),(1376,4685968447312595968073),(1378,1360019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756097 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc27282330f15 0x44418b807b0fba 0x1ee09d86fb010a 0x1ec38d82370f15) (w 0x4441d080ba8223 0x11205dc07b0e36 0x7d438d851908d2 0x138c22a827d051e)) (q (w 0x1ee03d80bb100e 0x88205dc5af0e05 0x92c23e41118172 0x616221833682eb) (w 0xbb20d5c44b1009 0xbfa0f1c2a506ae 0x201a0f5c45108b2 0x1ab20f9c7e9153a))) (q (q (w 0x13cc40c41f988ba 0x58410d42058fca 0xaa4047865e8447 0x233444b408f81d2) (w 0xcf2126c3b10fd2 0x211c199850908a6 0x191c067428390aa 0x1504101820b0992)) (q (w 0x10c40d981390602 0xe0405f8aa70dde 0x65a05fc3cd09aa 0x9a405f871b10ce) (w 0x16a42ac827b0e16 0x1c7205fc27d0e52 0x9a439380bf1102 0x9ec385827d0e52)))) (q (q (q (w 0x6c22b8a20817f 0x1c8438d871d0abe 0x153c3dc85691306 0x1ca413480bf099a) (w 0x1c7c13d870b04fa 0x2fe44087268037 0x2fa0cbcaa10035 0x6c0cb871d09ae)) (q (w 0x1c2c13e872904d2 0x156454f401b84f6 0x136c25740bf8e4e 0x135c393419781b2) (w 0x10241db4197832e 0x1afc42481390e12 0x16a438c80ad0ace 0x15b425d87270ab2))) (q (q (w 0x157c54f41b38e3e 0x2fc22584cd0e42 0x1c7422585ab083e 0x6c38c81970366) (w 0x9ec394870b0ada 0x10a00dc26904fa 0x68c04940bf897e 0x1ec404409385ee)) (q (w 0x2141b6803e832f 0x215a0d9c3e10ffe 0x1fb4062841702ea 0x2140cb85590366) (w 0x5d4212810282eb 0x101c1ea417591be 0x39409f8133086a 0x125c23383290716))))) (q (q (q (q (w 0x3f425241b382ea 0x127414d826104b2 0x4a42338497082e 0x170407a40fd818a) (w 0x10a12cc3d3018a 0x6ce09f81b302fa 0x204a155c0c101e9 0x2a32166c8570892)) (q (w 0x20442d0851d0a36 0x1cf421582cd102a 0x92c130825f008a 0x8c03283a9041a) (w 0x1fbc06082ab004a 0x83612f82b28047 0x59610681650565 0x5a440583b70069))) (q (q (w 0xd606080e50436 0x98439e842b10ad 0x156405d80350496 0xf7c4098165102a) (w 0x5d43f7802310f6 0x86a011c13f0366 0xa241da403584c2 0xedc43d88d482cb)) (q (w 0xe1c2c785590b52 0x59410f841d1016 0x12943f781291252 0x4fc33a80b1040e) (w 0x1eb40ba81b30046 0x129c4094023827e 0x8e0ba813f0046 0x131c3ef84b11015)))) (q (q (q (w 0x5a62d48559099e 0x75c42489af04c5 0x26ec35f824f04aa 0x12c4117885703ce) (w 0x16a42b6842b0ab2 0x1f7c1eb82c483cf 0x102c1ba832f03ce 0x2c0728005078e)) (q (w 0x10ac0b4880d101e 0xf241cf84390fde 0x12a416341698b1e 0x24a20f3c00b058a) (w 0x129c409812902d2 0x5a402384b882d3 0x6cc0ba80230f5a 0x202c52d83b6808f))) (q (q (w 0xd9c06c81870176 0x1fbc25388130972 0x5d449480230366 0x8e1da804710f6) (w 0x8a023c1f70085 0x43c3a44023827e 0xd20b4c7eb0e0e 0xb9c01f41b3817a)) (q (w 0x156c14987f2841b 0x221c47085670a56 0x98e2d7867f0d02 0x1202155c36714b5) (w 0x1fea159c4390b5e 0x23842b3855906ce 0xc1c2d782b30d02 0xace01180bd018a)))))) (q (q (q (q (q (w 0x221c47084290725 0x12e2162c67f0d02 0xd9c3284187830e 0xb3605880c1058f) (w 0x10e415982c50901 0x31418380950b5e 0xa4a159c023017a 0x159c1ba86bf110e)) (q (w 0xe9c4e38a5b0796 0x16bc10183b504fa 0xb2c3a94293812a 0x2c406082cd06ca) (w 0xa4e01181750526 0x1d5c38982630121 0xd941da827d138e 0xacc14982990406))) (q (q (w 0x25405e80c5060e 0x1fea131c02301ca 0x9f43ab82691102 0xe6a149c365076a) (w 0x125c1e983810266 0xa4e23c8293082e 0x16bc09d8a23122d 0xd6c02b883e8567)) (q (w 0x5a438386cd0a56 0xdb43ae4169883e 0x5a60b485590596 0x5a43aa82cb0fd5) (w 0xed406c81330276 0x98c14983670252 0x10c0118175041a 0xf4c12c829481b3)))) (q (q (q (w 0x24ac3f54169818a 0x8364d1881f0ff6 0x136c183885711e2 0x58411181b30496) (w 0x16bc23c817d0182 0x83642b820c8447 0x12cc49982551185 0x207c40b8379054a)) (q (w 0xe4c1cc83c10e7e 0x1afc42488870962 0xacc2b386bd11ca 0xc1c2d780e5000a) (w 0xc430d850e84c7 0xe642b68775086e 0x1f843f1864d0726 0x2c413188a10fd6))) (q (q (w 0x834125821b012a 0x221c4248855120e 0xaac2b386bf0d7a 0x67c26884db02e2) (w 0x139411185af03ee 0x3640be830706ce 0x652018c02308f2 0x4cc06c803102ba)) (q (w 0xd6c0cc86f88063 0x6562b389170d7e 0x8361a1844b0d61 0x1d54395810f0dd9) (w 0x8362ac856d041a 0x1fac36689d90e0d 0x2ec09e820d0ff6 0x7dc099812901de))))) (q (q (q (q (w 0x12423c817d09ca 0x3641b3803100ce 0x3640be83e30046 0x11da018c02308f2) (w 0x11e40be87f90012 0xc427284e30fd2 0x100c51540498046 0x8a033c35b0552)) (q (w 0x36601888310b56 0x2072077c25901f9 0x3d207ec03107c2 0x243f483dd00ca) (w 0x5a43fc81290eca 0x304018817502ca 0x233444883c68013 0xd6c46940658fd2))) (q (q (w 0x152410e413d8552 0x108409e80650a7e 0x86c3a380950162 0x3bc3fc80230366) (w 0x102a032c03102ea 0x2244094839f03ce 0x4f43f488cd049a 0x2c43a388cb0842)) (q (w 0x8c23c8095017a 0x1c140ba80ef0ff2 0x3f401880d90012 0x1d1c2108066817b) (w 0x112c07a8133119a 0x8c05e81290eca 0x1940ba80ef0ff2 0xc441880090e0a)))) (q (q (q (w 0xc62033c0d901fa 0xaa41a240bd8842 0x4a41df83c4827b 0x4cc4658387094a) (w 0x4f43f488cd00ba 0x5340b581ad00ce 0x1fe405e804300ca 0x5d406c800901de)) (q (w 0x8c02480fd0936 0x4ec0b280310e0a 0x261b38175094e 0x44c19d81d70289) (w 0x1d9433f81bd04d6 0x21cc445816f10a2 0x28641f78a9f10ea 0x107c3e988290252))) (q (q (w 0x110c2b6819106ee 0x110c4dd40239062 0x14f42a2821e8063 0x4ec0ca803e8093) (w 0x16bc004855d029a 0x1d7406b803e80cb 0xc1c03287f10252 0x43f740658012)) (q (w 0x4fc099800900ca 0x107426283630436 0x20bc4ce4065843e 0x103c1a786ac80cf) (w 0x9240c985a10582 0x4a403381ad04ee 0x12400483b106c6 0xdca024c203027e))))))) (q (q (q (q (q (q (w 0x167c29282c1068e 0x124101806480cf 0x1fbc22287568093 0x20742d5802280cb) (w 0x8e40988310ff2 0x80c26283f501e9 0x1aa05ec0090762 0x80c425874502ba)) (q (w 0x2f4079821b004a 0x16ac54f40258276 0x22401240bd8ada 0x131420e8022804b) (w 0xb9c101847d007e 0x12401284e10012 0xccc38a4023827e 0x9635e885508a6))) (q (q (w 0x20c2011c1650045 0x204c451836705f2 0x8c04a8009007e 0x1fea024c13f02e6) (w 0x144518367030a 0x3143f7889d01ca 0x52c004813f0046 0x1f5206bc023018a)) (q (w 0x4a43b240d9889e 0x1f54222800101df 0x2541d78659108e 0x2406b83770046) (w 0x204a024c0490112 0x35c04480490002 0x10a024c009027e 0x61c412405b80b6)))) (q (q (q (w 0x2c406088cb0092 0x2600480010046 0x2414c81870fe5 0x260248023018a) (w 0x8c00480f10681 0xe4409d86248013 0xaa4094875f088a 0xb9c26684d7102e)) (q (w 0x8e00480ab0856 0x299c40b86191459 0x240118049901a 0x1d02011c377099a) (w 0x5cc26680230266 0x22621c89868047 0x2c626b83b905b2 0x196442380890fa9))) (q (q (w 0x2c4044c0ab12fe 0x8c1bb8009083e 0x22400440b182e6 0x24a40b9802306ee) (w 0x135c39f40238162 0x1cdc3a4844305b2 0x8c09984cd0e82 0x2262708929083e)) (q (w 0x2c61c580d31029 0x2c4024837701b1 0x5cc4ba8659108e 0x2ac0118377099a) (w 0x782024c0890012 0x10ec40f82bd09f6 0x140b987d509ae 0x197c4c988e501ca))))) (q (q (q (q (w 0x1b6437988271066 0x211c01184cd11b2 0x2404489210cb2 0x4f2011c04906ee) (w 0x894042404982a6 0xbf40a585650046 0x2261d6829c8047 0xa2c1a585030a49)) (q (w 0xb0c11681f104f2 0x22445188373074a 0x29f44298aa7073e 0x4fc09d8089078a) (w 0x22609484f5053a 0x1504058c2d110a5 0x13d414e8a290112 0x30652a86ea8113))) (q (q (w 0x112069c4e50085 0x1514257828f039e 0x145413e88410b42 0x35e26884cd1026) (w 0x1c6206cc4cd1001 0xf7414e40f18002 0x3f624982e881e7 0x28f20a2c27f1515)) (q (w 0x1354373414b84fe 0x5a62b082ac82cb 0x109a0b9c20309cd 0x109404841758ac2) (w 0x5f627483108123 0x23d20c3c29b09bd 0x13a4353419389d6 0x2de22080b6832b)))) (q (q (q (w 0xa0a0d9c41f07d9 0x158c01d41bd85aa 0x73e2d6839c8077 0x2640f0857d041d) (w 0x10c01e84950ac6 0x19ac34f8947031e 0xdfc173849b040a 0x267c33388450ae2)) (q (w 0x10a01ec2a906ee 0x574021409982be 0x57e0f6804282bb 0x10a0c7c4db0085) (w 0x1a402141e789a2 0x18e031804280d3 0x10a030c0610085 0x674021416182c2))) (q (q (w 0x5ee0bd8042833b 0x10a0c0c1810085 0x67c021417f82fe 0x6260c581888087) (w 0x1aa0b5c18b02d5 0x157c18f406b8316 0x962ae80248317 0xf820cfc3d90539)) (q (w 0x135c465818f0466 0x7de26b88ca83db 0xfa102c2330011 0x34c326420d846a) (w 0x88e09f8674841f 0x232a112c6c513b5 0x3cc3294249945a 0x8cc06940f38002)))))) (q (q (q (q (q (w 0x3cc32783e908be 0x51a079c29f0536 0x5c408d424d84fa 0x194c29189db0a0e) (w 0x1af447284ad0cf2 0x19342d7855b0ace 0x194a079c67501e6 0x3cc32883710cf2)) (q (w 0x192417384790ce2 0x193411181e7031e 0x43c34340f381a6 0x4fc09d80170cea) (w 0x8cc079411b8266 0x67c15c40f38012 0x854074419f8cea 0x107c443819904ca))) (q (q (w 0x79c33841998552 0x66435f822f042b 0x16bc10781ed0c92 0x81400480f30c9e) (w 0xc0c1878309033e 0x78c15e40f381e6 0x3cc01188ca833f 0x3cc118867281e7)) (q (w 0x7b607981fe83c7 0x7b446581e31459 0x7b60c0822c83c7 0x1924154898b0705) (w 0x158c0f1820309ae 0x193416780f30ce6 0x28b4266867109c2 0x2f411e88c283ff)))) (q (q (q (w 0x2b040b7814910a2 0xb3c2b185ab0886 0x152c2b5814f058e 0xe8c00b829f084a) (w 0x28b43268649092a 0xa8414884e109ae 0x80c2668671081a 0x193c0f189830cea)) (q (w 0x3420ffc8cb03fe 0x534110842f04c2 0x28c32f89930c2e 0x171c1a9835705a6) (w 0xaa4084863f120a 0x192424a863b0c9e 0x61c10184cd0ce2 0x194c4bd86750422))) (q (q (w 0x78c0798673081a 0x232c0fb824903fe 0x7fc32988cb0f72 0xe9424483c28147) (w 0xa6c20b8381079a 0xa7c2fd40d183c6 0x197c4a382f10592 0x15404f842b0732)) (q (w 0x50409c8687002e 0x834068864f0552 0x28c11b818f0c92 0xd9200bc0f30ce6) (w 0x15ac47640d183c6 0x8740ae82748213 0x78c1018047082e 0x194421c834c83ef))))) (q (q (q (q (w 0x7dc1258a0f152e 0x193c0688753046e 0x5c33a81e3030e 0x34607986730146) (w 0x19241b6855b0429 0x19cc1068237031e 0x19d405181e301e6 0x1aca00bc0d1002e)) (q (w 0xaf4170837d061a 0x211c45c82cf11ca 0x19d4097875281a3 0x2040688371106a) (w 0x249c15382f30eda 0x211442388e5064e 0xa4435f86bd0d8e 0x19c41678649092a))) (q (q (w 0x19cc106823703ce 0x5c32980a301e6 0x76c2d482c68103 0x194c05181e30102) (w 0x8dc0c74081802e 0x28c07986730102 0x346167803a8103 0x5e0318ac5002d)) (q (w 0x3ce3a3800310c9 0x61e26680230e41 0x16c0ce8ac50101 0xb3c019419d80c6) (w 0x7e20fbc7e9100e 0x32c01a41f988c2 0x9a42a38412806b 0x211c0c0822d0456)))) (q (q (q (w 0x156454381ff90aa 0x3d406188dc841b 0x16c04440c380c6 0x8560bf822c841f) (w 0x277a111c8dd0e31 0x22ec0b88545139a 0x204a115c27d0866 0x92600482330046)) (q (w 0x10ca12cc89110a5 0x2a14429426382fe 0xe2c061808884cb 0x244c04440c38702) (w 0x83a044c3810016 0x2ae2107c00b0702 0x1e4422442758692 0xe041324277819a))) (q (q (w 0x8a40ef818884cb 0x6d20efc20b158a 0x2044104822d02f6 0x113c068427f8d72) (w 0x18dc04d82ff0bf2 0x211c40787bf059e 0x16a42b386bd037a 0xa0e01188130aba)) (q (w 0xa0e14180d30fbd 0x1ae09d806b01e9 0x204c00482330505 0x60425c42838046) (w 0x1d6c22b820c8517 0x6042d4822d04f6 0x8c4098283101a 0x6060118813040a)))))))) (q (q (q (q (q (q (q (w 0x2052102c17f0971 0x1f7a106c18101ae 0x277c4e4880b09b2 0xa0e01188130aba) (w 0x84c4cb857f0215 0xecc31382a30226 0x10e4453802f0f9a 0x19c2d1811b0a2e)) (q (w 0x7242a285410416 0x22ec0ce81cb0386 0x9a42ae83b104fe 0x8cc02380d304c6) (w 0x92c09d81290012 0x24a44058067859e 0x51c23a87df071a 0x8cc13180d3031e))) (q (q (w 0x211433686bd0ace 0x1a6c35088e50bce 0x83440682830d46 0x157407280010fde) (w 0x60440a80231026 0x75c0e982690012 0x46e28381f48227 0x11d403483e901e9)) (q (w 0x20c176406984c6 0x76401782a305e2 0x72410581710102 0x9fc45d84330386) (w 0x148c35186a1124e 0x11d4089818f1016 0x1f7c167811b04c6 0x203400087ef00d2)))) (q (q (q (w 0x4ec37e8079028e 0x1d6c011881304fa 0x9240c088150252 0x1e610588ba805f) (w 0x98c01780630cea 0x35c1248181102a 0x2052017c181102a 0x20e0b881810866)) (q (w 0x1f7c00080690fdd 0x60440a80231026 0x3e430240698492 0x1f5407085310c0e) (w 0x7f42a286330872 0x22ec0338021036e 0x4ec23a86fd04fe 0x159c13e8263028e))) (q (q (w 0x179c422866d0d7a 0x1a6c35088e50d3e 0x63c40589db0d46 0x20c017855d101e) (w 0x203403480010fde 0x94c094875b041a 0x205412481330e7a 0x8c40980090302)) (q (w 0x28ec14086d48043 0x1254461859310b6 0x128a017c56d0abe 0x13f44c684fd02ae) (w 0xaa42e1406784a2 0x1fbc11580ab0856 0x63c3ef86791016 0x1cf4119826301a6))))) (q (q (q (q (w 0x22ec2a2814b04b6 0x1a606b880d0012 0x8dc0bd40838bb2 0x20c12f804502e6) (w 0x1a612680690e3a 0x97c022817b02e5 0x8438e82350107 0x2ec03487fd049a)) (q (w 0x1ff4010871d046e 0x62205dc0bb00d2 0x15140a585a10a2a 0x35e13e822d1176) (w 0x38628c817b04cd 0x2ea089c1b10289 0x9d452840bb8b5e 0x246c027411b9336))) (q (q (w 0x42c08680fb003a 0x7407d81ba809f 0x265c2c0810d0216 0x251c4c986d30ae2) (w 0x196432f85e711ca 0x7624a83990cc6 0x197c00e8993054d 0x7624a809f0f0a)) (q (w 0x54009800f0101 0x4e1198046801f 0x170a00ac13f0175 0x1c2425e89df0856) (w 0x8d438c87210e3e 0x123c0b8832d0546 0x72428389d3044e 0x16942a185450a0a)))) (q (q (q (w 0xda423189a905f6 0x2694007818f002a 0x51605d811f04fa 0x51405980010d49) (w 0x2ec13e828f0272 0x4e0098233002a 0x2ce10580cf0991 0x72419682bf0452)) (q (w 0x4e41b4827f0a0a 0x10c409f89870916 0x47c13e89a5001e 0xd9c009828f0176) (w 0x4e1b3823304fa 0x2ec0098053008d 0x1fea009c0bb085a 0x16a43f540cf8b52))) (q (q (w 0x16a4394411f8026 0x4c00a8235028b 0x10bc0ae81f0802b 0x51e0238083051e) (w 0x2fc40f86cd0039 0x33c21582370106 0x47c004814514b6 0x1d24413882d0fae)) (q (w 0x2ec09787670272 0x7600985a9002a 0x5ec021c38f0085 0x33405c82370102) (w 0x884144828d008a 0xe2c20b8029043a 0x80c0a285a9003a 0xa2c00980150012)))))) (q (q (q (q (q (w 0x4e05d8053002a 0x4c17380ad0175 0x16c03181e28027 0x7601087fc802b) (w 0x462010c0fd0435 0x1cfa02dc0130156 0x1afc02d8199031e 0x4cc0048013045e)) (q (w 0x29fc21c870c80c7 0x1d0405cc27d04c6 0xbaa05dc1330012 0x4c05d80630172) (w 0x96a031c0690012 0x2e613e824d01c2 0x16c11a80bb8e12 0x18e0318367019f))) (q (q (w 0xd34031813f019d 0x1c62031c06308c6 0x96c18382350566 0x156c13e824d01c2) (w 0x18c3f787db0fe6 0x33c041824c819f 0x38609f86a4819f 0x118c1a68063019e)) (q (w 0x403d4063819e 0xdf4046407b80c6 0x68c1cb803b142a 0x4c094875700ca) (w 0xb3c3f787b70fea 0x1a1435288470fb6 0x1fb42b386bd0d8e 0xc5c009807b0fe6)))) (q (q (q (w 0x4070403b80c6 0xee031803b015e 0x5c43f88225045d 0x80c04189b9017e) (w 0x1f6c3f987ed0026 0xee01d806300f6 0xea031c05b0e11 0x7438e403b81a6)) (q (w 0xee0f3803a80cb 0xed203dc83d0125 0xee13e803b0466 0x27d2046c0090e3d) (w 0x24e13e80d714ee 0xb94090801101fd 0x109408440118082 0x2ec2b3863304a6))) (q (q (w 0x8d400987210ab6 0x79c034803b035e 0x1840434041869a 0xe0403b804080c3) (w 0x49400840418076 0x15dc2cc81ad0796 0x169428b89ab0c66 0x8cc020401184fa)) (q (w 0x118c0344041869a 0x79c33c40698082 0x8d455f80ba80ef 0xec131807700d2) (w 0x1a617380410872 0xe041e980c51551 0x16741da4087882e 0x63c0f3849909da))))) (q (q (q (q (w 0x1a420b80410702 0x1a61b382330076 0xf4c10780d300ed 0x34c38b40778076) (w 0x8cc0348077015f 0xad4016825880ef 0x21c38b83cf048e 0x11ac007803b00ee)) (q (w 0x8d4034804108de 0x652016c069007e 0x852020c5bf0f06 0x79c52d406984f6) (w 0x1c1a03bcab5005a 0xb403b835b0262 0xd6c1a981b280ef 0x1ca2043c4850902))) (q (q (w 0x1de01687fb00ee 0x49a05dc5591569 0x112c08080bb06b6 0x2ec092870a8177) (w 0x21a05dc0770896 0xb405d8087852e 0x1a1435e8855000a 0x1dc2ac85670d8e)) (q (w 0x48c3ab40bb8026 0x1be205fc7190896 0x2fc242835b0262 0x1b1c34280bb0e32) (w 0x4c03b85590ace 0x48c3aa4077846a 0x1c5c01687eb0896 0x159c36386851432)))) (q (q (q (w 0xb43f580130ab2 0x1de03b87db046a 0x2ee016805b0e91 0x1b1c3428307090d) (w 0x10205fc01307ca 0x2124009856d0332 0x10f422383e50d7e 0xcc400280bf08f6)) (q (w 0x4c1f286c70d0a 0x1a1404380770176 0xf9435e86c710aa 0x4c00280bb0ab2) (w 0x10611a8077005a 0x159c35f88490de5 0xb43fd80130ab2 0x10603b80410e72))) (q (q (w 0x1043ed805b0e6d 0x1284374404180ee 0x21e0eb811c80ef 0x14a205dc4a10e39) (w 0x107c05d40bf8f72 0x1fca05dc0bf145a 0x107c3fd40bf883e 0x112c0928764818b)) (q (w 0x10da067c4250e8e 0xba070c35310ee 0x157c24a880500ce 0x3f642a88e50ada) (w 0x3f407fc1e71049 0x4dc3828a550cfa 0x1fa42d587d31052 0x34c40e81250eca))))))) (q (q (q (q (q (q (w 0x108c067818f1026 0x204c2128747082a 0x1d1a067c0bb0d3a 0x20c440984250172) (w 0x2ec34e80bb019e 0x10ac4db87f88177 0x2ec09c80bb0e8e 0x2c0598948819f)) (q (w 0x7e4005c26510a6 0x10ac3fc83cd019e 0x79c17380bb0e8e 0x1fa434e80bb0272) (w 0x2ec25d80bb09aa 0x2ee21283188167 0x2ca067c0b31026 0x2cc01180cf027e))) (q (q (w 0x18342e6810c8167 0x111c2f3835706b6 0x7a436d890d087a 0x94c2d586f30ada) (w 0x20c42398010819f 0x20a405987e9019e 0x640db80d30fa6 0x8240bd80a3036a)) (q (w 0x1f3c11685490416 0x182008c06904f6 0x11bc051836b00fa 0x1c3410581c9038a) (w 0x34c0a1822904fe 0x934131827d0226 0x443b2874b1062 0x1d1c04e8813008e)))) (q (q (q (w 0x132c1ae40118e4e 0x43421b80fb063a 0x179c42a826d0216 0x1b6c36782af0ee2) (w 0x1bcc2b6855f0896 0x4200cc2530b56 0x2640e6401183ce 0x82c1f3808100ea)) (q (w 0x854116822902f6 0x2f42af80fe80c3 0x92c27c806104d2 0x16ac2b68a0f109a) (w 0x4943b280470896 0x2e4418870506b6 0x2cc09b80d30fd2 0x652008c8130022))) (q (q (w 0xe642c28379054a 0x18644388490726 0x2a008c69d0021 0xf341e281f903ce) (w 0x2e00881390702 0x354325835505e9 0x434079806d00e2 0x178c2f3894701da)) (q (w 0x1e1415486630cbe 0x2c3fc818f103a 0x20a4059812f0eca 0x94c04e87e90fa6) (w 0x1d1c0a087050cba 0x34c39380110272 0x22433c400b8d3a 0x4607283b107d6))))) (q (q (q (q (w 0x1a63fc807301dd 0x4600587e90022 0x1ce0fe88b70a59 0x4a407a8a31004d) (w 0x1cc10b809500d6 0x1b6c36785c910aa 0x204c41885ab0de6 0x3941f58aa70112)) (q (w 0x6bc21c83810762 0x54c06b82530016 0xfac04484c7103a 0x79c3a380e50762) (w 0x2c034800b0022 0x46005813f0fd2 0x42013c3530d81 0x77c465406981a6))) (q (q (w 0x1ae1ee808902b2 0x1fe4055801901dd 0x1f4c059883100d6 0x4417387471052) (w 0x204c03488250016 0x441ee80690126 0x4600884cf0016 0x46008813f0015)) (q (w 0x2e00881330015 0x2f2008c9850731 0x662258a0f1402 0x61a034ca2d0015) (w 0x1ee4005406b8942 0x1d6118871e80e7 0x23c03b81370979 0x54c11887190092)))) (q (q (q (w 0x135c039806b00ea 0x2c10880690166 0x12411885ca8093 0x2e005802300d2) (w 0x472024c65d01d9 0x21541438a9102d2 0xb5a034c44d108e 0x4943a3406b80e2)) (q (w 0x1ce097881280e3 0x1c1432e835b0cc9 0x4b43f48807059e 0x1c4393809d0016) (w 0x1234412812f1026 0x21a435084b680e3 0x16841ad84390a0e 0x4b42a287050c66))) (q (q (w 0x10940b7883104e2 0x5c4092874704a6 0x1c9c038827b045a 0x201c41282cf11ce) (w 0x7b2038c7e90016 0x1cc13d80710d3a 0x291a038c69d01a6 0x3ec07b831d06a6)) (q (w 0x1094085810d08fe 0x3b4025805104a6 0x36c41487d3013a 0x1c43b284450e4e) (w 0xbba025c00b100e 0xd6c076847f1332 0x1463f487050cba 0x14402581370e8d)))))) (q (q (q (q (q (w 0x251c33e80a50ff2 0x211c2f185e7110e 0x7dc33786670cd6 0x1c9c06d8825059e) (w 0x201c0388765088a 0x2c23c83f90fd2 0x1a74069869d03ce 0x141c07189b88097)) (q (w 0x9f431985a50a8a 0x7cc41885350872 0x211c4728835133e 0x1d1c04e80490bba) (w 0x239c16781390282 0x1c43b280db104a 0x204c393800b100e 0x1a740f387e90096))) (q (q (w 0x4a4024c69d01a6 0xd6c09d87048097 0x7cc423867d08fe 0x10943f481e7104a) (w 0x12c3b284450092 0x12418c800b100e 0x1c61588a9480a3 0x20c2028c0d300a1)) (q (w 0x201c21c8443000e 0x109403840078016 0x111402481330e8e 0x2c403804b0eca) (w 0x4ec0aa870480e7 0xb3c0f9866b128e 0x2c40387e90092 0x209413e828480eb)))) (q (q (q (w 0x1cc2d5883100ea 0x201c0258765088a 0x149c24840758016 0x1c3b24077859e) (w 0x1e0058807088a 0x273c04a8a6b0d45 0x1740fe817101ea 0xaec46588bb0866)) (q (w 0x168c2838517114e 0x207451c81530b42 0xb9c3fc885f09b2 0x2c40388e7104a) (w 0x176024807904fa 0x11e43a38425149a 0x239c03985ab1062 0x1c025800b100e))) (q (q (w 0x13c4024813300ea 0x1e028807505ce 0x11fa028c36f0091 0x1c14212835b07e2) (w 0x10cc09d874702e2 0x209402888310266 0x2c40384450092 0x1fa4025876503ce)) (q (w 0xb3c47e404b81a6 0x1ce1ad807680a3 0x6a203ac0bb0091 0x101435581b70482) (w 0x64c28884ab06fa 0x8b40b88527104a 0x1e54236826906ae 0x1a145488a3b02d2))))) (q (q (q (q (w 0x162436786d910aa 0x110c2d5856d00ea 0x20a43e988310322 0x1d600588070fd2) (w 0x10e4412805700e5 0x5c42d1887f0e0a 0x10cc13e813b0a8a 0x201c3f480751176)) (q (w 0x1ce02580490016 0x20c402480bb02dd 0x1aa03ac00b100e 0x85c08683b302a2) (w 0x19642e485e7108e 0xddc49080ab0cc6 0x1ab43a3805d07fa 0x145c41288e70266))) (q (q (w 0x168443f87050582 0x4ec0fe85450b46 0x111406f88bb04fa 0x1d405d81290eca) (w 0x20a4003804b00e6 0x11e4024800b100e 0x1241298318800f 0xd6c0284007800e)) (q (w 0x4fc024404b80ae 0x1ca2003c0071026 0x8c38f40498046 0x176042871a80af) (w 0x1ae211835713ed 0x1c8409b804b0dd1 0x8c385404b899a 0x1d622380e080e7)))) (q (q (q (w 0x8c403bca2d000d 0x1d74092873e80f3 0x7a4384407d89ae 0x1e402e8443024a) (w 0x1c02480230016 0x12c384408980f2 0x17422185ab0e96 0x1c03c80730016)) (q (w 0x1c02480890046 0x11fa011c07700f2 0x2394341852312da 0xd6c179863d128e) (w 0x1c2437b86e9084a 0xb3c1738125025a 0x6240b186268093 0x229c34d822d108a))) (q (q (w 0x141c28b852302f2 0x18cc0a585a104b6 0x1cc22282290a8a 0x93402b81530092) (w 0x174266801b09ae 0x61c2a784790016 0x4d417e8079000e 0x1dc003802300f2)) (q (w 0x10ec22082bc8047 0x1c01182108093 0x19402980768047 0x2c03c80230097) (w 0x23944a3819e8047 0x196432f843b0882 0x15c167892b05b2 0x107c1bb8005030e))))))))) (q (q (q (q (q (q (q (w 0x1c26b805680e7 0x110c039405780f2 0x61c02b849b05b2 0x1e402e841f000e) (w 0x1e402580230016 0x1e00382110016 0x1c3f780410fd9 0x1d7c22181fe8017)) (q (w 0x1dac40740238eb6 0x9a40c5404b89d6 0x17611a800680af 0x1ce02e81e70e41) (w 0x6ac440826d00f5 0x1bcc38481250e16 0xb43948723000a 0x215435f884900ba))) (q (q (w 0x159c36386850d7a 0x1c039855b0026 0x3c28f868e80ef 0x59420884f906c2) (w 0x6c442b8305079a 0x18c14782530e32 0x1dc38e81390e12 0x4c2b386bf1092)) (q (w 0x1ca4039855b095a 0x8540238007005a 0x17438d805d0036 0x4c24a8066801f) (w 0x63c38f4063800e 0x1ca4039856d00c6 0x174003871b005a 0x115c1c6400f801e)))) (q (q (q (w 0x183c2f880d1039e 0x140de809b0c6e 0x1af442382cf0e46 0x4c039800f03b6) (w 0x2722016c05d000e 0x15140b885a10a0e 0x1ca400d8229045a 0x1af4472855b005a)) (q (w 0x4c039800f03b6 0x1632007c05d000e 0xd5c21182ed0642 0x14d43b785a4805b) (w 0xb3c4e484b50a0e 0x1c119800e80c7 0x19e22586ca801f 0x1fea039c0a108b5))) (q (q (w 0x108c26e403b8076 0x63427d899680ef 0x17400780ae80f3 0x4fc007c0070466) (w 0x4ec22280c080bb 0x4c00781770266 0x4cc007407b800e 0x1d0408787008113)) (q (w 0x63c3f040938fc6 0x10cc115817100c6 0x159c35e88e5108e 0x24c13e80070026) (w 0x3c0f381330276 0x12440f4063800e 0xb44d1818f0faa 0x143a4842504a6))))) (q (q (q (q (w 0x1afc424800f01ca 0x249c35e88e5108e 0x1c00985670d8e 0x79c41387eb059e) (w 0xc5c00e80630266 0x1c007813f03ce 0x1ea016c19701a6 0x1b1c42486850de6)) (q (w 0x1c00985670d7e 0xe22024c1e70fc6 0x1c007804906e2 0xc5c09f801d01a6) (w 0x3c016800703ce 0x21243798102803b 0xc5c00985670d7e 0x237c0f3802d000e))) (q (q (w 0x19e200ec01d001e 0x1c0698041041e 0xb600e81e7001e 0x394061805b0445) (w 0x3c00380890e7a 0x46c00b4049803a 0x34c0248913002a 0x7400781e7005a)) (q (w 0x16c494401580ba 0xf641ee800b0082 0x541d8800f07a6 0xe12005c007003a) (w 0x2154122400f809a 0x5636389270d7a 0x1e00382330015 0x1c1f040098012)))) (q (q (q (w 0x215419c80248017 0x104420a81930d7a 0xc6c38481a10196 0xc40c281750ed6) (w 0x2124009856d0886 0x1a1435e88550d7e 0x44200bc0070d8e 0x1c01a401d840e)) (q (w 0x76003801c804b 0x10542fc80d10325 0x17c0ba804b00ee 0x110c3b5831b0902) (w 0x1afc424801308f2 0x1b1c34286bd10aa 0x21540b6402d8ada 0x69433e80db1216))) (q (q (w 0x1d40a4806b14ea 0xb3c2b685ab0886 0x9840104031884a 0x860038307084a) (w 0xed201ac0070441 0x1c10f4041800e 0x12e003821a8093 0x332026c0070195)) (q (w 0x1c12b405b800e 0x17e003823a80bb 0x105a031c0070819 0x1c101406b800e) (w 0x1de00388ac80eb 0x10fa03dc007085d 0x1c2244089800e 0x26600383128127)))))) (q (q (q (q (q (w 0xd9a022c0070089 0x1c238409b800e 0x2860038476813b 0x32051c00708f9) (w 0x1c1de400d800e 0x2ae00383aa814b 0x12c2057c00703b9 0x1c1b640b3800e)) (q (w 0x2ee00384c08173 0x130a01bc007006d 0x1c27740c1800e 0x32e00381be8187) (w 0x862066c007076d 0x1c01f40cf800e 0x34600383a2807f 0xaa05ac0070169))) (q (q (w 0x1c1b2402b800e 0x37e003826081af 0x582063c007018d 0x1c0ae40e1800e) (w 0x3be003814681c7 0x20a079c0070409 0x1c13b4083800e 0x1e003808c81eb)) (q (w 0x122046c0c70101 0x3ec311404981be 0x15cc228841b06f2 0x3de25d87f8818f) (w 0x1fe206cc0d9100d 0x9a4020403b8076 0x32c055808081fb 0x38401a40ab80d6)))) (q (q (q (w 0x8e201ac06b00b6 0x16e44387250e5a 0x1d407980830155 0x3842c880808197) (w 0x322071c0f301c6 0x112c07980e30042 0x8406b87568043 0x13402440218196)) (q (w 0x32c3f7404980d6 0x6c11440218042 0x2411b80c980ea 0xfca010c0210207) (w 0x1c2a037c25500de 0x42600480d70596 0x12c046c0b50119 0x2d606f80f301c6))) (q (q (w 0x42e00580b90eb9 0x9b4152825502f9 0x24cc2b685850b12 0x221c4248a130f1e) (w 0x2254232867f0e7e 0x2d4183810b0896 0xe2c2ac8013007e 0x8406b800b0212)) (q (w 0x1cf4066803e816b 0x20c071804b011a 0x4c05a880b01e6 0x40c00580210ab2) (w 0xa9c100883c8043 0x93c01780fe816b 0x1d1c06388e510aa 0x19fc33e8a0f09fa))))) (q (q (q (q (w 0x153420f83ef011a 0x20c3fc804b10a2 0x3cc06580e30896 0x15b441487d30142) (w 0x2c40985ab103a 0x19c2868334818f 0x45a02ec03700ba 0x9ac11f827301ce)) (q (w 0x3ac0cd40e78896 0x9cc0e881d5093e 0x1741368067118a 0x221c42a80e7006e) (w 0x19fc33e86010bd6 0x153450784fd0d12 0x3443fc841f07de 0x214441487d30202))) (q (q (w 0x207400487270896 0xde005856d0b56 0x271c02080571049 0x284a02bc0750fa6) (w 0x15c05587f901fa 0x92c12a824f10aa 0x10940488a0f0cfa 0x112c42880370e8e)) (q (w 0x16ac06380a100ea 0x1c9c409881d0ada 0xde00580090042 0x84401b4057945a) (w 0x1d407a80b080bb 0xdc1e8800d07a2 0x17602e82e70016 0x16ac0208a1714a9)))) (q (q (q (w 0x49437c87570896 0x5aa020c211026e 0x26403d80190382 0x2c031841f00fa) (w 0x152c0ad83ca80cf 0x25446881ad06ea 0x1f6168814d02d6 0x1d404c807b0146)) (q (w 0x133424c858f00ce 0x18c06f80c10202 0x2c2af80410422 0x19e0a6813c8083) (w 0x4dc03d8701017e 0x37c02088170fe6 0x2c1088063099a 0x7ec1a1828e8083))) (q (q (w 0x35c00d870b0286 0x2438c87090842 0xdc02b805d0082 0x7ec18380188143) (w 0x2406b87570286 0x15c01b805d0082 0x2ae0fd80188147 0x2406b81430eba)) (q (w 0x24ca058c00b060e 0x53c01788d90db2 0x4ac39588e301d2 0x19fc34d86e10ea2) (w 0x16ac01580b50032 0x35c0a181fb0ada 0x2405884950552 0xc1c02b855f003e))))))) (q (q (q (q (q (q (w 0xdc108805d0082 0x662af80a300ae 0x221c3af867f0121 0x1fcc210878501ae) (w 0x28400c88170e82 0x133402e82110082 0x660058057006e 0x1d404c807d00f5)) (q (w 0x40406f80c10176 0x202c24c80630b1e 0x15c10884cd101a 0x6401b87b90fde) (w 0x195c1af402b8016 0x1b4c3bb82a701aa 0x23944a3899301da 0x198c32c865f0bc6))) (q (q (w 0x10ac03f87850022 0x25c06b875b0286 0x1fbc154802b0e7a 0x84438e87b900b2) (w 0x203424a855f0012 0x133400c880b0f7e 0x660058057006e 0x157c3ac80ab0285)) (q (w 0x34439d842501b2 0x21438d82110372 0x643fe80570aca 0x159a00cc0d7006e) (w 0x17d2015c561005a 0x21d40d2823d04aa 0x60c0388851017a 0x15b42218561084a)))) (q (q (q (w 0xde2a48a04805b 0xfc1b880170acd 0x242b080050e4e 0xda002c06b0b56) (w 0x94026804901c2 0xaa00bc00b00d6 0xce41dd40258e66 0x211c42a80230616)) (q (w 0x19f40eb823d04aa 0x29d405e816f10ea 0x110c2b08025084a 0xfc00c83710ada) (w 0xd4040817f0c86 0x9a410a402380ea 0x109401a80bd0102 0x5c011874700ea))) (q (q (w 0x1406983f9001a 0x2422185610762 0x8dc00580190b56 0x21a00bc019000a) (w 0x2f406d823d04aa 0x1094016816f10ea 0x20a440e80d10e8e 0x15b400280170fa6)) (q (w 0x642d584430ac2 0x3c439340058016 0x43f840178012 0x7fc35e40238016) (w 0x8c05c85670fe6 0x8dc1b884430ac2 0xc06e4023807e 0x1fe412e8765024a))))) (q (q (q (q (w 0x16ac00280170046 0x2400c84430ac2 0x8e00480c8800b 0x205c06880310e7d) (w 0x2c02c85610f86 0x2240e38524804b 0x2bc14481f106a2 0x2b0411480510a0e)) (q (w 0x1d42d580630886 0x95412780688057 0x5bc33e81d70326 0x109453a80bd10ea) (w 0xac3e388210e82 0x15840688851016e 0x1642d5856d0886 0x8440118a2d004a))) (q (q (w 0x18c2b44025899a 0x844173800907ee 0x6400280250762 0x20d4195880c800b) (w 0x190c3ad845701b6 0x19401a808102fe 0x1d400280190762 0x1af40068237108e)) (q (w 0xfc17381db07f2 0xec403288130026 0x2c00280190302 0x1d6c0b8897c801b) (w 0x211c472883513b6 0xec400280651016 0x9600580750032 0x19406d87cf0eb5)))) (q (q (q (w 0x1492015c0750762 0x7bc0f2814d056e 0x3b404a80c30126 0x1a344de83510056) (w 0x16401285dd0c7a 0x12541678075145a 0x342668211101a 0x202c00c83b100ca)) (q (w 0xf2006c00b000a 0x133440682110056 0x202c00c80211026 0x2c002800d0fde) (w 0x3625d881c800b 0x182003c00b000d 0x1fc4215809f00de 0x15400a80530196))) (q (q (w 0x1cfc2b386ff0d7e 0x1f0c05681390282 0x1c2ac80130ada 0x14006800b000a) (w 0x14c07740078016 0x4c03c400d80d6 0x6609c8004802b 0x6c0238083051d)) (q (w 0x6e00280530012 0x3e4039806d020d 0x5401780ed049e 0x1fcc37c816708a2) (w 0x11e439c87570f6e 0x1b242f385e3000a 0x239435f8849108a 0x4c2b386bd10aa)))))) (q (q (q (q (q (w 0x3b200ac56d0ab2 0x1542c18243022a 0x1bac4cb8539005e 0x16c3ba80b30e82) (w 0x33415487250b76 0x198419f801507b6 0x239442a856d1376 0x6dc2f18887108a)) (q (w 0x7c436486bf0d7a 0xa3c2b3809504d2 0x79c06981410096 0x11c06580e30106) (w 0x4c2ac801f015a 0x14029800708f2 0x3ec1bc8612802b 0xd5432c81eb0c22))) (q (q (w 0x10ac008839906b2 0x1c1432e82a90006 0x1dc07b861f0c42 0x32c069805f0282) (w 0x1d943a3856d01de 0x39400a88290fa6 0x14c00380190036 0x28b4002812f000a)) (q (w 0xb7200ac00500a6 0x1b7c019880502d2 0x6600a856108ae 0x29a400c85350831) (w 0x1e00a8013000e 0x1a006c00d0009 0x215442386bf106a 0x5400981db0d7a)))) (q (q (q (w 0x1400080ad0eae 0x10ac4ae4001802a 0x43fc87650006 0x4e40978323002e) (w 0x15841d8800d0012 0x14c5168005002a 0x9e40214001800a 0x204022817f02be)) (q (w 0x1ac01a807b003a 0x403a803b0052 0x79c52d80b88007 0xc40f8831007e) (w 0x2ca002c00b0002 0x10ac05681e714b6 0x20c025808d0e92 0x1440a80f301c6))) (q (q (w 0x20c440f80130006 0x28b404d800b0002 0x1fec01480ce8007 0x29a002c0010e52) (w 0x1c9a003c56510c2 0x140038009007e 0x1e11b8002800b 0x1400384e11061)) (q (w 0xa002c0010fd6 0x26c002400780a6 0x1ec04e8044800b 0x26c000806b0052) (w 0x4e0528986801b 0x3401d87fb0072 0x4005800505ce 0xc92006c38b000b))))) (q (q (q (w 0x2a4082850f06ae 0x3c49580e90b16 0x18fc46c86d7004e 0x69c48e86951326) (w 0xc00282a903c2 0x8c11b8830801f 0x5604d80010006 0x18c00a4017899a)) (q (w 0x22403387068033 0x207c06f8137018a 0x540008003000a 0x13a00dc00b001a) (w 0xd5c2f380890496 0x1fc331814d06a6 0x3a40478011001e 0x22c3a483070286))) (q (q (w 0x1d43e787670036 0x207c41388150d9a 0x164173801f0fae 0x2400280150422) (w 0xc00680010046 0x4a001c0170016 0x65c00180150016 0xec429940018002)) (w 0x6400a80090002 0x1c00a826f001a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h62 h75 h80 h81 h91 h96 h116 h120 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756097 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4126,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1256 u27 27),(R u37 Z2285 37),Z3515⟩,⟨Z360,(R u96 Z1589 96),(R (R Z2458 u16 16) u44 44),Z3760⟩,⟨Z671,(R u101 Z1889 101),(R Z2776 u56 56),Z3911⟩,⟨(R u91 Z971 91),(R u121 Z2093 121),(R u62 Z3173 62),Z4017⟩⟩,⟨⟨⟨Z61,Z4148,Z61,Z61⟩,(R Z1338 u92 92),Z2342,Z3587⟩,⟨Z473,(R u101 (R u65 Z1704 65) 101),(R (R Z2562 u52 52) u58 58),Z3791⟩,⟨(R Z776 u75 75),(R u37 Z1911 37),(R u120 (R u116 Z2891 116) 120),Z3933⟩,⟨(R u21 Z1048 21),Z2160,(R (R Z3259 u123 123) u128 128),Z4039⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1461 21),Z2387,Z3654⟩,⟨Z499,Z1758,Z2636,Z3860⟩,⟨(R u96 (R u80 Z823 80) 96),(R u37 Z1974 37),(R u121 Z2934 121),Z3954⟩,⟨(R u85 Z1103 85),Z2207,Z3330,Z4086⟩⟩,⟨⟨Z179,(R u96 Z1538 96),Z2413,Z3713⟩,⟨Z530,Z1808,(R u120 (R u116 Z2690 116) 120),Z3882⟩,⟨Z923,Z2042,(R u57 Z3011 57),Z3975⟩,⟨(R u85 Z1167 85),Z2260,Z3436,Z4106⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4132,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2311 101),Z3524⟩,⟨Z406,(R u96 (R u80 Z1635 80) 96),(R u80 Z2465 80),Z3764⟩,⟨(R Z693 u16 16),(R u101 Z1894 101),Z2823,Z3918⟩,⟨(R Z985 u81 81),Z2112,(R u62 (R Z3181 u58 58) 62),Z4023⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4156,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2347,Z3598⟩,⟨Z477,Z1726,(R u116 Z2583 116),Z3817⟩,⟨(R u96 (R u80 Z809 80) 96),(R u101 Z1936 101),(R u57 Z2920 57),Z3939⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2166,(R u62 Z3265 62),Z4043⟩⟩,⟨⟨Z141,Z1496,Z2391,Z3663⟩,⟨Z503,Z1765,(R u116 Z2675 116),Z3864⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1995 101),(R u121 Z2944 121),Z3960⟩,⟨(R u85 Z1110 85),(R (R Z2221 u75 75) u123 123),Z3339,Z4090⟩⟩,⟨⟨Z187,Z1553,Z2418,Z3719⟩,⟨(R u28 Z573 28),Z1819,(R u37 (R u21 Z2710 21) 37),Z3895⟩,⟨Z929,(R u120 Z2051 120),(R (R (R Z3101 u92 92) u123 123) u128 128),Z3981⟩,⟨Z1188,Z2264,Z3463,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4136,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u28 Z1300 28),Z2329,Z3560⟩,⟨(R u65 Z441 65),Z1659,(R u80 Z2479 80),Z3778⟩,⟨Z724,(R u101 Z1901 101),(R Z2829 u56 56),Z3923⟩,⟨(R u28 Z994 28),(R Z2139 u44 44),Z3232,Z4027⟩⟩,⟨⟨⟨Z88,Z4166,Z88,Z88⟩,(R u28 Z1408 28),Z2366,Z3612⟩,⟨Z488,Z1732,(R Z2615 u52 52),Z3824⟩,⟨(R u80 Z814 80),(R u37 Z1959 37),(R u57 Z2924 57),Z3944⟩,⟨(R u85 Z1066 85),Z2170,Z3317,Z4049⟩⟩,⟨⟨Z156,(R u62 Z1518 62),Z2398,Z3677⟩,⟨Z507,Z1774,(R u120 (R u116 Z2680 116) 120),Z3874⟩,⟨Z897,Z2011,(R u121 Z2976 121),Z3967⟩,⟨(R u21 Z1133 21),Z2252,Z3399,Z4094⟩⟩,⟨⟨Z262,(R (R Z1576 u27 27) u32 32),Z2426,Z3733⟩,⟨(R u80 Z604 80),(R (R Z1842 u44 44) u52 52),(R u101 (R u85 Z2736 85) 101),Z3901⟩,⟨Z936,(R u120 Z2057 120),(R u62 (R u57 Z3112 57) 62),Z3995⟩,⟨(R u96 Z1219 96),Z2268,Z3500,Z4116⟩⟩⟩,⟨⟨⟨⟨Z35,Z4142,Z35,Z35⟩,Z1331,(R u62 Z2335 62),Z3569⟩,⟨Z466,(R u37 (R u1 Z1678 1) 37),(R Z2537 u81 81),Z3784⟩,⟨(R Z749 u16 16),(R u37 Z1907 37),(R u120 Z2841 120),Z3929⟩,⟨(R u28 Z1006 28),(R (R Z2143 u44 44) u58 58),Z3236,Z4033⟩⟩,⟨⟨(R u1 Z101 1),(R (R u28 (R Z1415 u27 27) 28) u32 32),Z2382,Z3635⟩,⟨Z495,Z1752,Z2620,Z3835⟩,⟨(R u96 (R u80 Z819 80) 96),(R u37 Z1969 37),(R u57 Z2928 57),Z3950⟩,⟨(R u21 Z1081 21),(R Z2194 u44 44),Z3322,Z4082⟩⟩,⟨⟨Z161,(R u96 Z1527 96),Z2402,Z3707⟩,⟨Z517,Z1788,(R u120 (R u116 Z2685 116) 120),Z3878⟩,⟨Z903,Z2024,(R u57 Z3000 57),Z3971⟩,⟨Z1154,Z2256,Z3420,Z4102⟩⟩,⟨⟨Z308,(R u96 (R u91 Z1584 91) 96),Z2435,Z3752⟩,⟨Z621,(R u116 Z1854 116),Z2753,Z3907⟩,⟨(R Z957 u27 27),(R u57 Z2070 57),(R u121 Z3144 121),Z4003⟩,⟨(R u120 Z1227 120),Z2274,Z3506,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4127,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u121 (R u91 Z1265 91) 121),(R u37 Z2291 37),Z3517⟩,⟨Z372,(R u91 Z1597 91),(R Z2459 u16 16),Z3761⟩,⟨Z677,(R u101 Z1890 101),(R u120 Z2792 120),Z3913⟩,⟨(R u91 Z979 91),(R u121 Z2100 121),(R u62 Z3178 62),Z4020⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4149,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1340 u92 92),(R u62 Z2343 62),Z3589⟩,⟨Z474,Z1712,(R (R Z2563 u52 52) u58 58),Z3792⟩,⟨(R u80 Z804 80),(R u37 Z1915 37),(R u120 (R u116 Z2892 116) 120),Z3934⟩,⟨(R u21 Z1050 21),Z2163,(R (R Z3260 u123 123) u128 128),Z4040⟩⟩,⟨⟨(R u65 Z126 65),Z1470,Z2388,Z3656⟩,⟨Z500,Z1761,Z2639,Z3861⟩,⟨(R u80 Z825 80),Z1983,(R u121 Z2940 121),Z3955⟩,⟨(R u85 Z1107 85),(R Z2217 u123 123),Z3331,Z4087⟩⟩,⟨⟨Z181,(R u96 Z1540 96),Z2414,Z3715⟩,⟨(R Z533 u27 27),Z1811,(R u120 (R u116 Z2691 116) 120),Z3883⟩,⟨Z924,(R u120 Z2043 120),(R u57 Z3013 57),Z3976⟩,⟨(R u85 Z1168 85),Z2261,Z3439,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4133,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2313 101),Z3525⟩,⟨(R u1 Z408 1),(R u96 (R u80 Z1640 80) 96),(R u80 Z2468 80),Z3773⟩,⟨(R Z694 u16 16),(R u101 Z1895 101),Z2824,Z3919⟩,⟨Z989,Z2117,(R u62 (R Z3183 u58 58) 62),Z4024⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4157,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R u62 Z2348 62),Z3604⟩,⟨Z478,Z1727,Z2592,Z3820⟩,⟨(R u80 Z810 80),(R u101 Z1938 101),(R u57 Z2921 57),Z3940⟩,⟨(R u85 Z1060 85),Z2167,(R u62 Z3267 62),Z4044⟩⟩,⟨⟨Z150,Z1500,Z2392,Z3665⟩,⟨Z504,Z1770,(R u116 Z2677 116),Z3866⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1996 101),(R (R u121 Z2945 121) u123 123),Z3961⟩,⟨(R u85 Z1111 85),(R (R Z2222 u75 75) u123 123),Z3341,Z4091⟩⟩,⟨⟨Z190,Z1569,Z2420,Z3721⟩,⟨(R u28 Z579 28),Z1825,(R u37 (R u21 Z2716 21) 37),Z3896⟩,⟨(R Z932 u81 81),(R u120 Z2053 120),Z3105,Z3983⟩,⟨Z1194,Z2265,Z3467,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4138,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u28 Z1302 28),Z2330,Z3561⟩,⟨(R Z455 u75 75),(R u37 (R u1 Z1666 1) 37),(R Z2482 u128 128),Z3780⟩,⟨Z736,(R u101 (R Z1904 u69 69) 101),(R Z2830 u56 56),Z3926⟩,⟨(R u28 Z997 28),(R (R Z2140 u44 44) u58 58),Z3233,Z4028⟩⟩,⟨⟨(R u1 Z90 1),(R u28 Z1409 28),Z2373,Z3613⟩,⟨Z489,Z1735,(R Z2616 u52 52),Z3825⟩,⟨(R u96 (R u80 Z815 80) 96),(R u37 Z1960 37),(R u57 Z2925 57),Z3947⟩,⟨(R u85 Z1068 85),(R Z2191 u44 44),Z3318,Z4079⟩⟩,⟨⟨Z158,(R u62 Z1519 62),Z2399,Z3680⟩,⟨Z510,Z1775,(R u116 Z2681 116),Z3875⟩,⟨Z898,Z2016,(R u121 Z2980 121),Z3968⟩,⟨(R u21 Z1140 21),Z2253,Z3401,Z4097⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1578 u27 27) u32 32),Z2427,Z3735⟩,⟨(R u80 Z609 80),(R (R Z1843 u44 44) u52 52),(R u101 (R u85 Z2742 85) 101),Z3904⟩,⟨Z942,Z2059,(R u57 Z3117 57),Z3997⟩,⟨(R u120 (R u96 Z1223 96) 120),Z2269,Z3501,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4143,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1335 u92 92),Z2336,Z3570⟩,⟨Z469,(R u101 (R u65 Z1692 65) 101),Z2541,Z3786⟩,⟨(R u80 Z754 80),(R u37 Z1908 37),Z2850,Z3930⟩,⟨(R Z1012 u52 52),Z2152,Z3237,Z4036⟩⟩,⟨⟨(R u1 Z102 1),(R (R u28 (R Z1416 u27 27) 28) u32 32),Z2383,Z3645⟩,⟨Z496,Z1753,(R u116 Z2624 116),Z3854⟩,⟨(R u96 (R u80 Z820 80) 96),(R u37 Z1970 37),(R (R u57 Z2929 57) u58 58),Z3951⟩,⟨(R u21 Z1083 21),(R Z2195 u44 44),Z3325,Z4083⟩⟩,⟨⟨Z175,(R u96 Z1529 96),Z2404,Z3708⟩,⟨Z519,Z1796,(R u120 (R u116 Z2686 116) 120),Z3879⟩,⟨Z904,Z2029,(R u57 Z3001 57),Z3972⟩,⟨(R u85 Z1156 85),Z2257,Z3427,Z4103⟩⟩,⟨⟨Z309,(R u96 (R u91 Z1585 91) 96),Z2437,Z3756⟩,⟨Z622,Z1866,(R u62 Z2770 62),Z3908⟩,⟨(R u91 Z967 91),(R u57 Z2074 57),(R Z3155 u126 126),Z4006⟩,⟨(R u120 (R u96 Z1228 96) 120),Z2275,Z3509,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4128,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u121 Z1268 121),Z2299,Z3519⟩,⟨(R Z378 u16 16),(R u91 Z1598 91),(R (R Z2460 u16 16) u44 44),Z3762⟩,⟨Z688,(R u101 Z1891 101),(R u120 Z2795 120),Z3915⟩,⟨(R u91 Z980 91),(R u121 Z2102 121),(R u62 (R Z3179 u58 58) 62),Z4021⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4151,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z1378 91),(R u62 Z2345 62),Z3594⟩,⟨Z475,Z1723,(R (R Z2565 u52 52) u58 58),Z3810⟩,⟨(R u96 (R u80 Z806 80) 96),Z1931,(R (R u120 Z2909 120) u128 128),Z3935⟩,⟨(R u21 Z1052 21),Z2164,(R (R Z3262 u123 123) u128 128),Z4041⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1482 85),Z2389,Z3658⟩,⟨Z501,Z1762,(R Z2646 u123 123),Z3862⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1985 101),(R u121 Z2941 121),Z3956⟩,⟨(R u85 Z1108 85),(R (R Z2219 u75 75) u123 123),Z3333,Z4088⟩⟩,⟨⟨Z182,Z1543,Z2415,Z3716⟩,⟨Z565,Z1814,(R u120 (R u116 Z2692 116) 120),Z3885⟩,⟨Z926,(R u120 Z2045 120),Z3052,Z3978⟩,⟨(R u85 Z1170 85),Z2262,Z3454,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4134,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1288,(R u101 Z2316 101),Z3543⟩,⟨(R u1 Z414 1),(R u96 (R u80 Z1646 80) 96),(R u80 Z2470 80),Z3775⟩,⟨(R Z697 u16 16),(R u101 Z1896 101),Z2826,Z3920⟩,⟨(R u28 Z991 28),Z2135,(R u62 (R Z3184 u58 58) 62),Z4025⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4160,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2351,Z3608⟩,⟨Z479,Z1728,Z2594,Z3822⟩,⟨(R u96 (R u80 Z811 80) 96),Z1957,(R u57 Z2922 57),Z3941⟩,⟨(R u85 Z1062 85),Z2168,Z3270,Z4045⟩⟩,⟨⟨Z151,Z1506,Z2394,Z3668⟩,⟨Z505,Z1771,(R u120 (R u116 Z2678 116) 120),Z3868⟩,⟨Z883,(R u101 Z1997 101),(R u121 Z2974 121),Z3963⟩,⟨Z1128,Z2250,Z3372,Z4092⟩⟩,⟨⟨Z258,Z1573,Z2421,Z3722⟩,⟨(R (R Z587 u16 16) u44 44),(R (R Z1839 u44 44) u52 52),(R u37 (R u21 Z2719 21) 37),Z3897⟩,⟨(R Z933 u81 81),(R u120 Z2054 120),(R u62 (R u57 Z3106 57) 62),Z3990⟩,⟨(R u96 Z1213 96),Z2266,Z3491,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4140,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1305,(R u62 Z2332 62),Z3566⟩,⟨Z459,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3782⟩,⟨Z737,Z1905,(R u120 Z2837 120),Z3927⟩,⟨(R u28 Z1000 28),(R (R Z2141 u44 44) u58 58),Z3234,Z4029⟩⟩,⟨⟨(R u1 Z92 1),(R u28 Z1410 28),(R Z2379 u126 126),Z3620⟩,⟨Z491,Z1749,(R Z2618 u52 52),Z3830⟩,⟨(R u80 Z816 80),(R u37 Z1961 37),(R u57 Z2926 57),Z3948⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2192 u44 44),Z3319,Z4080⟩⟩,⟨⟨Z159,(R u62 Z1520 62),Z2400,Z3689⟩,⟨Z513,Z1782,(R u116 Z2682 116),Z3876⟩,⟨Z899,Z2018,(R u121 Z2981 121),Z3969⟩,⟨(R u21 Z1142 21),Z2254,Z3412,Z4098⟩⟩,⟨⟨Z290,(R u96 (R u91 Z1580 91) 96),Z2430,Z3739⟩,⟨(R (R Z615 u75 75) u92 92),(R (R Z1844 u44 44) u52 52),(R u101 (R u85 Z2745 85) 101),Z3905⟩,⟨Z943,Z2064,(R u57 Z3118 57),Z3999⟩,⟨(R u96 Z1225 96),Z2270,Z3503,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4145,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1336 u92 92),Z2340,Z3582⟩,⟨Z471,(R u101 (R u65 Z1698 65) 101),Z2547,Z3787⟩,⟨(R u80 Z759 80),(R u37 Z1909 37),Z2852,Z3931⟩,⟨(R u116 Z1025 116),Z2157,Z3253,Z4037⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1449 21),Z2385,Z3652⟩,⟨Z497,Z1755,(R u116 Z2627 116),Z3858⟩,⟨(R u80 Z821 80),(R u37 Z1971 37),(R u121 Z2931 121),Z3952⟩,⟨(R u21 Z1085 21),Z2197,Z3327,Z4084⟩⟩,⟨⟨Z176,Z1532,Z2409,Z3710⟩,⟨Z521,Z1799,(R u116 Z2687 116),Z3880⟩,⟨Z920,(R Z2034 u56 56),(R u57 Z3002 57),Z3973⟩,⟨(R u85 Z1157 85),Z2258,Z3432,Z4104⟩⟩,⟨⟨(R Z352 u69 69),(R u96 (R u91 Z1586 91) 96),(R Z2456 u44 44),Z3758⟩,⟨(R Z668 u69 69),(R u37 Z1878 37),(R u62 Z2771 62),Z3909⟩,⟨Z968,(R u57 Z2076 57),(R u62 Z3166 62),Z4011⟩,⟨Z1235,Z2276,Z3512,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4130,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u121 Z1271 121),(R u101 Z2304 101),Z3521⟩,⟨Z402,(R u96 Z1634 96),(R (R Z2461 u16 16) u44 44),Z3763⟩,⟨(R Z692 u16 16),(R u101 Z1892 101),Z2806,Z3917⟩,⟨(R u91 Z982 91),(R u121 Z2106 121),(R u62 (R Z3180 u58 58) 62),Z4022⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4153,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u62 Z2346 62),Z3596⟩,⟨Z476,Z1724,(R (R Z2567 u52 52) u58 58),Z3816⟩,⟨(R u80 Z808 80),(R u101 Z1932 101),(R u57 Z2919 57),Z3937⟩,⟨(R u21 Z1057 21),Z2165,(R Z3263 u123 123),Z4042⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1488 85),Z2390,Z3661⟩,⟨Z502,Z1763,(R u120 (R u116 Z2674 116) 120),Z3863⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1986 101),(R u121 Z2943 121),Z3958⟩,⟨(R u85 Z1109 85),(R (R Z2220 u75 75) u123 123),Z3337,Z4089⟩⟩,⟨⟨Z184,(R Z1551 u126 126),Z2416,Z3718⟩,⟨(R u28 Z568 28),Z1818,(R u116 Z2693 116),Z3886⟩,⟨Z927,Z2048,(R (R (R Z3073 u44 44) u52 52) u58 58),Z3980⟩,⟨Z1182,Z2263,Z3458,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4135,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1296,(R u101 Z2317 101),Z3559⟩,⟨Z429,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R u80 Z2474 80),Z3776⟩,⟨Z722,(R u101 Z1898 101),(R Z2827 u56 56),Z3922⟩,⟨Z992,(R (R Z2138 u44 44) u58 58),Z3211,Z4026⟩⟩,⟨⟨⟨Z87,Z4161,Z87,Z87⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2356,Z3611⟩,⟨Z480,Z1729,Z2606,Z3823⟩,⟨(R u96 (R u80 Z813 80) 96),Z1958,(R u57 Z2923 57),Z3943⟩,⟨(R u85 Z1064 85),Z2169,(R u62 Z3276 62),Z4047⟩⟩,⟨⟨Z154,(R u62 Z1510 62),Z2395,Z3670⟩,⟨Z506,Z1773,(R u120 (R u116 Z2679 116) 120),Z3873⟩,⟨Z896,(R u101 Z1998 101),(R u121 Z2975 121),Z3964⟩,⟨Z1129,Z2251,Z3373,Z4093⟩⟩,⟨⟨Z261,(R (R Z1574 u27 27) u32 32),Z2425,Z3724⟩,⟨(R u80 Z602 80),(R Z1840 u44 44),(R u37 (R u21 Z2720 21) 37),Z3900⟩,⟨(R Z934 u81 81),Z2055,(R u62 (R u57 Z3111 57) 62),Z3993⟩,⟨(R u120 (R u96 Z1217 96) 120),Z2267,Z3493,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4141,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1313 u58 58),Z2333,Z3568⟩,⟨Z463,(R u37 (R u1 Z1677 1) 37),Z2511,Z3783⟩,⟨(R Z747 u16 16),(R u37 Z1906 37),(R u120 Z2840 120),Z3928⟩,⟨(R u28 Z1003 28),(R Z2142 u58 58),Z3235,Z4031⟩⟩,⟨⟨(R u1 Z99 1),(R u28 Z1414 28),(R Z2380 u126 126),Z3632⟩,⟨Z492,Z1751,(R Z2619 u52 52),Z3833⟩,⟨(R u96 (R u80 Z817 80) 96),(R u37 Z1962 37),(R u57 Z2927 57),Z3949⟩,⟨Z1076,(R Z2193 u44 44),Z3321,Z4081⟩⟩,⟨⟨Z160,(R Z1521 u32 32),Z2401,Z3691⟩,⟨Z516,Z1785,(R u120 (R u116 Z2684 116) 120),Z3877⟩,⟨Z901,Z2022,(R u121 Z2982 121),Z3970⟩,⟨(R u21 Z1144 21),Z2255,Z3415,Z4101⟩⟩,⟨⟨Z300,(R u96 Z1583 96),Z2432,Z3742⟩,⟨Z619,Z1848,(R u101 (R u85 Z2746 85) 101),Z3906⟩,⟨Z946,(R u57 Z2067 57),(R u121 Z3143 121),Z4001⟩,⟨(R u120 (R u96 Z1226 96) 120),Z2271,Z3505,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4147,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1337 u92 92),(R u62 Z2341 62),Z3586⟩,⟨Z472,(R u101 (R u65 Z1703 65) 101),Z2560,Z3789⟩,⟨(R u80 Z760 80),(R u37 Z1910 37),Z2858,Z3932⟩,⟨(R Z1036 u92 92),Z2158,(R (R Z3258 u123 123) u128 128),Z4038⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1455 21),Z2386,Z3653⟩,⟨Z498,Z1756,(R u116 Z2630 116),Z3859⟩,⟨(R u96 (R u80 Z822 80) 96),(R u37 Z1972 37),(R u121 Z2933 121),Z3953⟩,⟨(R u21 Z1086 21),Z2201,Z3328,Z4085⟩⟩,⟨⟨Z178,(R u96 Z1537 96),Z2411,Z3712⟩,⟨Z525,Z1800,(R u116 Z2689 116),Z3881⟩,⟨Z921,(R Z2035 u56 56),(R u57 Z3010 57),Z3974⟩,⟨(R u85 Z1166 85),Z2259,Z3433,Z4105⟩⟩,⟨⟨Z353,(R u96 Z1588 96),(R (R Z2457 u16 16) u44 44),Z3759⟩,⟨(R Z669 u69 69),(R u37 (R Z1888 u5 5) 37),(R u62 Z2773 62),Z3910⟩,⟨(R u91 Z970 91),(R u57 Z2080 57),(R u62 Z3172 62),Z4015⟩,⟨(R u57 Z1245 57),(R u37 Z2278 37),Z3514,Z4125⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
