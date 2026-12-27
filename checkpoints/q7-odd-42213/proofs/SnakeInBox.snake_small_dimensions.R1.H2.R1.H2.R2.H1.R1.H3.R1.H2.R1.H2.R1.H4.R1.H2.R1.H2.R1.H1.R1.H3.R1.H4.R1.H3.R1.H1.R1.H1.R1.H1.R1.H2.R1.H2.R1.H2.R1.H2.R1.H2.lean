import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2748102 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125353990062096) (lf 57349) (lf 57349)) (lf 1335331) (lf 876621) (lf 909419)) (node (node (lf 756688309476966532) (lf 1753251) (lf 756688309476966532) (lf 756688309476966532)) (lf 1925293) (lf 123709085556881) (lf 137454121795762)) (node (node (lf 46732801187861) (lf 15302574180) (lf 46732801187861) (lf 46732801187861)) (lf 1482931) (lf 53332555767837) (lf 3277077)) (node (lf 7969822186296669536392) (lf 103915996946589) (lf 123709890961569) (lf 3260747))) (node (node (node (lf 2483200005) (lf 123155503644696) (lf 2483200005) (lf 2483200005)) (lf 88255274414894044026257412) (lf 6241755205) (lf 139104396091621)) (node (node (lf 113809185431687) (lf 13087604776) (lf 113809185431687) (lf 113809185431687)) (lf 12685025453) (lf 186923151433796) (lf 139105067180221)) (node (node (lf 99516339626117) (lf 138553766936676) (lf 99516339626117) (lf 99516339626117)) (lf 846777897163571348) (lf 123709890928797) (lf 3227941)) (node (lf 51129237020685) (lf 1564831) (lf 59930430971941) (lf 3408225))) (node (node (node (lf 4764803079) (lf 123155772080156) (lf 4764803079) (lf 4764803079)) (lf 127005338443943) (lf 6376005711) (lf 132507192058063)) (node (node (lf 114909770817679) (lf 15436513332) (lf 114909770817679) (lf 114909770817679)) (lf 11879702695) (lf 122609976533143) (lf 140754267521246)) (node (lf 118208171548823) (lf 12416622745) (lf 1576312102422429726) (lf 3326257)) (node (lf 34636696870935) (lf 6778691653) (lf 131407277777095) (lf 3244399))) (node (node (node (lf 1677795335) (lf 15436333086) (lf 1677795335) (lf 1677795335)) (lf 128105521160357) (lf 1712209) (lf 141303419363565)) (node (node (lf 12013723795) (lf 1925187) (lf 12013723795) (lf 12013723795)) (lf 3288670225) (lf 14967087323) (lf 3293443)) (node (lf 153933305790472) (lf 4094124085) (lf 14966972575) (lf 3547567)) (node (lf 8191210140627843072142) (lf 127007486173319) (lf 7047258153) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 131951059927056) (lf 1204357) (lf 1204357)) (lf 1368227) (lf 1679555) (lf 2056427)) (node (node (lf 9887797121270329483268) (lf 15302156388) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1532067) (lf 1080978823360118928) (lf 16980598971)) (node (node (lf 86321931657363) (lf 16107880560) (lf 86321931657363) (lf 86321931657363)) (lf 1466515) (lf 68725718556749) (lf 3211543)) (node (lf 102815008792731) (lf 851282596235411612) (lf 141302345441489) (lf 3391829))) (node (node (node (lf 10000343173) (lf 15771828248) (lf 10000343173) (lf 10000343173)) (lf 99517145063557) (lf 14027432133) (lf 139104396091565)) (node (node (lf 96217938911367) (lf 125355600674856) (lf 96217938911367) (lf 96217938911367)) (lf 15906218149) (lf 121510330785989) (lf 1153060609606910140)) (node (node (lf 6641530511650192507012) (lf 16913318012) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819308723) (lf 139103053717709) (lf 3227943)) (node (lf 88521223397525) (lf 21475344444) (lf 1603338648727093284) (lf 3514795))) (node (node (node (lf 9597689991) (lf 15771861020) (lf 9597689991) (lf 9597689991)) (lf 15503581351) (lf 7449731143) (lf 16040911055)) (node (node (lf 7674638247921714299016) (lf 138550545711156) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11745419407) (lf 999917878962077846) (lf 137454927200446)) (node (lf 10671546515) (lf 1531963) (lf 123710025162959) (lf 3506485)) (node (lf 10551816850382935736334) (lf 125908377247941) (lf 131407143297191) (lf 3457393))) (node (node (node (lf 22541666230281) (lf 138549069316126) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034123428) (lf 6510223437) (lf 9445818464107210014928)) (node (node (lf 7748434236364146507923) (lf 16107724912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 91882494582086001678942224) (lf 16846151899) (lf 3416479)) (node (lf 119307280507029) (lf 68723570860061) (lf 1585320401457348688) (lf 3342661)) (node (lf 123705863954589) (lf 5436399685) (lf 860201) (lf 83572547584016)))) (node (node (node (node (lf 1335431) (lf 10200834072) (lf 1335431) (lf 1335431)) (lf 29140078370853) (lf 1794255) (lf 62129722662957)) (node (node (lf 112710479126669) (lf 1335403) (lf 112710479126669) (lf 112710479126669)) (lf 4094042157) (lf 14698586323) (lf 2072701)) (node (node (lf 117108525670547) (lf 15033262176) (lf 117108525670547) (lf 117108525670547)) (lf 169328817643556) (lf 123709890978005) (lf 3424537)) (node (lf 102815008776339) (lf 4228341791) (lf 8302034753247350751392) (lf 3178845))) (node (node (node (lf 13221601413) (lf 10469269532) (lf 13221601413) (lf 13221601413)) (lf 125906229502117) (lf 14832738501) (lf 130307497500845)) (node (node (lf 927837191354318991) (lf 131952670539816) (lf 927837191354318991) (lf 927837191354318991)) (lf 8707709976289488437388) (lf 990910679573217428) (lf 17249034463)) (node (node (lf 1237015) (lf 16913358972) (lf 1237015) (lf 1237015)) (lf 12013854871) (lf 9298167940976811344076) (lf 3522857)) (node (lf 103914654638229) (lf 565315) (lf 128108474179749) (lf 3457381))) (node (node (node (lf 11208351879) (lf 92369580261406) (lf 11208351879) (lf 11208351879)) (lf 26940786647049) (lf 16040730831) (lf 8855513644349823500462)) (node (node (lf 1204243) (lf 1753283) (lf 1204243) (lf 1204243)) (lf 16040452239) (lf 123709622509721) (lf 141304224686305)) (node (lf 118208171532423) (lf 12819341499) (lf 123710025097375) (lf 3211583)) (node (lf 10551960982613777367054) (lf 954875284410613892) (lf 1071984270166769830) (lf 3424633))) (node (node (node (lf 79790579942186610048679940) (lf 12080930868) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118009301034107016) (lf 6510223377) (lf 9445818464106941382832)) (node (node (lf 46730922074131) (lf 123159530176596) (lf 46730922074131) (lf 46730922074131)) (lf 97318390276241) (lf 1810525) (lf 3178761)) (node (lf 119307280507017) (lf 4094009373) (lf 123710025212121) (lf 3342663)) (node (lf 88521223381137) (lf 5436383241) (lf 132506789388457) (lf 10939924496)))) (node (node (node (node (lf 873787397950718084) (lf 10201096216) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894341157) (lf 1679437) (lf 68726792429613)) (node (node (lf 918828891648401540) (lf 16912449571) (lf 918828891648401540) (lf 918828891648401540)) (lf 7315234853) (lf 14698569875) (lf 208915598639164)) (node (node (lf 117108525703317) (lf 15436906596) (lf 117108525703317) (lf 117108525703317)) (lf 103916265447589) (lf 121510733455517) (lf 3522845)) (node (lf 981886983952629915) (lf 1564859) (lf 9445746396616225063072) (lf 3162463))) (node (node (node (lf 7231862348606289805445) (lf 10469531676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412490009117514285188) (lf 15906480269) (lf 9298226494919463764140)) (node (node (lf 10035389090457605750792) (lf 116560312827956) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3288719375) (lf 122610110881991) (lf 16846282975)) (node (lf 10268893331) (lf 101167016493206) (lf 1826911) (lf 3260715)) (node (lf 8117414157133615939732) (lf 1728707) (lf 1044961022799544484) (lf 3244397))) (node (node (node (lf 13356032135) (lf 116558836432926) (lf 13356032135) (lf 13356032135)) (lf 10920940892388331929608) (lf 13893165199) (lf 13577312605488510992464)) (node (node (lf 10403094675) (lf 15302418532) (lf 10403094675) (lf 10403094675)) (lf 3288719377) (lf 123159866687640) (lf 3195139)) (node (lf 1253401) (lf 12550824091) (lf 14967070879) (lf 3440961)) (node (lf 105014166282391) (lf 5302181895) (lf 7584161893) (lf 3539321))) (node (node (node (lf 84122371432581) (lf 1597603) (lf 84122371432581) (lf 84122371432581)) (lf 10994736881380318609442) (lf 132506252353743) (lf 2056371)) (node (node (lf 46731190542357) (lf 15772319828) (lf 46731190542357) (lf 46731190542357)) (lf 797232803100295312) (lf 68725718605909) (lf 3326223)) (node (lf 119309428007049) (lf 95509714816837451367415836) (lf 141302345490641) (lf 3490121)) (node (lf 725166411895472272) (lf 1477237857751449608) (lf 131957033582760) (lf 13087408144))))) (node (node (node (node (node (lf 548869) (lf 15436218384) (lf 548869) (lf 548869)) (lf 303139) (lf 876635) (lf 1941739)) (node (node (lf 756688309946753158) (lf 15033172003) (lf 756688309946753158) (lf 756688309946753158)) (lf 1433763) (lf 132505178579089) (lf 3080296)) (node (node (lf 46732801122309) (lf 1884374) (lf 46732801122309) (lf 46732801122309)) (lf 12550840499) (lf 68725987057741) (lf 3293461)) (node (lf 7969822190145161576584) (lf 139100905971885) (lf 141302345474257) (lf 3293515))) (node (node (node (lf 4630683653) (lf 125354526933016) (lf 4630683653) (lf 4630683653)) (lf 99517413531813) (lf 7315497029) (lf 132507057823949)) (node (node (lf 96217938927759) (lf 116559507521576) (lf 96217938927759) (lf 96217938927759)) (lf 15906250925) (lf 186923151433748) (lf 141304224653501)) (node (node (lf 117108525670533) (lf 1884267) (lf 117108525670533) (lf 117108525670533)) (lf 828761849185206420) (lf 139103322218701) (lf 3309861)) (node (lf 10478164998020038606868) (lf 12819226783) (lf 59930162274341) (lf 3440993))) (node (node (node (lf 2617434119) (lf 125354795368476) (lf 2617434119) (lf 2617434119)) (lf 11342766215) (lf 7449747535) (lf 132507192058031)) (node (node (lf 97317584773257) (lf 12080472116) (lf 97317584773257) (lf 97317584773257)) (lf 12819243183) (lf 999917878962176198) (lf 140754267521214)) (node (lf 10268893319) (lf 12416524441) (lf 123710025195735) (lf 3391797)) (node (lf 52231030431771) (lf 5704818693) (lf 131407277777063) (lf 3285391))) (node (node (node (lf 2751537159) (lf 10604077086) (lf 2751537159) (lf 2751537159)) (lf 128105521225897) (lf 6510223439) (lf 132507192107217)) (node (node (lf 14161207443) (lf 1597547) (lf 14161207443) (lf 14161207443)) (lf 7583703081) (lf 14832853203) (lf 3318163)) (node (lf 153933305774088) (lf 4094124061) (lf 8265145767599913156766) (lf 3178821)) (node (lf 8191210140077751713934) (lf 127008023044231) (lf 925801) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 138548129792016) (lf 1335429) (lf 1335429)) (lf 1466531) (lf 1794253) (lf 1941613)) (node (node (lf 86321394720901) (lf 1884195) (lf 86321394720901) (lf 86321394720901)) (lf 1053944579064430754) (lf 1080987069898670224) (lf 2056411)) (node (node (lf 99516071190675) (lf 16913186940) (lf 99516071190675) (lf 99516071190675)) (lf 12550824083) (lf 68725718556701) (lf 3277079)) (node (lf 120407194837147) (lf 1135011022429913260) (lf 123709622460577) (lf 3424597))) (node (node (node (lf 11074084997) (lf 131951596797976) (lf 11074084997) (lf 11074084997)) (lf 125906229469349) (lf 14832771277) (lf 132507057627309)) (node (node (lf 113810124955783) (lf 15436415016) (lf 113810124955783) (lf 113810124955783)) (lf 12684992653) (lf 117112149942421) (lf 1153060609606779068)) (node (node (lf 7822122132367603810436) (lf 16107044971) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819308711) (lf 121510330736797) (lf 3309863)) (node (lf 88521223397517) (lf 21475344432) (lf 13134568226422339960868) (lf 3539297))) (node (node (node (lf 10134560903) (lf 131951865233436) (lf 10134560903) (lf 10134560903)) (lf 15503515783) (lf 7449862223) (lf 16040911023)) (node (node (lf 7674638256168252850316) (lf 14227767363) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452263) (lf 999917328870719638) (lf 17249050865)) (node (lf 118208171532435) (lf 4228358203) (lf 15101321431) (lf 3522869)) (node (lf 10551960965571011592206) (lf 117111747289221) (lf 1071984270166999238) (lf 3482023))) (node (node (node (lf 1677860873) (lf 11274616867) (lf 1677860873) (lf 1677860873)) (lf 8560081976655523119240) (lf 7583965261) (lf 9445818464107210014896)) (node (node (lf 1220629) (lf 16912449603) (lf 1220629) (lf 1220629)) (lf 97318524493969) (lf 14698569883) (lf 3449251)) (node (lf 88520954929289) (lf 4094074925) (lf 193520556818524) (lf 3162439)) (node (lf 88521357598865) (lf 4765294601) (lf 132506789404901) (lf 85771570872336)))) (node (node (node (node (lf 1597575) (lf 10939990040) (lf 1597575) (lf 1597575)) (lf 55528357437477) (lf 1925327) (lf 68727060930637)) (node (node (lf 112710479093893) (lf 1925283) (lf 112710479093893) (lf 112710479093893)) (lf 3288702989) (lf 14295916691) (lf 68726792364093)) (node (node (lf 117110136283283) (lf 15772418144) (lf 117110136283283) (lf 117110136283283)) (lf 169328817643540) (lf 139103322218715) (lf 3473689)) (node (lf 120409073901723) (lf 4228243487) (lf 9445746397716005191840) (lf 3244381))) (node (node (node (lf 11074183301) (lf 10940022812) (lf 11074183301) (lf 11074183301)) (lf 125905692565637) (lf 15906480325) (lf 139104127393965)) (node (node (lf 927837191354310790) (lf 138549740404776) (lf 927837191354310790) (lf 927837191354310790)) (lf 1433647) (lf 972894631594852500) (lf 17248936159)) (node (node (lf 17044108140563) (lf 138554572243056) (lf 17044108140563) (lf 17044108140563)) (lf 12819161239) (lf 8265136760400524181660) (lf 3162411)) (node (lf 121506840682645) (lf 581699) (lf 130307497435301) (lf 3506533))) (node (node (node (lf 13355835527) (lf 98966650126366) (lf 13355835527) (lf 13355835527)) (lf 57727649128457) (lf 14027448463) (lf 1974385)) (node (node (lf 1543675923) (lf 15033172035) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715618958) (lf 123709622493337) (lf 141304157569248)) (node (lf 14429708439) (lf 12685107355) (lf 15101321375) (lf 3277119)) (node (lf 88521357615255) (lf 1026932878448541828) (lf 1071983720075411622) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 548899) (lf 84122371432583) (lf 84122371432583)) (lf 385069) (lf 7583965201) (lf 9445818463007429755056)) (node (node (lf 46732801122323) (lf 125358553464916) (lf 46732801122323) (lf 46732801122323)) (lf 132503030833321) (lf 53332555817045) (lf 3211529)) (node (lf 119307817394325) (lf 8389107757) (lf 141302345490653) (lf 3408201)) (node (lf 123705863938201) (lf 7047094281) (lf 131957033582820) (lf 92368640737296)))) (node (node (node (node (lf 1089541) (lf 13087473688) (lf 1089541) (lf 1089541)) (lf 55528894275589) (lf 5436448837) (lf 110016382146554406048989228)) (node (node (lf 918828892453707908) (lf 16912769148) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094009357) (lf 8043744303020015894674) (lf 1711436585126035516)) (node (node (lf 99516071190661) (lf 15301697636) (lf 99516071190661) (lf 99516071190661)) (lf 103916265447573) (lf 139103053766813) (lf 3522847)) (node (lf 981886983818403986) (lf 12819325087) (lf 15504023779) (lf 3211615))) (node (node (node (lf 1105927) (lf 13087506460) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 8707854109071898083468) (lf 1957999)) (node (node (lf 10035389090457605734408) (lf 14362771508) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 4228243495) (lf 122610110881943) (lf 16846282943)) (node (lf 118207768879251) (lf 104465954029718) (lf 53332690034719) (lf 3309867)) (node (lf 8117414157133615939724) (lf 1859779) (lf 1062975421309026468) (lf 3309933))) (node (node (node (lf 7305658333200028598407) (lf 14362591262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10920940892388331913224) (lf 16040845519) (lf 13577312605488510992432)) (node (node (lf 12013707411) (lf 1884227) (lf 12013707411) (lf 12013707411)) (lf 7583703087) (lf 123159866671256) (lf 3227907)) (node (lf 13745439023113) (lf 16845856923) (lf 14967038159) (lf 3473729)) (node (lf 7010483411371519295630) (lf 1468216364241534982) (lf 62129454227497) (lf 3187075))) (node (node (node (lf 92918464454789) (lf 14227767331) (lf 92918464454789) (lf 92918464454789)) (lf 1433773) (lf 123709085573265) (lf 1859795)) (node (node (lf 29138736029701) (lf 131955623329876) (lf 29138736029701) (lf 29138736029701)) (lf 1080961229026328744) (lf 68725718605853) (lf 3457297)) (node (lf 6789122479188201341064) (lf 103916399665309) (lf 141302345490593) (lf 3162443)) (node (lf 1008894837821505688) (lf 1477237857751433224) (lf 131957033566376) (lf 116557896908816))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9664552976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 319523) (lf 12175328519692063703106) (lf 1958123)) (node (node (lf 756688309946753156) (lf 15033720928) (lf 756688309946753156) (lf 756688309946753156)) (lf 1532079) (lf 132506252353681) (lf 2072827)) (node (node (lf 83418980732527781374738436) (lf 1753195) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12148170899) (lf 53332555702301) (lf 3326229)) (node (lf 7969822190145161560200) (lf 139100905971869) (lf 123709890896033) (lf 3342667))) (node (node (node (lf 4630814725) (lf 15436283928) (lf 4630814725) (lf 4630814725)) (lf 95119098552453) (lf 7315628109) (lf 132507057823917)) (node (node (lf 113810124972175) (lf 14362673192) (lf 113810124972175) (lf 113810124972175)) (lf 12684992677) (lf 186922681532436) (lf 139104127525053)) (node (node (lf 117110136348821) (lf 1925350) (lf 117110136348821) (lf 117110136348821)) (lf 846776247694688404) (lf 123709890863261) (lf 3326245)) (node (lf 10478164998020038606860) (lf 4228358193) (lf 1603340847951945796) (lf 3473761))) (node (node (node (lf 4764917767) (lf 15436316700) (lf 4764917767) (lf 4764917767)) (lf 15503532199) (lf 5436465167) (lf 16175194319)) (node (node (lf 6493974569610265067656) (lf 15772057652) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702671) (lf 999917878962176150) (lf 140754267390142)) (node (lf 118207768879239) (lf 101716973658265) (lf 15101321435) (lf 3424565)) (node (lf 34636696838159) (lf 6778560517) (lf 128108608413863) (lf 3342703))) (node (node (node (lf 22541666164741) (lf 15771877406) (lf 22541666164741) (lf 22541666164741)) (lf 128105521160329) (lf 7583965263) (lf 132507057856721)) (node (node (lf 12013756563) (lf 1925315) (lf 12013756563) (lf 12013756563)) (lf 62125695639569) (lf 16846135515) (lf 3326211)) (node (lf 88520954929301) (lf 8389107771) (lf 1843297) (lf 3227973)) (node (lf 88521357631641) (lf 963883583311200390) (lf 7584161833) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 85772107743256) (lf 1597573) (lf 1597573)) (lf 1859747) (lf 1925325) (lf 68727060930661)) (node (node (lf 95117487743109) (lf 1884323) (lf 95117487743109) (lf 95117487743109)) (lf 1417261) (lf 1080987069898653840) (lf 2056379)) (node (node (lf 117108257235091) (lf 125359358771296) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 105181121531399715726917660) (lf 3293463)) (node (lf 120407060603027) (lf 1135011022429847708) (lf 141302345441441) (lf 3473749))) (node (node (node (lf 13221568645) (lf 138548666662936) (lf 13221568645) (lf 13221568645)) (lf 125905424130181) (lf 15906513101) (lf 139104127590605)) (node (node (lf 113811198828687) (lf 11275165736) (lf 113811198828687) (lf 113811198828687)) (lf 15906349229) (lf 121510330671253) (lf 1139548160517701820)) (node (node (lf 7822230218758660702340) (lf 16108052592) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819308695) (lf 139103053717661) (lf 3424553)) (node (lf 103914654638235) (lf 21475328048) (lf 130307497681093) (lf 3391845))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (lf 8486285992611741450374) (lf 14027448519) (lf 131407143362735)) (node (node (lf 7674638256168252850312) (lf 14228676692) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226767) (lf 123709622509781) (lf 17249050849)) (node (lf 14429642899) (lf 4094124059) (lf 123710025162911) (lf 3277117)) (node (lf 10551960982613777399830) (lf 125907840311429) (lf 1071984270166999206) (lf 3252619))) (node (node (node (lf 2751602697) (lf 11275624488) (lf 2751602697) (lf 2751602697)) (lf 8560118005452542083208) (lf 62128917192781) (lf 8892402629997261095088)) (node (node (lf 15944596496403) (lf 16913031292) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849705) (lf 16846119067) (lf 3514795)) (node (lf 101715631349911) (lf 4094074909) (lf 193520556818512) (lf 3211591)) (node (lf 123705863954585) (lf 5436399625) (lf 128108608659625) (lf 86871082516496)))) (node (node (node (node (lf 1335443) (lf 92369177608216) (lf 1335443) (lf 1335443)) (lf 55528894308389) (lf 1794243) (lf 68727060930605)) (node (node (lf 112711552835717) (lf 16107044899) (lf 112711552835717) (lf 112711552835717)) (lf 7315267629) (lf 14698602707) (lf 208915598770268)) (node (node (lf 86321931657349) (lf 131956428636256) (lf 86321931657349) (lf 86321931657349)) (lf 169328347742228) (lf 123709890977949) (lf 3490073)) (node (lf 837756402579759250) (lf 1432179320012783646) (lf 9445746397716005126304) (lf 3277149))) (node (node (node (lf 13221666949) (lf 92369446043676) (lf 13221666949) (lf 13221666949)) (lf 125906229436549) (lf 13758931085) (lf 8855504637150434525356)) (node (node (lf 1187857) (lf 12080144436) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 990909030104334484) (lf 17248936127)) (node (lf 17044108140551) (lf 104465954128038) (lf 9298167940976811278492) (lf 3195179)) (node (lf 6936696433977169445004) (lf 1614019) (lf 1062977070778040516) (lf 3539301))) (node (node (node (lf 11208417415) (lf 10603749406) (lf 11208417415) (lf 11208417415)) (lf 10920940892388331929636) (lf 14966972615) (lf 62129856946257)) (node (node (lf 1812111379) (lf 15033983072) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 123159866687700) (lf 3162371)) (node (lf 14429642887) (lf 16845873339) (lf 14967070935) (lf 3350935)) (node (lf 88521357615247) (lf 1026937276495052932) (lf 1908841) (lf 3473785))) (node (node (node (lf 92918464454791) (lf 1597475) (lf 92918464454791) (lf 92918464454791)) (lf 483373) (lf 62128917192721) (lf 2056419)) (node (node (lf 15944596496389) (lf 15436775508) (lf 15944596496389) (lf 15944596496389)) (lf 132503030833297) (lf 68725987057755) (lf 3178765)) (node (lf 119309428007061) (lf 8389107741) (lf 123710025212065) (lf 3424585)) (node (lf 123705863938193) (lf 1477237857751449668) (lf 1080992019110461608) (lf 98965710602256)))) (node (node (node (node (lf 1409359877) (lf 116558433779736) (lf 1409359877) (lf 1409359877)) (lf 88253503491431971867082756) (lf 6241787981) (lf 110016824881924623630434348)) (node (node (lf 9961593105863934074886) (lf 98967321215016) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7315365933) (lf 1744981) (lf 141304224768189)) (node (node (lf 117108257235077) (lf 15772450916) (lf 117108257235077) (lf 117108257235077)) (lf 101716973625493) (lf 123709890928845) (lf 3178789)) (node (lf 981886983952621714) (lf 12819226783) (lf 8634112179769926238370) (lf 3293535))) (node (node (node (lf 1543577607) (lf 116558702215196) (lf 1543577607) (lf 1543577607)) (lf 1324083581831888902) (lf 1695823) (lf 1648378493627121710)) (node (node (lf 97316511015053) (lf 123157382692916) (lf 97316511015053) (lf 97316511015053)) (lf 7449468967) (lf 119311441649815) (lf 16846151871)) (node (lf 87421443301511) (lf 104465551376534) (lf 53332689936415) (lf 3326251)) (node (lf 8117414157133615890572) (lf 1613893) (lf 1062977070777794724) (lf 3342701))) (node (node (node (lf 1122313) (lf 123155906297886) (lf 1122313) (lf 1122313)) (lf 128104447402149) (lf 16040714383) (lf 13577312605488242360368)) (node (node (lf 14161191059) (lf 1884355) (lf 14161191059) (lf 14161191059)) (lf 3288703017) (lf 1794139) (lf 3252619)) (node (lf 153933305790484) (lf 9224227824150620029082) (lf 122609976598687) (lf 3506497)) (node (lf 8191210140627843104918) (lf 127008023109831) (lf 860261) (lf 3219847))) (node (node (node (lf 92919001325701) (lf 14228414548) (lf 92919001325701) (lf 92919001325701)) (lf 1417379) (lf 132505178595473) (lf 1859763)) (node (node (lf 46730922074117) (lf 138552693194836) (lf 46730922074117) (lf 46730922074117)) (lf 1080961229026295952) (lf 53332555767885) (lf 3522833)) (node (lf 7969714099905612644488) (lf 139100906021045) (lf 123709890961617) (lf 3195211)) (node (lf 1008894837821505680) (lf 647245) (lf 1925227) (lf 14362476560))))) (node (node (node (node (node (lf 1106053) (lf 15771762704) (lf 1106053) (lf 1106053)) (lf 1351843) (lf 1695949) (lf 1925347)) (node (node (lf 1155085) (lf 15301640227) (lf 1155085) (lf 1155085)) (lf 1925295) (lf 1080987069898670284) (lf 16980599003)) (node (node (lf 83418980840616371454885892) (lf 1925334) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1532083) (lf 68725987057693) (lf 3162391)) (node (lf 87421711769747) (lf 139100905906333) (lf 141302345474209) (lf 3178833))) (node (node (node (lf 9463472261) (lf 10201423896) (lf 9463472261) (lf 9463472261)) (lf 125905692598437) (lf 7315496973) (lf 139104396091597)) (node (node (lf 113811198713999) (lf 123156577386536) (lf 113811198713999) (lf 113811198713999)) (lf 11611185293) (lf 1531274456545656852) (lf 1153060609606910172)) (node (node (lf 117110136283269) (lf 16108011632) (lf 117110136283269) (lf 117110136283269)) (lf 846777897163456660) (lf 139103322218653) (lf 3211559)) (node (lf 10478164998020038557708) (lf 175926021685296) (lf 1603340847951945764) (lf 3490145))) (node (node (node (lf 4765048839) (lf 10469859356) (lf 4765048839) (lf 4765048839)) (lf 127004935774343) (lf 6375989319) (lf 16175194287)) (node (node (lf 7674566190327676371080) (lf 131953475846196) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226791) (lf 972895731106496662) (lf 140753462083774)) (node (lf 14429659287) (lf 101716906541208) (lf 123710025195679) (lf 3473717)) (node (lf 52231030431767) (lf 97926681115943859833552900) (lf 131407143526599) (lf 3441009))) (node (node (node (lf 1677795333) (lf 131951999451166) (lf 1677795333) (lf 1677795333)) (lf 6789194545579406164104) (lf 62128917192783) (lf 141303419314353)) (node (node (lf 14161240211) (lf 16107044931) (lf 14161240211) (lf 14161240211)) (lf 7583703057) (lf 14832853147) (lf 3350935)) (node (lf 84122774184073) (lf 68723570860085) (lf 53332690051153) (lf 3293509)) (node (lf 88521357631633) (lf 1035941177349128326) (lf 7584161833) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 86871619387416) (lf 1204359) (lf 1204359)) (lf 1351717) (lf 1695939) (lf 62129722662989)) (node (node (lf 95118293082253) (lf 1925155) (lf 95118293082253) (lf 95118293082253)) (lf 3288703013) (lf 14430150867) (lf 16846119099)) (node (node (lf 99516339626131) (lf 15436873824) (lf 99516339626131) (lf 99516339626131)) (lf 33538661720085) (lf 105181121517887267174711324) (lf 3408153)) (node (lf 120409073885339) (lf 1564735) (lf 9445746397716005191888) (lf 3490133))) (node (node (node (lf 11074117765) (lf 86871887822876) (lf 11074117765) (lf 11074117765)) (lf 99517413499013) (lf 14027432077) (lf 139104127590573)) (node (node (lf 927837190414786694) (lf 15771959336) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906218125) (lf 990910679573217476) (lf 1153060608667254972)) (node (node (lf 7822230220957683957892) (lf 16912449643) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12416508055) (lf 139103053652125) (lf 3457321)) (node (lf 103914386186389) (lf 1597507) (lf 130307766132933) (lf 3424613))) (node (node (node (lf 13355786375) (lf 10940039198) (lf 13355786375) (lf 13355786375)) (lf 1384489) (lf 14966989007) (lf 16040714415)) (node (node (lf 7674638256168252833928) (lf 1753155) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 119311441764505) (lf 17248952545)) (node (lf 10671546503) (lf 4228341787) (lf 15101321423) (lf 3326269)) (node (lf 10551960982613777399822) (lf 125908377182341) (lf 1044962122311188646) (lf 3408249))) (node (node (node (lf 2751668233) (lf 12080021539) (lf 2751668233) (lf 2751668233)) (lf 8560118009301034123400) (lf 7584096337) (lf 9445818464107209818288)) (node (node (lf 29138736029715) (lf 14363033684) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849681) (lf 9224371956933029675162) (lf 3547567)) (node (lf 101715094462601) (lf 8389107765) (lf 193520556802128) (lf 3227975)) (node (lf 123705863954577) (lf 7047094341) (lf 132506789404841) (lf 9663963152)))) (node (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (lf 55528088969221) (lf 1053962173398220994) (lf 68726792429645)) (node (node (lf 112711552966797) (lf 16107462768) (lf 112711552966797) (lf 112711552966797)) (lf 4094009381) (lf 14430134419) (lf 208915598770236)) (node (node (lf 99516339658901) (lf 138553498501216) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674136010772) (lf 139103053766869) (lf 3522841)) (node (lf 981871590655615122) (lf 12819325087) (lf 9445746397715736690848) (lf 3293533))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 13221798021) (lf 13221798021)) (lf 6641602578041397330052) (lf 15906611405) (lf 9298240007368015970476)) (node (node (lf 44533509398541) (lf 13087703092) (lf 44533509398541) (lf 44533509398541)) (lf 4228259887) (lf 990910679573102740) (lf 17248805055)) (node (lf 1252017190627065862) (lf 104465954128022) (lf 9298154428528259072156) (lf 3244331)) (node (lf 8117288054694580748428) (lf 1630403) (lf 1062977070778040484) (lf 3178861))) (node (node (node (lf 13355901063) (lf 13087522846) (lf 13355901063) (lf 13355901063)) (lf 10920940888539839889416) (lf 16040714439) (lf 62129856716849)) (node (node (lf 10134659219) (lf 15301640259) (lf 10134659219) (lf 10134659219)) (lf 3288719401) (lf 119311374647448) (lf 3187075)) (node (lf 7895918115861830975622) (lf 16845889723) (lf 122610245099679) (lf 3408193)) (node (lf 105014166282395) (lf 1630279) (lf 7584161893) (lf 3506553))) (node (node (node (lf 92919001325703) (lf 1335363) (lf 92919001325703) (lf 92919001325703)) (lf 876589) (lf 101553901350691461298487312) (lf 2056403)) (node (node (lf 29139004497941) (lf 14227955796) (lf 29139004497941) (lf 29139004497941)) (lf 132503030800529) (lf 53332555816989) (lf 3162383)) (node (lf 119309428072601) (lf 68723570810909) (lf 141302345490649) (lf 3457353)) (node (lf 123705863905425) (lf 1477237857080344584) (lf 128108541542568) (lf 9664225296)))) (node (node (node (node (lf 4630585349) (lf 14362542104) (lf 4630585349) (lf 4630585349)) (lf 88255274378863047984037892) (lf 7315529805) (lf 110016824868412175078228012)) (node (node (lf 87420906365063) (lf 11274838056) (lf 87420906365063) (lf 87420906365063)) (lf 11879686309) (lf 51132995510293) (lf 139105067180253)) (node (node (lf 117110136316053) (lf 131956697071716) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163571364) (lf 139103322218709) (lf 3195173)) (node (lf 1286173) (lf 1564847) (lf 1876069) (lf 3318163))) (node (node (node (lf 2617319431) (lf 14362574876) (lf 2617319431) (lf 2617319431)) (lf 11745435815) (lf 5436465223) (lf 16175194343)) (node (node (lf 88520417992841) (lf 125356405981236) (lf 88520417992841) (lf 88520417992841)) (lf 7449600047) (lf 118211661586583) (lf 16040845503)) (node (lf 10671562903) (lf 12416622761) (lf 1576312652513886286) (lf 3178801)) (node (lf 1302559) (lf 6778626117) (lf 128108608643239) (lf 3162479))) (node (node (node (lf 22541666164743) (lf 125354929586206) (lf 22541666164743) (lf 22541666164743)) (lf 101716705222823) (lf 8781650092566125265038) (lf 13577312604388730732592)) (node (node (lf 10403111059) (lf 876611) (lf 10403111059) (lf 10403111059)) (lf 7583703085) (lf 6376104027) (lf 3260675)) (node (lf 1261021641035644936) (lf 1548349) (lf 14967038111) (lf 3522881)) (node (lf 8191210140627843104910) (lf 118211393151111) (lf 7047258153) (lf 3391869))) (node (node (node (lf 92919001391241) (lf 1753123) (lf 92919001391241) (lf 92919001391241)) (lf 1532077) (lf 132506252353741) (lf 1728691)) (node (node (lf 46732801155093) (lf 15034138720) (lf 46732801155093) (lf 46732801155093)) (lf 1080961228892078224) (lf 68725987057749) (lf 3178773)) (node (lf 7969822190145161576596) (lf 139100906021021) (lf 141302345474265) (lf 3244363)) (node (lf 1008894837821472912) (lf 630851) (lf 893035) (lf 123154966773776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24d638887d30f45 0x4841178381064d 0x24e61808336926f 0x24ee15282a70369) (w 0x24f637587e30d29 0x2623d6c7e10f59 0x3fc189493f886a 0x250e2ad84c29283)) (q (w 0x1e844a2c7e10fbd 0x17324a4c695128f 0x19dc360494b8cfa 0x188401a83d2929b) (w 0x1a1c35384af0962 0x3640ca494f8922 0xd4c0ce49518352 0x12c24a9c1b7037a))) (q (q (w 0x255e35389558cee 0xc4a4acc6850d4d 0x66a4adc36d01ee 0x22fa4aec309060e) (w 0x257e46388c90c42 0x1d5a4b0c11f0961 0x1f743be49638fc2 0x259e34286aa92cb)) (q (w 0xcea3a2c7d30e89 0xe8419b49698742 0x25b63f0878892d7 0x18842da496f8f42) (w 0x25ce12285ce92e3 0x1d744bac7a90f4d 0x25e64b1874292ef 0x1aa24bdc7d30f15)))) (q (q (q (w 0x91c02d497d8d0a 0x2606366896692ff 0x76a4c1c68906b9 0x47c41e41db83ca) (w 0x182c3564985906e 0x157c264498789e2 0x262e31086ae9313 0x1e0a371c6e30e19)) (q (w 0x9e4202873b0f3e 0x1814323828a8e1b 0x263e1218338931b 0x264608983050641) (w 0x1aaa4c9c223064d 0x1b9c39e499586be 0x123c258473d84f2 0x26661848336932f))) (q (q (w 0xa2a4cdc3850d55 0x26761cc839f0c52 0x5f24cfc38f0755 0x46445c49a183ca) (w 0x12c24c2c985022e 0xc0419049a38a5a 0xd041a1889c934b 0x26a614f828a934f)) (q (w 0x22b23f0c7e10e85 0x189c35749ab8686 0x1ea43a449ad8a5e 0x129418a878f135f) (w 0x1ec43e5878c9363 0x26ce12285d08f1b 0xa2a4dac3850641 0x1e2425249b78732))))) (q (q (q (q (w 0x25e41d649b98dd2 0x26f63d4878e9377 0x26fe0f981e510b9 0x1f424e0c60b0d5d) (w 0x27163ac89c38fa6 0x5f24e3c96d0f9d 0x19fc19c49c983e6 0x273634384ee9397)) (q (w 0x260239dc73b04f1 0x149c4cd49cf8a3e 0x12640c684ee93a3 0x213c42b8018831b) (w 0x69e28381a68933 0x215e104820b0671 0x1f8a4dac3011369 0x1a6418987458e8a))) (q (q (w 0x3dc283837713a7 0x275e3e987e293ab 0x1a6a3a2c7450d31 0x141c34c49d98c1a) (w 0xdbc3a2831093b7 0x27761e784b28e8b 0xea44b1c9630fbd 0x278617087fa93bf)) (q (w 0x278e39687d30eb1 0x9e437a87db0e65 0x1a3c34040898112 0x27961ba83ac8deb) (w 0xfe43d187d30ee9 0x1a1436049e78ada 0x27ae03687e893d3 0x18da4f6c7cd0db5)))) (q (q (q (w 0x27be2da85b90552 0x18dc15182a904e1 0x27ce1c1828a93e3 0x12d2396c7d30e59) (w 0xdf44f949f589e2 0x144f6877e93e7 0x1f7c34c49ed880a 0x251c34c49f78dd2)) (q (w 0xc424fdc56f13f3 0x1f7c34b49fd86de 0xc0419147df8dd2 0x28064b784a093ff) (w 0x280e0c5851b09dd 0xc82502c62d0b6d 0xe1c1454a0786be 0x8542d4437f86fe))) (q (q (w 0x1b9637386e49413 0x1a02373c30501d1 0x1a343404a0b8d16 0x1e242504a0d8616) (w 0xc1c3404a0f8dd2 0x1a3e24a868f1423 0xa2a509c21504a9 0x1a1c3404a15860e)) (q (w 0x140408084a2942f 0x286e10783149433 0x12824a3c9470add 0x1f8c375c6eb0f16) (w 0x17842d44a1d8d32 0xdbc4a04a1f842a 0x1e3c37687491443 0x288e07f84ff0946)))))) (q (q (q (q (q (w 0x1d24512c36f0625 0x3fc251878f0dda 0x277e4ef86988ddb 0xc4c4bcc9790751) (w 0x28a607f84a2944f 0x105a515c46f0add 0x19c4335844d0c56 0x27e42b54a2d876e)) (q (w 0x19a2517c36f13f3 0xa2a518c6710546 0x258c34b4a338d1a 0x28de1b783ad146b) (w 0x1de251cc6150d2d 0x1bbc38b47798f52 0xb8c3068a368e2f 0x28f609881609477))) (q (q (w 0x20da51fc3c10941 0x25ec3f14a4181f2 0x1f944de84a29487 0x12522c6990fcb) (w 0x274a36dc6dd0db6 0x1bc0b146dd86de 0x29262f083f6948f 0x772525c60b0d29)) (q (w 0x125437a4a4d8312 0x29260378a488deb 0x19b2527c3c1117d 0x572528c4610c16) (w 0x108c34a4a538262 0x295e0758a0694ab 0xcda52cc2d50755 0x296e1048249142a)))) (q (q (q (w 0x1fd252ec301063d 0x1bbc3984a5f88e2 0x2986120828a8e63 0x1bc23785e707f1) (w 0x299607f831494c7 0x2972377c6ef0e95 0xef42dc474b8462 0x128a534c20f14cf)) (q (w 0xfd23c4c6e90f12 0x1cdc13c4a6b88de 0x29b61c786c88e6f 0x1a523c5c93d0f15) (w 0x24f627f87e58fca 0xa2a3bfc77f0809 0x1a6a537c38106f6 0x1bc4584a7192c6))) (q (q (w 0x1f2c3e44a7388de 0x15bc32f87a50f93 0x29d629c86c88f4b 0x29de1e085d907e9) (w 0xe144cd86790649 0x15640c584ee94f3 0xf042524a7b8d16 0x29fe31885b694fb)) (q (w 0x2023b9c7ad0ee5 0xa941904a818056 0x1dde3e587769507 0xac2520c0ff1481) (w 0x22c0de4a85811e 0x1bc03587f2950f 0x2a2e31785b69513 0x1c3a546c3bd0949))))) (q (q (q (q (w 0x1b540024a8f92da 0x1f2c39746d58dae 0x15aa397c7130daf 0x18245194a918a02) (w 0xeb44fb87569467 0x2a561018a649527 0x1c4254bc5390ad5 0x2a663ac87118fa6)) (q (w 0xf9254dc6850d85 0xab41c443e5876e 0x123c2624a9d86a6 0x1ba43a18312953f) (w 0x1d0e1e785b88dd3 0x2a8615683550719 0x1a5a551c46f13f5 0xe843644aa586de))) (q (q (w 0x2aa607d8162954f 0x2aae10a85e104ad 0xf92556c1870371 0x23c0654aaf80b2) (w 0x2ace1c78a269563 0x1c544d7c9af0625 0x3bc0ae4ab582ba 0x2ae61e784b6956f)) (q (w 0x2aaa55dc0eb0969 0xc243404abd80de 0x61c0744abf8926 0xe6c3644ac18222) (w 0x33404884869587 0x121a562c1f1018a 0x2b1e06680c5085e 0x274e1bb810113a5)))) (q (q (q (w 0xc42564c0eb0945 0x183434a497992f2 0xd6c1ac86809597 0xd6e4d7878e86b3) (w 0x150420289650f35 0xe2e1a9838a8f1f 0x259634683990d91 0x2ba4d7c68d1585)) (q (w 0xb841d64ac38592 0x1e9c237856c959b 0xdd454947a78f52 0xa941c64a93906e) (w 0x16e421985b6959f 0x2b4e226859095a3 0x57a56ac36f0759 0x123c2594ad780de))) (q (q (w 0x274e28589d295b3 0x1a5a3c5c78b0941 0x1ebc2d24adb8c1a 0x1a5c3f187af8fa6) (w 0x290e521869895bb 0x19aa56fc50b1489 0x2ca570c671085a 0x1bc12c4ae38592)) (q (w 0x128a573c5e715cb 0x28c0664ae98a16 0x2bb62cd85ce95d7 0xa2a577c08f0379) (w 0xd441c64af18c96 0x2bce019812114ba 0x130a57ac5490985 0x131a57bc4950a86))))))) (q (q (q (q (q (q (w 0x1b1257cc14d092e 0xef42dd4afb8aa6 0x2bfe07c8ade95fb 0x9fc1818239063d) (w 0x15c02c83389603 0x2c1610783269607 0x1732583c2a70379 0x1f4c3e34b098b36)) (q (w 0x2c0c163824c8fa7 0x51c2638339066e 0x61401583229617 0x293c252402b8236) (w 0x2c3e23c8596961b 0x2c2c588c14710ad 0x11e42a485969617 0x2c561f885aa9627))) (q (q (w 0x5fa3d8c7cb0f61 0x12da58bc1830052 0xd445674b1989e2 0x1dd2567c3230642) (w 0x11cc1fd865f0fa6 0x4c419b477580da 0x275c3e847d3871e 0x275e0c4835c8fa3)) (q (w 0x2c1258dc4cd153d 0x18843544b0581d6 0x26a616189a8963b 0x12ca58fc04f0b9d) (w 0x166c2e94b21823e 0x2c9623983fa9647 0x1662590c48f1641 0x1b940024b27885a)))) (q (q (q (w 0x2ca62a584c88dcb 0xfea595c2a30b75 0x177c48f4b2d80da 0x92c19c4b2f8bca) (w 0x2cce05181e09663 0x1a6a4dbc39f136d 0x8d41914b358a16 0x2ce61658334966f)) (q (w 0x2cee342839f0d86 0xc0449c82c70671 0x2a0e5418322967b 0x202259fc54b0989) (w 0x1a025a0c2e305c2 0x1d843af4b4386aa 0x2d164db89388ebf 0xbea5a3c485019d))) (q (q (w 0x2cec4f94b49853e 0x1440624b4b8602 0x15419a4b4d809a 0x2d4628f84b0969f) (w 0x2ba25a9c3bd0071 0x19e43614b558202 0x2d662cd85ca96af 0x1c6a5adc02d0965)) (q (w 0xf5c263471b8ec2 0x2d7e4e283aa96bb 0x1b1c36286471465 0x24a41ba884496c3) (w 0x2d961c786c496c7 0x25aa5b3c75f0755 0x16ea5b4c301027e 0xe6c3624b6b8cea))))) (q (q (q (q (w 0x24825b6ca330516 0xa9c11c4b6f8782 0xc449f4b71805e 0x2b8e0288ae2927f) (w 0x2dc2561c0511585 0x18143284b71840e 0xf9e1db83e68ca3 0x126a2cec3bb0b39)) (q (w 0xed41e8449b8772 0xf4e1da83d287a3 0x9321eac3b507a9 0x180c31a424d8412) (w 0x18de30186368c6b 0x8e231cc6030c71 0x81c11b4239840e 0x2a863508aa0846f))) (q (q (w 0x2c825b4c34116d1 0x81c4d44b21899e 0x187e2ff861e9353 0x186a30ec5ff0c39) (w 0x81411e461b8bfe 0xf1e1d883c6847b 0x8721edc3b307b5 0x180431e421d8406)) (q (w 0x87e101821e8c7b 0x28b2110c2030441 0x180c4f84a2d8502 0x2c061448b0093e3) (w 0x1dd24a7c415129d 0x1b84002477585ca 0x1b6636c80048dc3 0x9e2002c6df0009)))) (q (q (q (w 0x1cd413c46df8e66 0x9e639c82788e67 0x101239ac77b0809 0x1e0420247398efa) (w 0x1df63c184048ef7 0x1bea202c7850809 0x1ea438a46fb8f96 0x1c663b087188e2b)) (q (w 0x1bda37ec7610df9 0x1f6c38346f78fb6 0x1d863ed876a8e0f 0x1efa3b5c7db0f31) (w 0x1f6c36f47818fb6 0x1cd63ed87348dbf 0x1b6238fc7dd0e3d 0x1f7439946d98fba))) (q (q (w 0x1ce63ee87388e67 0x1ca2390c7cd0e41 0x1f343b247298f9a 0x1dbe3e6876e8ecb) (w 0x9e2002c7c30009 0x1f0c3bd42798f86 0x1c0e3cf87028ef7 0x1e5a3b3c79f0ecd)) (q (w 0x1e7c3ce47838f3e 0x1b863cf86e08f0b 0x1be23bec79f0ef9 0x1d5439246f98eaa) (w 0x1c163aa87048e4b 0x1d023a7c7550e9d 0x239400c47418eaa 0x103e20780188eab)))))) (q (q (q (q (q (w 0x621dcc3b90031 0x21d400c43b5876a 0x1e6647180188f2f 0x621d7c3af0031) (w 0xeec00c43b7876e 0x102620480188777 0x6220ac4150031 0x236400c479d9142)) (q (w 0x1ea646680188f3f 0x623dfc8ed0031 0x234400c47c391d2 0x1f3646e80188f97) (w 0x623edc81b0031 0x22dc00c47dd91aa 0x1fe63fc80189037 0x105a00cc83b0031))) (q (q (w 0x21e420b4017802e 0x3600684169077 0x20ea009c013082d 0x224c3aa44179126) (w 0x1676106859c8eab 0x1e623cbc2010f2d 0x21dc1d747999122 0xeee10683ba875f)) (q (w 0x1e7a3cec86d0f39 0x21f43d4479f9112 0x1efe44d87be8f53 0x1f2a3e1c8970f85) (w 0x22343e647cb9102 0x1f6e40987da8f9b 0x206a3eec8850fb9 0x1fc43fc481b90e2)))) (q (q (q (w 0x6641980188fe3 0x253a3fcca5b0675 0x179c3ba483b8816 0x21d630585ba8eeb) (w 0x85418848798d36 0xdb41b7884c9143 0x23363f088a0916f 0xed2468c7ad0b4d)) (q (w 0x19a246ac1430272 0x4a46cc62308fe 0x1aaa46ec5450a9e 0x239631a88e3855a) (w 0x12c425b84330cee 0xc82474c51f12ae 0x19e43468a83071a 0x253e4db833691db))) (q (q (w 0x17fc14a84230e19 0xc8a4abc5a70b52 0x2dce1808a5b8452 0x23ca5bac5dd10bd) (w 0x175c47d4b778bba 0xdd441b4b7991e6 0x23943534b7b86de 0x153c23c858e91cb)) (q (w 0x12bc21988e496fb 0x2dfe28f89590d0a 0x24825c0c5dd117d 0xe644d44b838bba) (w 0x252c137826d066a 0x2e16122863f0bde 0x2e1e31f85ef1295 0x17325c4c94515b5))))) (q (q (q (q (w 0x2e3631f8b8b848a 0xc425c7c5f10b36 0x13c42b549bb9376 0x2e4e1de84b49723) (w 0x2d360aa8b4d0671 0xc0c5cac033063d 0x3e42514b019602 0x11bc1fd4b978a02)) (q (w 0x58c54784a69733 0x1e92253c50101f2 0x132a3d2c60f08da 0x1a143624a8f8a72) (w 0xc0c58083209737 0x119c23684049603 0x2e7e07a8162973b 0x261e2b789870cbd))) (q (q (w 0x169a5d0c53b0ad5 0x261a5d1c6110426 0xc0c4eb4ba588de 0x2e9e17183ac8607) (w 0x180432d4ba986be 0x80c12a4bab8bfe 0x12545014bad840a 0x3a2501c6870aae)) (q (w 0xc145d7c4970296 0x1e7c5d8c10f030e 0x143854bb38116 0x10c5dac1370e17) (w 0x58412c80fd01e2 0x1cc45d6871702c6 0x1df43dd861e976f 0x3c409a86e49773)))) (q (q (q (w 0x58c0b08bb701fa 0x1b5c3ea4bbb8e2e 0x2efe5d68bbd8d06 0x2e6a5e0c4f30941) (w 0x13cc5d04bc38abe 0x3c4099815c978b 0x2f2621b8634978f 0x19402f8bc70db5)) (q (w 0x2f143bf8b9d1776 0x2eee23684670e2e 0x3ac5e5c20f0649 0x1aaa5e7c301179b) (w 0x9e43a64bd18d12 0x13f43d2474d86f2 0x58c5e6825a8f4b 0x1c02396c72d0e22))) (q (q (w 0xdc1e94bd3800a 0x12d433c8433064a 0x14b409286ab0d5e 0xa5c2d34bd5891e) (w 0x4942584bd7853a 0x2f6e21b86aa97b3 0x1cb43d187c7130d 0xc04342806f08de)) (q (w 0x3b4370472d8bca 0x96c2d1865e8f8f 0x1bc23783fb17bb 0x2f863af83ac97bf) (w 0x2f963418be38fb2 0x1cb41af8be78bca 0x2fa604580ce8e5b 0x2fae03783c107f5)))))))) (q (q (q (q (q (q (q (w 0x5825f6c46d0add 0x221a5f7c05f026a 0x19625f8c2030b4e 0x1bc0b04bf38896) (w 0xef407589f497eb 0x11bc1fd81630ade 0xb8c39649f580de 0x23ac30685a48e5b)) (q (w 0x15ba5fbc3b111ae 0x1a5c4974bf989fe 0x10dc1584bfb8bfe 0x3409081bd045e) (w 0x6243cf8bb30516 0x27c05280a30316 0x247444481e103ba 0x112c2b64bb39762))) (q (q (w 0x2eac5ce84050cba 0x22c117803897fb 0x1efc14580eb077a 0x28c0c484a30942) (w 0x1740f081dd013e 0x2edc5d8815303ce 0x11d45dd880b10d2 0x2eb42b5856f0a72)) (q (w 0x2ffe498889b0e62 0x2ff43a78ba306f1 0x1e941868bff09e6 0xd2c5d58b97109a) (w 0x24841d683ab071e 0x1f5c4ba896d0ebe 0x1f643e787ad17ee 0xde634187d50f92)))) (q (q (q (w 0x1d3e27f89451595 0x2d243cf80eb16a5 0xb1404f84a30942 0x1745d981e1017a) (w 0x2edc5d8815303ce 0x194c1278bbb10be 0x11d4400856b0a72 0x1cc45d68b971086)) (q (w 0xe3c1d6835f0ade 0x13fc3a7875f0756 0x1f5c4ba896d06f2 0x1f643e787ad17ee) (w 0x1a0c3ea87c91756 0x1a5427a8bfc817b 0xdcc23682bf0e7a 0xeac32f865b06ca))) (q (q (w 0x23f4479860d075a 0xb8c5d68bab017a 0x25143ec87310ebe 0x1f543e487d712ea) (w 0x1a0c3e787ad17ee 0xf4a05ec5e50e5a 0x6f425a84350062 0x1de45ef4379824a)) (q (w 0x1f243ec87310fae 0x1a62396c6830faa 0x123c4fa436986d2 0x1de43ec8717017a) (w 0x179434187d712ea 0x2404171872c817b 0x128205ec5e5017a 0x4d44f6472d8762))))) (q (q (q (q (w 0x1e9607581628e9f 0x95a4fac3010649 0x1c5c02f81610086 0xe845cd4acb8e62) (w 0x18725a9c6cb1693 0x283a5d1c7350f6e 0x1a0c3e78bb38782 0x2e8e2ff8ba2976f)) (q (w 0x1b7c39f4bbb852a 0x2ff601185aa97bf 0x18723c3c7350f0d 0x1b2c4f44bff852a) (w 0x300e01181629803 0x30161d983b11491 0x2b2c02285a31491 0x1edc29d8707026e))) (q (q (w 0x301414a861d1746 0x58c06987d70ef2 0x1f6438b806f02c2 0x1c1e3658b9a8c3b) (w 0x1e3c4958b5310c5 0x83c2d348638a72 0x71c1d4835f13ea 0xf14385486390c6)) (q (w 0x1eb456585ab026e 0x1f5c3bc8c050f9e 0x1bc0b0816301a6 0x27ca385c7d90e2e) (w 0x2d4e10486050596 0x2d4c603c6850d91 0xea41c78301067a 0x1c2c10789f506be)))) (q (q (q (w 0x18745f888630a76 0x58c0b080eb0262 0x2f40378469180a 0x1eb43ec87170ebe) (w 0x1a0c3eb87790f9e 0x15bc2b584410a72 0x302634187d712ea 0x302e0aa814d0f7d)) (q (w 0x19b23a7c74f0f1d 0x17143648a6f1542 0x27d4494863f0492 0x1c2c1d0820f067a) (w 0xf143a7853b10d2 0x4c426583d71492 0x58430e80eb01a6 0xc04037846902c6))) (q (q (w 0x1de43ec871705aa 0x226c22084610fae 0x24c44758899125e 0x1a0c29c8933091e) (w 0x15bc2b58c0911fa 0x1f5c4ba80bd176e 0x1d04202461d8d06 0x30262ff86948e17)) (q (w 0x816102820304ad 0x1864606c2910d35 0x30461b28698981f 0x4da609c06f0409) (w 0x185c34a4c158002 0xdd460a8106982f 0x1c34069853b0d32 0x1bc602816302c2)))))) (q (q (q (q (q (w 0x1c5c39d87030dc6 0x110460487790fb2 0x1f5c4ba856f182e 0x1a0c3e789451822) (w 0xc3416b8c130dc7 0x251460787d90e62 0x41a607c6830f9e 0x2edc6074bd397a6)) (q (w 0x83c4fa461d8c3a 0x25d430e856a981f 0x58a30ec6830fae 0x1f5260ac06501fa) (w 0x1946014c198f62 0x58406986e49807 0x306e128821702c6 0x21a260ec7170fb1))) (q (q (w 0x18fc3384c1f8abe 0x2ff610b8bfc9843 0x143a60dcbef1835 0x1b6c3ca80f101da) (w 0x1aaa611c77f0ef6 0x2eea612c3250cf2 0x13dc0834bbb884a 0x1dac2a04c2789e6)) (q (w 0x2f4c08381350dfe 0x137c1fe84fd0a0a 0x2ff43a743fd81a6 0x1d3e06984df1776) (w 0x74615b82b903a1 0x1a0a15cc4250b49 0x18fc363476b983a 0x2ff64998929183e)))) (q (q (q (w 0x1d3c5dd8863125d 0x137c0b0816301d6 0x218e1d088688e9f 0x111c1fc4bbb97fa) (w 0x187405e85670e9e 0x1de43e787ad0ebe 0x1f6438b82510fae 0x157c433474f8d06)) (q (w 0xcf45a986cb0d92 0x1a741d4838f0602 0x12d234ec9f506be 0x1a7447e8bfd891e) (w 0x11452483bd093e 0x1f643af84f1176a 0x4c434187d70ef2 0x24aa34ec0d301d6))) (q (q (w 0x309c202892f0d96 0x2fbc60d80050e02 0x85c107830d0d3a 0x9440b0816301a6) (w 0x1a7634187d90e2e 0xe3c19e8b531535 0xc04612835f0752 0x2eee0988bbb16a7)) (q (w 0x309c2028b53125d 0x2fbc60d80050e02 0x13c4186869d1776 0x4c410b820f0ebe) (w 0x5840b180d301d6 0x1a0c3ec871704a2 0xea41a681ce800b 0x2fbc36d87370722))))) (q (q (q (q (w 0x15b42318004839f 0x25d430e80bd0e9e 0x15b2002c6830fae 0x58c002841d07fa) (w 0xc34128821702c2 0x25d43ec87170c3a 0x2fd2002c6830fae 0xd3634187d90e2e)) (q (w 0x34c36c87270479 0x169a1fec25702c6 0xd7c1d4469d8c16 0x1c5c03783fc8e03) (w 0x1a0c3ec8acb0e62 0x16a21a6c2d7069a 0x141a683fd9806 0x1f3c3d687d90e2e))) (q (q (w 0x182c35340058d06 0x2fc41a6c6cb0d0a 0x16923a7c899112a 0xec447588e7069a) (w 0x1f3c3d6874f000a 0x187427880bd0d06 0xd3603783f8800b 0x1a5a3a7c5ff0b4d)) (q (w 0x2e4a148c6190522 0x20c42d4848f024a 0x23da30cc20310f6 0x118c1de873517fa) (w 0x1bfc02283f91492 0x3ac069810717a6 0x94410b816102c6 0x1c5c27a8503061a)))) (q (q (q (w 0x1f3c3d686190fb2 0x1a0c3eb8779180a 0x2d4e27884ff0a0e 0x15b25c9c0d317a5) (w 0x101429e81cf088a 0xed20e7c6e5176a 0x2e4c5234445806e 0x301438b830d07fa)) (q (w 0x1eb430c87d70ef2 0x13c427f85070f9e 0xff634187d91596 0x18661b283910751) (w 0x1f6438b83fd17e9 0x18740028b530d06 0xff623883fa800b 0x1dfc022876f07b5))) (q (q (w 0xfec1fb846302c2 0x1de45fe83bd00de 0x1f643eb81250e2e 0x141c34188f31086) (w 0x246c27f850309ea 0x1876278800511ae 0x2d4e1c286cb17a9 0x58c06980f5039d)) (q (w 0x235c443891b00de 0x1c7423187349777 0x114565822107f2 0x2fd45dd800100be) (w 0x2d4c42184f70a0a 0x1c5c38d877912ea 0x1a0c3ec87d70ebe 0x246c18682d705ba))))))) (q (q (q (q (q (q (w 0x3ac1924b5391ae 0x2b2c5e681629777 0x291a5e6c71700be 0x221c48d81cf01e2) (w 0x2f345fa8c1511ae 0x1d7c38b871b12ea 0xb7434187d90fae 0xe1427984fd05ae)) (q (w 0xc0449085011086 0x18744908b5311e6 0x73e05e8005123e 0x11a41fb8c03078d) (w 0x123c26583d700de 0x4c45fa461d91e6 0x88456586e496a7 0x5840b18c0301a6))) (q (q (w 0x1da403783f70e4a 0x2d4c265861d07ae 0x1c5c46b8887061a 0x1f6416e88f3091e) (w 0x187634187d70ef2 0x2b2a392c0f10945 0x1cdc37087210442 0x26743544acb8e76)) (q (w 0x1a14365835f1736 0x247444481c70752 0x3e4421499d8a72 0x17c5e68163070a) (w 0x3044490899d176a 0x246c18687251596 0x30543af88d7110e 0x247c5fa83010e2e)))) (q (q (q (w 0x187438b82dd05ae 0x25d42b5856f0a72 0x1f3c3eb896d128a 0x1e7a30ec6830fb2) (w 0x1c9600680170026 0x18724cec2951819 0x1605e8005039e 0x1b14364863f0da5)) (q (w 0xaec6078254839f 0x2b2e1de8bfc8c3b 0x2f3610b806504b5 0x1efa5eac06f04b5) (w 0x1de43eb4c03824e 0x303634183fb180b 0x96a607c63f0ba1 0x12d25e7c163179e))) (q (q (w 0x111260dc48f024a 0x27143414445840e 0x30960a9833c938b 0x2f3e38b8731179d) (w 0xeaa613c37517c9 0x17fc2d24c298726 0x30b632289e89857 0x30be1c1862912f9)) (q (w 0x32a580cb010515 0x259a618c0a508fa 0x1bc5e74c338d96 0x1a0c3ec8be506be) (w 0x107c34a4005800a 0x2fbc5e389ec979f 0xac24f6cc15178a 0x132a61ac08f0c52))))) (q (q (q (q (w 0x58261bc6c90666 0xe3c3614935926a 0x162f480049873 0x2f945ff84f70d31) (w 0x1b941af87bd080a 0x83c10b89f51726 0x10fc23485a50b52 0xef41fb83fb008a)) (q (w 0x21fc186849d096e 0x25143d68905119e 0x1a0c3eb87790f9e 0x85e06980eb0bbe) (w 0xfdc4f680451769 0x2fac1e0846308d2 0x1f5c4ba8779182a 0x1bc0b0816301a6))) (q (q (w 0x177c34187d90e2e 0x27b410b88ee93db 0x1364037816102c6 0x21fc05e856502b2) (w 0x1f6438b8905119e 0x1448085df0d06 0x27b631f85cc842f 0x15ac16b82dd0dc5)) (q (w 0x177c34187d712ea 0x1b8c092861c97ff 0x309c1af8373107e 0x18765ff8be50756) (w 0x1b8e16b82dd0e75 0x2ffe32182490b99 0x1d7c43f830d0c39 0x25d42b587d90e62)))) (q (q (q (w 0x12742ef86830fae 0x241c4db8b9a8c3b 0x1b2c61786cb1102 0x2f4484861d1216) (w 0x85c278856b0a72 0x177c34187d712ea 0x30ba05ec0051202 0x2edc477461d8d96)) (q (w 0x177c10b84f1017a 0x1f2a002c0051202 0x241c00b800d0026 0x85e05980c8817b) (w 0x9623a9c7530729 0x1b224f1c3ab13c6 0x26dc3624c278cea 0x30ee34286cb185e))) (q (q (w 0x2c0261ec48f0995 0x1d641d44b0193e6 0x2a640b147118e22 0x30fe34486ac9533) (w 0x11c4389877707f5 0xf141fb4c4182c2 0x12cc21883d2878b 0xb3c5b64c438962)) (q (w 0x2db66178b9b13d2 0x1b6a622c6850d01 0x2fbe5f78bc7182a 0x277a623c00d07a5) (w 0xea24efc50706ea 0x137c2a04a35946a 0x31262af88588a83 0x21524bbc9770ad5)))))) (q (q (q (q (q (w 0x54c4b54c4b8abe 0x1cbe3978160989b 0x121a627c4570d91 0x13fc2b54c51889a) (w 0x3156283856a98a7 0x315e30286090d81 0x132a62cc6790645 0x131a62dc13107ae)) (q (w 0x13fc5074c5d87c6 0x494093801898bf 0x5c00987c298c3 0x44c1db4c63925a) (w 0x185453883ac98cb 0x44c6304a7186e6 0x1676303859c98c3 0x19425cacb950641))) (q (q (w 0x2e6c4f48c67859e 0x31ae24b83b898d3 0x6f2636c3011899 0x14a44ac4c6f8122) (w 0x28c0654c718c4e 0x29bc1904c7385de 0x3e441f4c75824a 0x31e604f80c498ef)) (q (w 0xff2385c70b05d1 0x111c2b643fd80d6 0x30a263dc46307ea 0x185c2d242d985b2) (w 0x1cb44654617877e 0x31fe21983d298fb 0x12823b3c7670f75 0x305a3ddc7b3137a)))) (q (q (q (w 0x2f7c1744c81928a 0x320e02e826a97bf 0x32161d983b107e9 0x321e06680270195) (w 0x32262f7863f0cd9 0xcd2645c53d0ad9 0x15542614c8d847e 0x324614c821c991f)) (q (w 0xf9a5c6c5ef1719 0xf92649c5c108ae 0x325602b84550982 0x1f5a64bc0e30935) (w 0x11c42b64c9992ea 0x327631086a69937 0xfda50ec3c11439 0x182c2de4c9f8782))) (q (q (w 0x2c7e0268b1e9943 0x27e2651c1470989 0x2d52652c50706ee 0x17241264b5592da) (w 0xf9a653c0590596 0x1e43ce4ca988aa 0x5fc02581849957 0x251e4a3869a995b)) (q (w 0x16da657c08f019d 0x22c2658c6250462 0x4543ce4cb38bc6 0x166c2db4cb58212) (w 0x45403c817a996f 0x2ce61678b389973 0x1e7265dc48f098d 0x18344a44cbd821e))))) (q (q (q (q (w 0x32fe390877e9293 0x1b1c3628b391465 0x13344cb4cc1936e 0x33160358b249987) (w 0x1d2a663c51f0d5d 0x55465d4cc98702 0x32f60908cbc9997 0x26761b9899d0759)) (q (w 0x12c2666c4df0945 0x1cb2667c4af006a 0x3dc0ae4cd189fe 0x335625288ca99a7) (w 0x258266bc6470d8d 0x178c535496189a6 0x321266cc3b10766 0x1652642c4610bc6))) (q (q (w 0x33763688cdb890a 0x26741d680b70111 0x141c1ba856f034a 0xffc00188df10e6) (w 0x22631f86c08007 0x254a05bc54915a5 0x30141fb40938126 0x19142a786c6834b)) (q (w 0x5c00683ae87ff 0x337e080831295a7 0xec41d985e907ed 0x338e1d88a1e99c3) (w 0x174a672c2a9046d 0x30143414ce78c92 0x33862f48ce119d3 0x15843634ceb80de)))) (q (q (q (w 0x14b43564ced8c8a 0x33c634289d099df 0x13c4679c6270d4d 0x6f4013817c99eb) (w 0x149c4c04027822a 0x1ed637787b499ef 0x33e62628455098d 0x33ee25884310965)) (q (w 0x1a6267ec7b50621 0xf744a14cff8fce 0x340e1798ae09a03 0xeaa682c7a118a5) (w 0x147425b4d0785c2 0x130c02b84c49a13 0x343621986349a17 0x343e1d883b314d5))) (q (q (w 0x2882688c3df0991 0xbdc1354d138dde 0x18842db4d1580ba 0x34661e885b89a2f) (w 0x129268dc055098d 0x58268ec3b101fe 0x319c3624d1f80d6 0x3ac1894c678d82)) (q (w 0x348e2f18ce89a43 0xdb41894d2599b2 0x34a61ef84ca9a4f 0x133c4d1c1191345) (w 0x19dc3554d2b891e 0x34be04889529a5b 0x782698cd1d1195 0x2c9c35740ab8156))))))))) (q (q (q (q (q (q (q (q (w 0x34d629084b09a67 0x12c269bc54b0b1d 0x4c5694d398926 0xb0c3374ad391c2) (w 0x34460a28d109a77 0x16e269ec2af0c6d 0x150c4e64d3f8b36 0x35062a78ad2939b)) (q (w 0xd6e1d8835b0949 0x350e2a2868b09dd 0x197251cc3731471 0x18da6a2c2e708e6) (w 0x12546854d47855a 0x352e08683ae9a93 0x18ec6a6c2e30cb9 0x35461b7869a9a9f))) (q (q (w 0x2f7a6a5c11d1a95 0x2db2439c8df10e6 0x14e42b64b6d8d96 0x354e12785f697bf) (w 0x27726aac6450ce1 0x1f41d749dd823a 0xf9c2614d5780ee 0x265e26789969ab3)) (q (w 0x12542624d5b823e 0x335608f8cd49abb 0x357e24a85550989 0x51c26483dd11b5) (w 0xc1c4d44d618ab6 0x9b413783390676 0x236c44f82450686 0x2b4a6b1c8e10bd2)))) (q (q (q (w 0x35860a38d611abe 0x14a44698ca511d5 0x12bc41c85390a3a 0x12cc08c84c5116a) (w 0x35960a3848f1642 0x23ac0fb8b41146d 0x188c0be88b5113e 0x8d4116860b0c5a)) (q (w 0xebc2dc85b50066 0x2ca459f83e3092e 0x236c2cd8d61028e 0x35a631185b49acf) (w 0xce26b5cd2511ce 0x35ac4694d6d8602 0x358446d859b1ace 0xd0c670889e9ac3))) (q (q (w 0x359e67483f699c3 0xce21d9c3b10766 0x227c1228d570612 0xecc6b5c5e911b6) (w 0x1740a38ce11adf 0x1740a38d6e9ae3 0x358402e8ce11ac2 0x16e467285b49ac3)) (q (w 0x35844674ce58cf6 0xec40758cd49ac3 0x35be122826c99ab 0x17a444f88db045a) (w 0x2f861718be09ae7 0x2cfc59485c51395 0x51c46d8d2511a6 0x138422a8ad29aeb))))) (q (q (q (q (w 0x359425784c7098a 0x1fda6b2c147091e 0x174036818303ee 0x35e62f588da9aef) (w 0x233c6b08d7511ce 0x35ee0a388ce9aeb 0x17407589c911a5 0xecc1ad8d251072)) (q (w 0x236c2f588e713a6 0x165a1adc5d506de 0x1b342a58c8503ee 0x1b446987790fee) (w 0x1a0c1d98d250fae 0x175446d85eb11ce 0xd0c44f835b11d6 0x232a1adc341116a))) (q (q (w 0x35d46b0835b1aca 0x35864cf833c86b7 0xd6e6bd835b119d 0x238443b89b70ff1) (w 0x1a0c4e38cd08ff3 0xaa42da49c791d6 0x35d669288e69acb 0x1fe46b285bd0c4a)) (q (w 0x1c1c4754d658b36 0x172c668832b0972 0x1f3c31f896d0b9a 0x3594692868311ce) (w 0x166c6bd8d711ac6 0x234c26788cb11b6 0x35961ad88cf09a2 0x234c6b285eb1ae9)))) (q (q (q (w 0xd6c46788db09a2 0x3596075817a86b7 0x35926b1cd6b1ac5 0x25b43fb84a503ee) (w 0x35ae4cf833a9acb 0x1a1431086cb0d4d 0x343c47588e71ae3 0x91446d4d0f99a2)) (q (w 0x35fe3e786829afb 0x36062ef8ce30f5a 0xd041a188b5113e 0x14a451788ea9b07) (w 0x12bc27884e115a6 0x131c45a853908aa 0x133c2478b21098a 0x20e2517c8cf028e))) (q (q (w 0x3ac47588b5136a 0x12946688ce30a02 0x1f3c4b687ad18fa 0x177446583b10d06) (w 0x2c846be889e9643 0x99c16a8d6a9b0b 0x1d7c3d685a9041e 0x355c34187d90f9e)) (q (w 0x361444f83390612 0x2c862ee83b11642 0x233c6c18147145e 0xf9a517c35b11ae) (w 0x177446b4d6b80b2 0xb8412d4d8586b6 0x227c6bb83b29b0f 0x51c59f89cb048a)))))) (q (q (q (q (q (w 0x28bc46988cf11b6 0x13444674d779b0a 0x35de6bb8a2f11a6 0xdbc671821519f9) (w 0x35dc1a18ce3913e 0x1a9a67ec35b11ae 0x2b4c4db85230c66 0x1b341ee84951736)) (q (w 0x1a1459f8b290a96 0x233c46d814709a2 0x28bc46988e110ee 0x35de28f84ae945f) (w 0x147c6c4c6cd12b1 0x33f451788ea9b17 0x33f61228338945f 0xc8a6c6c11f0645))) (q (q (w 0x1eb466a85a9041e 0xec434187cf12da 0xd04180835b11ae 0xd6e6c28a2f116a) (w 0x2a0c01b88d51689 0x238443b811f1b1a 0x602517c30106b6 0x2d9a66ac02d006a)) (q (w 0xb9c5f14b67871e 0x7cc3fb8b7b0d06 0x1740c18a2f03ee 0x178c69283b311a6) (w 0x361626788ce945f 0x23742c84a2f945e 0x32140be8d4b095a 0x1fdc269877903ee)))) (q (q (q (w 0x17403688d30fae 0x227c6708d250d06 0xf244708a2f0686 0x234a256c35b0bc6) (w 0x123c3bc8b3f19b2 0x175c5fb88cf0f66 0x12b43488d8511ae 0xd0c67188b4895b)) (q (w 0x17bc46d47b38682 0xe3c16a83a691bb 0x83c6be833b04d2 0x1f3c3af87ad0b52) (w 0x17741d886830fb2 0x239c6c0889f11ba 0x2d1246ec7b3095a 0xc0408f8a2f9506))) (q (q (w 0x238443b88dd116a 0x26144d248dd8f66 0x12741b78375116a 0x1ecc46e89a586be) (w 0x1ecc6bc88d68f67 0x22d2256c4ad11ce 0x604075811f0626 0xecc3ec805d0dde)) (q (w 0x26946b18d850d06 0x17546b144ad895a 0x22d41b78d208f67 0x1a0c3ec86ef0682) (w 0x12b41a1889f0bd2 0x32940e1800291bb 0x20e442a82b70722 0x7ac1d483ad11a6))))) (q (q (q (q (w 0x1d7c1b781f703e2 0x1f3c4a287d90e32 0xe34187d712ea 0xc02e88dd02f9) (w 0x17a4670806d0fee 0xd0445a8343113e 0x3502001cd85095a 0x256436284330a8a)) (q (w 0x26dc28f86850d9a 0x1b344c08959055a 0xd6c47088770a3e 0x233a0e1c00311d6) (w 0x116c2198ad30aaa 0xd6c5cd86c30d4e 0x1b2c6ba44ad8d0a 0x12b600188eb095a))) (q (q (w 0x182c31785a511ad 0x26dc1d4835f0d5a 0x238443b84ad071e 0x1eb43ec875f0762) (w 0x1a0c0e188d30f9e 0xe00188eb0d0a 0x15ac29c84c5119d 0xd6c00184f10952)) (q (w 0x70c46987d712ea 0x1ecc001cd850d06 0xd0c2f4889e8387 0xe6bd80030386) (w 0xcec18382cf0515 0x21dc12282270672 0x18fc6ba41c391c2 0x10a433688e68953)))) (q (q (q (w 0x1fe414f83d11a4a 0x21dc46a80030952 0x1f3a254c35b0b66 0x1a0c02e806d1aca) (w 0x232c1d887b30766 0x21dc46a84ad8006 0x12a4469885586b6 0x1ecc50289c68953)) (q (w 0x166c00188cb07a2 0x12a41ad887711aa 0x9b2254c85511a6 0xce40e183091aae) (w 0x12a444f82450b9a 0x166c1ad887711aa 0x35bc256889e8387 0xd6c0e1802d006e))) (q (q (w 0x334454588ea8953 0x1a0c3e7896d0ff2 0xc46584a911a6 0xb401b8d730b36) (w 0x70e6bd835b0386 0x12a6115810b0645 0x236a0e1c1c311b5 0x234a3d9c1c30bda)) (q (w 0x233c0a384ad1a4a 0x227c46d85eb11ce 0x234a0e1c1c30f66 0xf5466a84d11642) (w 0x70c46b800306b6 0x360c0e1c8cf028e 0x1ece2a78c2c895b 0x164424a842915a5))))))) (q (q (q (q (q (q (w 0x2ca42a58b3f016e 0x13c4467835b09a2 0x40441c81f30942 0xec43e7896d094a) (w 0x1a0c00188cb1af6 0x70c1a088b511a6 0x1ca6394823c86b7 0x13c43eb87791a1d)) (q (w 0x1f3c4b683b10942 0xc465835b0d06 0x8da001c4ad11ae 0x17a4001435b854e) (w 0xe0e18343113e 0xc820e1c3a10679 0x8ac4ff43b1867e 0xe1419244ad867e))) (q (q (w 0xc67588188ff3 0x13344b68d309073 0x349434188d30f9e 0xc40c88cf0bc6) (w 0x99c17887f690ab 0x178c1d9805d00d6 0xcfc19a89b70446 0x91442a88b50602)) (q (w 0x206446d88e110ee 0x20e444f43b38006 0x12f419c43b38766 0x9142f7833f0ba2) (w 0x233c1808839113e 0x236c1d988e70c7e 0x21561b783a88fef 0xe3c365875f11d6)))) (q (q (q (w 0x1a0c36486c10fb2 0x19d42e885dd0972 0x2e3c5c685ef11ae 0x233c41c889f048a) (w 0x236c1d988e70c7e 0x1ea21d9c7f7116a 0x23e4009800d002e 0xc0e1cd83028fef)) (q (w 0xbbc1458a3314de 0xf8c63548dd85ea 0x25fa4c0c4c9098a 0x10124bfc3e3013e) (w 0x8da4d2c42509be 0x16d415289c7806e 0x166c4b94ad38b6e 0xa2c1bf8c3e92e7))) (q (q (w 0x30b62f186829643 0x3400980170fb5 0x44c3734c3f9052 0x12544e646e78926) (w 0x1b3457d49cd8a26 0x178c4934c6b8cee 0x32964db8a9a990b 0x1a9c15683510515)) (q (w 0x14b447d4cd58d56 0x336607b80ff1096 0x318e496800d18c5 0x2682647c495191d) (w 0x46c541413d827a 0x894178826a9343 0x13442644ce180f6 0x18c42dd4ce3828e))))) (q (q (q (q (w 0x318c11983cd19d7 0x343e44b868b1466 0x19424b9c5ed12e5 0x27f2690c2d108ba) (w 0x51c43f49fd8406 0x35061718bac9a63 0x352e283837513f1 0x2cda6abc2450669)) (q (w 0x50c09c87970236 0x25b453e4d638602 0x1c46388815c9acb 0x97612e89b70669) (w 0x131a6b7c3bd0b79 0x49c52d4d73828e 0x263e0aa898e94b7 0x1e5c0a68113145d))) (q (q (w 0xc044478201131e 0x2a0c12e4a2f867e 0xc0444782010646 0x28bc43f425d867e) (w 0xe3c1ba8710945f 0x1c4619c83350262 0x1c446bac24b1115 0x47c09288111062)) (q (w 0x2d3a388c30101d6 0x1c445418b45136e 0x1c46180888f0402 0x2a0c5a2814d10fd) (w 0x80438887970226 0x304a388c301111e 0x35e64088b4f977a 0x21ac3888d7b8682)))) (q (q (q (w 0x1c4643d85d5145e 0x28cc508848f10fd 0xcd42df82490516 0x2a0c59b89b70bee) (w 0x974180888f0402 0x35ec43d8711024e 0x1c44093825d10d6 0x21aa12ec5d510f6)) (q (w 0x175419f83411af2 0x17de1718bbe8b7f 0x152c6714711912a 0x46c1218796977f) (w 0x358c25684a90672 0x34c419c4d7b8602 0x222a6bec5f3048a 0x35ec6be8d818bde))) (q (q (w 0x16a26bdc5bf0602 0x360e1018d7d8782 0xd7c0ae87d30751 0x8ac256831f01d6) (w 0x1c5c3d68d83110e 0x1a0c3ec87cf0ebe 0x17541808d7b1022 0x222a2dfc25d0b7e)) (q (w 0xb8c44388950bd6 0x1cc43d68bad1b06 0x21ac34187d90f9e 0x97612e85d50b7e) (w 0xc0419f8a5b145d 0xe1428088308b7f 0x1f4e115831f1456 0x25d43e98d83110d)))))) (q (q (q (q (q (w 0x1a0c3e787d70f5a 0x97444c85d50602 0x21ec6c08895067e 0x35ec40845bf8b7e) (w 0x30bc58e8b008fa7 0x8043658b4b1676 0x28be3428301111e 0xce4118824b0be9)) (q (w 0x42c3cb8143168a 0x8045ca8321063e 0xd045178301111e 0x17d252dc25d1132) (w 0x26dc6b183350492 0x296c1c189f3168a 0x8044088341145e 0x97444c8301111e))) (q (q (w 0x1cc460945f58b7e 0x17545a74a5b8fb2 0x16fe2fa85bf10d6 0x93c12e8a2f1131) (w 0x1a0a2fac5d50e22 0x18ec65247118baa 0x204452d8710945f 0x17d62ea85f50682)) (q (w 0x8ac18f86cd1695 0x2264180888f0402 0xcfc2df888304ba 0x57452b83a884bb) (w 0xce419a8131071e 0xcfc18085f3048a 0x36043ec87170ebe 0x17d4435871104ba)))) (q (q (q (w 0x9762fa886b0fa6 0x16fe085811b0f2d 0xce42fac2451115 0x9b23e9c33f0602) (w 0x26da014c2290052 0x1e5c025826d0446 0x223c10083330052 0xa606b833f04ba)) (q (w 0x1f4c01485f50669 0x1e5a014c33f0602 0xa419c814d16e6 0x17d4180833f131e) (w 0x924584402990fe 0x1f4e3b5815c84bb 0x17a44354a578262 0x16fa580c02914b7))) (q (q (w 0xd0418083391aea 0x16fc50383a88b7f 0x1d7c1808939071e 0xd0458086830fb2) (w 0xa44358d791a62 0x1a40b140299602 0x16fe2f28d4080d3 0x1e5e00980170f2d)) (q (w 0x8d41e84a07801a 0x2c261188a8a9603 0x1ab25b9c63f1535 0x13c43058bad86be) (w 0x11d42b7865f17ca 0x1d44bf447585ce 0x1a042e384ca92ff 0x304e21983d08b8f))))) (q (q (q (q (w 0x30be36486770995 0xf926a0c4710add 0x5ea6b1c5cd08ae 0x19626bac14300ee) (w 0x27f44374d798c76 0x146450349fd8052 0x12ca6bdc88f0a56 0x80c44385a9077a)) (q (w 0x1f6437789fc9b03 0x363e1af89c09b0b 0x364621c82af0c69 0x28fa5f6c4fd17d9) (w 0x149c355478d8f1a 0xc44080835f1062 0xa44378203062a 0x1aac29688309b27))) (q (q (w 0x12d26cac35f06da 0x14b43554d978cee 0xa46ca886e9b33 0x147c6968b509b2b) (w 0x1a146ca4d2d89a6 0x366e1b688309b2b 0x21bc1af8d2d0232 0x175c5f84d2d8052)) (q (w 0xc1c4eb4bf1910e 0x367602b83e493af 0x1e5a6cfc5e11b05 0x149c0f98543004e) (w 0x281a013c87f111e 0x17746c14797911e 0x360e3ec8682940f 0x34cc0134da18bc6)))) (q (q (q (w 0x131429381f30a92 0x364c08086771062 0xc5443f8d2d10f6 0x21bc101831106be) (w 0x13c42b740278052 0x25d434286ab1a5b 0x220c2378c2d0fae 0x34c4188835f004e)) (q (w 0x21bc1018da10dde 0x34ce44a80278052 0x156c66a842b0f2d 0x1b042aa8a31073e) (w 0x1a1431f8b73194a 0x21fc44782011116 0x30b2699cd330f2f 0x36863d68d938f9e))) (q (q (w 0x182c3178a2f0cb1 0x1f24188835f12fa 0x30b43ec87d50dde 0x11bc6d08a07110e) (w 0x8043cb88950bc6 0xa44378203111e 0x133c43d84d11106 0xf42517c87f1a66)) (q (w 0x366443d4d33806e 0x80c1888a9506be 0x32926ccc02910de 0x2fc444a86290c7e) (w 0x368644782010c16 0xdfc6d1c64b04b9 0x368635386ab1b42 0x222c44782010a5a)))))))) (q (q (q (q (q (q (q (w 0x1a146cc87470f62 0x36826d2ca2f1022 0x13c4445888f0402 0xa443780ff0946) (w 0x1d244de8da510f6 0x1a146cc87470f62 0x1aba100ca2f1022 0x11fc33947478c52)) (q (w 0x2e3c44347b18c4e 0x30b43cb8894911f 0x80c18a87e10f9e 0x21bc100883101ee) (w 0x80651788110052 0xc543cbc7e11afd 0xa44378203145f 0x281a6bfc2010baa))) (q (q (w 0x133c43d8c2d1832 0x21fc2f68887004e 0x17dc43540278402 0x80444a85d5004e) (w 0x16a42f68886804f 0x1f3c5a787ad10d6 0x14b45fe83bd0d06 0x3dc07f883110f6)) (q (w 0x35fc07580271022 0xa4437887f0406 0x9e44582010baa 0xc543a489bd1431) (w 0xa443782030202 0x7dc24285968bef 0x367c6ca887a940f 0x1f3c3af87ad0752)))) (q (q (q (w 0x21ac44386830fb2 0x2dcc2f785eb071e 0x9c10085d51116 0x2e3c52d40279132) (w 0x1a0c44585dd110e 0x9c4fe87e10f9e 0x28662f48b4e8403 0x296e4458b8d10d6)) (q (w 0x22544fe87e11b25 0x2252013c0270402 0x178c2ee888b111e 0x1b2c44c42018d06) (w 0x2254013888f93fa 0x166c52d49fd8bc6 0x177444a888b110e 0x1bbc4474a5b8bc6))) (q (q (w 0x286443582010fb2 0x1b4c013488f804e 0x9c419686c8969f 0x16bc2d9863b0996) (w 0x14e416a83d700ba 0xfd41fd8bf10cb2 0xef4305856d130e 0x14b43428bfd19de)) (q (w 0x1de43e787ad169e 0x1f543e487d712ea 0x123c075831106be 0x20c443f8a9510f6) (w 0x1f64377831501ee 0x80c50c886b0402 0x2254237802910de 0x133452d888f1106))))) (q (q (q (q (w 0x1f643778a9510f6 0x21fc50c886b0402 0x5ea2d9c02910de 0x1fbc0f8807f0686) (w 0x16fc342886b08ea 0x25d43e4831501d6 0x1f5441887310dde 0x30b42fb87d90fae)) (q (w 0x21bc10188950bc6 0x220c4088d310052 0x133c43d80270d96 0x21fc2d9881109a2) (w 0x22646c286828b67 0x1f843e782008b7f 0x17a44fe886b0bef 0x16ce2d985bf1107))) (q (q (w 0x16cc2cf85dd1b01 0x35ea2dfc87f091e 0x221c4b984b107ba 0x21fc24785b30b7e) (w 0xd0c2fa89ca8b7f 0x2a52443c87f028e 0x221c40885f78bee 0xa4437848f10f6)) (q (w 0x17dc437488790fe 0x16fc41845f78052 0x1eb418a80eb01ee 0x8043ec87cf0dde) (w 0x21ec014886f0406 0xcea100c88b0bee 0xd0c26286b70bea 0x221c1008811028e)))) (q (q (q (w 0x9e2d9802710fe 0x366a100c8830f2d 0x1fbc0a3817d03e2 0x17450c806d1022) (w 0x1a0c3ec8731040a 0x804188831501d6 0x16cc43f82031106 0xa4437802710d6)) (q (w 0xe0018818804f 0xa014c4391a79 0x1b2c5b942019a3a 0x8163678b7c8407) (w 0x26922d9c15112fd 0xd1425445bf8bfe 0x17d61a18d748953 0x23b22fbc5171075))) (q (q (w 0x142464047ef8d0a 0x20663668b7e9023 0x2ee2418c5e117d5 0x19d4687483b8bfe) (w 0x21be16f8a7090d7 0x20e04180070109 0x21617e827b05fd 0xbf624684070915)) (q (w 0x305a17fc3050951 0x14245e74305883a 0x10c421a81ba8917 0x9c07a87c6891b) (w 0x1f1e2f488aa8953 0x6f243dc06f13d5 0xc5243fc6af1b22 0x1b344f4421b8436)))))) (q (q (q (q (q (w 0x221e3678cda9107 0x222e343851b1335 0x34ca447c4330d5d 0x1ed42d448958862) (w 0xdc2d883d28f6b 0x11bc30689469133 0x1c9648e872491db 0x251e31483830d5d)) (q (w 0x25fe2a584d1140d 0xd0c0a38b11129d 0x1dc121826c930f 0x26960938c649337) (w 0x66a4f5c4950995 0x27f60f081e303ca 0x18f2503c4f90941 0xa3c1104a19857a))) (q (q (w 0x178c2ee891e94b7 0x2a5632586c894e3 0x174c578c60515e1 0x2dce34984a2969f) (w 0x16525bec54b0995 0x35da5bfc47f0a4a 0xa5441d4bb9899a 0xec241dc6590cba)) (q (w 0xdcc34c43b18602 0x15402c84c8979f 0x12c02784c880ab 0x120423d800c97d7) (w 0x2d263668b4897e3 0x305e472862f0d4d 0x15aa60cc67b0969 0x255a632c56d083a)))) (q (q (q (w 0x9c36a4957804e 0x1b6601386d88dab 0x1b6a372c0270dc9 0x9c37046db804e) (w 0x1cee013873a8dc3 0x1cda39ec0270e79 0x9c36f4737804e 0x1cce01387328dbf)) (q (w 0x2ed213cc02704f1 0x9c3864bb5804e 0x1b8e01386e28e1b 0x2fba3a6c0270e99) (w 0x9c6114bef804e 0x2f4e0138bd29847 0x19ca013c0271725 0x1c325c9c2d508c2))) (q (q (w 0x4443ce4c8188c6 0x343e3bd879499b7 0x73268ec6e10e75 0xce20e6c0d301aa) (w 0x17b42e64d319296 0x229269ec59b048a 0x202a6bac901042a 0x3642774d7b88e2)) (q (w 0xaa414f866c9aff 0x3616237865c9b03 0x5c00680130fb9 0x5342624d919226) (w 0x10c44474d93892e 0x365633c86a6911f 0x366615782ad0379 0x2cf2530c20914c1))))) (q (q (q (q (w 0x51c54f4b3d8682 0x26041f384c8953f 0x367e11985bc9b37 0x368613d82850711) (w 0x173a6d2c33f14b9 0x28526d3c24707c6 0x285619d8337047e 0x36a608d8341166d)) (q (w 0x253c2e286311b3d 0x1b226cfc3cd0672 0xdb466f4dab936e 0x36b609384b499bf) (w 0x1aa26d7c2450ba5 0x174a6d8c6030c12 0x17ac2e64db38476 0x36de10a825a9b6b))) (q (q (w 0x36e62e680590b95 0x1d526ddc6070c0a 0x2e54190868101ba 0xce26dec6070c12) (w 0x35c0c24dbf828e 0x50c3aa4dc18306 0xc043404dc38272 0x1f6438b815e9b8b)) (q (w 0x371e30a870c82bf 0x1a026e4c11d0309 0xc043038609091e 0x24c467788489b97) (w 0x180c30486a69b9b 0x16dc4e385b49b9f 0x1d546e18998938f 0x42c08d87549333)))) (q (q (q (w 0x37461e0891c9b87 0x1b245b3cb670fb1 0x17a425c8dd38d06 0x104c302860907ca) (w 0x104e4578dbb05aa 0x375630386050b95 0x5f408a8109076d 0xdd44984dd783e2)) (q (w 0xeac1d6838f0406 0x20a40a38dd71092 0x1cc412c805d00de 0x17a434187d90ebe) (w 0x17346dd823b120e 0x224c3028dd50826 0xbe445782d50c0e 0xbe6143828105f6))) (q (q (w 0xe3c209cb5f0d05 0xb5430286090d86 0xbec17c86670baa 0x315a143c2870502) (w 0x2ef412c42f98a96 0x18145c5466780de 0x123c5dc48938c0e 0x147c2478cce9717)) (q (w 0x2ef64e584c49773 0x18243648b670e21 0xa1c44982d50c0a 0xe3c5af8c2c8e23) (w 0x17bc131892d0676 0xb5464a82451126 0x36ba131c711050e 0x98c14386070c0a))))))) (q (q (q (q (q (q (w 0xdbc6e64263924a 0x180c304835f06da 0x18242a586c8850f 0xc0419a47118c0a) (w 0xd841b5873c96bf 0x36be6858d5896cf 0x28226ddc3730e19 0x4c419e4a098782)) (q (w 0xb544cf4dcd871e 0x376608487549bab 0x30e26edc4f90d29 0x346a61cc6050c12) (w 0x1cf43e24d1b80b2 0x37760a38b288f8b 0xc5a6efc30f0759 0x3fc3744de1841e))) (q (q (w 0x16943b983f49bc7 0x25de4bb83ac8ee7 0x1eba54cca990759 0x14c1f347af8782) (w 0x379e01982369bcb 0x32462d48c910b49 0x224a6f4c023004d 0xf5c1a64deb8bde)) (q (w 0x19b42e58ded88c2 0x98c30386030c0a 0xdbc45046078bd2 0x1a0c6f7c7d90dde) (w 0x144624df18bd2 0x181c2f5891d1be2 0x17a434187d70ef2 0x24b44928deb115e)))) (q (q (q (w 0xa4468e46079052 0x34761e08a068523 0x1b8a6f5c6df0f6d 0xb7412d4df18dc2) (w 0x1e1c23b42138426 0x181c367891288ef 0xe3c42a4607925a 0xc240a48ac08f0f)) (q (w 0x30e41d54ac18926 0x19bc242880705c2 0x1d7c13186030c0a 0x111c3bf4c398fb2) (w 0x15bc2b684f50a06 0x8c36d8c391226 0x5840b1804501a6 0x25d41a6806f07f6))) (q (q (w 0x1f643eb87170ef2 0x175447085fd0d06 0x181433784610cd6 0x249261cc2630c06) (w 0x19ac61c88af0bde 0x24b4301860504c6 0x24c2303c8290c0e 0x30e649686070d96)) (q (w 0x11a41fd84210add 0x37d617c89069be7 0x13c46e74df79872 0x1a0c3eb89750ade) (w 0x17542308df71226 0x181461c866b0cde 0x24c449682630c06 0xae42b746078c0e))))) (q (q (q (q (w 0x24b215cc469077e 0x30e649883bf8d96 0x197a6e7c06f07f5 0xb8c1d34df785c6) (w 0x37d63668df49bf3 0x244c1c78711120d 0x1f643af83ab1bf7 0x22bc30385e50d06)) (q (w 0x37f630388af05c6 0x14e4302860914d9 0x380626f86949bff 0x15ac1d684f11759) (w 0x1f643af86030c12 0x179434187d712ea 0x2eb63038dfd115e 0x1824701c6d30d85))) (q (q (w 0x37f42b286530c0a 0xeac5d6838f0c0e 0x179434187d90ebe 0xeac6ff8607115e) (w 0x179434187d90ebe 0x1a5a5d6c607115e 0xb8c5d64dfd86ce 0xc425d6c607115e)) (q (w 0x224c4924e058b46 0x107c30f4e078baa 0x382e7038bac9c13 0x244a17cc6cd05f1) (w 0x36f26fac9311bea 0x383619f8301131e 0xea41af836f118a 0x2eb434187d90ebe)))) (q (q (q (w 0x37ec70589071bea 0xdcc16f83a69bf7 0x197414a86589c1f 0x1e9e3d387d69c23) (w 0x382c6fd86070d06 0x382e21286589bf7 0x38341c28b971091 0x2e5e4838829175a)) (q (w 0x1c32706c4fd0add 0xdac1b08e1385b6 0xea41d5853d1c2b 0xe84666838f10ca) (w 0x2e5c46280ff0d92 0x23842fe86050c12 0x1f643af8dfb0a72 0x25d45f687cf12da))) (q (q (w 0x181c41486830fae 0x241a2fecdf51262 0x20a62fe88f91b96 0x18241438a6d0751) (w 0x1d7c6fd85390c0a 0x20a446286830fb2 0x181c2f185fd11f2 0xea41af8dbc850f)) (q (w 0x263c34187d90ebe 0xe3c5d6833f0602 0x17f648989070e22 0xdbc414c9c50751) (w 0x2314388838f10cb 0xa1c48989070bfa 0x182436986c08bfb 0x37ec29c86530c0a)))))) (q (q (q (q (q (w 0xa1c2fe85650d22 0xa1e30385e30c0e 0x1d522fecac303c1 0xa1c0c18b1717d6) (w 0x238601684b68c0f 0x19ba55cc1231571 0x201c58bc6cf090a 0x181417182e1125a)) (q (w 0x2b3a5cbc2630c06 0x2c0c3038dc303e6 0xd0418081471b26 0xbe414384d11bba) (w 0xe9a303c7110a96 0x2b3e1b78b97138a 0x19fc1a18cfd1249 0x22bc2a58147098a))) (q (q (w 0x134430388c5159e 0x24c4388838f050e 0xbe6489890705f2 0xa3c18846078bd2) (w 0x181c44988ae8e23 0xbe617c85d5124a 0xeac1b782e31871 0x224e4da89308c0f)) (q (w 0x244e3418be10fb1 0xd0c19d82451249 0xa1c0a38913115e 0x244e496838f120e) (w 0x212447c8119132d 0x15ac62a84ff09e2 0x182436186cb1262 0xe3c48382870c0a)))) (q (q (q (w 0x1a0c3eb89751226 0xfea489c82905f2 0x1d5423882ff1ba2 0x1f403f8077100e) (w 0xbfe17c828700ba 0x212427f81171125 0xd0447c8a910ad6 0x25d417c82871b96)) (q (w 0x1a0c46289070fae 0x1eb41e08a1e8eab 0x15a423783be924b 0x18246d886ad09e2) (w 0x24c417c835f0c06 0x1a0c3eb897506de 0x99a1dfc7551226 0x98c1a182431436))) (q (q (w 0x2d323aac28700ee 0x370c04d805502e6 0x1034140811b022e 0xefc29c890704c6) (w 0x15614383410602 0xc820b9c4ff1765 0xd7c170880700aa 0xce41c788290756)) (q (w 0xa1c18083411272 0x1a0c3ec875f115e 0x182453a4055918a 0xefa304c3bf0c0a) (w 0x4546ec49139bfe 0x181c4144997850e 0x1d7c1df853918ae 0x15448986830fb2))))) (q (q (q (q (w 0x13c2654055915e 0x123c26784c48c0f 0x13fc44948f991f2 0x7c440384710ade) (w 0x1de44ba82ff02f6 0xd1434181170fae 0xbfe17c8055050e 0xd160758755132d)) (q (w 0x201c0de84711a59 0x5ec03e807f0132 0xbe4143840d0502 0x1b2c173892c8133) (w 0x13fc1c789310756 0x11c462b856f0c12 0x14e414381f1100e 0x2662140c2f9077e))) (q (q (w 0xd7c414838f0bea 0xa040bd809900fa 0x1541438343068a 0x25d43ec86ef0ebe) (w 0xbfc46286830fae 0x17c451f891c8133 0x1184237892d0cda 0x1f5c4b689750ade)) (q (w 0x180c30286830f9e 0x2124280805504c6 0x337a02ac2f90132 0x15447c40998dde) (w 0xefc29c8907050e 0x1561438907028e 0x98e02a85e9115d 0x1561318e0700a9)))) (q (q (q (w 0x1972131c1030db5 0x2d22140c44b0882 0x1b345cd42878aa6 0x1b442938a7885f3) (w 0x1dec3ca850c85ff 0xe8436786c6868b 0x103631f8553077f 0x95c12d82b50479)) (q (w 0x21a418081c28beb 0x181632c892a8c07 0x182612b8a5b04b1 0x214a3aac2e70cbd) (w 0x17fc552477b92d6 0x100e201850c8f2b 0x8661b58219062d 0x2172286c6cd19e1))) (q (q (w 0x8245a2480796d2 0x1541a083010672 0x45c1a089b49093 0x22be1a083389127) (w 0x2eaa462c3650d2d 0x1ca439b48f985c6 0x244e5b48866920f 0x96a48ec24b0b9d)) (q (w 0x20b2496c01d0042 0xc0445749318682 0x265e39385f4915f 0x2666108836b062d) (w 0x2d624dac09f00b5 0x24ba50dc5eb0c7e 0x100a50fcbfb06de 0x13e43bf44018802)))))))))) (q (q (q (q (w 0xd9c18844038a12 0xe441c9873694b7 0x1a9635285ba94eb 0x211a53cc35f1bc1) (w 0x1b22567c9110a4e 0x20ba5a4c1e108ba 0xbc1ad4b4d83da 0xcd25cbc5bb06b7)) (q (w 0x1b0a5d6c20b0412 0x18fc6da4be18c7e 0x201c4104beb8b36 0x30e65f5892a900f) (w 0x16d262bc64b1105 0x2fac4634cf18bd6 0x248a696c8bf1182 0x8da61cc91b1872))) (q (q (w 0x8ec5f54db18c5e 0x33c62cd8cf09b6b 0x22fc460895f118e 0xa2e02a828a9b7b) (w 0x29ba1bfc05506fd 0x1544f74a6f80aa 0x26a602a89a893df 0x27ca4dbc055136d)) (q (w 0x1545a549f380aa 0x2d1602a8b449697 0x2e124a7c055129d 0x1540064b8580aa) (w 0x4e02a8012801b 0x30ea00bc055002d 0x1545b64c3b80aa 0x311e02a8c4696db)))) (q (q (w 0x330263ac05518e9 0x15466a4cc180aa 0x329602a8ca499ab 0x2c8246ec05511b9) (w 0x1545f84b2180aa 0x261e02a898697e3 0x29826d5c0551b55 0x15450a4a6180aa)) (w 0x15602a8d9e942b 0x22326cfcc09125d 0x824444889717d6 0x1b87))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,548888),(2,1026920227352682521),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,207993875794555024665588318212),(20,138554573168781),(21,65288783476258500376731781),(42,4685803656946319460248999295107205),(52,1261030437329993745),(65,92369178460297),(66,131953274978448),(68,1153058959735447774),(73,4462669916623847844076646281920645),(76,238049972101149),(85,67103020796430335752716423),(91,68010194893611054185111712),(94,119861130412236),(158,65287861030954679141466247),(175,1697870804890583048),(185,1878069770869022805),(198,9224371956933029240979),(210,1697914238821498888),(211,85838345315539249942134796),(225,97867676246166),(230,10551960982613777358867),(231,9298285040065083850942),(232,10551960975468025602070),(237,57429843203460139597349006),(256,186922681524277),(257,139104396042430),(258,1085491220020134095),(265,10920940921525658525704),(267,4219251282054889266484086431613062),(268,1387164214124453908),(269,1387164214124249093),(270,10773132750418941878276),(271,10773348923201055662084),(272,10773348927599370608644),(283,810742502202318980),(284,1026915284316102788),(286,161631296610310),(294,1035923583082487942),(302,1071984270167023791),(305,119989023840511190087385094),(316,1806001728584532012),(320,13577312602189103489072),(323,16980385951),(325,102266259734690),(328,517249969057446105599272303691146228449284),(348,13135667104731418599501),(364,175925014814737),(380,139103322226878),(382,131956429430928),(383,76473450434678256271859860),(385,9224218816401206665373),(386,1711436584656183373),(418,2515281263158786803703400460992540),(422,12101532530699875459097),(428,124258908332187),(429,98967322140813),(436,1711436584052023325),(444,564567156693471044646867304605),(447,1139514621251829917),(453,1135011022027194523),(471,80273342496835),(472,103366241099924),(473,1777731),(474,887298196832829572),(475,896305396087570564),(476,950348591616016516),(477,124804368744580),(479,1085498367181308063),(482,12101532542244747280389),(483,11953940565911115702276),(488,116561924366468),(489,125358017388676),(490,125358554259588),(493,179225630400518),(498,117661570228358),(499,126457663250566),(510,12101532540045589946385),(511,1153054010859184318),(512,12839492380485957165084),(513,119688268305299409180672066),(514,15053020595190753755202),(516,923326993851793540),(518,132506655137951),(519,932334193106534532),(521,6979829808),(522,986377388634980484),(523,119860593524899),(546,108312969494662),(570,911230263721344433026392399889),(571,2271892347914856037619194541916176),(581,1711436583582441549),(582,7564052382712339865754),(588,711649014467035166),(589,981902380739747986),(595,3579051193653321211912),(596,14942159953224739758086),(598,125906229469332),(646,139103321890973),(672,1576312102623756318),(718,15436906723),(729,8523364128893101547655),(735,15053034108739421585474),(739,619042261483807790925434208406),(762,89471357805394803795492870),(763,9445872508950864920789),(766,549707644132933932576710770832),(769,9297974255951700525086),(770,111230030337156604477898832),(771,8191322758105713942663),(772,6004316231099598000573751083728900),(779,1603350193800781901),(780,175930249535519),(781,13429734148748914294828),(782,139104395632813),(783,13429788191944442740780),(794,1080994217999302828),(795,1135039063399170220),(796,1135037413527748780),(798,201218077605934),(808,1080995317645164718),(819,468400752277372953),(839,124259512541371),(846,1603411766451937316),(850,76473007717346079250292900),(874,1751936540138848260),(875,3481897),(876,1769950938648330244),(877,1787965337157812228),(878,68725651185684),(879,1751958533056086060),(880,1823994134176776196),(881,1819512527466668073),(882,1842008532686258180),(883,959366236768223379),(884,229252201357332),(885,231453372358724),(886,563000536660877337),(887,3547445),(890,1017933926738911410),(891,3186959),(892,3350799),(893,3481873),(894,3547409),(896,21476384830),(897,3318037),(898,3350805),(899,139104395968702),(901,152464114477134587713712420648475194359824),(902,262470492037476332793191841836),(904,1387141674136117293),(906,3514649),(907,3547417),(908,3547421),(909,3547423),(911,3219749),(912,3252517),(914,1026940575633997924),(916,218256145440774),(918,186923151433795),(919,163279154626568),(920,3547433),(921,1769972931565568044),(922,14352044320389790793794),(923,1783483730447679532),(924,14499618272979467206722),(925,1819512527466643500),(926,1842030525603495980),(928,3350833),(929,8560320698775009263749),(930,68725651185700),(931,9445872508950931800237),(933,1031427681110368429),(934,307041168527758110209454997532),(935,1603340298196131876),(937,1801474489457164318),(938,13577312604388730732561),(943,3547457),(944,3187015),(946,3252549),(947,2990405),(949,2302056),(951,3252551),(953,3984965149813216165956),(954,508966136084504593),(955,3481929),(956,3514697),(957,6789212564924643311646),(958,14942340130748496445506),(959,14610298737421724516418),(960,3187055),(961,3318109),(962,3318111),(963,175934679261237),(964,229254349103124),(965,563009333223923780),(966,196269604307029),(967,32040039506528530462162974),(970,208915598762037),(971,2531432),(972,80273342496875),(974,756685010740740136),(975,1026900988382969956),(978,153941627314184),(979,207265525932126),(980,954843394345042004),(982,3416421),(983,1896074823731028053),(984,77380587593332632860598448),(985,1153060609002840271),(986,1391669466240679972),(989,196269000269892),(991,1134987379439861884),(993,1080944183911415920),(994,1652879341253935148),(995,15436415081),(996,3481969),(997,117657543164036),(998,126453636186244),(1000,3121529),(1001,57176282546196),(1005,684627416702812184),(1006,1008886589873487968),(1007,229256563884092),(1008,3416373),(1010,563009333223923732),(1015,1130504673687732372),(1016,657604719426961424),(1019,981901280825409620),(1020,9334867750697129189524),(1027,1008905828776001560),(1032,1878069770868924493),(1036,76473413554725100480798930),(1037,810728206269186100),(1044,6979829820),(1048,12101519022650443505689),(1052,548905),(1053,500916249433740747871160036878566971506754),(1060,99517346291862),(1066,175930249560117),(1067,12349366422),(1073,138551283908638),(1074,68726456565813),(1077,75868950649410937341124720),(1079,68727060791341),(1081,277318820447446740839849852944),(1082,1031448572636463213),(1084,940903649198873063455611125820),(1085,83572547723273),(1087,5192923328738667914020240177209492),(1089,139104194666718),(1091,8892344075504718184593),(1093,1153060607526084765),(1095,1153060606586691772),(1097,139100368904345),(1098,121510263562405),(1100,128106796458149),(1104,1387164214594281513),(1111,99516943638678),(1115,138548934582325),(1122,208915598770235),(1126,1878056573977665577),(1128,1878060425221546020),(1130,887298197302730884),(1132,77380144857964065217847501),(1134,72844459150362295791755409),(1136,8117540287059636330629),(1137,9445872513899875238061),(1138,77380587633869427754893516),(1140,633901773527669425848832401556),(1142,4612194980717128286268),(1148,1657386792460812329),(1155,3910970977696532979718),(1161,1080963426639806494),(1166,1044962122311188615),(1170,1878056575655387177),(1174,10920940892388331790341),(1176,1135008823070654488),(1178,194065480204296),(1179,828761848849604741),(1180,104465954152598),(1181,6383316631413488566420),(1182,563009333559468052),(1183,108313439240333),(1184,1387155418501259289),(1185,972895731106570438),(1186,3416445),(1187,9445872508950931742893),(1188,1589839395522650204),(1189,1071984270166614182),(1190,140753462083795),(1191,828760199515095190),(1192,837758051981418645),(1193,544759509646406076895413289100),(1194,1130524467246309524),(1195,59152755433118627762520994345885483044),(1196,140754468831452),(1197,169328347684889),(1198,119858781192347),(1199,8744567407048492089396),(1200,8302025742199402438809),(1201,3121473),(1202,15973728443),(1203,140754468700348),(1204,101166211129494),(1205,101167016435862),(1206,3416405),(1207,2892117),(1208,9335137996365948010692),(1209,127008962560169),(1210,3514721),(1211,436900847075950640),(1212,34088887427108),(1213,3449173),(1214,140754468831420),(1215,9445818456958974501009),(1216,69823657410009289765077124),(1217,9334908288592877338778),(1218,689132662241525788),(1219,968371787963637913),(1220,972895730300870806),(1221,9445872508951536042172),(1222,1085498914319466658),(1223,968375086901174407),(1224,959370087072440467),(1225,6936804533563641110676),(1226,1153060609606778941),(1227,118485651263122198826647558),(1228,1387137825308483604),(1229,8560118005452407775367),(1230,1711543788650594349),(1231,21476401200),(1232,6789217068525815013509),(1233,9335025395928627650713),(1234,7859209291242790887558),(1235,101715093651496),(1236,105015844151461),(1237,101715094102056),(1238,9445872508949925167261),(1239,130856783405215),(1240,382843355278901268),(1241,1071984270166769833),(1242,59847953106111429574983815),(1243,12819202210),(1244,229253879201812),(1245,32988905996324),(1246,3514709),(1247,725165861937872926),(1248,1153060607593250925),(1249,3449209),(1250,2629736),(1251,71335183677961894102401192),(1252,68010047053911997807755400),(1253,116010826121366),(1254,1139534415481462938),(1255,139103322153148),(1256,9445872513899069612189),(1257,68725181423645),(1258,563003283292266521),(1259,9224227824150619873437),(1260,14020088508101866258492),(1261,1711436584387575837),(1262,8449581680390569140357),(1263,68725986803741),(1264,954842291477291049),(1265,3837202016899514548232),(1266,175930249445405),(1267,3837359668177857462280),(1268,140754468847838),(1269,999919528229519510),(1270,1085495069049110694),(1271,76171182117838041390874820),(1272,623994324093810174514053849224),(1273,1139514621721690274),(1274,103366241058964),(1275,229256563753020),(1276,563003286044246076),(1277,563003285909930044),(1278,4503234731298638596562915014361230),(1279,101167217803412),(1280,194069977014340),(1281,1139531116677685405),(1282,9335097462319832735908),(1283,1531292598890307652),(1284,13134550210373489172521),(1285,124259512500402),(1286,124258908332179),(1287,229254349103172),(1288,137454121795771),(1289,89464348029142593159110694),(1290,7010591504910408499350),(1291,1139534965237235890),(1292,201218077605927),(1293,132506655170758),(1294,563005484933226556),(1295,208924121587765),(1296,1387177410411536409),(1297,563003285439946777),(1298,169333179719700),(1299,34088887427092),(1300,1531274456545533977),(1301,193521630584924),(1302,633898146676441616215547707565),(1303,57178161709076),(1304,9445818464106941382829),(1305,138000387637410),(1306,68726725001276),(1307,68726724927536),(1308,208915598811181),(1309,563012082606710825),(1310,153941761531912),(1311,186923755470933),(1312,810733700538114069),(1313,187475121897532),(1314,563000536660934676),(1315,153934379556884),(1316,12101519014403300991001),(1317,208923115102300),(1318,67102393593621030745907350),(1319,1026919676791791668),(1320,8892402627794478932049),(1321,153941761531924),(1322,1711436584052170821),(1323,83020107423764),(1324,21476286526),(1325,1387177408666705956),(1326,103366442524836),(1327,810727104274112564),(1328,1040433780048076967),(1329,12101573072442370629657),(1330,1387155418031357977),(1331,1044961022799282245),(1332,1044961022798503973),(1333,12101573076292473503812),(1334,137454927200319),(1335,851279847053607069),(1336,16107995241),(1337,8855193813449732988937),(1338,1783483730783207455),(1339,12101573074642400837702),(1340,1387212600152334356),(1341,990912328638914717),(1342,186923755413524),(1343,8560320698774472466596),(1344,756695457309204614),(1345,828761849185280148),(1346,71333560125763489279221905),(1347,66497856775238581375606917),(1348,92368640614409),(1349,9335097462319832473764),(1350,186930197864468),(1351,968389381894357087),(1352,1585320401457291293),(1353,6641530496802959556656),(1354,1126026915335356591),(1355,193529012559964),(1356,270242367599181832),(1357,140754468847806),(1358,1067457027616506011),(1359,999917878962200729),(1360,138004615635100),(1361,563012082338594876),(1362,208915598770229),(1363,137454927200415),(1364,1261037034399662085),(1365,10920927384338228887560),(1366,66497856775239681491239059),(1367,117661570228391),(1368,62870636653085369849487502),(1369,105007387418644),(1370,270245116378267668),(1371,1261037034399776787),(1372,8449599696438547423365),(1373,990909030104334357),(1374,10920927384338228887577),(1375,137454121820307),(1376,117108659953811),(1377,113260906021007),(1378,4868332964280174423327107244474504),(1379,594278926303732231058777817224),(1380,186926976696405),(1381,990910129816895557),(1382,175925887311889),(1383,1139532208941039644),(1384,1044961022799618212),(1385,71335183677961894706446504),(1386,175930249486384),(1387,1261030437330010132),(1388,972895731307806868),(1389,1711436585461653564),(1390,4612172464368527114300),(1391,562996686692261908),(1392,9445818464106941358256),(1393,113260906135695),(1394,10920940892388331929625),(1395,10920981424784978264089),(1396,1531292598487195668),(1397,62870636662092569238446216),(1398,1044962122512515238),(1399,66497856833787026402869393),(1400,1076487317018214562),(1401,76169374120719643837636741),(1402,8302007728900404797638),(1403,1013430327178879174),(1404,118761685827731),(1405,1153058958661370015),(1406,1062975421308764229),(1407,562996686692261913),(1408,8449563661043385147557),(1409,109413756452999),(1410,846777897162416149),(1411,66497856833789775383339156),(1412,9335097462319832539309),(1413,569517707998579925212902785177),(1414,12544812889799286751252),(1415,77380144799411771631329440),(1416,118209849352345),(1417,77380144799408473029337248),(1418,107598382910851809831845897),(1419,8892402629996791070865),(1420,972894630654935133),(1421,1013431976379195542),(1422,9445872513900143747260),(1423,1044962122310688903),(1424,76473265944715673285705885),(1425,1071983720276738214),(1426,12101573076290526912520),(1427,77379997225458082443272352),(1428,1013428677844189334),(1429,8449626707038779580580),(1430,12101532530699741241361),(1431,131956697014313),(1432,1040432680938946695),(1433,67102393539577835217404049),(1434,14020088505352013185053),(1435,8449437547608159715461),(1436,131403989008559),(1437,1153060605177249967),(1438,99517547618454),(1439,1013428677844287638),(1440,131951059410985),(1441,1017928977191755954),(1442,828761848782536854),(1443,72846082459336082153635976),(1444,75566055012632637669105814),(1445,9445872480361213501602),(1446,8301759998481479745564),(1447,69823804902881143901438114),(1448,9335065929974743187604),(1449,153941761663001),(1450,1878069769794920477),(1451,140753461821619),(1452,1071984270167023814),(1453,7969952822021810364549),(1454,972895731106103367),(1455,104465954152614),(1456,9445818455308029493410),(1457,138553901416509),(1458,140754267390015),(1459,1842030525804879918),(1460,12148007065),(1461,1130533264211607716),(1462,9335137990865168122015),(1463,1135032458745126981),(1464,125355601207437),(1465,12544348980005004877844),(1466,125354929627166),(1467,125358553505876),(1468,1080989269122424916),(1469,98966516506685),(1470,1013428127752831126),(1471,77380144799411770892746909),(1472,125356406022196),(1473,138553766936681),(1474,1085494516138713224),(1475,1085494515803168934),(1476,1878069771674361916),(1477,1139534415213011140),(1478,132506655146153),(1479,132506655170729),(1480,193528878342238),(1481,9445818463007428714545),(1482,846777897163571333),(1483,71335072983970160288530573),(1484,12101573076292473487368),(1485,140754468716734),(1486,123314603042287727034376258),(1487,1261023840260128773),(1488,1585320401323122719),(1489,307042983687519092713074475052),(1490,7464798320405253933127126865420336),(1491,175929444237353),(1492,175934544945193),(1493,1657386792460812336),(1494,12752191651),(1495,7932901679850289528979),(1496,968373436358566035),(1497,229254953140309),(1498,2435105338364073656324),(1499,57181383393365),(1500,9335065929974877429893),(1501,846776247694688277),(1502,8191327264456402321558),(1503,123709488152729),(1504,1531277205727518788),(1505,1153060607257723039),(1506,1585320401255964703),(1507,1261054626988498963),(1508,1080994217999442092),(1509,846776247694557221),(1510,89464348029139843910148101),(1511,208915598639149),(1512,1153060607593251003),(1513,207993875794555023565875363844),(1514,10920940892388331913241),(1515,1603338648727035949),(1516,8117540287063797440669),(1517,9445872513899875115196),(1518,61150491679154695724429164440912732168),(1519,193529012559952),(1520,1153058959735447742),(1521,25300533296),(1522,6979813424),(1523,62126433894441),(1524,62870636594536924620849285),(1525,132506655170726),(1526,1585329197751640141),(1527,119996218156275477900419097),(1528,1013429776952729733),(1529,111225344855152483168288847),(1530,153934379556886),(1531,13135216812939207835715),(1532,1585335794821406800),(1533,208924121587772),(1534,990910129817288852),(1535,1085495069049110703),(1536,139104396099806),(1537,76170185763930494244798588),(1538,3088713),(1539,139104194642110),(1540,208915598762076),(1541,1135025313731870844),(1542,57179973910536),(1543,1085495069048881318),(1544,208915598639163),(1545,130306356584580),(1546,1261054627659587589),(1547,77380587633869427217891501),(1548,1022438075987951764),(1549,8117535783463230546077),(1550,3088665),(1551,1135029716073283614),(1552,9445818460808339390640),(1553,168797668150216573936684183442075429158916),(1554,968378385436033183),(1555,130857119236286),(1556,175925082054687),(1557,1603340298196131908),(1558,3080305),(1559,8781650096413811916950),(1560,72845418376549429549342860),(1561,139104395952316),(1562,626470504595802700874704461969),(1563,75566645376010738036424871),(1564,91266982174820),(1565,1139543211775533218),(1566,999917329072046230),(1567,981897982155882520),(1568,31435650284589178228449288),(1569,8412688192243149996164),(1570,139103389237426),(1571,1026940575633998021),(1572,1004420928631373854),(1573,122609975451678),(1574,118209849475231),(1575,1126021966526472382),(1576,1080987069898653895),(1577,1585335794821480533),(1578,1585335794821480477),(1579,1139537714419056815),(1580,1130504673687797908),(1581,999917328869679127),(1582,8523368657784918950023),(1583,1878069770600489028),(1584,959366236432547868),(1585,1080983771162443888),(1586,193520556818509),(1587,9445858997602965242062),(1588,9445872508401847353550),(1589,1139534414944387231),(1590,118209849499807),(1591,66498484090639526938181777),(1592,1153060609002741965),(1593,72845455265533977341075596),(1594,64382089111547529435299997),(1595,963856087868710933),(1596,53198639737299335484866695),(1597,12987985065750416711748),(1598,186931204554819),(1599,130307430326404),(1600,2150175605558518084890695901233196),(1601,8560081976655523119113),(1602,16108011625),(1603,7674638256168252850309),(1604,8892393620047616409769),(1605,1585320400517718047),(1606,855785096216961193),(1607,120411020517574),(1608,881501563393400291938766487556),(1609,131407277514886),(1610,14966907031),(1611,981902380739747991),(1612,3088737),(1613,193520556818449),(1614,9445872513900143747292),(1615,12101532542245754421256),(1616,1044961020786016365),(1617,999917878962176153),(1618,1153060608801079458),(1619,131404995559591),(1620,126458804101254),(1621,50780529785106249844572200),(1622,7969822190145161560199),(1623,62870636653085369849487496),(1624,8892375604550803300525),(1625,131952670482472),(1626,6198813158030546354216),(1627,1062977070912282788),(1628,55616491367525793297211525),(1629,972895731307823254),(1630,6678478045741919027240),(1631,10810269458237556883522),(1632,9445732866023583219874),(1633,1013430876867567764),(1634,12101573076290526978065),(1635,9445872506202488479932),(1636,1031425481885720733),(1637,972895731307823239),(1638,1531276106215890964),(1639,990910679573217413),(1640,1531292599292960835),(1641,1261037034668236822),(1642,77380587633858430155210914),(1643,1153054010657718447),(1644,76473413523137769741950997),(1645,64381498707634834069553192),(1646,76473450434700800018350225),(1647,169330495365149),(1648,8560068465856640852101),(1649,1013431976379072665),(1650,70126147096801536703266948),(1651,1040455772629680294),(1652,2695272),(1653,8449626711987856973988),(1654,1153054009651085471),(1655,9335178530960543547549),(1656,1085497268072390852),(1657,9445872513900143673549),(1658,9445872513900143550557),(1659,139103321948317),(1660,972895731106570390),(1661,972894631594926228),(1662,1040432680939102358),(1663,237502900961340),(1664,1040450275608510671),(1665,77380144857964063606808745),(1666,1873566170973192277),(1667,175926021529617),(1668,8302007727800557535380),(1669,999917878962176135),(1670,1080994217999245484),(1671,12876304794493026664514),(1672,8191327264457945718919),(1673,1950127363832848409),(1674,72846340682231216505757705),(1675,9335137996365948010660),(1676,70126147164364328817426564),(1677,972895731106242695),(1678,1531292599561445461),(1679,153933305790481),(1680,131957436235919),(1681,2695281),(1682,7584096323),(1683,169328347684884),(1684,8191322758109539254407),(1685,1139528917520195737),(1686,810739199908806708),(1687,4462669916623847844076646281920657),(1688,8781695141205238923414),(1689,116561924366501),(1690,8302007727800892760212),(1691,9445746396616225120464),(1692,990910679572709523),(1693,77380144857966262831538351),(1694,130857387729065),(1695,1044962122512498852),(1696,193520556802065),(1697,1013430877135978650),(1698,1657386792662138897),(1699,1135039063399170237),(1700,999919528296767623),(1701,68725987065885),(1702,13577312605488242360361),(1703,13577880060690558484521),(1704,1711436585126035509),(1705,128108541542441),(1706,9445818460806795878576),(1707,1040435979876712617),(1708,69521425955105635693084806),(1709,990910129817165977),(1710,999919528296767638),(1711,120411020517526),(1712,1441249748434731056),(1713,70126220951341722831732870),(1714,229254953082900),(1715,57179302821896),(1716,8892375604550803497156),(1717,126457663250599),(1718,101167217819798),(1719,1062977070777532485),(1720,139104396026076),(1721,972895731106496665),(1722,1026938374059368485),(1723,9335065929974743187652),(1724,13577880060690827116624),(1725,1134986279256858705),(1726,1603338648727232548),(1727,75566055071195379098886291),(1728,8892402627796626940069),(1729,3539048),(1730,13577312605488242499632),(1731,10920940888539705516040),(1732,139104060448988),(1733,139104060448981),(1734,7859141737249454194841),(1735,1153060607592603709),(1736,1008926177124515936),(1737,122060287959187),(1738,1153060608667254963),(1739,1130524467044843668),(1740,8744747577974843482260),(1741,549710667369995814319500083332),(1742,117661570228375),(1743,208924121587804),(1744,103915929854108),(1745,127558852845743),(1746,103366241099940),(1747,8560329705974398263431),(1748,1031423832416788613),(1749,1126030763625906338),(1750,8117526774614708363397),(1751,8486502191785355919566),(1752,76473302878739515617616004),(1753,1071983720075411495),(1754,132506655170599),(1755,89464348029142593159110664),(1756,1071984270166999175),(1757,2535563670948496279326199804018734),(1758,7231934393004308856884),(1759,968375086901149849),(1760,7969822190145161552008),(1761,10939662436),(1762,137454121795765),(1763,20771479616327491572077834781940203566),(1764,65289853400915678338285701),(1766,97867675459607),(1767,12101532530699741241369),(1769,1126030763625349168),(1770,21476401329),(1771,4381493223491685054086858595696774),(1773,1711436585126027349),(1775,1441181021038223381),(1777,1878047777884643353),(1778,126457663250575),(1779,810742502202318997),(1780,207994783005536658841307095046),(1781,1643872141999194156),(1782,12102005474083972915225),(1783,1697925785773842473),(1784,262463237744567271133242507268),(1785,12987985065750416695304),(1787,13577312604388730732585),(1788,1441214007326769193),(1790,1711436585125765173),(1792,1711436585126060123),(1793,9298285045013825716414),(1794,11363685297294435385397),(1796,13429788191944442781740),(1797,111225344864159682288812109),(1798,1585320400853270605),(1799,1441220607819104301),(1800,13577312605488242360365),(1801,2292174755704676234238832587186220),(1802,2292174755704676234238832788545585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2748102,get4 s2748102 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2748102 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206a403c8071179 0x18fc2e54dcb801a 0x376600b87be9ba3 0x3400b80130f99) (w 0x37862f78c0e9bbb 0x37d6223844107e9 0x372e00b80131b95 0x37ee11386250b6d)) (q (w 0x37fe10582070645 0x16f2703c3bd10f1 0x385e2f882270c4a 0x1b1243cc35f10f1) (w 0x4fc1d0896b0cf2 0x38663e4865a92d7 0x386e00680170f39 0x34fa66bc3a319ad))) (q (q (w 0x4c6ec4d3f8bda 0xdac39d4dd9801a 0xdd441a4e1d86c2 0x208407f88bc9c3f) (w 0x20ac07f88c69c43 0x203408088169c47 0xe8c54a4e259482 0x26fc5a68840952b)) (q (w 0x7940f587ea937f 0x20bc0f887ec8fd7 0xdfc35747eb8fd6 0x389e1af8828969b) (w 0x20a2714c2cd0d91 0x18342d54e2b86ca 0x32364db8c8c9c5b 0xe7c4db8a6f1325)))) (q (q (q (w 0x38be05180c49327 0x259e366837f12cd 0x1b14718c39f19a9 0x38d63668e338d0a) (w 0x1f7271bc3910e19 0xa2a084c109022a 0xa2a71cc2ed05e6 0x6f40dc808f0312)) (q (w 0x350c00b41b986fe 0x38ee1158da49a87 0xe5e1ce83970515 0x2d3250ac9b71429) (w 0x625a6c6630c8e 0x38f600680170026 0x1f6a71fc67915f5 0x3906406810f0242))) (q (q (w 0x24ca721c3091035 0x1ab2722c6cd0d9e 0x18ec6a24e478c66 0x392e62b89669c93) (w 0x17bc31f82f30cd5 0x392e2938e4a9c9b 0x33f270dc0131c35 0xf0c1fb4e4f8602)) (q (w 0x394e06b881a9ca3 0x297272ac35d0515 0x3f43724e5793e6 0x17b41364e5981e2) (w 0x11e42ca4e5b848e 0xe5c526828a9cbb 0xc4c14b821e9cbf 0x10741fa4e61862a))))) (q (q (q (q (w 0x8ac3a7891a883b 0x358c2e7474f841e 0x398e15089b69ac7 0x2082732c33504ce) (w 0x2a2a733c84101f2 0x190c2e64a8b844e 0xa2c51983029cd3 0x39ae24285988607)) (q (w 0x3272736c6cd12f9 0x17c42db4e6f8da2 0x18bc1454e718c42 0x39d63668a9a9ce7) (w 0x16da72dcb1f1cb5 0x29bc1934e779826 0x1eec2d44e79822e 0x25be4b78a3e8f77))) (q (q (w 0x304a73dc50b1095 0x304e2dc85b7006a 0x5a6e3c6131b8d 0x196a73ec5150a4a) (w 0x129273fc65f0886 0xe041924e81803e 0x3a16167837e9d07 0x220a3c6c4f10f19)) (q (w 0x13842994e878c92 0x1ac3fa4e89886e 0x372a745c1f502c2 0x1692746c5130a46) (w 0x1ebc3f14e8f8782 0xef46504e9195b6 0x34843644ca1954a 0x2c0c1db4e9383c2)))) (q (q (q (w 0x3a5e1de89b89d2b 0x3a6623082d50cb9 0x29326f5cdeb0c35 0x1b6c53a439b8736) (w 0x1ac1738a98949b 0xe761ce833c9533 0x337a2ccc47f0b31 0x4e419c4e9b8fc2)) (q (w 0x3a463068e909d3b 0xeaa74fc18b036d 0xbac1454ea185ce 0x18ec5534ea385e2) (w 0x128c2788cd49d4b 0x3a9e5cd839f0d0a 0x259a754c3e50ba5 0xd7c0de49678a4e))) (q (q (w 0x3ab623883f89d57 0x1aaa1a2c46b0689 0xf044d84eaf86fe 0x1b459249b1842a) (w 0x1b0c22d8b9a964b 0xb2c19d4eb18d0a 0x3ad62708dca9d67 0x3ade1018629136d)) (q (w 0x16e275cc2a5046d 0x34fa6d8c5b51b62 0x177c4864ebb841e 0x192c2e64ebd914e) (w 0x231c2f2889c9d7f 0x3a26744897c9d83 0x3afa726c6291c99 0x19aa530c28b14c2)))))) (q (q (q (q (q (w 0x2baa75fc6290542 0x275c1454aeb85de 0x3b0e3238ca493af 0x1dca762c37f070e) (w 0x1dce230860b07ae 0x32da763c13f02f9 0xabc0da4ec98bd6 0x3294325837e9d97)) (q (w 0x3b3e3258ca49d9b 0x2a6a766c3871d99 0x2c9c4724ed18ca2 0xb1417d4b278d4e) (w 0x39ca769c0cf018e 0xe5c4eb4e738d12 0x1a9a4ebc6ad0c5e 0x1aba76ac62d0a5e))) (q (q (w 0x39ce1bf86ab1ce6 0xe22768ceb11da1 0x182c6fb4ed786a2 0xa2c31986ae9db3) (w 0x9241ce4edb86fe 0x3b7615285ba873b 0x39ca76fc2db1c39 0x1ca453a4e738a4e)) (q (w 0x4fc74947298726 0x24421d4ee18742 0x2a1e08a8a869dc7 0x39e07384eb0935) (w 0x13ae1838a1106ba 0x3aa2772cc950679 0x3aa605680a905a2 0x2a7a4f5c55513d5)))) (q (q (q (w 0xc046d44a9f899e 0x2ee62668bb89b53 0x266a727c33f1c9d 0x1b343d9499b8686) (w 0x25fe367897e8f67 0x23e23d8c6d10f61 0x157c5b648f98bca 0x36f63488dbc96db)) (q (w 0x2c92181ca6f0605 0x1b2c7624b258bce 0x264e19f89929d8b 0x371a5a6c6cb1699) (w 0xb247544dc78bfe 0x15600580549d53 0x33524ebc37f13ad 0x3862773cb9b18ae))) (q (q (w 0x39c270cc75b0c16 0x1ac0b14e718456 0x3bae17686729dd3 0x196a776c6790679) (w 0x2ccc72f4eef853a 0x8ec6b04b33872e 0x2f6e5ed897c9ac3 0x7723e2c7c50c79)) (q (w 0x3e44194ef18316 0x1e40be4ef39026 0x205407c88349deb 0x209407c88449def) (w 0xb7c16d873c9df3 0x21442ef885e9df7 0x18744db82029dfb 0x17a42ee88a89dff))))) (q (q (q (q (w 0x3c0e2f48cb29e03 0x26dc3148ebf0d51 0x1a1436582030c7e 0x3c1621483d09d7f) (w 0x1b2c1018e4d136d 0x38e45168a609c9b 0x39341068b8c945b 0x3c1e1a18a149c9b)) (q (w 0x2f464f98bd10515 0x27b2784c5dd1231 0xeea785c209041a 0x3c360098017001a) (w 0x2982787c6750d55 0x3c4e33e8f11860e 0x3c5644b85d71111 0x3c5e44e85e1117d))) (q (q (w 0x3c6628b85291c35 0x58a78dc033096d 0x1bc2f4876b8ed6 0x1a1447189589e3b) (w 0x3c7e1b086e291c7 0xeaa790c2490515 0x6f276fc3a91dbe 0x782791c08b0246)) (q (w 0x15462a88f25814a 0x3c9e28985230fed 0x3ca631683c90b75 0x38f213cc2790ea5) (w 0x1d4e29685170a52 0x3cae2cd822d0e85 0x3cb633a820d19a9 0x3cbe4b388e31d9d)))) (q (q (q (w 0x1cea798c51f0d9a 0xf4a799c36306e2 0x154c7734f358852 0xcf2773c6850d9a) (w 0x206a79bc9b7060e 0x4445564f398222 0x1fde23d87f6955b 0xdac18b828f0759)) (q (w 0x3abe2968eae862f 0x337279dc1ef19b9 0x5c1da4cdd83ea 0xf3c1e484170026) (w 0x5c1dc84b49e7b 0x105c009800d188e 0x3cfe03086e0988f 0x2b924cbc6d9132d))) (q (q (w 0x1e9c6164f418476 0x377e6ef825a8f4f 0x3aba7a1c2df14e9 0x1a1429688e31d9e) (w 0x3b3e0c680169d5f 0x3cf27a2cec51359 0x1cc46ef4f478c92 0x3c2c75f4ddf8ebe)) (q (w 0x101c20585629e93 0x3b9e28f8ee69e97 0x3d366168c991455 0x3d3e28b85291b95) (w 0xc36a86ff0209 0x6e60f381b8820b 0xc40168ec712a5 0xb8c17387f28dff))))))) (q (q (q (q (q (q (w 0x43408e87dc9d8f 0x3d4e10a85a69ea3 0x2bf27aac3090679 0x4fc4b44afd8c16) (w 0xd760cb835c9eaf 0x105c7acc4910d01 0x31127adc20b041a 0xa843374f5d860e)) (q (w 0x33527afc44f0c52 0x12ba7b0c6850746 0x379c25a4f638cee 0x3d7c4f44de78b76) (w 0x2227afc645194a 0x3b0c5e84f658a8a 0x147c4a387b31eb6 0x4a2761cc710d0a))) (q (q (w 0x17b45304f5b81ae 0x16bc33b8d769ecf 0x16be28f8cc70d56 0x3a1a6bbc4170771) (w 0x251c5e84e878a9e 0x11a42318404928f 0x3da63be86e297a3 0x11a47b5c5050add)) (q (w 0x361e0368d869edb 0xa2a7b7c2d50cdd 0xa8417d42ef85de 0x3d8e7b186aa9ee3) (w 0x3daa5f3c2e317cd 0x343c2874f6b88da 0x2e7e0328b9e9a1f 0x24aa554c0651551)))) (q (q (q (w 0x244c46348f991f2 0xdc416e83ac9227 0x16f42cd85f886e3 0xef4305820f0b76) (w 0x1b4596865f04b6 0x83c76442e585ca 0x3dce1018922965b 0x18162ff86010c09)) (q (w 0xfe41fa801f078d 0x3dd664c8682803f 0x20a2043c0870379 0x10946874f7786da) (w 0x1f5c4ba856f0cb2 0x27ca7bcc7d50f92 0xc0419f8383191a 0x3dee70e8be4991b))) (q (q (w 0xd7c2b78b930759 0x18846b88b1d09e2 0x1f643af86cb0d0a 0x4a25c9c7d712ea) (w 0x3b746f340d981b2 0x339608e8ce49dbb 0x31ae3668f6118d5 0xcf253dc49114f5)) (q (w 0xdb41d44f61829e 0xf1603383c49efb 0x17327bfc02307ed 0x1d32557c5cb155e) (w 0xb541694bd797ae 0x3d861258f609f03 0x2d7e122833f16bd 0x2b4a7c1c5dd1111))))) (q (q (q (q (w 0xf3c2dd46a38d46 0x2f745cc4ad3846a 0x1ddc36b846f05c6 0x223c31a47778f92) (w 0x1d746b08ae68c6b 0xb8c38987150dae 0x172422b86508daf 0x19dc77684cb0596)) (q (w 0x24aa389c6c50d8e 0x36d412b4bdd8bc6 0x209c107806f000a 0x356c09288ad13ea) (w 0x230c42388f716be 0xd7c1ba84f109fe 0x24bc5fd8d9f154a 0x248c48285ff1ee6))) (q (q (w 0x2a943a588c296bf 0x2fac5c9832b125e 0x22444db85ff0bd6 0x1f643af83a906be) (w 0x39e4423474b871e 0x24bc41389df0682 0x230c10e8eff000a 0x2e4e10782771122)) (q (w 0x8544978e4d1159 0x169c0128b93154a 0xe7c3a5891b1856 0x248c2ff8b5f071e) (w 0x1f3c3d687d90e62 0x11bc3024b938d06 0x1f245c98d619256 0x22b25c9c6830faa)))) (q (q (q (w 0x2f765ee8b8f0bd2 0x2f765ee85dd1235 0x1f4634187d11725 0xef41e08c1b11ed) (w 0xcac6644b939856 0x211c5c9891b1872 0x30241ba88c309e2 0x24bc5fd89b7154a)) (q (w 0x18fc36788830d8e 0x248c44885ff0ca6 0xcfc1344b938a96 0x26dc5cd474f8e9e) (w 0x2a9449786cd1516 0x166c2f6874f1186 0x9142a588910bfe 0x30e60fa85948e9f))) (q (q (w 0xe3c7be8847159e 0x2a9449786cd1736 0x30ac2d38025043a 0xb9c402874f1236) (w 0x2eac456846105aa 0x2e4c49588f90c0a 0x1d7c3d689450f92 0x1a0c3ec87cf0faa)) (q (w 0x17fc3e889110a96 0x2f74491890504ee 0x23e213bc9230e46 0x1eb44a287c91726) (w 0x1d3e34187cf0faa 0x5740b080ef1e7d 0x237c34187d90e2e 0x399419347d18036)))))) (q (q (q (q (q (w 0xc041228229067e 0x237c03788ac91bf 0x5740b080eb00ba 0x230c34187d90e2e) (w 0x55441387990fa2 0x22440988147029a 0x24144918bdd04ee 0x209c6ad88f68fa3)) (q (w 0x367c00284f109fe 0x2d7c77f874b125e 0x1cc44a287c911f2 0x1a0c3ec87cf0faa) (w 0x393c456874f1222 0x237e48289231122 0x2d7c3a58f531235 0x1eb44a287c911f2))) (q (q (w 0x1f643e787d50e62 0x17fc3a789110d06 0x30e23a5c9051246 0x2444567854b0d9a) (w 0x1184173880508de 0x18145d58847125e 0x25143e4895b154a 0x1f643e787d50dde)) (q (w 0x2e1c413892b0d06 0x17fc19d833d1356 0x24423a7c8ad048a 0x211c497846f12ce) (w 0x1f247be8aa50c0a 0x1f3c3ea875f128a 0x2e1c4958c2d0fb2 0x128a302c8910bfe)))) (q (q (q (w 0x1f3c1b7896d0802 0x1a0c7bb882901fe 0x24442a58b1b11ee 0x24bc7268d608803) (w 0x20a43ea836f0f92 0x26ac41384010d06 0x22b4122860519fa 0x1d2c3a7839f071e)) (q (w 0x2f743e888df1186 0x9dc3c18923120a 0x100638b816084ef 0xcea302c2e30cb5) (w 0x25143ca474b9ad6 0x1b3466a474f8f9e 0x123c26684c28f07 0x20161708be48fa3))) (q (q (w 0x572423c64116b1 0x3fc0ae41c7838e 0x100c27d810491bf 0x41600186db0efe) (w 0x100e25b8ce5095d 0x18ec27dc5e71b09 0x248e0a3833c9237 0x23b24d5c4230c35)) (q (w 0x176c32d48ed8a0e 0x1b346344acf8c1a 0xd4c0d6819496bf 0x74e35581d301be) (w 0x102c20885f70911 0x27340e98d5c86a7 0x164c0eb8afa83a7 0x31aa0ebc6870a26))))) (q (q (q (q (w 0x75c4e684ef1102 0x74a0ebc5130d0e 0x17de28985930d0e 0x122424a80891b5d) (w 0x10442c7859303ee 0x2e4e20585130d0e 0x12245c980891205 0x1a1c205841103ee)) (q (w 0x2e4e28985930b1e 0x17345ff82090515 0x198c2618d0b07ce 0x3c3c35786290cca) (w 0x12544e6818f035a 0x144c2c785930822 0x22045a689e88cc7 0x75c2c981f90cc6))) (q (q (w 0x144c2c784851726 0x3ddc18b8a748cc7 0xcfc60b8b448ccb 0x4c436d86651176) (w 0x5745e3806700c2 0x1d7c38b86ef02c6 0x3e478e87d9114a 0x242441f85e3185a)) (q (w 0x216c40f88cf120a 0x12240fa81d31102 0x102c2088b930cc6 0x144c2c9858f0d0e) (w 0xd4c47741d383ae 0x13bc1be895086a7 0x1a1c2488b511176 0xe3c5cd46638a26)))) (q (q (q (w 0x23ec2f186659052 0x1a1c355835f0cc6 0x163c0eb8353090a 0x74c2fb85130b26) (w 0x333c06c84ee83af 0xc34477849116a2 0x2e4c1a981f503ae 0x144c2c9858f0d0e)) (q (w 0xfe206cc5f703a6 0x1c5c3bc816118b6 0x1b920e9c7d90fae 0x75e2028133026a) (w 0x1aac1af8b651051 0x23ea1a9c6870a26 0x17de5bb85e3193a 0xd4e343851306a6))) (q (q (w 0x13344408e4b1205 0x24021a9c0d906a6 0x178c2ee89091cde 0x1a9c54e84ee8cc7) (w 0x1a1c47784910d56 0x12224a8c3530a26 0x2736205841119ae 0x18ec452823f05a5)) (q (w 0xeb432c8df705aa 0x1f541c7875f0f92 0x242461688290fb2 0x11844e68f3b0146) (w 0x182c355835f0b2a 0x1a1c28986630d4e 0xb9c66b8908939b 0x1a0c3ec875f075a)))))))) (q (q (q (q (q (q (q (w 0xd7c4e681ef0ffa 0x198c355888113e6 0x3112331c6870a26 0x39425a8c7f0b5a) (w 0x198c0ca80090226 0xdf4477849109de 0x1a1c4a886ab0d4e 0x1992072c3530a26)) (q (w 0x39426689950bee 0x39606c85130d0e 0x656105820d0d01 0x96a1a9c0590679) (w 0x8540378aab056a 0x16dc15389c6856b 0x174c1048f208b5b 0x150c06c45f78b36))) (q (q (w 0x199603789348cc7 0x3c4249ac51914f5 0x172a4a8c5b7044e 0xed24cac64907ba) (w 0x1cda4e6c155029a 0xcda53dc99d1822 0xe5c0a9833d04be 0x2a765d5892a84bf)) (q (w 0x1ab217cc54b05f1 0x1645f54aab8d0a 0x14742574b4d9436 0x19fc67d4b659e7a) (w 0x2eae0928cc29727 0x125c184814d01d1 0x2f7633f84c281d3 0x305e1db83b90985)))) (q (q (q (w 0x62615c38f05f1 0x13fc28387a91836 0x11cc1724c6989e2 0x1cf43de861e85cb) (w 0xdd44c283208c3f 0x26da635c30d06be 0xdbc1d34cc39506 0x335611282669993)) (q (w 0x373a4f8c02d13e1 0x22e4527889d1e2e 0x82410685ce99af 0x156c2aa8dca99cb) (w 0x356e28a841699fb 0x367e10682090ba5 0x2c426d7c6211d91 0x123c0ca4b118686))) (q (q (w 0x1fc52c826a832b 0x1f643af8209040e 0x1f543e48d450fe2 0x4400580150bc6) (w 0x1e7417183aa94b3 0x2c3ec875f14b2 0x248a52cc011002a 0x30b452c8db5871e)) (q (w 0x173431d863f112e 0x834104820b0f96 0x296600a80110016 0x392e104820b1b69) (w 0x21b26adc5251ab5 0x35341fc82d51906 0x824103846f1b0a 0x1f543e487d70ef2))))) (q (q (q (q (w 0x3b262a58a9e9907 0x358a52cca591119 0x3c3e10682090022 0xdd443889850649) (w 0x81c105835f06de 0x1076210841c9e23 0x20a20cac6850329 0x1ea40ca889b1e22)) (q (w 0x36d400880150016 0x22026dac2090416 0x2bf41fa4e4b9c96 0x225c171846f0cbe) (w 0x542f685eb0f3a 0x83410380110016 0x152c4414afd8baa 0x26b42aa84169e23))) (q (q (w 0xd7c3e186cb0112 0x3c4444288290f4e 0x4400580150d0a 0x37da78bcd9f07ba) (w 0x22242f6879d10ea 0x1184782889714ee 0x356c2c985910d9e 0x22142a584d103e6)) (q (w 0x1de44ba87c918a6 0x226c34187d70faa 0x4400580151e2e 0xf5c2ea820d040e) (w 0x3c5e24e8d9f07ba 0x2a42790c3751051 0x226c78888851eea 0x5478b80191e42)))) (q (q (q (w 0x3c5e2ea80110016 0x17ec3bc87c915f9 0x1a0c4c387d70faa 0x3c444f488850d96) (w 0x367c1eb820b04fa 0x45c19249878baa 0x20cc1af836f10e2 0x81c1058f211052)) (q (w 0x3c5c29c89871136 0x22344408db51c96 0x22224c3ca590baa 0x21b43068afd8bda) (w 0x22142378d4d0cb2 0x1f2431f8bbf112e 0x18ec2ea86830faa 0x152c3d388849b6b))) (q (q (w 0x2c444364e4b8a72 0x2c462ea846f1a9a 0x165c2c9842b082d 0x1b3426881f70cc6) (w 0x3c5c58888849e2f 0x1f246a287f11c96 0x192444b8c2d0faa 0x2c6da889b0c7e)) (q (w 0x324c31d85d5002a 0x223452c89870022 0x81c2db49879102 0x32a42634a59841a) (w 0x133c2478147153e 0x32a631685ba9623 0x36d634286cb1639 0x78422c845d185d)))))) (q (q (q (q (q (w 0x98e0798262985f 0x1f42725c9871025 0x11341f34f1787ce 0x8341038ad09e77) (w 0x1e6c30c854095a3 0x10f439c883b0e1a 0xb6c21285ed0ca2 0x361432c886d05be)) (q (w 0x1f543af87c91a9a 0x1e9c61684df0fb2 0x224443b82831e9a 0x11bc2cf85d50c76) (w 0x2b4431b4f3f912e 0x81c43a4f538b6e 0x301c3694f73841a 0x18ec7c2c6c7180f))) (q (q (w 0x3e261c785391f0f 0x21dc38683910f1d 0x29dc57e4f8b9122 0x10f422386511906) (w 0x654364887d1f16 0x14e414186530d0a 0x1f5c3bc87a709be 0xb7c6a6886d071e)) (q (w 0x19642128d8505b6 0x178c34187d50f92 0x2c3e58f4d08de 0x296257ec011002a) (w 0x183436388891e7e 0x182c57e889b0da6 0x194c1c78f890cb2 0x1e9c29c846f0aca)))) (q (q (q (w 0x178c34187d50f92 0x2bf65f9870c94b3 0x21dc71585030d26 0x1f2426f88291122) (w 0xeac16d82df0faa 0x2fce34187d90ebe 0x1df470e8da510e1 0xd7c4488877040e)) (q (w 0x1e7c53b887c90ef 0x19641de8f73032a 0x5422584471bea 0x224623780110016) (w 0x21dc27e81950f51 0x2fcc44d87cb1122 0xeac17182db10da 0x137c3af87790f92))) (q (q (w 0x3d343ec87d70faa 0x178c41486830f4e 0x11bc008800b002a 0x22462788a3e90ef) (w 0x3d4a43bca5910ed 0x2966106820704fa 0x2fce4388c610649 0x21c2309c6130d29)) (q (w 0x3ac07f8ef30ff2 0x1fe60ac82070416 0x320e34187df0f9d 0x12da703ce07141d) (w 0x152c58d4e1d8a42 0x10d421480ce9de7 0x10b40674f3f87a2 0x3cfc2dd86370052))))) (q (q (q (q (w 0xdd45f94f5383ea 0x44105835f06de 0x18d47b14bf3840e 0x20ca31ac51f198e) (w 0x30ac4144cc799ee 0x1f2c43b88850bc6 0x30ae00880150016 0x16bc79e83dd0b9d)) (q (w 0x13345c586350cc6 0x30ac1af83250256 0x194c7258159111a 0x824103820b04fa) (w 0x1f2c43b8885041a 0x1b3400880150016 0x3c522d7c877110a 0x164a31ac5d514b2))) (q (q (w 0x3c5a52cc5430a22 0xe32615c4110a86 0xa2613e82890b5e 0xe36103820b1775) (w 0x123c3e98131167d 0x18d443b8885099a 0x392c1c685af0ca6 0x5400887cb0512)) (q (w 0x2b7c43e46358016 0xa241ba838d0c6a 0x2c00c85af1136 0x70a144c011002a) (w 0x2e243e7438d82a6 0x3a5c3e745af8d06 0x320c30585bb0d06 0x16bc444820d040e)))) (q (q (q (w 0x2047a9463590fa 0xeb217dc4ad05f6 0xbec3f84adf85ce 0x222431a80eb15be) (w 0x1a0c3ec875f0b5e 0x834103827d0ca6 0xa2443b88850506 0x54005869102b2)) (q (w 0x37341d542838022 0x36943ce82e30fa6 0x3ac34187d90ebe 0x824103820b064a) (w 0xd7c00880150016 0x143444d42838506 0xa2443b88850506 0xbee2908baa8507))) (q (q (w 0x21dc44285e30506 0xa0e44082891c96 0xdbc1b68cc71135 0x1f64377831306be) (w 0x21f472580ff0d06 0x2c2f182831036 0x21dc4428011002a 0x3dc69a88328513)) (q (w 0x1f64377831301d6 0x221426685e30d06 0xdbc725848f10ee 0x1f2c14481951136) (w 0x2c00882831036 0x54c5994283802a 0x16be2af84ca8513 0x3a3a31ac4f90d31))))))) (q (q (q (q (q (q (w 0x12b43cf88338c1a 0x3ac1c782f90f7e 0x1f3c3d680ff1036 0x1c5c0b0806f0f3a) (w 0x4c43e98c2d0fb2 0x1f6c1dc85e316fa 0x1f443d48c1709a2 0x12b614183b70a96)) (q (w 0x1cdc67b83650f7d 0xea416f82db06be 0x18436d84ad0756 0x38f43af871702c2) (w 0x3e407880fd0fb2 0x178c3ed87d3185a 0x305c09887a909a2 0x1e642a58b7d0fa2))) (q (q (w 0x103c1db8415075e 0x12b614183b90812 0x1e9c29c81470995 0x21de14183b9076e) (w 0x1f4c3d38131151d 0xedc1da8bfd01d6 0x28aa444c2830772 0x14e43d34a8f89e2)) (q (w 0x2eee4e18c2c9757 0x31a47a647598eb2 0x178c278888898d3 0x31a43df48899e9a) (w 0xee41da83bb188a 0x103c2568d910602 0x31a614184150812 0x3642641c3011889)))) (q (q (q (w 0x102420784ad1112 0x1c92444c283082a 0x29943ce87cd1d76 0x1f4c3f085e50bae) (w 0x1ea446f80ff0e1e 0x102420783b51112 0x31a440d8283082a 0x1e9c6c848898262)) (q (w 0x1054204840f095a 0xedc44484cb0a72 0x3642444c2830772 0x102420784ad10ee) (w 0x1f6a43bc283082a 0x184a43bc8771112 0x3f437046138a12 0x13fc2b440f181e2))) (q (q (w 0x237e0758b189113 0x103c532c8770179 0x2c6614184150812 0x36642dd82a5160d) (w 0x2cae14f8b2a960f 0x174c2e582450bf5 0x331e2698e1c98d3 0x172a67bc5431a15)) (q (w 0x19d4345868d145a 0x1b3c044863f0bde 0x1a042768016945b 0x58a69ac59b07ba) (w 0x351a6e6c1611bd2 0x2b4c4fa85b90bd6 0x37a62cd83cf046a 0xc64550caa10b75))))) (q (q (q (q (w 0x1b9c24983589c3b 0x3a3e4db833c86b3 0x36274bc68b1eb1 0x46c3e540d98d9a) (w 0x50c3e54ebb8216 0x47c1904f158272 0x1e403987ca9e2f 0x3d6607786d89ea7)) (q (w 0xdd434d8963174d 0x33ec44c84b292c7 0xe5615b83949133 0x96a468c8d10ead) (w 0x140c2b7472f8e5e 0xf744234f6388d2 0x3c6e01b8f1a908f 0x114e06784530189))) (q (q (w 0xcf27b9c2e31991 0x2afc122828b06ae 0x3e260a68bff0612 0x131c27084551e79) (w 0x130a7c5c48f1302 0x13227c6c5cb08b6 0x58222dc45708b6 0x74a7c7c0610086)) (q (w 0x14640064f9180de 0xf7457a4f938a56 0x123c2a184c495eb 0x3e5e28e85989f2b) (w 0xfac1f48bdf03a5 0x6d21f5c7d712ea 0x6727ccc0d701be 0x17a45ea44e789ce)))) (q (q (q (w 0x6dc1c581bc9f37 0x11ac0828698836f 0x106c1e3410588ca 0xd1623283448717) (w 0x289220dc5431ab9 0x1b827cec7d90dde 0x14642584f9f81de 0x331e08c8cc69f43)) (q (w 0x3e8e24981130961 0xeda04cc0990f55 0x30827d2c03301b6 0x3d6c7ca4c218d9e) (w 0x144426684b1199e 0x1b8c6144f95892a 0x11a4231877d0e1a 0x30444ce856f178a))) (q (q (w 0x1c5c4a2875d0f56 0x30a627f870f0e2a 0x347434a8bcf0c35 0x11a423784630efe) (w 0x25144b687b909fe 0x3e9e53a83aa979f 0x15bc3d5875f133a 0x251460886e3179e)) (q (w 0x2f145e84bcf89fe 0x1b945e787a10ade 0x30545fa81350dc2 0x13fc6148bef178e) (w 0x15bc52a8a00979f 0x372a52ac4ff0916 0x113e270844f0856 0x12c2332c6650ad9)))))) (q (q (q (q (q (w 0x12742788507130a 0x2f461e48d08930b 0x24e20585250125 0x3c42168c2d10165) (w 0x7dc7354c2988a2 0x51409d881a9a13 0x3ea6167828a9cd7 0x305a7d5ce591dd1)) (q (w 0x52e4c081510296 0x4a26dec3bd1b79 0x3d6c6214fad800e 0x3d6e2378d4c9887) (w 0x29dc5cc806307b5 0x1aa27d7c46f0bce 0x11fc6e547018e02 0x53440d4fb188f2))) (q (q (w 0xab47d44fb382aa 0x3ea61a886730ce2 0x27c27dac1531635 0x8b42db85b90866) (w 0x3ede1f18cca93e3 0x342c67c86231d69 0x39ac11b881b0b7a 0x12cc201811d021a)) (q (w 0x372a201c48f099e 0x13a43404b6596ca 0x36e06b80db098a 0x13947c580e10d01) (w 0x123c06d84b10966 0x188c67840db8b36 0x37ec7c440e19e7a 0x231c6d38f2b1036)))) (q (q (q (w 0x22742ea88710b36 0x2e0446085e30bd2 0x28365068a6089d3 0x33dc2588ccf1ca5) (w 0x2bd45b285110836 0x2406d4b65891e 0x123c67e8d0a9bf7 0x3c7444e4e538816)) (q (w 0x47401988171a7e 0x206c1e784b301d6 0x123c4388dfb1ca6 0xf8c73584c69bf7) (w 0x205a729c81b0252 0x2274729810d1e3a 0x16d42dd85ed0066 0x12bc075852b086e))) (q (q (w 0x37ec6e58f3d19f6 0x205a019c59b091e 0x39aa332c89d0cca 0x17b4237866513ba) (w 0x4c42618f8d0a72 0x22f40198cf907ba 0x231c2cd848f16ca 0x1bc1f58b988067)) (q (w 0x22743eb877914c6 0x231c2748c2d091e 0x133c40b84cd117a 0x1a2c55f40338066) (w 0x283411385b91e7a 0x123c4ca85ed0b36 0x206c43885ed0b36 0x17b42cd8da71e56))))) (q (q (q (q (w 0x12ca019c03307d7 0x133c08680db1e7a 0x29a41fb40db891e 0x1f5c398877904ae) (w 0xf5c03786830fb2 0x167c6968a1b0476 0x22742f586530b36 0x12ce274803307d6)) (q (w 0x39ac06d8c5d0829 0x123c43883cf1e7a 0x33c4312840281b7 0x133c06d44038bd6) (w 0xfac25988170806 0xce01985eb108e 0x36e6478d4907cd 0xb421f5c1530995))) (q (q (w 0x18436d42d188ba 0x11760e9840380ce 0x22ea332c5e3118d 0x3dd42b749dd89a2) (w 0x29a62788461141b 0x133c2614b65917a 0x113c44144c3891e 0x2d645c04c8f88a2)) (q (w 0x2d925acc5d51182 0x11442268b59191e 0x128451f8dbc96b3 0x194c2b787a112da) (w 0x10ac2788461090e 0x3a3445e8f4f1172 0x2e3c44e4a3f96b2 0x23042438b810bd2)))) (q (q (q (w 0x28fc21585310822 0x286c5a683e496b3 0x227451688c696cb 0x2d6446085e90bc6) (w 0x22ea516c44f10e2 0x22f2516ca2d09d2 0x12cc45f4b599456 0x15bc45d85311292)) (q (w 0x118445e84870822 0x2324463842b09e2 0x2bd2259c817147e 0x113c22888bb129a) (w 0x2526259857d0b06 0x389445d8a571ab9 0x372c28885151172 0x205c259857d1292))) (q (q (w 0x12ce516842b089e 0x372c2718ca31175 0x15f4259842b089e 0x25265df88ba89c7) (w 0x138e25984e3089a 0x104429884c31175 0x10ac2718c51090e 0x12ce51f844f0966)) (q (w 0x160c7d884e50111 0x29a2227c4b3089e 0x113e22788bd145a 0x2302259c94d1285) (w 0x3894522444f889e 0x114422684b28987 0x138e5f7889c8967 0xcc47286cd090d))))))))) (q (q (q (q (q (q (q (q (w 0x104445c844f1176 0x2dea298c68b0816 0x205a472c35f1e46 0x28b6075811d0fa6) (w 0x2b745bd81f511c9 0x105451684b7077a 0x2c6c67b813101be 0x18342438489099a)) (q (w 0xcc67e88bf09de 0x1044227887109d2 0x1a2c32984910816 0x194c29888c91176) (w 0x3892298c8b91182 0x67c52184a3177e 0x239645d850b06ea 0x1544d382e31525))) (q (q (w 0x106c6cd867f1b96 0x277443881471946 0x293c1f183dd0a96 0x67c2618a430942) (w 0x22ec1ba850b11ca 0x2a8c45e40559182 0x1561ba850b00aa 0x1aaa261ccfd0111)) (q (w 0x214a330c6ad0cc2 0xcc4265425f84be 0x13c454b43318cfe 0x28b62a58b5e91cb) (w 0x138e40b88b509c5 0x1a1451fc0891181 0x156c6004a438d96 0x17ac4234a578c8a)))) (q (q (q (w 0x29a67d8858e908f 0x2774746854b01b2 0x2a42549c6cb1176 0x33ca500c5011402) (w 0x36a551c6cb0d0a 0x2a8c6e584c319fa 0x2a8e36586851176 0x20da500c5391401)) (q (w 0x189c3578a011d8a 0x22e45278a4319fa 0x22ec4388aa3099e 0x280654988bd0d96) (w 0x13c429c896f0ad5 0x28047a788b9147e 0x1a143658a93117a 0x1041ed496f917e))) (q (q (w 0xa22500c3f507f6 0x1ec5f4428983ce 0x166c2f68da6947f 0x1de46e683fc9487) (w 0x1ac01d88b50e2a 0xc240a683389527 0x2d6e08e8b5a9547 0x133c735816711c1)) (q (w 0x11c42f48a0c82cf 0x1e4278889d0fea 0x59e735816700fa 0x23242958b7b13f1) (w 0x14e42708f4f1b96 0x2c4454f8af907ba 0x359a470c4cf09e2 0x12dc1de84c707ae))))) (q (q (q (q (w 0x123c40d810d11c2 0x2386274805d099e 0x2d7e247804f098d 0x14e44f34be9899e) (w 0x11c426384c507ae 0x2fa447080790fea 0x13a402e84cf091e 0x279e76488bc91c3)) (q (w 0x59c4f348e191c2 0x14ec386416791c2 0x23244b788c691c3 0x15ac2b6850708de) (w 0x326c3fa8dd7106e 0x21c42cf88c107c6 0x22f467c84c702ce 0x133c2628539167e))) (q (q (w 0x1f5c4ba8147091e 0x3cf45c884ae82cf 0x1f5c4ba8167117e 0x14e459f88bd19f2) (w 0x123c26784c50aaa 0x13a43414167828e 0x4644e4416782ce 0x27260918f3892df)) (q (w 0x2eba4f3c51d1b95 0x3c7d641918322 0x2fa60988b1a975f 0x31462f7824504d5) (w 0x319a647c5191d3d 0xf3c5fe4c678d16 0x352617e843a99e7 0xb543718c891139)))) (q (q (q (w 0xe4c6dd4c899186 0x357630c83ab075a 0x10cc60784b9095d 0x231c64482450bde) (w 0x1b8c44e84610f4e 0x15b4231877d1aba 0x106429c87d712ea 0x186446184f5116a)) (q (w 0x33f434187d90ebe 0x214c274848f09e2 0x23042a588bd0abe 0x31c63658c709913) (w 0x322446487a7118e 0x14e42a58cfd117a 0x1ab431989b69913 0x21c41c7882906be))) (q (q (w 0x33f6464868509e2 0x137c3c78c23038d 0x17247d2826a9acf 0x2ebc3288c930b8e) (w 0x6bc0ee4c939b42 0x4c42658c9303ce 0x214c5fe80eb0fa6 0x359c6fa853d077a)) (q (w 0xb54555835f1052 0x18ec32c865d0c16 0x18444e8cfd0d92 0x1fd402e806f00ce) (w 0x11bc23a87a703a6 0x123c43888c3116a 0x10642038c8909e2 0x1c5c63888c70d0a)))))) (q (q (q (q (q (w 0x1f5c4ba87790fb2 0x232434187d50f92 0x22f42748167102e 0x21c44648e330d9a) (w 0x214a0d7cc8909e2 0x31407581e7038e 0xcc79e8d2117fa 0x183434988bf1052)) (q (w 0x1a3431d8ea30cb2 0x101c43886c50d8e 0x1f243ec87170816 0x227402e87a70faa) (w 0x1ac3fa809100de 0x1a0c644846f03a6 0x13c4274848f118e 0x141c41b8167102e))) (q (q (w 0xb6c57e4c93835e 0xeac7158e0f0d26 0x1e9c649838f1052 0x1f543af87c908de) (w 0x1b4c27a86830fb2 0x106446188b5117a 0x13a40d788c70d22 0x12c406b84ac95fb)) (q (w 0x133459f8d0b199e 0x231c57e84ad891e 0x29a257ec4f11912 0x322427884cd0d9e) (w 0x24402980c894d3 0x1fd417b84cb0906 0x3ba444e813100ba 0x272478e87d30ed6)))) (q (q (q (w 0x1c5c283883701d6 0x29a445e86830fb2 0x59c40b848f0816 0x324e64484e9035e) (w 0x292406482f71139 0x33f61eb804f00a6 0x33f4690c1550995 0x205c1fe87f5091e)) (q (w 0x33f664484e902ce 0x100c0b08c5b07ed 0x33f440d80d118b7 0x10a463d88bf0efe) (w 0xef41e483cb086a 0x1de44ba8c9317fa 0x1a0c3ec87d70e2e 0x2bf453488bd09ea))) (q (q (w 0x13a424788c3116a 0x102c20c8167102e 0x6be0d784f11912 0x1b4c2378d790d81) (w 0x164257ec8c7117a 0x183457e4c9383ea 0x230257ec691118e 0x32242478d2107c6)) (q (w 0x34862318c8a99fb 0x116405982d11c51 0xbdc51f80c903ce 0x29241fa889d08c2) (w 0x31444604a3f87ae 0x4c45fa889d05ee 0x1fd451f84cb18a3 0xdc01883fd005a))))) (q (q (q (q (w 0x123c5fe83bd07a6 0x1de43ec8717035e 0x59c40b86830fae 0x167c2788c8909d2) (w 0x28fe45e8cfd1392 0x1fd43ec871718a1 0x1a0c3eb877907fa 0x3a8c44e4c51902e)) (q (w 0xf5c22c8a490192 0x1fd423e8c510996 0xdc01883fd005a 0x2ff46e583bd07a6) (w 0x123c51f868b0d1a 0x1a0c3eb8779035e 0x32242748167102e 0x27242cf887109e2))) (q (q (w 0x38ca51fc8bd19fa 0x316c3bf4a498d96 0x206c1de80d118f6 0x22d44e48cf317fa) (w 0x1f6438b848f1186 0x1a0c3eb89750ef2 0x32242748167102e 0x2b2c1fa4c5189e2)) (q (w 0x32406284610352 0x26364c68daa9597 0x263404782f51595 0x372c34584ef031e) (w 0xf5c1ef804f00a6 0x2a4c3fa81550996 0x13d451f88bf18a2 0x1a0c3eb87790a06)))) (q (q (q (w 0x13a4247849d117a 0x59c40b819f035e 0x13c46448a491192 0x130c61543df90e2) (w 0x29a43678d0b0d16 0x6bc24783df099a 0x3a2c2c843df9912 0x1f6438b84cd17d2)) (q (w 0x59c40b8531185a 0x12741ef88c709e2 0xb3405944c39912 0x18ec01886c90192) (w 0x22fc57e8f7917fa 0x22d44e4887719e6 0x1f543e4819f1186 0x127429884dd0822))) (q (q (w 0x1743d3853d031a 0x1fd4037889d1d46 0x22f423781d300d6 0xf7c4638c2d0986) (w 0x24d4429887109d2 0x13bc0c78167102e 0xb3624784f11912 0x14c06481ab0199)) (q (w 0x3a8c16681550996 0x1ac03787f5113a 0x22f423781d300ba 0x13bc298818f0986) (w 0x30b4274848f093a 0xf7c4638167102e 0x63e43884f11912 0x322424781551a51))))))) (q (q (q (q (q (q (w 0xb3615c8d0e8357 0x21dc67988bf15fa 0x4c43e98bd301a2 0x67c24e88c3116a) (w 0x1f5c4ba87cf0f5a 0x137c21e87d50f92 0x74c03080670f4e 0xf7c4638c2d08de)) (q (w 0x6ac4e484e9091e 0x6bc0c78dcb117a 0x59c40b84f11912 0x343c34886d281a3) (w 0xf5c22b841d0d82 0x1e9c26f80d10996 0x127446188b5117a 0x1de40cf84e9091e))) (q (q (w 0xf7c4638c2d0fae 0x63c6e5843d1912 0x4c474540d1835e 0x133459f87d1016e) (w 0x123c0c78dcb01a2 0x30b43ec8717035e 0xf7c4638167102e 0x357205bc4f11912)) (q (w 0x28e43c786191c26 0x10f428184f50f4e 0x12b46e588c9117a 0x251405b868b0d0a) (w 0x30b43ec87cf0ebe 0x230c45a83df118e 0x2de0d784f11912 0x308c22e81330fa5)))) (q (q (q (w 0x184033877f0f1e 0x33a068c68303a6 0xe2415580c903aa 0x13bc30581931556) (w 0x121c429865905aa 0x14f422582811b96 0x1fd402e80d1087a 0x11bc3d3847503a6)) (q (w 0x29244ba87c9118e 0x23243eb87d50d0a 0x141c27b85050d06 0x123c46188b5117a) (w 0x21c42788c8909d2 0x205c05b8837035e 0x2dc7ca40d182ce 0x230205bc0d102ce))) (q (q (w 0x6bc05b8dcb15ea 0x2de06884cd091e 0x214a068c51113cd 0x22d436d813512d2) (w 0x12e4364418f8262 0x6ae2ec8d448327 0x7cc00481150125 0x42c11889fe8127)) (q (w 0x2a2a0d7c3411092 0xf420eac59b0bda 0x3d621efc031086a 0x251451c445d81f6) (w 0x17a434144ad8f9e 0x252c77285d08987 0x17ea298c5ef048a 0x8ec2e885d30b36))))) (q (q (q (q (w 0xfdc32b83d704b2 0x1bc2f3824f1b9e 0x96431d8db28bcf 0x10ea2fdc2e31a9a) (w 0x3dc41f4657972e 0x133440f4849903e 0x1d9c1c549e789a6 0x9414c85a31356)) (q (w 0xf9422a8c4e8533 0x4cc09a8a4c88ab 0xeb40b082dd0ecf 0x20a43ec875f0e2e) (w 0x1b6a4d5c5e90986 0x1b7a51cc133026a 0x13aa51fc3930722 0xb3c19e4a4d936e))) (q (q (w 0x2a4e124825d14d3 0x166c19e83511499 0x19dc13f80150602 0x293607184970926) (w 0xc041a8832b0641 0xc6473b85b886a3 0x242cd84eb1272 0x38c24b84930cee)) (q (w 0x38c1a88a4c81c7 0x28cc34040e381ba 0x542cd830101c6 0x20f2071c27f050a) (w 0x44c609428586ea 0x8c42db82ad064a 0xc042cd82490516 0x1a021a8c0e3002a)))) (q (q (q (w 0x374275c33d0d76 0xd442e6830101ae 0xab419240dd8b36 0xa2a1a8c2310b6e) (w 0x38c06e83511b46 0x376180859b002a 0x20fc47f887b094d 0x38e452881f11de)) (q (w 0xc94145849b1685 0xf9460986250822 0x129e00382350b6e 0xc9431b837d0515) (w 0x16dc60983cd06a2 0xedc11a84a70b72 0x172c12e82090496 0x374180859b0b9a))) (q (q (w 0x39c4f98e54894f 0x3114342864b136e 0x129c180859b1612 0x27bc58085b681cf) (w 0x1a0424d840b0c6e 0x374180859b1466 0x39e253863f01ce 0x166c1188c1306a1)) (q (w 0x39e07389ef8602 0x19345498d9d0b9d 0xc042cd80e70492 0xa0c6e140e7894e) (w 0x4a073c59f01ce 0x1a042488f3d1ad2 0xf9402b833d06ae 0x32c414583010b92)))))) (q (q (q (q (q (w 0x39c787859b17fe 0x8d43e544a78c82 0x1d0c1da4a4d8496 0x92c5268a938b72) (w 0x166c06e84a70b9e 0x2a4a253c0e71e1e 0x172c12583b7046a 0x3c3c06e859b0b9a)) (q (w 0x2c643e14a4d81ce 0x2a4c57ec2351597 0xd4425585b89603 0x1aec4db86810462) (w 0x92c2e78057067a 0x374180859b1602 0x129c52680e71e1e 0xedc6e840e7949a))) (q (q (w 0x3745498b01046a 0x69426143518b36 0x225a0d2c06f0bd2 0xd44104828317d6) (w 0x129e1f1891c86a3 0x341be86410c6d 0x11141e683250b6e 0x12ae2cd83b5006a)) (q (w 0x8d443b863f0f85 0xa2c37a84ab0b72 0x172c672824913de 0xd4406e83010b9e) (w 0x12ae2cd80e7094e 0x92473486a10c6d 0x1bd424a828b0d02 0x304c1e68325001a)))) (q (q (q (w 0xedc11a85b90b6e 0xd4406e830113de 0x12ac1ee859b094e 0x2b4468c40dd81ce) (w 0xd4406e800b040e 0x3762cd80e7094e 0x1f92073c283112d 0x43c30589331cf6)) (q (w 0x3a42dd868701d6 0xf7469a83d118c6 0xedc24b868111f6 0x3742f580e707c6) (w 0x26da1a8c59b0602 0x125c62244ab8c62 0xd4418e80e88c6f 0x1714551840b09da))) (q (q (w 0xf8c1db84970d02 0xc0406e85eb01ce 0x8c42dd431d8b36 0x5c255839f1466) (w 0x20ac0d283bd063a 0x125c1a0833d0d02 0x166c1db8aa3029a 0x17141eb80e70602)) (q (w 0x17b445883dd07c6 0xcf218ec0dd0bd6 0x12540064351947a 0x26dc43586310d02) (w 0x1c5c2dd8351073e 0x130c0d287d9077a 0xf5c07383010b36 0x1bc11a83dd0b8a))))) (q (q (q (q (w 0x17ac4588da91056 0x285a350c0dd0bda 0xf3465446f5892a 0x1a8418e47e5801a) (w 0x1a8611a87e4863b 0x1bd4350863710ed 0xf741f183010b36 0x33a41fc4637863a)) (q (w 0x21ae239887b0fcb 0x21ac40a8a890fc9 0x48401c47e588e6 0x534255833c90d7) (w 0x16ec014886b10ee 0xef4398825b041e 0xb8c34181a50fb2 0x1f943f987e910f6))) (q (q (w 0x1754180859b0106 0x17141f183d70bda 0x96e06e85eb01ce 0xcf44db82311d05) (w 0x39c180814d021e 0x20a23f2c0dd0bd6 0x30c169491d871e 0x24746128953017e)) (q (w 0x16ec1af8a6f086e 0xf34090886b064a 0x2443f283b7046a 0x1754180859b04b6) (w 0x17142e085eb01ce 0x2fe20583e301ba 0x1f4c3e787df1059 0x3902061c60b0d06)))) (q (q (q (w 0x30c0ae882d06ea 0x1a0c3ec871701d6 0xf342dd8e1d064a 0x12fc1db8681046a) (w 0xcd419e8131029a 0x39c2ea83010b36 0xf8c06e85c50bd6 0x30e18e8637017e)) (q (w 0x3742f580e70955 0xf342dd425b8186 0xb5420947df846a 0x664074831b0562) (w 0xe3c180832d0386 0xf7c55180e7136e 0xd5c4db82310b76 0x1f7c43b84970d02))) (q (q (w 0x1754180859b04b6 0x3742e285eb01ce 0x18dc05f840b07c6 0x16ea05fc0c3063a) (w 0x2a240b040c39a8e 0x3424a8a0a84b7 0x125c505801686af 0xd5c1db46378602)) (q (w 0xc042cd80bf0c6e 0xf8c06e85eb01ce 0x2a8c43b40bf87ba 0xc7405f8da90682) (w 0x2fe06e85c507c6 0x3a7474a431d91de 0xd5e1808da90682 0x18de07383011985)))))))) (q (q (q (q (q (q (w 0x4845ca80351541 0x18dc06b83b7046a 0xf942088c970d02 0x166c19a8b030672) (w 0x17ac07385c50602 0x1daa31bc0bf01ba 0x229440f87df80de 0x207a435c0eb0fcb)) (q (w 0x31a3f2c7e518ee 0x1b4c1ef802d03de 0xb4c36385bb010a 0x1f941c28a6f1a8e) (w 0x55c11a886b064a 0x101c64a80e7076e 0x15c1f2844d08b2 0xc641c280c282af))) (q (q (w 0x1f643988bd48187 0xc6634188a5103e 0x17b42ea88a505c6 0xc940618e1c923b) (w 0x35c1e8891d041e 0x325c34081570012 0x15c1f284070822 0x1754180859b065a)) (q (w 0x17141ab85c10bda 0x2fc06e85eb01ce 0x21aa061c31d0c6e 0x17b42e28357017e) (w 0x3742f580e70baa 0x22940d2881e82af 0xc941c089b68c6f 0x17b42ea87e502ae)))) (q (q (q (w 0x2fc2f580e706ae 0x1714061833d063a 0x2472061c30101ba 0x17141ab80c3041e) (w 0x2fc06e85eb01ce 0x3742f580bf1212 0x15c0a483b6817f 0x8d41188397067a)) (q (w 0x17ac48440c38602 0x26c769415781ba 0xc7636b81628137 0x182c3c08a190cb5) (w 0x11941c585bb0ec6 0x2f541a6820f004a 0x1cc43bc87c915ce 0x1a0c3ec87d70faa))) (q (q (w 0x207c31b82e3077a 0x17542cd859f114a 0x2fc24e83d70bda 0x17ac07385c506ae) (w 0x32012c15701ba 0x33cc56984e5086e 0x14ac061819882af 0xf2425584b50b76)) (q (w 0xd6419e8d3509da 0x55c1db814d0dce 0xf7424789a50d02 0x171405f802507c6) (w 0x17ac07383010b36 0x157c0cc402581ba 0x123c1e484b50a56 0x156c00b40bf89da))))) (q (q (q (q (w 0xd6426584ed017e 0x1a04012814d0dce 0x2fe2cd8301091e 0x351a061c8770f85) (w 0x2b4c192869f086e 0x174a0abccf3046a 0x55412584cb0d72 0x55e093815686af)) (q (w 0x55c0618113017d 0x166c247868106ae 0x9406e85eb0602 0x8c41c18324817f) (w 0x17dc1248a688187 0x17ac07383010516 0x2f920abc02501ba 0x33c48483579d8e))) (q (q (w 0x12ae36985830b0e 0xd5c4588acd1011 0x33c34187d90ebe 0x12ac7d185890b1a) (w 0x19242b086c70da6 0x16ec0cc8f3d0742 0xe0415082ab0102 0xc941a0835f055a)) (q (w 0x55c1188a830186 0xc04373835909da 0x3742f685eb0baa 0x44c0078009017e) (w 0x96a0ccc59b157e 0x207c12dcd830e2e 0xa2c59c85f686af 0x2644541835986aa)))) (q (q (q (w 0x3742f580e70602 0x166c55f8113004a 0xcbc0738b4e8957 0x3742f58199004a) (w 0x12ac2cd8abf06aa 0x7ec2c28d4289cb 0x32406283c908a2 0xe0415082ab1c3a)) (q (w 0x37c55f849309ca 0x174c16880090102 0x942cd84ab065e 0x4e40a48357001e) (w 0x17b405f81990262 0x26a06fc0dd0baa 0x160428e85210afa 0x8c444c84b509b2))) (q (q (w 0xd5c06f83250b62 0x2fc2f585d50602 0x4e404081310926 0x37400785ed0332) (w 0x2d3a04dc1130012 0x1a2c7a340df8d1a 0x2b4c1da824b0ba6 0xc941c082ad1c3a)) (q (w 0x39c180859b0462 0x26c01280dd0bd6 0x17ac07380de8333 0xc04340802501ba) (w 0x2bf419240df8b36 0x170c12585f706aa 0x3742f5819901be 0xc04340809b004a)))))) (q (q (q (q (q (w 0x2bc42fb40df8b36 0x3742f5802501ce 0x2a0c1ac83208333 0xc042cd868101be) (w 0x9406e85eb01ce 0xaae29486ac81bf 0xeb448482e31149 0xd7c34187d90ebe)) (q (w 0x3e6a1abc20f064a 0x1cc448488a505c6 0xd5c40f86830fb2 0x17ac2f685d50602) (w 0x33aa05fc0bf01ba 0x50c05f43578462 0xc0412589b7067a 0xd5c06e85eb01ce))) (q (q (w 0x20aa1acc59b0792 0x2fa255c8150c0a 0x37c1ac83b91b52 0x26c06e85eb01ce) (w 0x3d8418d835c817f 0xc0434689b7066a 0x92c5a7824b01ce 0x2fc09381250812)) (q (w 0x9406e85eb01ce 0xf241ab840b0136 0x3a5c00940bf8b36 0x9412585d30c92) (w 0x37e2cd8301017e 0x66218dc1431661 0x37a4192862f06fa 0x2b2c093823515a6)))) (q (q (q (w 0xc042cd80bf01be 0x26e04d80dd0bd6 0x2fe0a38a471055 0xd45ca82ad0b75) (w 0x24e45658af3046a 0x166c07580bf1662 0x17ac2f688b10602 0x55459840bf81ba)) (q (w 0xc0405f8b371596 0xc9205fc0dd0bd6 0xe3c4db82311c4e 0x17540738301067a) (w 0x304206fc0dd0bd6 0x1c7442586df0a16 0x6c192860914de 0x2b2c107828f05ae))) (q (q (w 0x924125825715ca 0x39c180830d0476 0x37a0ccc06f1256 0x167c0cc8351065a) (w 0x1cc438b85d50602 0x130c3e789450fb2 0x20ac037809b11f6 0x17ac2f688b10682)) (q (w 0x20ac03787a501ba 0x242449980bf0682 0x22c426187d90e2e 0x2fe06e85eb0bda) (w 0x132c0d7854b09b5 0x37e0a6849715f2 0x3742f58909017e 0x136a05fc09b004a))))) (q (q (q (q (w 0x66624b8af916fa 0x174c19e82cf14dd 0x83c11d883f064a 0x207c18c8ae713ca) (w 0xb8c18081991216 0x30b43ec87310ebe 0xa3e5fa881e8333 0x1c5c0cc8131029a)) (q (w 0x6ba0cccc2d0fb2 0x17542cd81990272 0x3742f580e70bda 0x66605f809b004a) (w 0x36a41a0831b1595 0xc6606e85eb0602 0xa3e0988155051d 0x2b2c11a8ba90649))) (q (q (w 0x1c5c3af8301051e 0x2fc2f58c2d0fb2 0xa3e0cc831901ba 0x20b4406850b1c0d) (w 0x8ec1248ae714de 0xd7c1d3838f067a 0x39c180859b064a 0x251417180dd0bd6)) (q (w 0x95411d8e8e8637 0x1754180820f0462 0xd4606e85eb01ce 0xd661bd838102ad) (w 0xc6414783510635 0x1f3c3af87310332 0x2fc1718c2d0fb2 0xa3e1ac83248333)))) (q (q (q (w 0x37e04d802501bd 0xc6e1808a83129d 0x2594361854b0da5 0x26dc346833d0b86) (w 0x17ac073830102ae 0x3bdc574435181ba 0x3742f68359106a 0xc94118835086b3)) (q (w 0xc64459830106b2 0x3742f688a501be 0xeb47a183a886b3 0x5845e3835f0806) (w 0x2b2c4288235064a 0xd64098815502a6 0x25b406f8319102a 0x1f643e7875f0e2e))) (w 0x66444f88a5185a 0x2fc2f5830104ee 0x6fc0dd0bda 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,548888),(2,1026920227352682521),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,812186592599971418776158175302),(18,127008962568373),(19,207993875794555024665588318212),(20,138554573168781),(21,65288783476258500376731781),(25,8523427204580276338740),(42,6641390878616971542557),(52,1261030437329993745),(65,92369178460297),(66,131953274978448),(67,8117414157133615890445),(68,1153058959735447774),(73,8301958157964865118341),(76,194069506990109),(77,127008962683061),(85,67103020796430335752716423),(91,968391029953372212),(94,119861130412236),(95,1135034115059785840),(97,9335083925129450070164),(104,8302030245798761365556),(108,1139534415682822360),(109,8486502193434690511054),(110,127558852845749),(111,9298199470569765896277),(112,72846304058987637320040653),(113,554661822953375923578011254852),(114,9445872500154973249620),(115,1966243),(116,118207835963539),(120,14942245541958624911366),(130,517249969199435356758772348388945642438660),(132,8264848494286016135264),(158,65287861030954679141466247),(165,69823657410009289765150852),(171,8523427188635210186902),(175,1697870804890583048),(179,968391029953863732),(185,1878069770869022805),(198,9224371956933029240979),(199,8052572228991956614139932133441540),(200,7932942222692631871635),(201,9224444012877531635902),(202,139102651064483),(210,38487470710809),(211,85838345315539249942134796),(213,1657386792662114321),(215,1031423830739042451),(219,623988277361513036796581281932),(220,626464157218677831915835392145),(225,97867676246166),(227,10330604557878645956628),(230,10551960982613777358867),(231,9298285040065083850942),(232,10551960975468025602070),(233,933473892937211103989964414984),(234,1139537714687090857),(235,2150158270771006118226982751887364),(237,57429843203460139597349006),(256,186922681524277),(257,139104396042430),(258,1085491220020134095),(265,10920940921525658525704),(267,4219251282054889266484086431613062),(268,1387164214124453908),(269,1387164214124249093),(270,10773132750418941878276),(271,10773348923201055662084),(272,10773348927599370608644),(283,810742502202318980),(284,1026915284316102788),(286,161631296610310),(294,1035923583082487942),(301,756683909214969878),(302,1071984270167023791),(303,4361163777002981773012769679245342),(305,14647097636781151133702),(315,107),(316,3910993502291873857566),(320,13577312602189103489072),(321,1335409),(322,954848891298807869),(323,16980385951),(324,67103315863271821324558481),(325,102266259734690),(327,571997515831541710110667751572),(328,517249969057446105599272303691146228449284),(332,4132561611055247695909),(341,9335178530960543686844),(346,89464348029142593092001817),(348,13135667104731418599501),(358,32522336530565199693055217815095060357337705889820),(360,131402243891334),(364,175925014814737),(370,61151141169389175156961632587841085457),(375,8892168410377017901201),(380,139103322169534),(381,1013428127954018461),(382,131956429430928),(383,76473450434678256271859860),(385,6678505075586893078685),(386,1711436584656183373),(395,1441321209106374676),(396,1040457420151922834),(397,828761848111349908),(398,53802733505002410699030536),(408,999917328065257639),(418,2515298597341762042045660530229276),(422,12101532530699875459097),(424,76170850062926216135278742),(425,896320791397974151),(427,8449626711987857039533),(429,98967322140813),(436,1711436584052023325),(440,175924880678941),(444,564567156693471044646867304605),(447,1139514621251829917),(453,11953940565911451246596),(454,118209446723743),(458,1432179320012808222),(459,105014904504479),(461,8191196629828961018006),(462,1040429382202810518),(471,80273342496835),(472,103366241099924),(473,1777731),(474,887298196832829572),(475,896305396087570564),(476,950348591616016516),(477,124804368744580),(479,1085498367181308063),(482,12101532542244747419653),(483,11953940565911115702276),(488,116561924366468),(489,125358017388676),(490,125358554259588),(493,179225630400518),(495,14228693133),(498,117661570228358),(499,126457663250566),(501,999917328870719647),(510,12101532540045589946385),(511,1153054010859184318),(512,238045945315336),(513,1787965337627672585),(514,15053020595190753755202),(516,923326993851793540),(518,132506655137951),(519,932334193106534532),(521,6979829808),(522,986377388634980484),(523,119860593524899),(525,1013430327178879126),(526,1477237858623922246),(546,108312969494662),(551,121510062096436),(553,7637744768020833730696),(554,1126017567943016582),(557,1076479072627450006),(558,14499438108649850052614),(570,911230263721344433026392399889),(571,2271892347914856037619194541916176),(581,1711436583582441549),(582,7564052382712339865754),(588,711649014467035166),(589,981902380739747986),(595,1044962122311327879),(596,14942159953224739758086),(597,911196410662007376466395594776),(598,207266331369517),(601,9445732883618252595407),(609,3080233),(625,983009022641549517153559281695),(627,995397782834733202),(628,968391029953470516),(629,8818561596209619058838),(637,13577312605487772336169),(646,139103321890973),(664,8892402627247877898409),(672,1576312102623756318),(680,68009715161141307633746065),(716,77380144799410672119685280),(718,15436906723),(726,71335183677961894102368397),(727,968389381894430870),(729,8523364128893101547655),(735,15053034108739421585474),(739,619042261483807790925434208406),(755,54504352014707390149655910084514226201),(762,89471357805394803795492870),(765,61150491971345420812094143837891797000),(766,549707644132933932576710770832),(769,9297974255951700525086),(771,8191322758105713942663),(777,1711436585461522509),(779,1603350193800781901),(780,175930249535519),(781,13429734148748914294828),(782,139104395632813),(783,307042076882518952194490089516),(794,1711436583985127484),(796,1135037413527748780),(798,201218077605934),(808,1080995317645164718),(811,4787215711312213236697871265726632),(816,9335178533711067709628),(817,9445872500154771898583),(818,131953475788852),(819,468400752277372953),(839,124259512541371),(846,1603411766451937316),(848,76473007717344430653874309),(849,636377653311096785366848798888),(850,76473007717346079250292900),(874,1751936540138848260),(876,1769950938648330244),(877,1787965337157812228),(878,68725651185684),(879,1751958533056086060),(880,1823994134176776196),(881,1819512527466668073),(882,1842008532686258180),(884,229252201357332),(885,231453372358724),(886,563000536660877337),(887,3547445),(890,1139534965237276850),(891,3186959),(892,3350799),(893,3481873),(894,3547409),(895,36558191984228425040572666752892289157),(896,11807069267783719944254),(897,3318037),(898,3350805),(899,139104395968702),(901,152464114477134587713712420648475194359824),(902,262470492037476332793191841836),(904,1387141674136117293),(905,9445813951710079991958),(906,3514649),(907,3547417),(908,3547421),(909,3547423),(911,3219749),(912,3252517),(914,1026940575633997924),(916,3910993494594822594566),(918,186923151433795),(919,31433842382078812268707848),(920,3547433),(921,1769972931565568044),(922,14352044320389790793794),(923,1783483730447679532),(924,14499618272979467206722),(925,1819512527466643500),(926,1842030525603495980),(928,3350833),(929,8560320698775009263749),(930,68725651185700),(931,9445872508950931800237),(933,8486430124843791220886),(934,307041168527758110209454997532),(935,207266331320373),(937,1139532216055480348),(938,13577312604388730732561),(940,2629745),(943,3547457),(944,3187015),(946,3252549),(947,262463237929012188375112933380),(949,57176282529800),(951,3252551),(953,8744698052668835012676),(954,508966136084504593),(955,128452537766644901264826376),(956,3514697),(957,6789212564924643311646),(958,14942340130748496445506),(959,14610298737421724516418),(960,3187055),(961,76473782476093025332609186),(962,3318111),(963,175934679261237),(964,229254349103124),(965,563009333223923780),(966,196277657444437),(967,32040039506528530462162974),(970,208915598762037),(971,2531432),(972,80273342496875),(974,756685010740740136),(975,1026900988382969956),(979,7584096350),(980,954843394345042004),(982,3416421),(983,1896074823731028053),(984,9335137996365679403184),(985,139104395993295),(986,1391669466240679972),(989,3837377681477190844452),(991,1134987379439861884),(994,4095654608808867905580),(995,15436415081),(996,3481969),(997,117657543164036),(998,126453636186244),(1000,1013431976379195590),(1001,57176282546196),(1005,684627416702812184),(1006,1008886589873487968),(1007,57177356312596),(1008,3416373),(1013,725163654659670032),(1015,1130504673687732372),(1016,657604719426961424),(1019,68010121088617062100770900),(1020,1139500321626857493),(1026,57178631512081),(1027,1008859096579031064),(1032,1878069770868924493),(1036,76473413554725100480798930),(1037,810728206269186100),(1044,6979829820),(1048,12101519022650443505689),(1049,13134644792564009181269),(1052,548905),(1053,500916249433740747871160036878566971506754),(1059,1085494519158989007),(1060,963856092365234197),(1066,175930249560117),(1067,12349366422),(1073,138551283908638),(1074,68726456565813),(1079,68727060791341),(1081,277318820447446740839849852944),(1082,1031448572636463213),(1083,968354193227153521),(1084,940903649198873077202123989084),(1085,83572547723273),(1087,5192923328738667914020240177209492),(1089,139104194666718),(1091,8892344075504718184593),(1092,12987070831177568526416),(1093,1153060607526084765),(1095,1153060606586691772),(1096,186931808608341),(1097,139100368904345),(1098,121510263562405),(1104,1387164214594281513),(1111,99516943638678),(1115,138548934582325),(1122,208915598770235),(1126,1878056573977665577),(1128,1445714860993978404),(1130,887298197302730884),(1132,77380144857964065217847501),(1134,72844459150362295791755409),(1135,972894630654484501),(1136,17614238573113873849913672600012554271),(1137,140754468700333),(1138,193529013575777),(1140,633901773527669425848832401556),(1142,4612194980717128024093),(1148,202326246514729),(1155,3910970977696532979718),(1161,1080948030725062686),(1165,13577880060690088460329),(1166,70428452419756175852970020),(1169,968378385436033177),(1170,1878056575655387177),(1174,10920940892388331790341),(1176,1135008823070654488),(1178,120410818732189),(1179,828761848849604741),(1180,104465954152598),(1181,6383316631413488566420),(1182,563009333559468052),(1183,108313439240333),(1184,1387155418501259289),(1185,972895731106570438),(1186,3416445),(1187,77380587593326032837787810),(1188,1013418779890360372),(1189,1071984270166614182),(1190,140753462083795),(1191,828760199515095190),(1192,584377824763664348869828092066),(1193,544759509646406076895413289100),(1194,1130524467246309524),(1195,59152755433118627762520994345885483044),(1196,140754468831452),(1197,169328347684889),(1198,119858781192347),(1199,8744567407048492089396),(1200,8302025742199402438809),(1201,4612194984565083021341),(1202,15973728443),(1203,1139534412461129885),(1204,101166211129494),(1205,1153043562746863769),(1206,3416405),(1207,68010047306115776165101704),(1208,9335137996365948010692),(1209,127008962560169),(1210,3514721),(1211,436900847075950640),(1212,34088887427108),(1213,3449173),(1214,140754468831420),(1215,1085491219684073617),(1216,69823657410009289765077124),(1217,9334908288592877338778),(1218,534854480019500388186961190964),(1219,1335449),(1220,972895730300870806),(1221,9445872508951536042172),(1222,9224457526423246438562),(1223,968375086901174407),(1225,7047471480609208246420),(1226,1044962122311327951),(1227,6003850754157854623380473691291652),(1228,1387137825308483604),(1229,1044928033289609351),(1230,1711543788650594349),(1231,21476401200),(1232,6789217068525815013509),(1233,9335025395928627650713),(1234,7859209291242790887558),(1235,101715093651496),(1236,105015844151461),(1237,262463237818318213133973389316),(1238,9445872508949925167261),(1239,130856783405215),(1240,454910295165706260),(1241,1071984270166769833),(1242,59847953106111429574983815),(1243,12819202210),(1244,229253879201812),(1245,32988905996324),(1246,3514709),(1247,725163659088871452),(1248,1153060607593250925),(1249,3449209),(1250,2629736),(1251,71335183677961894102401192),(1252,7859123709654858776628),(1253,116010826121366),(1254,968382232652865668),(1255,139103322153148),(1256,9445872513899069612189),(1257,68725181423645),(1258,563003283292266521),(1259,626473226191728006767756697757),(1260,14020088508101866258492),(1261,1711436584387575837),(1262,1013429225250824244),(1263,68725986803741),(1264,954842291477291049),(1265,3837202016899514548232),(1266,175930249445405),(1267,123709622493208),(1268,140754468847838),(1269,120410953269398),(1270,1085495069049110694),(1272,623994323909329235072704127109),(1273,1139514621721690274),(1274,103366241058964),(1275,229256563753020),(1276,563003286044246076),(1277,563003285909930044),(1278,4503234731298638596562915014361230),(1279,101167217803412),(1280,12102532343011962634308),(1281,1139531116677685405),(1282,9335097462319832735908),(1283,1531292598890307652),(1284,13134550210373489172521),(1286,57181114957904),(1287,229254349103172),(1288,137454121795771),(1289,89464348029142593159110694),(1290,828756900778885270),(1293,132506655170758),(1294,563005484933226556),(1295,208924121587765),(1296,1387177410411536409),(1297,563003285439946777),(1298,169333179719700),(1299,34088887427092),(1300,1531274456545533977),(1301,193521630584924),(1302,9335133491666540486862),(1303,57178161709076),(1304,9445818464106941382829),(1305,138000387637410),(1306,68726725001276),(1307,68726724927536),(1308,14647012049144898576388),(1309,563012082606710825),(1310,153941761531912),(1311,1751958533391613983),(1312,810733700538114069),(1313,1040457422433755271),(1314,563000536660934676),(1316,1139543211775852706),(1317,208923115102300),(1319,1026919676791791668),(1320,8892402627794478932049),(1321,153941761531924),(1322,1711436584387780685),(1323,139104395911375),(1324,77379554476576516559511712),(1325,1387177408666705956),(1326,103366442524836),(1327,810727104274112564),(1328,70126220951326327857029282),(1329,12101573072442370629657),(1330,65894058146370255682830449),(1331,1044961022799282245),(1333,12101573076292473503812),(1334,137454927200319),(1335,851279847053607069),(1336,16107995241),(1337,8855193813449732988937),(1338,1783483730783207455),(1339,12101573074642400837702),(1340,1387212600152334356),(1341,119697677108564914904727598),(1342,186923755413524),(1343,8560320698774472466596),(1344,756695457309204614),(1345,828761849185280148),(1346,71333560125763489279221905),(1347,66497856775238581711151237),(1348,92368640614409),(1349,9335097462319832473769),(1350,186930197864468),(1351,193528878473313),(1352,1585320401457291293),(1354,1126026915335233695),(1355,193529012559964),(1356,508939744919584785),(1357,140754468847806),(1358,1657456611449176112),(1359,122060220833945),(1361,118209849376915),(1362,208915598770229),(1363,137454927200415),(1364,1261037035473543173),(1365,139104060407996),(1366,66498779238544706425299091),(1367,8781695141208057888974),(1368,62870636653085369849487502),(1369,105007387418644),(1370,270245116378267668),(1371,1261037034399776787),(1372,8449599696438547423365),(1373,990909030104334357),(1374,10920927384338228887577),(1376,117108659953811),(1377,113260906021007),(1378,4868332964280174423327107244474504),(1379,594278926303732231058777817224),(1380,186926976696405),(1381,131951194325124),(1382,175925887311889),(1383,111225787599531549271654441),(1386,175930249486384),(1387,1261030437330010132),(1388,972895731307806868),(1389,1711436585461653564),(1390,4612172464368527114300),(1391,175929444237329),(1392,9445818464106941358256),(1393,113260906135695),(1394,10920940892388331929625),(1395,10920981424784978264089),(1396,1531292598487195668),(1397,72845455265533977341075592),(1398,1044962122512515238),(1399,66497856833787026402869393),(1402,8523409190731657134287),(1403,1013430327178879174),(1404,118761685827731),(1405,1153058958661370015),(1407,562996686692261913),(1409,109413756452999),(1410,846777897162416149),(1411,567044850418962585529831628948),(1413,569517707998579925212902785177),(1414,12544812889799286751252),(1415,77380144799411771631329440),(1416,1035946126090641542),(1417,77380144799408473029337248),(1418,107598382910851809831845897),(1419,8892402629996791070865),(1420,80273342496881),(1421,1013431976379195542),(1422,9445872513900143747260),(1423,1044962122310688903),(1424,76473265944715673285705885),(1425,1071983720276738214),(1426,1477242804748230673),(1427,5192923331761425220963724154306720),(1428,1013428677844189334),(1429,1031448572636569773),(1430,1085497268072390693),(1431,131956697014313),(1432,1040432680938946695),(1433,549697367230418014353709252753),(1434,14020088505352013185053),(1437,1153060605177249967),(1438,99517547618454),(1439,1013428677844287638),(1440,131951059410985),(1442,828761848782536854),(1443,72846082459336082153635976),(1444,75566055012632637669105814),(1445,9445872480361213501602),(1446,132506655170695),(1447,69823804902881143901438114),(1448,9335065929974743187604),(1449,153941761663001),(1450,1878069769794920477),(1451,140753461821619),(1452,12987516733171685883956),(1453,7969952822022145908869),(1454,972895731106103367),(1455,7969961830870466764935),(1456,9445818455308029493410),(1457,138553901416509),(1458,1085494519158980814),(1459,1842030525804879918),(1460,12148007065),(1461,1130533264211607716),(1462,9335137987016877424799),(1463,1135032458745126981),(1464,125355601207437),(1465,12544348980005004877844),(1466,125354929627166),(1467,125358553505876),(1468,1080989269122424916),(1469,98966516506685),(1470,1013428127752831126),(1471,77380144799411770892746909),(1472,125356406022196),(1473,138553766936681),(1474,1085494516138713224),(1475,1085494515803168934),(1476,1878069771674361916),(1477,1139534415213011140),(1478,132506655146153),(1479,132506655170729),(1480,193528878342238),(1481,972894631259168916),(1482,846777897163571333),(1484,12101573076292473487368),(1485,140754468716734),(1486,123314603042287727034376258),(1487,1261030437598470149),(1488,1585320401323122719),(1489,307042983687519092713074475052),(1490,7464798320405253933127126865420336),(1491,175929444237353),(1492,175934544945193),(1493,14966202465),(1494,12752191651),(1495,810733705035423879),(1496,968373436358566035),(1497,229254953140309),(1498,2435105338364073656324),(1499,57181383393365),(1500,1139534415213011077),(1501,3448945),(1502,8191327264456402321558),(1503,123709488152729),(1504,1531277205727518788),(1505,1153060607257723039),(1506,1585320401255964703),(1507,1261054626988498963),(1508,1080994217999442092),(1509,846776247694557221),(1510,89464348029139843910148101),(1511,309517049934616048952525709337),(1512,8449622214436684669076),(1513,207993875794555023565875363844),(1514,10920940892388331913241),(1515,59153161093694333277679636634717765660),(1516,8117540287063797440669),(1517,1153060609606656188),(1518,999917878962077875),(1519,193529012559952),(1520,1153058959735447742),(1521,25300533296),(1522,6979813424),(1523,7583793193),(1525,132506655170726),(1526,1585329197751640141),(1527,119996218156275477900419097),(1528,1013429776952729733),(1529,117108928127037),(1530,153934379556886),(1531,13135216812939207835715),(1532,1585335794821406800),(1533,208924121587772),(1534,990910129817288852),(1536,139104396099806),(1537,76170185763930494244798588),(1538,3088713),(1539,9482707448654196359358),(1540,208915598762076),(1541,1135025313731870844),(1542,57179973910536),(1543,1085495069048881318),(1544,208915598639163),(1546,1261054627659587589),(1547,67103352950414751847989380),(1548,1022438075987951764),(1549,8117535783463230546077),(1550,3088665),(1551,1135029716073283614),(1552,8892375605650248040624),(1553,168797668150216573936684183442075429158916),(1554,968378385436033183),(1555,130857119236286),(1556,1139534415212978383),(1557,8486515704233505497222),(1558,3080305),(1559,67103316020913201512439958),(1560,72845418376549429549342860),(1561,139104395952316),(1562,626470504595802700874704461969),(1563,75566645376010738036424871),(1564,77379554490089513994657937),(1565,1139543211775533218),(1566,999917329072046230),(1567,981897982155882520),(1568,31435650284589178228449288),(1569,4624924244112600478662396315099268),(1570,139103389237426),(1571,68916889267328125742186644),(1572,1004420928631373854),(1573,122609975451678),(1574,118209849475231),(1577,1585335794821480533),(1578,1585335794821480477),(1579,1139537714419056815),(1580,1130504673687797908),(1582,8523368657784918950023),(1583,1878069770600489028),(1584,959366236432547868),(1586,193520556818509),(1587,9445813956108596502734),(1588,8855509139100794634438),(1589,55617266225352479594938429),(1590,118209849499807),(1591,66498484090639526938181777),(1592,139104395894989),(1593,72845455265533977341075596),(1594,64382089111547529435299997),(1596,53198639737299335484866695),(1597,12987985065750416711748),(1598,186931204554819),(1599,130307430326404),(1600,2150175605558518084890695901233196),(1601,139103389237429),(1602,16108011625),(1603,7674638256168252850309),(1605,1585320400517718047),(1606,1139514621721649314),(1607,66196547657539709675143308),(1608,881501563393400291938766487556),(1609,68010268698602297355378833),(1610,14966907031),(1612,3088737),(1613,193520556818449),(1614,9445872513900143747292),(1615,12101532542245754421256),(1616,114856513184054455839531061),(1617,999917878962176153),(1618,1153060608801079458),(1619,131404995559591),(1621,50780529785106249844572200),(1622,7969822190145161560199),(1623,62870636653085369849487496),(1625,131952670482472),(1626,6198813158030546354216),(1627,1062977070912282788),(1628,55616491367525793297211525),(1629,972895731307823254),(1630,6678478045741919027240),(1631,10810269458237556883522),(1632,9445732866023583219874),(1634,12101573076290526978065),(1635,1013427027301343385),(1636,1441220604396478512),(1637,972895731307823239),(1638,1531276106215890964),(1639,990910679573217413),(1640,1531292599292960835),(1641,1261037034668236822),(1642,55617081735402543207481477),(1643,812157582365157721746906185753),(1644,76473413523137769741950997),(1645,64381498707634834069553192),(1646,76473450434700800018325649),(1647,169330495365149),(1648,8560068465856640852101),(1649,1013431976379072665),(1651,1040455772629680294),(1654,1153054009651085471),(1655,9335178530960543547549),(1656,1085497268072390852),(1657,8449599695888791535749),(1658,9445872513900143550557),(1659,8302021240249378291847),(1660,972895731106570390),(1661,972894631594926228),(1663,237502900961340),(1664,1040450275608510671),(1665,77380144857964063606808745),(1666,1873566170973192277),(1667,175926021529617),(1668,77380144799410672119259281),(1669,999917878962176135),(1670,1080994217999245484),(1671,2515281262251981731506388558430236),(1672,8191327264457945718919),(1673,1950127363832848409),(1674,72846340682231216505757705),(1675,9335137996365948010660),(1677,972895731106242695),(1678,1531292599561445461),(1679,153933305790481),(1680,193520556695583),(1681,2695281),(1682,7584096323),(1683,169328347684884),(1685,1139528917520195737),(1686,810739199908806708),(1687,4462669916623847844076646281920657),(1688,8781695141205238923414),(1689,116561924366501),(1691,9445746396616225120464),(1692,990910679572709523),(1693,77380144857966262831538351),(1694,130857387729065),(1695,1040457421158686884),(1696,193520556802065),(1698,1657386792662138897),(1700,594282553745472044725884289164),(1701,68725987065885),(1702,13577312605488242360361),(1703,13577880060690558484521),(1704,1711436585126035509),(1705,128108541542441),(1706,9445818460806795878576),(1707,1040435979876712617),(1708,69521425955105635693084806),(1709,1013431426018992285),(1710,6490680590218210865775342847918111),(1711,120411020517526),(1712,1657456611449176161),(1713,8560329705974331129990),(1714,229254953082900),(1717,126457663250599),(1718,101167217819798),(1719,1062977070777532485),(1720,139104396026076),(1721,972895731106496665),(1722,1026938374059368485),(1723,65894242622850078675615876),(1725,1134986279256858705),(1726,1603338648727232548),(1727,75566055071195379098886291),(1728,8892402627796626940069),(1730,13577312605488242499632),(1731,1333122667058069521),(1732,139104060448988),(1733,139104060448981),(1734,7859141737249454194841),(1735,1153060607592603709),(1736,1008926177124515936),(1737,122060287959187),(1738,1153060608667254963),(1739,1130524467044843668),(1740,8744747577974843482260),(1741,549710667369995814319500083332),(1743,130857387475107),(1745,127558852845743),(1746,103366241099940),(1748,125906229338245),(1749,1126030763625906338),(1750,8117526774614708363397),(1751,1139543212379906212),(1752,626467786025566774630070681732),(1754,139104396026044),(1755,89464348029142593159110664),(1756,1071984270166999175),(1759,968375086901149849),(1760,7969822190145161552008),(1761,10939662436),(1762,137454121795765),(1763,309519165997544756919495245870),(1764,65289853400915678338285701),(1765,981897982156111924),(1768,1085495069049110726),(1769,1126030763625349168),(1770,21476401329),(1772,1135026966690889852),(1773,1711436585126027349),(1774,126458468614348),(1775,130870057134768111030018056),(1776,1085494517078237350),(1777,1878047777884643353),(1778,126457663250575),(1779,39216871107069651019518920144064970920),(1781,277331515939669825596911108140),(1782,12102005474083972915225),(1783,1697925785773842473),(1784,262463237744567271133242507268),(1785,12987985065750416695304),(1786,1477237858758156356),(1787,13577312604388730732585),(1788,1441214007326769193),(1790,1711436585125765173),(1791,101167217795220),(1792,1711436585126060123),(1793,9298285045013825716414),(1794,11363685297294435385397),(1796,13429788191944442781740),(1797,111225344864159682288812109),(1798,1585320400853270605),(1800,13577312605488242360365),(1801,2292174755704676234238832587186220),(1802,2292174755704676234238832788545585),(1803,1085493417432424617),(1804,11843877110563008741424),(1805,981897982156013608),(1807,756690507694317608),(1808,8264952076524132671509),(1809,8855247886883912065045),(1810,810733705034899477),(1814,107599010140684363212816420),(1815,53199193144132843315757192),(1816,9445872513898734149794),(1817,1153060607727730850),(1818,1139534415682830498),(1819,2150158270771006118244576347389983),(1820,1085469776657326242),(1821,125906699329705),(1822,981897982155915292),(1823,1153045212417122463),(1824,6678405983748827086872),(1825,810746348211044404),(1826,141302344679536),(1827,9335178522163913654445),(1828,1657456062096015377),(1829,1335320),(1830,139104396042409),(1831,127005741097110),(1832,12101532533448654258181),(1835,9334881263145949888674),(1836,15089819494548301324294),(1837,574474002144125892829205790855),(1838,77380144799411771899764896),(1839,549697972062271710891632468118),(1840,93098061459254595310223364),(1841,105016045478050),(1842,467996952005378106702003716232),(1843,8264843990133075779605),(1845,7932910683750807928884),(1846,139104060448956),(1847,9335178533710396661980),(1848,9335137994716478873769),(1849,77380587539285585618550941),(1850,139104194666686),(1852,55617266207344130883035289),(1854,1013431426018943123),(1855,13577312604388730724400),(1856,1531270603892400133),(1858,9335128966624020021405),(1859,139103724904655),(1860,633901772937351095292698001564),(1861,693314430718719309225184665622),(1864,4612194982366664106044),(1865,619042563678369192688057835670),(1866,7342632901535245418628),(1868,13577744987886713684072),(1869,229253879078941),(1872,175929444253713),(1874,137453852942447),(1875,102768140539741981528203284),(1876,8523413693229088104591),(1877,8117288054694178029629),(1878,12101532540045724098568),(1879,9445872503452903686301),(1880,140754468593854),(1881,1076464776895651990),(1883,1139543212782575778),(1884,851279296895164548),(1885,963869836328476806),(1886,1026943871617933408),(1887,1139543212447031458),(1888,1080962877890568244),(1889,9445872508951267549365),(1890,1139543209560785053),(1891,92368641335345),(1892,123709488275609),(1893,71635791567149200395419796),(1894,9445872503451293073565),(1895,75566055071188231870718099),(1896,9445872508401847091374),(1898,9445872513899338244253),(1899,860291444757594268),(1900,13577871053491303743529),(1901,633901772789696058665725083805),(1902,39216871107069651019518920144669016232),(1903,14906410425567597281333),(1904,75566719199019674828529817),(1905,71334740861516989099909265),(1907,9335092956520309342367),(1908,153933305774097),(1909,77380144848956864553410729),(1910,138001461330070),(1911,111225344864159680141066285),(1912,67103463518288104782012566),(1913,123709488275606),(1914,65287897906426778783719557),(1915,6198808653876867432469),(1916,1035913686403424277),(1917,1842034377115516977),(1918,1026913084621266974),(1919,1139543212379512994),(1920,15302197353),(1921,16107503721),(1922,116562259910788),(1923,774712055513161878),(1924,15436906601),(1925,132506722295971),(1926,124809201172684),(1928,139104194666711),(1929,8560329680132989329570),(1930,117658013065348),(1931,7859159753297432559769),(1932,9335047913926496157736),(1933,990910679572848773),(1934,2751668244),(1935,14905446626656480796713),(1936,68726456565789),(1937,66498779238544706290983045),(1938,67103020796430335752716433),(1939,9335065932723455115348),(1940,9335083949870810767524),(1942,9445872501254350430382),(1943,77380587548292787960299677),(1944,9335092956520309342365),(1945,1819512527667970077),(1946,125358352932996),(1947,842267699459670166),(1949,126457864577158),(1950,1031444175731146949),(1951,64080337249461892902092932),(1952,10921224649951651635225),(1954,9445872508949924954269),(1956,139104396050663),(1957,1008928926440464542),(1958,7584096348),(1960,8265100695865148883040),(1961,963854442695893129),(1962,104464745939091),(1963,101166211129497),(1965,13577312605488242499625),(1966,139103389237435),(1967,9445872508950059393186),(1968,1040435979473903751),(1969,193522435891277),(1970,9445858998152788189403),(1971,69823915709446375725146274),(1972,262470492037476332793191866409),(1973,1585329197751574557),(1974,193520556679197),(1975,9445818464107209818161),(1976,1080967826297438376),(1977,11806479219254102499369),(1979,57178765828125),(1981,14905446650295980785710),(1982,175926021627933),(1983,12101532525199028715525),(1984,8781505959233355628593),(1985,15302156393),(1986,1080994767486828734),(1987,1080987070770954351),(1991,153934245339143),(1992,933473892937211103989964546073),(1993,995412629462950021),(1995,77380144799408472895103136),(1996,6936696433976968110220),(1997,1333091880732491801),(1998,207266330877972),(1999,122406174444903459155132420),(2000,8080646798916378140820),(2003,14611262516536061296671),(2004,633898146454972586095898132642),(2005,123622995615119364350681094),(2007,6653437521059243050305994499850281),(2008,8892344073304956895284),(2009,968372886065676340),(2010,1013431976379195551),(2011,1040450275608535175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2748102 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30b40ccc4010fb1 0x228c18c881d00de 0x4c406e85ed0136 0xd640a688ee86b3) (w 0x83c14743598136 0x1cc44f28bd5107a 0x207461687d90ebe 0xb8c1ac831b0682)) (q (w 0xc0406f88a311fa 0x26c2f580e70baa 0x37e06e85ed017e 0xe9a147cf1d1039) (w 0x18ec1c7865b16e6 0x390412585d3067a 0xc0478e882d15d2 0x1f643af82e301d6))) (q (q (w 0x1f543e487cf12da 0xa3e075828f0d06 0xd5a1acc10b0631 0xd443248e1b151a) (w 0x32f412585d313d6 0x1f3c4b68ae9106a 0x228c4598c2d114a 0x942ea859b051e)) (q (w 0x3742f680bf0136 0xa3e06f835901d6 0xd4609887d31029 0x1f6438b813115ad) (w 0x2ba4720435d8d06 0xd7440f882d02aa 0x3ac34187cf12da 0x1bc0af8c2c86f7)))) (q (q (q (w 0x4c41a8837b103a 0x37c0758359051e 0x26c06e85ed0baa 0x48456540df817e) (w 0x6bc18c415f821e 0xa3e037831c835f 0xc76124832f1cad 0x16ec31789830515)) (q (w 0x57c01a832d032e 0x19344f98325063e 0x8d4350831d0ba6 0x1bd40aa81531596) (w 0x17ac07383010b36 0x65e06f802501ba 0xb8c7cd83851795 0x3ac07c8909107e))) (q (q (w 0xc041ae88ef063b 0x207c34187d90e62 0xc640cb8351914a 0x3742f685eb0baa) (w 0xd420cbc0df0136 0x17540cb814d0272 0x26c06e85ed0bd6 0xa3c484419781be)) (q (w 0xc0440f88ef063a 0x229434187d90e62 0x6be0cb81ae851f 0x5c1c1888f06ad) (w 0x1a242bb854902ae 0x2be434084cb09b6 0x6bc14786f5092e 0x17b4012809b032e))))) (q (q (q (q (w 0x37c06e85d50bd6 0x1ab20abc59b0602 0x96218cc6a90afe 0xcf218ec87b1682) (w 0x2b2c12585d30d7e 0xa3c37a855b0d42 0x9404d8197035e 0x3742ea85eb0bda)) (q (w 0x55c2cd830101be 0x1a8409580c286a3 0x3a1c36689d1136e 0xd4426484db05f2) (w 0xa3c37a81570d0a 0x26c06f8197035e 0x17ac2f680e7004a 0x166c18080dd0baa))) (q (q (w 0x10c475c86a4804b 0x1afc35a8e330d52 0xaaa04dc62d0d0a 0xf8c24d8f291d72) (w 0x26dc0ea809b0ba6 0x942cd8c45067a 0x30e31686850496 0x37618c82ab09a9)) (q (w 0x16ec26a84310f05 0x75406e8eb91e52 0x942cd839f136e 0x135206fc62d0d0a) (w 0x16dc79485c11cea 0x372095c62d0b36 0xa947b341578d0a 0x37c09581571d72)))) (q (q (q (w 0x18b4012859b07c6 0x37435984ca81bf 0x77206ec6850d52 0x3cfc35380b10d66) (w 0x3ca42dd819b0862 0x37475c83870542 0xd1c0bb817900b6 0x2d3c325809b0676)) (q (w 0xc1c06f89730ba6 0x942cd80c30cfe 0x4c31686850496 0x135c6c584d88137) (w 0x18b404d814302aa 0x96c4f3409b8026 0x16ec1ad843b0902 0x135c26c8f3d0a3a))) (q (q (w 0x94098814302aa 0x173c2ea89730026 0x38fa06ec24b0b36 0x16c05881c30742) (w 0x10ec24085890106 0xd1c19d40838a3a 0x136424784cb0d7e 0x92c2e9864b0106)) (q (w 0x942cd85bb06b6 0x22dc188408392e6 0x22745bd8ba68163 0x1bbc05888c9118e) (w 0x37e34187d90ebe 0x173c2ea80130a56 0x353444e412b8496 0x1bbc3e480b1118e)))))) (q (q (q (q (q (w 0x6ec34187d90faa 0x26d402d819d0182 0x10ec23082fd00e6 0x9fc04184d30256) (w 0x83c75c835b046e 0x4c0128f3d0b76 0x18ec2e785d512e6 0x374125859b0ba6)) (q (w 0x16e56580e70136 0x8407f80f30209 0x1f2418983111a9a 0x1d5c3ad87e1128a) (w 0x272c5be408386de 0x30626b84db068e 0x242c17180831991 0x132c45d8909114a))) (q (q (w 0xcec4e5838f0d7e 0x9dc125863b0076 0x14944da8d2e8107 0x2d546a2883f0ffa) (w 0x2efc4ee89091216 0x1a0c3ea87c90f9e 0x1a0c4fb87ce820b 0x34bc420412b86de)) (q (w 0x13c427f87ff136a 0x1f543e48d450256 0x4ae34187cf16aa 0x4ac48a84ff13ed) (w 0x4ae34187cf06de 0x24cc4598f5b122d 0x22747ad88bc82af 0x1f240ab812b118e)))) (q (q (q (w 0x5d408286830faa 0x1754041817702f2 0x173c06085d30c76 0x2b2c12589730b36) (w 0x2efc4774083804a 0x1f543e48d8511e2 0x228c47d82e3185a 0x37402d80c10106)) (q (w 0x39c04d8013004a 0x18ec2e785d512e6 0x2b2c125859b0ba6 0xcd40a1834680b7) (w 0xa2c4db8307067a 0x174c325805b0c62 0x92c012859b12e6 0x16e0738acb0026))) (q (q (w 0xa2a041cf3d0b69 0x368c11380c19e6e 0x10ea06ec5ed1a7e 0x3b7404b81bb0b16) (w 0x12d40ce8631175e 0x272c4b48307136e 0x3741a38b030676 0x166c26b8f3d0a3a)) (q (w 0x4c1f18057004a 0x274c42541058496 0x16c07381048257 0x16c1f184d91596) (w 0x2b146a441059596 0x16d42ea80df0a56 0xd6c11b829f0c62 0x4c012859b041e))))) (q (q (q (q (w 0x14c02780e70136 0x134c79e8acb00b6 0x3bb47014157820a 0x16e431885c1136e) (w 0x3cf426981570b76 0x26c009824b0b36 0x2b2c02d805701ce 0x3c0c06f4157820a)) (q (w 0x83c2ca819783e6 0x16d42db8f050862 0x26dc35f86b50c62 0x15c07380250676) (w 0x92c2e683e309aa 0x1bbc058419b8b36 0x6f434189dd0fb2 0x16b4218820f1d72))) (q (q (w 0xa2c31885b50b6e 0x2c6012859b060e 0x24244528f731215 0x27740d7c7d90ebe) (w 0xcf41c7825b8d06 0x66c0bb81750162 0x4c12580251b46 0x135402b80e70136)) (q (w 0x41478183e302ae 0x1b0a058cacb00b6 0x66e77686c90aee 0x96a0d7c1af0d05) (w 0xe3c01284d51e06 0x135405885c10336 0x39c04d824b02ae 0x16c082805707c6)))) (q (q (q (w 0x89c4cd409b9596 0x26c058c5ed1e0e 0x39c02d8057020a 0x154c4fe405b9596) (w 0x6ec097409b8742 0x16d4218819702fa 0x2b2c02b804f0b36 0x941ad8eb9041e)) (q (w 0x14c04d8e6d033a 0x2b2c02b80b11d72 0x6ba082c02501ce 0x19e43628157871e) (w 0xcf20cbcf031176 0x15c7a5819702ae 0x1b4c78188bb1596 0x3c0c0ed80de82af))) (q (q (w 0x3ac51740df8742 0x70c06f895d027a 0x92c029804f02ae 0x83c1f18f031176) (w 0x39c02b80b1004a 0x18c42cd8083020a 0x2b2c009805b04fe 0x36c421886ac81bf)) (q (w 0x166c75c80df0d0a 0x15c07380b1004a 0x16dc56580130c62 0x166c56580130c62) (w 0x92c0738da30182 0x4ba060cacb00ae 0x24421c84351bce 0x15e42b9817d018e))))))) (q (q (q (q (q (q (w 0x3c1406340df8af6 0x3ca40f585bb07be 0x37c36985630c5a 0xc1c14582d3010a) (w 0xcf436486c30cfe 0x166c11b89b71dda 0xf8c02d8013004a 0x39c0588053009e)) (q (w 0x1704565824b00ae 0x2d045f240df8182 0x2aac1af82a10192 0x10a42188435114a) (w 0x26fa082c6311e06 0x25d41d6856b06da 0x5f43ec87d70ebe 0x4bc0648b410d06))) (q (q (w 0x2294278852f0856 0xd6c15586ad1176 0x4142dd8b2b1d72 0x166c3668563037e) (w 0x13c1f1805b004a 0x39c0588f0300a6 0x14e400980df0c62 0x92c77686c30d92)) (q (w 0x3042e08acb00ae 0xd7c3cb8312820b 0xf2445d812f091a 0x6740be80eb0cae) (w 0x26c2bd85790ae6 0x1b2436181050da6 0x16c012859b1dda 0x3c0c029804f07c6)))) (q (q (q (w 0x92c02b80e70162 0x18c413f80c10b82 0x26e565801301be 0x7c40d880850561) (w 0x13c0c18181025e 0x6ba042cacb00ae 0x22ec0428329188a 0x16c41e484350936)) (q (w 0x3c0c1f180250b36 0x2b2c02b80e70162 0x22ea042c38f0c62 0x940618f03035e) (w 0x15c07380b107c6 0x3240fe40c39596 0x12bc08c851d0856 0x6cc17e8656820b))) (q (q (w 0x41409781f103e6 0x2cac0c1818106b6 0x30c33f83290b76 0x26c1c783a1010a) (w 0x2c406080df0c62 0x4c07380250b36 0x14c02b804f00b6 0x247448440859596)) (q (w 0x18c42da85bb041e 0x39c2cd833b136e 0xd1c02b83e30496 0x941a3409b804a) (w 0x7fc4a980e28163 0x22ec36681ae8183 0x36540d740c39e06 0x3c0c45d80c10186))))) (q (q (q (q (w 0x3dc435681ae8183 0x3c0c45d80c10192 0x25a433c838f073e 0x10d40588b030676) (w 0xef421484330862 0xf8c009824b0136 0x2b2c0298057009e 0x14e0428025025a)) (q (w 0x2e4c257852b175d 0xd1c74a409b8cfe 0x940298f3d0136 0x2b2c02d801301ce) (w 0x3cf406e4053810a 0x13ac219895080b7 0x34f42f6859b01ba 0x15c029805b0936))) (q (q (w 0x4c12580e707c6 0xf8467340539596 0x3804386405b8496 0xcec1808346810b) (w 0x147470d40b1867a 0xc1c4d440c18a22 0x37617089e48187 0x1a6c15b841f0e19)) (q (w 0x267460883ad0752 0x33c444a8dae81bf 0x1a3453040e38c42 0x33d425141058cea) (w 0x83410586f5082e 0x443e58283112e 0x4be3fc80150016 0x1a0c2ea8f0b1119)))) (q (q (q (w 0x21f4097896d0f9e 0x1b2c3e5819514ae 0x4400580150d0a 0x370a097c283112e) (w 0x21b209ec2830bba 0xf042f783d7034a 0x370c785863f1b3e 0x55e1418897111a)) (q (w 0xc920cbc4851871 0x3fc24f887110f2 0x834103820b01d6 0x7d4443419b877a) (w 0x21f45f983a8835f 0x1f643af838f02ae 0x4bc44d813d0d06 0xb0c51941579c96))) (q (q (w 0x32020d8cc210112 0x31942b5856d09ea 0x6ee42789b68367 0x178c5ba80bf10c1) (w 0x8c4002885083b7 0xd7c09283250762 0x76c7908829105e 0x21641c781bb0602)) (q (w 0x29f20ddc8530d22 0x76e030872301e2 0xf5c460859b0bf5 0x1bc12783f919ae) (w 0x18ec2f388c083ff 0x83c43a420b8ca6 0x1e0431e420d917e 0x2e9a12dc2210e3a)))))) (q (q (q (q (q (w 0x196c15e825b052e 0x1d7c460859b041a 0x2f5457287d50f92 0x22fc17187d90e62) (w 0xfdc1e183bd193e 0x1f5c3bc83f908ca 0x83603785e30d06 0x196c32f83e90415)) (q (w 0x7fe32a81fe8417 0xf6c3b88e590949 0x7fc32e846507d2 0x2b9410680470416) (w 0x1cc44b687790f92 0x1f643e787d70faa 0x127445a82e30d06 0x77a0ffc8170bc6))) (q (q (w 0x3c2c07341898312 0x82e28f8f2683bf 0x3ed2106c1471e29 0x151406c425b8a9a) (w 0xa0e09289c881b3 0x2a1a0c8c30b0321 0x7bc2a8428f83e2 0xaae2938cdc853f)) (q (w 0x12ca161c49519ed 0x134c4b742fd8ab6 0xc662978eda8617 0x3d7a194c6cb1d85) (w 0x177464f43518d96 0xd662b08c2e86af 0x3ea21aec5ff0c3d 0x79c599437b9cc6)))) (q (q (q (w 0xe1e2eb8e9086fb 0x1bfa18dcdff0635 0x17843bb4035806a 0xec66048a7a874f) (w 0x26e21e1c06f1355 0x302406f43df81fe 0xb9612782e481bf 0x33c06382c50165)) (q (w 0x20b407f88c8818f 0xdbc24f89f6858b 0x6dc15281bc87c3 0x36640db435b86b6) (w 0x24fc0db40298052 0x341db8a1a87d3 0x3d92200c0170026 0x2d8220bc6cf0d16))) (q (q (w 0x55c4db441f936e 0x28cc16085cc8877 0x177439242c18cea 0x28c423c847f0802) (w 0x1b3c2ea863f082e 0xcac362427d84fa 0x1a2c2a2826b04e2 0x11fc1e8800d005a)) (q (w 0x385c113867308f2 0x1f1c78482f30c4a 0x9c636785d504fa 0x2b2a13ec5e31265) (w 0x17743d743d1801a 0xedc1dc8d728803 0x126e26f8698891b 0x383224fc54b1c69))))) (q (q (q (q (w 0xa9401c44af88d2 0x10ac21481b7037a 0x149c1c281bc8967 0x13ae0a3894e89cb) (w 0x34e2276c54b1a15 0x12046ee454d8222 0x1394460455188f6 0x28b2272c0eb01fe)) (q (w 0xaaa2b1c903080e 0x158e48185630a96 0x37742a486cd0b29 0x7d429385510ac6) (w 0xaac51645519206 0x240c2a884110a86 0x11ec2a485908557 0x158e2a589028aa3))) (q (q (w 0x158c2c7847f1459 0x158e4818527080e 0x37742a482fd0b1d 0x240c29386630ac6) (w 0xd7c54c45638d9a 0x11fc35784e5124e 0x200c293842d085e 0x162426688f50556)) (q (w 0x240c2b184d1104a 0x13946148ddc89cb 0xf7c38745739206 0x3fc48c8ee90782) (w 0x222c24488c11cde 0x13942b984110d0e 0x134441286cd0b2a 0x158c48184cd11ea)))) (q (q (q (w 0x122629382ab1006 0x1f1c73986211dd5 0x13962ea8f09190a 0x3fc34289d11181) (w 0x22342c584e50ed6 0x134441286cd00d6 0x158c48184cd11ea 0x1222155c2ab1006)) (q (w 0xaae48182ab0a96 0xfda244c37f19dd 0x3bc21c5c3f90716 0x158e2ac84e583ca) (w 0x165a2b9c4f11d55 0x3fc53e457785fa 0x15ee2f08db68af3 0x13ba2bec47f1bb1))) (q (q (w 0x278a0c5c18b0a2a 0x1564362457f85c2 0x19fc01545818d16 0x14444b0458396b6) (w 0x2cc449445858922 0xc6c4d0810b0f7e 0x242c0a3889b09d6 0x42c74a44eb8602)) (q (w 0x1df22c3c3010236 0x24c4275458b8a7a 0x125c59f44eb82b2 0x306a2d6c4d10276) (w 0x142423b45b18a5a 0x11472c44f989f2 0x101423b806902c2 0x1de468e8831087e)))))))) (q (q (q (q (q (q (q (w 0x1f3c3eb896d1022 0xf042f08683034a 0x94481406980de 0x64e653819288ef) (w 0x314c29c8331098a 0xcc633f8679049e 0x95c4af8b2d07cd 0x131c68d8cf91c46)) (q (w 0x136c78e806f03fe 0x159419b867f0662 0x1f5c4ba87d90e62 0x5641a385e90d06) (w 0x167c24e823b049e 0xa2c12488c0898f 0x1d341078349186a 0x1bc07c8a4104ae))) (q (q (w 0x230c43888c91e3a 0x341c3fa823b0e62 0xd7c16b82dd05aa 0xeac17188c71052) (w 0x17a434187d90ebe 0x1dec1d083308bcf 0x13fc1d884e310a6 0x1d7c1d582d70bce)) (q (w 0x1f3c4a287d90e2e 0x17a434187d712ea 0xcc61278159068e 0x136c0378b5d06ad) (w 0xcdc263867f117e 0x159424e8331071e 0x17a434187d70ef2 0xcc61278159068e)))) (q (q (q (w 0x232434d83650109 0xb7416b8c010532 0x2b946f988c704ae 0x329c53181a500de) (w 0x14e422084cb07ae 0x123c05b8a0d0ad6 0x230c11d83311172 0x25143ec8731116a)) (q (w 0x1f5c4ba87790f9e 0x21612785e90d06 0x63c0dd853b0efd 0x230c042833b12d2) (w 0x93c0ac8347116a 0x1bc6f98a0d0882 0xf5c0d280230ef2 0x3c74069848f0996))) (q (q (w 0x1f5c4ba856b0a72 0x4c405b84e90d06 0x10e431c418f9172 0x28c40d841bb855e) (w 0x18fc20b86c71f62 0x27920d8c6cf10e2 0x1dbc7d742af85ce 0x29dc5e084490efe)) (q (w 0x205c0b388b90782 0x37dc6a6806f0c1e 0x25b43bc87c9074e 0x1a0c3e787d70faa) (w 0x176c45a88c308de 0x3ac58643319176 0xf5c1ab805d02fa 0x1f5c4b687791292))))) (q (q (q (q (w 0x51c0fb86830f9e 0x176c2cf81ff13ba 0xe9e19888bd1176 0x22e424784cd1031) (w 0x167c19888bd074e 0xe9e46488bb0ca6 0x30b445e854b03a5 0x1b423985db0662)) (q (w 0x205c24783a70fea 0x2c92198c8bb02ce 0xcc445c83c11a46 0x692198c3a70fea) (w 0xf5c25b83a7877a 0x148427687d10506 0x205c24784cd0a96 0x3d3445e43b182ce))) (q (q (w 0x2dc4b188370762 0xcc430688b91176 0x277473589808763 0x1fd445e828f0a96) (w 0xd7c3ba84f109fe 0xe1c1e08bb703fe 0x20dc45d860d10e2 0xec419885db00aa)) (q (w 0x2fbc7d3428f9182 0xe1e5f78a748663 0x123c2668a3d167d 0x10e61e584b68763) (w 0xbba224c0f10945 0x3ac75542ef85ea 0x138e29e870c898f 0x23b22edc5191b95)))) (q (q (q (w 0x118451845e786ea 0x17ee51986c88bef 0x1ef4202861b1bb5 0x18265bd83a88c0b) (w 0x187e1ee854919c5 0x18de63486bf0995 0xf8c40d807b19a9 0xb9c3fa88bb0c6e)) (q (w 0x1f643af83ab05aa 0x272c4388a15185a 0xcec1c783090cfa 0x91419c8b87118e) (w 0x89c72d881a8c73 0x18e42f681d513e2 0x285433e8309170e 0x75612288710672))) (q (q (w 0x18e66168c1d1a3d 0x1956179864d918e 0x195413485ef0c99 0x1f403d88170fea) (w 0x19360ea8131048a 0x195440b81471175 0x91413382f10fea 0x22ea32ac1d50262)) (q (w 0x193432bc81b029a 0x19360ea86550096 0x21da32ac04b0cad 0x231c45d8aa302aa) (w 0x19341128655170a 0x1b22326c1d5048a 0xa2c5a7864b192a 0x355c33c867d060e)))))) (q (q (q (q (q (w 0x914438864d136e 0x2dc5ac41d583aa 0x31445c88371d16 0x1cec01780f10952) (w 0xb5416f82db04d6 0x1f6438b88b51186 0x12a661687d712ea 0x22f430682f91191)) (q (w 0xd242548d850cb6 0x18ec32582d10516 0x1c3ea87c910e2 0x584030805d0fa6) (w 0xd2661687d90e2e 0xd246d58c951365 0xcf409886390fea 0x4144db8f13184a))) (q (q (w 0x269c40b824510e2 0x9e2082c1d5049e 0xafc1a581c5838a 0x6ac56f80b90756) (w 0x11cc31c806b05ce 0x4141468ce10fea 0x1bf43af82451186 0x30b43ea87c90fb2)) (q (w 0x75412789a7102e 0xd2c14d81c4820b 0x2ec05c83ab057e 0x1ac17381ab15be) (w 0x1bf43af84730c72 0x30b43ea87c90fb2 0x157c77686c88173 0x184473f41ab8742)))) (q (q (q (w 0x1f0453a83930c7a 0x6ac4298a390756 0x91445a88c30c76 0x1f543e487d90ebe) (w 0x93c4d38817185a 0xbe20e2c13103aa 0x1834464829b933e 0x7146c2865b117a)) (q (w 0x1f543e487d90ebe 0x13c455541c5985a 0x1f3c67788b91766 0x1a7434288c7185a) (w 0x23241af8f33106e 0x1c7430c8829043a 0x1b54370873714ea 0x22d409a81331472))) (q (q (w 0x1f3c3d687d90ebe 0x93c4d38817185a 0x71416d82df1186 0x231c0ea88bf0036) (w 0x19fc2e084ca838b 0x6ae2af81c30356 0x4c40d581c510a5 0x22fc4638105048a)) (q (w 0x2dc7798b588357 0xd260ed8c90838b 0x5840e288b9149e 0x25b43ec8717116a) (w 0x1f5c4ba87cf0f5a 0x93c4d38817185a 0x75445f88c70036 0xa5c58a44a98356))))) (q (q (q (q (w 0xb7c30883ad0cbe 0x7246fa809c8c23 0xeac06a81cd05b6 0x72637b8a3f0daa) (w 0x1e9c63d853b1845 0xbe445e846f141a 0x16ac716860f1192 0x230c0e4871d043a)) (q (w 0x25d43bc871b116a 0x184403087d30fae 0x1f543e4871702c2 0x1f643af87cf0f5a) (w 0x23220e4c8bf185a 0x100c5c58a750c12 0x20dc51580ed117a 0xe445c808b016e))) (q (q (w 0x18440e483bd149e 0x214c3e9816101d6 0x6ac254832d02a6 0x6c082826104ca) (w 0x1f6438b875f116a 0x1f5c4ba87cf0f5a 0x1fd461687d50f92 0x205c45f88c70172)) (q (w 0x230c0ea824f134e 0x1dc421f83da81db 0x56c72c83f707f6 0xd240b04105826a) (w 0x29f407e8779020a 0x1f3c4b687ad149e 0x22e445a87d90e2e 0x25d40768fb3038a)))) (q (q (q (w 0x231c45f8c2d0fae 0x93c0ea89a7102e 0x16cc72181c2820b 0x3b47d9810510a6) (w 0x230c46380b90fea 0x93c4d38817048a 0xfd205cc8bf03aa 0x176a076c5a514a2)) (q (w 0x22e41418c190a56 0xbcc07683bd149e 0x22fc1c7843b0c12 0x3b429886c881db) (w 0x1f5c3af87ad0ef2 0x232434187d90f9e 0x19d41eb83e307ba 0x18fc6f085ef1c9a))) (q (q (w 0x2e612280b9171a 0x3b67d98f551035 0x2f1c1d5840314e9 0x4c430a825f02c2) (w 0x3c4c16a833d0cb6 0x8b4670807b04d6 0x22d4461887101da 0xcc45c8a430bda)) (q (w 0x1fd43ec87170ebe 0x30b43ea87c91a8a 0x75412789a7102e 0x167c6968d3d0c76) (w 0x1daa076c2450172 0x20a40fa8e7d098e 0x366c13584db00ba 0x3384178808f1036))))))) (q (q (q (q (q (q (w 0x10ec19686bf044e 0x15441b80ed071e 0x192452185ed10e2 0x35143fa80331172) (w 0x205c61687d50f92 0x18ec0ea824f134e 0x2e42cf8d2d1a7a 0x12fc19e4055848a)) (q (w 0x3c4c5308a1101db 0x23245458685136e 0x166c4b985ed00aa 0x15612288710172) (w 0x2e63328beb1701 0x91405c80551175 0xa2c5198a1080ab 0x22f40c78bf48173))) (q (q (w 0x205c037849d0762 0x3074261410582ce 0x80c082c8c9020a 0xcc45f828f118e) (w 0x7fc45c415b913a 0x227446388bb02b6 0x1724364418f80aa 0x301c38941ab8996)) (q (w 0x1f246a6863b17be 0x130c3eb87d512ea 0x231c2f4856508de 0x227445d818f028e) (w 0x172449141c580aa 0x2cfc33b867f0d92 0x22f44ee854b177e 0x22ec0c78147038a)))) (q (q (q (w 0x10c46c08038831f 0x372c04a81bd0966 0x5dc0bc81751466 0x9242e284db07ba) (w 0x3bb426284cb066e 0x1a2c33c867710e2 0x251434c8b7b06be 0x13fc44e84c30f9e)) (q (w 0x22e436386cf117a 0x1b2402a88bb02b6 0x63c10188c90c7e 0x214c5e788168073) (w 0x22f401c8153028e 0x22d446186c70d9e 0x22ec0ad88b9113a 0x80c464863f00aa))) (q (q (w 0x32642614039831e 0x14e42a588bd18a6 0x63c10188c90072 0x15444e815b1172) (w 0x314c45e40399176 0x297a04ac5390a96 0x6f42278a0d018e 0xd7c5bd8187012e)) (q (w 0x206c34c8dcb01d2 0x5dc0bc81751466 0x92412584ff07ba 0x22f426d84cb066e) (w 0x19dc33c868b1dda 0x260436386c90d9e 0x1f5c4a28975012a 0x23242f484c30f9e))))) (q (q (q (q (w 0x2274438863f0406 0x22ec01c8fb300aa 0x246c3644095893a 0xb8c2b286d30d0a) (w 0x27740ff40e9918e 0x1f543e480e9117a 0x21c44c087130d06 0x3b0445d80391f66)) (q (w 0x2544638055113a 0x152c3d388bc81d3 0x231c45d80e90a72 0x2140584095812a) (w 0x59c7798817117a 0xe47d980951172 0xe602a889d1176 0x25d454b8c010209))) (q (q (w 0x2dc27486830fae 0x22fc14788c70c7e 0x342042c89d0066 0x1f44266858f07ba) (w 0x105c2a586cf1f62 0xa3c4638085117a 0x22ec44e8033117e 0x138c62940339172)) (q (w 0x2165e2861914aa 0x18a4357844f0cdd 0x18fc04288c90d96 0xb8c16b835f118e) (w 0x25d41d583a905aa 0x1f3c3eb875f128a 0xa3445a88c30fb2 0x214c019889d0986)))) (q (q (q (w 0xe41c7843b0742 0x130c44e408580aa 0x1a445f409580aa 0x220c2f588171192) (w 0x194c31f81b112fe 0x152c44e88b51186 0x22f402a80331176 0x1fd417188c7010a)) (q (w 0x1d7c38b8d070756 0xe3c44e80950fb2 0x3962019c0550072 0x100c0b18161026a) (w 0x34845e384050efe 0x3bd201ccbc5095e 0xcc4604055822a 0x1a606f856e8067))) (q (q (w 0x72a042c50706ea 0x64a04ac09d01aa 0x32bc145409d8cf2 0x3462908c92816f) (w 0x379206ac41118cd 0x83449c40e988b2 0x153c58741059b52 0x1b1c731866e82b7)) (q (w 0x2f42a7864508f2 0x188458e85130a46 0x59e34288811cde 0x240a0bac54f1cb9) (w 0x148c05e41798406 0x1514072418f8a26 0x15142a780bc81cb 0x6c60898c028327)))))) (q (q (q (q (q (w 0x1b120e2c4cd14b1 0x140447e41c98d16 0x73631f83be8397 0x21a0eac3410635) (w 0x3ac56f80bb06be 0x1f643b5875f0dfa 0x1ae1738c2d00d6 0x2b2a043c3550515)) (q (w 0x1fbc01941ff98ba 0x5c40b58582843b 0xc041a08d8c82d7 0x3562aa80d482e3) (w 0x97e09181111595 0xc4a0c5c5470315 0x534565426186ce 0x152c20f428f82aa))) (q (q (w 0xd26275882c85cf 0xd9e27f85071079 0x24ec2db82ad1d95 0xefe1b089408763) (w 0x10c64998a2311f5 0x20aa227c451090d 0x156477844318862 0x3b633f80ec88b3)) (q (w 0x1aba217c42f089d 0x2cc458c444f8a4e 0xc0408d810b041a 0x12ce1b9873c8953) (w 0x23320ffc28f03fd 0x92c4e544bf86de 0xca0ffc1ff1632 0x28ec4854005800a)))) (q (q (q (w 0x6d627381b4898f 0x138e29285150019 0x37c2273ca6f0379 0x3e4c66744e994b6) (w 0xc6c5988c608a8f 0xb8c567454f8602 0x122e245870c8ab3 0xee2042c49b0109)) (q (w 0x1560be805500e6 0x10e60068f930871 0x210a2c1c1451595 0x29922d9c8f319be) (w 0x148c0068013002e 0x160e2c189808bb7 0x160e2c1813b1301 0x228a304c4911f41))) (q (q (w 0x137c68746118782 0x39f41db46158ada 0xdd457f463d89c6 0x19560068d768c9b) (w 0x279232bce1f1165 0xdd441f466585c6 0xf4600983d08d03 0x1a1e2928e7d0a2a)) (q (w 0x324a1e8c01707a1 0xd7c58246898902 0x1eb45c48d651c5a 0x27a234dc5d90782) (w 0x195234ec6490ab6 0x179c48046558026 0x179e485883f1212 0x1a7e28d852f07a1))))) (q (q (q (q (w 0x1a9628b852907a1 0x163c2cb81f30a6d 0x153229bc411080e 0x4fc65c45978a42) (w 0x2a2475646b583ce 0x2a2462046b98fe6 0x155470d46bf8fe6 0x250c22b89e88daf)) (q (w 0x292c33746e78ab6 0x1bf616880c48def 0x1dfc3728a39156d 0xca37fc53d080a) (w 0x15845a4471d972a 0x1dd62b08f248e4b 0x1dde3e388471e01 0x1dee0668c870101))) (q (q (w 0x128453e84ff1845 0xfd4030846308d2 0xf041e283571782 0x3c8c556879c8f03) (w 0x5740e880948f07 0x19c03084031472 0x386c63888b2812b 0xca0e8c4dd09ea)) (q (w 0xef40308c1b0dfe 0x7c1fa83f9078a 0x13c43ec87170ace 0x12743eb8779083a) (w 0x5840118a38803f 0x7c04a83f702c6 0x1dfc6ae86f90ec6 0x1d7c68784050e6a)))) (q (q (q (w 0x10743ec871b0e2e 0x67c24e87d70ef2 0x7443d388b0803f 0x227c690801f09be) (w 0x1ae405a8975115a 0xf5c34187d70ef2 0x1d0438882e88047 0x22cc01984f5080a)) (q (w 0x1dec051837f14de 0x1e9c2b6846108c6 0x2d443688ad113e 0xb541af885103ce) (w 0x2aec1894095856e 0xfd41de8c1b0066 0x2f9441480950ace 0x21440f3878306be))) (q (q (w 0x1f6437781590046 0x107427886b912ea 0x1a0c3eb877907ae 0x8e24783e307ba) (w 0x3ac4d28d270065 0xfd45248a72812b 0x12c41de84b907ee 0x1bbc436809517fa)) (q (w 0x1de41eb84f10fb2 0x123c1f186830fae 0x8c41a85071166 0x2ec4350879c8047) (w 0x29e455540959406 0x2a34316859b0b76 0x386c04a803301fe 0x20d44598a030b36))))))))) (q (q (q (q (q (q (q (q (w 0x140427f88511152 0x8c45180390f02 0x22b444f83dd07c6 0x25b43ec86ef0e2e) (w 0xf5c27889750f9e 0x229434187d70ef2 0xf2c6478c468047 0x22c6d6809599e6)) (q (w 0x2ec4247879d1f26 0x49445283dd07c6 0x1de435c81e71146 0xcc1eb86830fae) (w 0x31cc53789f483a3 0x52c04582350242 0x1e0426d88a51152 0x227c01981d1093a))) (q (q (w 0x5642b2886d115a 0x3d3445887cf12da 0x15ac29c856f08c2 0x1ae40f389750046) (w 0xf5c34187d70ef2 0x22c04a8bfc8297 0x2da04ac1e71f26 0x2040c88aeb05de)) (q (w 0x2540f3886d0f3a 0x2de23083dd07c6 0x2dc0c8c12319b5 0x28a445188a507c6) (w 0x1f3c4b681590296 0x22c41eb87790d72 0x25d4011856f1e9a 0x22ca05bc6830fae)))) (q (q (q (w 0x21b444f808516da 0x1f3c4a287d90ebe 0x21634187d712ea 0x22c44368b6d0cad) (w 0x21401180b71e9a 0x15ac377895b0066 0x2dc41a8f4d1162 0x8c2b7846310a2)) (q (w 0x1a0c3ec87d712ea 0x2dc40644085914a 0x2cc4fa80251502 0xdbc15980330506) (w 0x1c3416a835f0cae 0x30444ce8d5d01be 0xf8c31f8c011166 0x14ec45288a307ba))) (q (q (w 0x14e404281bf0072 0x22c4230846308d2 0x8c7a6856f0ad6 0x25143bc89750d72) (w 0x1f3c3eb875f0e2e 0x22b444f86830fb2 0x1b5a011c3d702b2 0x21b452b8a4918e2)) (q (w 0x8e01188aa810b 0xca05bc2fb0065 0x4ec65540df824a 0x4ee0bf8185195a) (w 0x2c4c70d85230b31 0x191c69d86c28297 0xa0e65f8c9083a3 0x78208bc1170065))))) (q (q (q (q (w 0x36a0d4c1e30352 0x386a06dc4110aaa 0x13d44fc41e38aba 0x49609284e685f7) (w 0x1fda1e2c3a10b01 0x143401944e78902 0x38f41ba8dd88a1b 0xd3c0e082788abb)) (q (w 0x27941d4815d05b6 0x68c38b875f10de 0xca0e0c3750e32 0x8bc01943818702) (w 0x88e1118032845f 0xca18fc31f0065 0x24dc01943238646 0x166649c80328acf))) (q (q (w 0xca190c3210065 0xc94019411f823e 0xc9e1938032864b 0x4b2094c30d0251) (w 0x484019412d861a 0x43e08780328243 0xca085c10b0065 0x46c01941138226)) (q (w 0x49e09380328237 0xca114c2290065 0xd04019433f867e 0xc0618080328683) (w 0xca1c4c30d0711 0x8c4019422b8456 0x8d611a80328463 0x8da1a3c30d068d)))) (q (q (q (w 0xe140194237861a 0xe0e1c18032870b 0xca350ca5d0065 0x2da401946b994de) (w 0x1be654180328daf 0xca37fc9f30065 0x2d1401947119696 0xae01580328e37)) (q (w 0xca3a0cbb10065 0x187401947639876 0x1dee5b680328c3b 0xca3c0cc1b0065) (w 0xde4019478393ea 0x1e5e63a803286f3 0xca3d2cc610065 0x27fc01947af98da))) (q (q (w 0x1f0646e80328f7b 0xca3e1c9a50065 0x2cf401947e59b4a 0x1fd644980328fdf) (w 0xca17fc2ff0065 0x22bc01946038c06 0x1fe61868e208fef 0xca40bc30d1c49)) (q (w 0x393c019481b9c82 0xc0e1818032906f 0xca429c30d1c45 0x264c019486b9c76) (w 0x21d673c803290e3 0xca43bc30d138d 0xca401948799ce2 0x21f677f80328653)))))) (q (q (q (q (q (w 0xca443c30d1dad 0xc34351488b991a 0x22364a380328d47 0xca447cc6b0065) (w 0xc340db48939e2e 0x22566e28032836f 0x310a44bc30d1d71 0x320c0194899861a)) (q (w 0x2fe05f8032913b 0xb121adc30d06b5 0xc3404d42c5861a 0xc6e18d80328137) (w 0xca1f4c30d07d1 0xc345d7415f82be 0x960128032915f 0xca014c30d0051))) (q (q (w 0x35b4019430d8b0a 0x13ae27580328b0b 0xca45acc590065 0x161c01945b18b62) (w 0x41608280328b0f 0xca0b8c1710065 0x11dc01944a98952 0xd261a4803288ef)) (q (w 0xca45ccebb0065 0x754019454f8a9e 0x5ae0b5803283ab 0xca0d8c1b10065) (w 0x2f64019469b8d36 0xce09280329177 0x4961a1820d02f5 0x1ba245ec4d101b5)))) (q (q (q (w 0x1f2a374c7cf0206 0x16f20a4c14f0292 0x53e31186730852 0x19d433d8c370ba1) (w 0xf742ad89950c92 0x23061078326917f 0xafc22183050e19 0xc1630685591bee)) (q (w 0x2d4406b8d0b182d 0x3bcc2a5848f1772 0xd942594443899a 0x230e1a085988967) (w 0x85e13d82a3042d 0xa8e725848d0fb5 0x2dfa463c7e11449 0x155436048c983d2))) (q (q (w 0x31943bf48dd8d16 0x242a476c0fb0db6 0x23f448b886904b6 0x247601280049237) (w 0x15da498c14703a9 0x1e6c29f45778a96 0xc04585453f8e72 0x6d40de479b8682)) (q (w 0x1cc41728908836b 0x1f243eb87790fb2 0x186a172c5e90faa 0x1a64552861b884a) (w 0x14ec3be493786de 0x11a62b7856b08d2 0xdbc41f844f1215 0x31a227c35f06da))))) (q (q (q (q (w 0x254c208840b090e 0x1c08a86b50116 0x35f235ac1f10012 0x398c3354939841e) (w 0xf8462f493b9536 0x186a49fc4ff0dba 0x9d452d8dfd042a 0x1f3c4a287d90dde)) (q (w 0x3c34310808284eb 0x147c47f40838a6a 0x14b428b80828a6b 0x124c24886548107) (w 0x26bc056828a8923 0x1586322856108be 0x309a1a9c05706a5 0x26dc361461b8c8a))) (q (q (w 0x21541ca83ac9287 0x68405d439586de 0x1a1435b8e308177 0x251e01288aa8343) (w 0x3c043bb80e11c35 0x35c60b49498f8e 0xb0c2a18ccf0962 0x1ddc4a480c10836)) (q (w 0x1334247886d1e06 0x3ac5298ef28183 0x30434187d90e2e 0x1a62161cec9102a) (w 0x148445985438cae 0x25145a884b109e2 0x133406086830f9e 0xffa060c2c3091e)))) (q (q (q (w 0x30445242c38d9e 0xffe02086e48183 0xc92372c22f0649 0x22c61847778462) (w 0x276c45349518f82 0x1c324a9c36f0182 0xa5428184f51a42 0xea415b8aa50d32)) (q (w 0x227c4568619075a 0x1d5c1b780c1114e 0x2524781495d8f42 0x214449a868312bf) (w 0x20d445287cf12ba 0x32dc454495d92a6 0x22ac10785a10c16 0x1a0c2ea8311154a))) (q (q (w 0x25764ae87e106de 0x156c2aa8cfb1c35 0x123c26781191946 0xa545524961914a) (w 0x16fa14ac36f075a 0x2a9434c83951a42 0x1cf4399875106de 0xadc44f88ad0366)) (q (w 0xa5442a836f075a 0x2740584395914e 0x54c62683eb098a 0xe3c30c88510abe) (w 0x25841a38855072a 0x1f643eb875f12ea 0x3044a9883512ba 0x78a04ec8a5091e))))))) (q (q (q (q (q (q (w 0x51c2a740b18aae 0x133c247879b0682 0x150c04e88a5033e 0x27426789850d22) (w 0x229424780c1114e 0x117c05287f283c7 0x8c506846108e2 0x3d3445889490c8a)) (q (w 0x229405880c1114e 0x54405543959c36 0x1e041538445072e 0x1e0c1ca84f1037a) (w 0x37c0f1881510da 0x2294058809d0e82 0x11f435f40ab9c36 0x1b4c1de85611292))) (q (q (w 0x12c43c08131097a 0x193c27881e10d8e 0x123c4368395072e 0x2c406f80c1114e) (w 0x1ae470d80ad114a 0x1a4443680ab0702 0x2ae0f18815013a 0x1de406583fd0fe5)) (q (w 0x2f9405487d705aa 0x1e74019835f0d06 0x10d421483791e02 0x1e041de83c90796) (w 0x123c43680ab0a56 0x30445381e3102a 0xce452809d0e82 0x2a242388f011819)))) (q (q (q (w 0x14ac3c083bd0792 0x1fcc06088a7114a 0x1a0c60283fc8153 0x1e041de895f0157) (w 0x2b645280c1114e 0x2a405684f10729 0x27401981e70fe6 0xce49a81e3102a)) (q (w 0x132c01287c70045 0x2a6003815507a6 0x16741c089b7039d 0x10542228cf30f06) (w 0x155476788950152 0x21b4208840b0d16 0x205424780c1114e 0x2a6452878101be))) (q (q (w 0x29c327832f1f01 0x1ae42658be5136e 0xc8c011835f0702 0xdc7808e1b0f06) (w 0x123c4368cf30796 0x37c06088a7102a 0x2c645287810602 0x132a153c95f1149)) (q (w 0x123c43680b1139a 0xa9c01188a50f02 0x2c640a80c1114e 0x1dbc0b0813507b5) (w 0x13d400f877f07da 0x14e42b58c650ada 0x1c5c4ba8d210162 0xa9c34187d90fae))))) (q (q (q (q (w 0x27434888a50152 0x78c40a803310a2 0x22b444f80c1114e 0x8bc2fd401f816a) (w 0x1ae43cb8783065a 0x5340aa80a70f3a 0x191401184cb08be 0xa9c458855b08fa)) (q (w 0x14ac28c8f4d1c36 0x123c436801f09e2 0x27418088a501be 0x30445381e3102a) (w 0x14641538a0c803f 0xce06088a709e2 0x11c401980a90159 0x274348801f0fe6))) (q (q (w 0x30445381e3102a 0x20d432b89da803f 0x1a4406088a7003e 0x73c34582a6803f) (w 0x352c455838f0a72 0x304453868313be 0x7c3f189c30d22 0x644679879c8067)) (q (w 0x14643458555031a 0x3c0478182a7169a 0xcc41a88ab0d06 0x229400f87e31386) (w 0x33cc15c88a8803f 0xef46fa8d0f051e 0x4c43e980eb096a 0x132c3d6877912ea)))) (q (q (q (w 0x14e43e787d709be 0x1e9c6168f4d0046 0x22b404288b11e06 0x229c247849d113e) (w 0x2054296819f0182 0x229400f88b31a56 0x21452b8f188067 0x12d41de8df4810b)) (q (w 0x1840ae80eb1846 0x30f40e9813100ce 0x13dc29c87170ef2 0x1f643eb84f10a0a) (w 0x30b47a687a70046 0x2144588f0308de 0x2294247889f115a 0xcc41a801f1166))) (q (q (w 0x2a7a011c0c1114e 0x21445887a70a72 0x205400f88b3114a 0x7e06088a70046) (w 0x8e436849f1149 0x3ba2019c47300d5 0xdbc6f1406b81fe 0x27668987d8810b)) (q (w 0x7c45180a7985a 0x22c401188b3004a 0x2b645580a9902a 0x2b4058c7a7114d) (w 0x2d66b880ad9162 0x13fc060c6ed0049 0x386a0c8c01f1146 0x18fc20b86cf11b2)))))) (q (q (q (q (q (w 0x78e45288470bd6 0x2d44598191114e 0x2b64558815015a 0x229c05f893f1a09) (w 0x194c6b881e31166 0x2d600f88a31156 0x1a2205fc46f1111 0x106c41a8e1b0a96)) (q (w 0x228c012814713a6 0x7dc2688551003e 0x25d405f88a70323 0x228c4588c2d0fae) (w 0x22ac05a88a5015a 0x2b5401240ad803e 0x1f643af80ad1d8e 0x22ac05a88b1185a))) (q (q (w 0x8be01188b2815b 0x2d445880b1015a 0x1a0c31f8f02815b 0x228c012893f0f9e) (w 0x1282058c8b3003e 0xa2c4bd86251ade 0x1a644b2835b0fc6 0x1a0c3f98f0303e2)) (q (w 0x1f3c41a80eb1a82 0xdbc36e88150f42 0x974511893f13a6 0x2b429c886d004a) (w 0x7c45188b309fe 0x1a8c37f40b18162 0x1f2432c860b1556 0x3c0c616846f0faa)))) (q (q (q (w 0x18fc3258e331162 0x2b429c886d0c76 0x2aaa05ac0b10b36 0xa2c012862f0d46) (w 0x38cc4b28f85058e 0x2b429c886d1ae2 0x2c405a859b0b9a 0x1a3c70d40b18aca)) (q (w 0x21b4317862d0516 0x119432c40b58b36 0x376c309853f0896 0x1f2412e80b51166) (w 0x30b43e787d5128a 0x227c45688b11e06 0x2c400f88a3015a 0x182c2cd85cb07ba))) (q (q (w 0x2d605888a703c6 0x30b407f89b90f9d 0x13446c088151162 0x3c140128d9310ee) (w 0x16dc1de8037088a 0x2b429c80b50b6a 0x2c4453801f1146 0x328a01bc59b1b72)) (q (w 0xd6c2db40b589a2 0x7cc2c181150052 0x21b431f80a909a2 0x229c2cd80ad0a72) (w 0x20d434880370162 0x8bc00f88a313a6 0xde01280b1114e 0x160c57b8bf10b21))))) (q (q (q (q (w 0x21b405484d103ee 0xdc2f580ad0a72 0x3a841c78f848163 0x32d409d41158aca) (w 0x2c426881f707c6 0x2a601b85eb0152 0x2c6039814502f5 0xeaa09dca9513ad)) (q (w 0x14f441484af1c2a 0x25d43ec875f0a76 0x21420a2c6830fae 0x22cc0a286850276) (w 0x227c43688ad10ca 0x2b429c801f1146 0x78e45380251162 0xcec5ee814709b5))) (q (q (w 0x3e142e085c3066a 0x7c05481e3071e 0x17ac2ea80ad0a72 0x337c45140a9806e) (w 0x64445941e3803e 0x20d405483470046 0x1a0c3ec86ef03c6 0x8e01280370baa)) (q (w 0x12bc1c78f871075 0x214429d853d028a 0x22b445986850276 0x14e42cf889f10da) (w 0x1f243eb8975015a 0x940f188350faa 0x228c34187d90dde 0x22c4453846f003e)))) (q (q (q (w 0x8c453846f17f2 0x1f5c4ba85eb1162 0x228c01b85d50d06 0x2a9c0494023803e) (w 0x160c6af86550cee 0x13442d680b50c3e 0x18ec0a38115114e 0x1fcc0358d45102a)) (q (w 0x940f188350046 0x22c4056853910da 0x1bbc38b875f0bd6 0x1a0c3ea87c90fb2) (w 0x7c45180370baa 0xde08087888047 0x8e45280231155 0x228c41a83751489))) (q (q (w 0x1ae01184f1003e 0x1ac07589311ded 0x228c452883513a6 0x1f1c414406b803e) (w 0x229417c8e87071e 0x8c29185131c36 0x10ea054c06b1166 0x1a1436686a90c5e)) (q (w 0x2a41af88a505f2 0x1c72035c06b1166 0x15dc3ce867f02da 0x1b342d686e708b6) (w 0x15242688d111e22 0x2b611a83248153 0x386c452861f1155 0x8c03585250a2a)))))))) (q (q (q (q (q (w 0x22cc0608814822b 0x7c45184f10a4e 0xa3c38940c18046 0x8d411882e70876) (w 0x125c0a684ca828b 0x45406088aa82db 0x1754533406b80d6 0xc4434184a1041e)) (q (w 0x166c37789c312f6 0x1a6445587e70fc6 0x13c400f88a306de 0x1c1a060c9470046) (w 0x11bc1d488b1071e 0x15ac2b787570a72 0x4041b680990f12 0x1e8a08ac01f1146))) (q (q (w 0x295c4588a8f1776 0x20d428d852f1c36 0x8c2788947022a 0x2294459806b114e) (w 0x3ac19240238182 0x306237834480d7 0x228c1c288910d59 0x25b401188a9003e)) (q (w 0x37d464d8070822b 0x98c36c877f0de6 0x2f046b280ff01e6 0x646307896d0bb2) (w 0x3c4417c8e850d5d 0x6420f1c5270d9a 0x176423783f50082 0x40e081821a8323)))) (q (q (q (w 0x78c4538b990322 0x18344598685022a 0x227c43688ad0c16 0x1f3c3ec86ef0c22) (w 0x1a0c3eb89750ef2 0x22a42ec801f1146 0x1f3c3d685a50046 0x176400f86110d06)) (q (w 0x386a08ac0231152 0x3b1461989ad0a36 0x22c452b86cb10da 0x317c4594191822a) (w 0x3c0434187cf0322 0x228c01188a90c22 0x198c0a54191803e 0x52e40a81f309a2))) (q (q (w 0x1f3a10dc0231e01 0x3c4434188b31022 0x22a400f88a30c7e 0x45445888ab0046) (w 0x8be10d8191114e 0x8d61fd843f06ad 0x7cc26889a70309 0x227c64881db102a)) (q (w 0x229c01086110f5a 0x22a453e80eb0322 0x1a0c3e7896d0046 0x17400f88a30436) (w 0x61411a8282830b 0x8417f88b3140e 0x184444f88ad041e 0x64445381151162))))) (q (q (q (q (w 0x1f5c3bc87ad045e 0x8c4548a7d01d6 0x86c34187cf12da 0x18442d4801f1146) (w 0x1eb401188a9003e 0x61610d86830f9e 0x13442a586cf0b25 0x283c40a84f103e6)) (q (w 0x1844451836f1bc6 0x22c401188a9003e 0x1f3c0c888a7022a 0x76e0c2821b0d06) (w 0x22cc36883df0295 0x1a0c3e7818503b6 0x22a400f86111146 0x229c08a88b10046))) (q (q (w 0x456452821b0322 0x283a0a5c54b0ec5 0x3a6c0a588b30a16 0x229408a883510da) (w 0x1f3c01188a90c22 0x86c00f88a30d06 0x61607c8a7c8297 0x8c454821b176d)) (q (w 0x20d400f88a30a02 0x52c4538191822a 0x22cc32b89d88297 0x22c408a80231152) (w 0x228c459850b0296 0x76e08a8835003e 0x38cc37f80a90bb5 0xbe436680d9059e)))) (q (q (q (w 0x22c4436854b1e22 0x2054268894503b6 0x1f3c4b68e9b030a 0x20d40a58cb30d06) (w 0x228c01188a9022a 0x22940c888a7003e 0x8e28985da803f 0xfe01f804706ad)) (q (w 0x3c6c25b88d503a9 0x3b42023c171023e 0x32944db864f0c92 0x1aa45e486aa8153) (w 0x2560918094822b 0x24ca0a5c36f174d 0xa3c4a7419195aa 0x222c350871d0446))) (q (q (w 0x177441141d58602 0x86e1ba8a3483b7 0x57a117c36f1711 0x976438883702aa) (w 0xaf412c83f10b49 0xb8c6fb8e7f0f8a 0x8bc12e801f0956 0x1eb44a287c9118a)) (q (w 0x1f643e787d50e62 0x204c4db828d104e 0x183410d880d0ca6 0x1a0c40f838f1046) (w 0x4bb 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,548888),(2,1026874044844417049),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,1376296),(17,1139534415615606897),(18,15504023604),(19,207993875794555024665588318212),(20,623994324093756107127457480757),(21,65288783462737805420044340),(25,66496823744035462549020689),(26,4462669919949758916085530609467525),(27,1878051627853062173),(28,871594416375427377095166386201),(31,1477236208819298311),(35,8117540287060575985716),(41,594281042772655960527213838468),(42,35893435875760034625076810092987433105),(45,127008761307271),(52,63145470000283397004509128841547497532),(53,846774597486805013),(65,5132046386948955325913233922572492),(66,1878069769794920473),(67,1130507421997170850),(68,1153058959735447774),(73,8301958157964865118341),(74,64987622045090663359455365),(76,194069506990109),(77,534854479835226631924347887669),(78,1697925784700100633),(83,563012081532968985),(84,9445872508400303440034),(85,468427692124086289),(86,8449455560355388366900),(88,64986551926765506207555719),(90,1013431976379170969),(91,1013428127953821748),(92,1017928976185000098),(93,673467491848248150193405566984),(94,119861130412236),(95,12987070839973862948949),(96,307043285808307049324398264348),(97,105015374389413),(99,515045321926098099812703469702),(104,68010268680586249578455185),(106,1153053461439013079),(108,139103322202328),(109,126458535805143),(110,1441220602986995729),(111,117108525670452),(112,72846304058987637320040653),(113,9335137995816192155860),(114,1153060607929049172),(115,1966243),(116,15436669071),(118,968389931717607590),(120,14942245541958624911366),(129,1387164216272003077),(130,1031428780621766708),(132,8264848494286016135264),(133,84122639949876),(135,86321663205428),(137,117107988783156),(138,77380587633869427754631340),(139,86321931657268),(141,84122639835188),(143,117108257234996),(144,86321663090740),(146,6235720156976780476548),(147,117107988668468),(148,5756068780064155664437),(149,8855139785649448198197),(150,7822104116319625445429),(151,16979877913),(157,5132068669567430998846772379639965),(158,1335401),(162,633894519419322388763752284212),(164,117658415718532),(165,1441220607819030569),(167,77380144830940816575168676),(171,1564835),(173,9445818456959042052256),(175,1080950232232017972),(179,9445872508951536083158),(181,64382088985431893978685492),(182,122060220711059),(184,117108995465268),(185,1878069770869022805),(186,9445818456959310487712),(188,139104395903166),(194,1531279404347662361),(196,67102393593621030745907342),(197,9224385467181551575197),(198,9224371956933029240979),(199,1139534415615672526),(200,11807051246229122359344),(201,123710025154764),(202,139102651064483),(203,77380144799411771899355281),(204,207259619737608),(205,940903646874263511160196374549),(208,1139533316036747426),(210,38487470710809),(211,85838345315539249942134796),(212,67102393467518591308046478),(213,619039843300095640392799936662),(215,8892344075504718160017),(216,9298118361792853803060),(217,7139717697535322645810782765695020),(218,465521675725584822268471689356),(219,623988277066311086771828523061),(220,626464157218677831915835392145),(221,138554371768461),(224,1072093857122443868022692323348),(225,97867676246166),(226,9445746396066402181280),(227,10330604557878645956628),(228,140752388317374),(229,9298113844446847803421),(230,1085494518890610847),(231,9298285040065083850942),(232,9445858998153123594415),(233,933473892937211103989964414984),(234,76473413496155762182078516),(235,2150158270771006118226982751887364),(237,125354526973976),(239,15571148963),(241,9335115474518580412573),(255,4868350298464477935320818852593777),(256,186922681524277),(257,139104396042430),(258,1085491220020134095),(261,1139534415615606868),(262,10268893316),(265,10920940921525658525704),(267,4807446121387851603921227706597510),(268,1387164214124453908),(269,68726725001245),(270,1130504672009945140),(271,10773348923201055662084),(272,10773348927599370608644),(273,95119098552372),(276,92919806599220),(277,125905424130100),(279,1878069771674361909),(280,125905692565556),(282,99135754586077220823400456),(283,774711505958502453),(284,1026915284316102788),(286,161631296610310),(294,1035923583082487942),(301,123709488275615),(302,571997213968904572893823565848),(303,1080981019094589574),(304,1387177408666705940),(305,14647097636781151133702),(312,1085491219482910825),(314,933516806482952131245741875241),(315,107),(316,3910993502291873857566),(318,138554572243049),(320,13577312602189103489072),(321,3969676942344038088528525418889584890446413828),(322,954848891298807869),(323,16980385951),(324,67103315863271821324558481),(325,102266259734690),(327,131955824976004),(328,517249969057446105599272303691146228449284),(330,1711543788650274861),(332,4132561611055247695909),(333,1441290984080728112),(335,8301967182756440096913),(337,7969961794035753451544),(341,139103657795741),(343,1441220607818833937),(346,89464348029142593092001817),(348,13135667104731418599501),(352,75868876875959185482023074),(353,132506252337342),(354,9297843628468399939605),(358,32522336530565199693055217815095060357337705889820),(360,131402243891334),(364,175925014814737),(370,13909926021396013850641),(371,9445818456958974656674),(375,1085469776657268881),(380,139103322169534),(381,563003286044237884),(382,1153040266292764879),(384,1466420),(385,6420241645857945133108),(386,34714767393885434898098191061512039516412014067753),(389,8301994186211859808392),(390,1013430326977044532),(395,1441321209106374676),(396,77380587431177754084917405),(397,101165137297460),(398,89469365773264254690205734),(399,846777896962129972),(400,846777896961998900),(401,828760198978109492),(402,846774597487591476),(403,846777896022474804),(404,1139543211977121844),(408,53174799168554637821224831493932834841),(415,12416524340),(416,12416393268),(419,101716101103669),(420,138546787024920),(422,12101532530699875459097),(424,1139543210768965794),(425,109414159106183),(427,1477236208819552264),(428,7933032301282316247190),(430,37480722248663321169739820),(435,954848891298914397),(436,1711436584052023325),(440,175924880678941),(445,77380144830929270763659426),(446,67101729398243836627697809),(447,1139514621251829917),(448,103915459944500),(449,139100905906228),(451,5679337158002905140103077129609241),(452,851282595698409525),(453,812186592599971418775486529540),(454,118209446723743),(459,105014904504479),(461,8191196629828961018006),(462,1040429382202810518),(467,108306593292313),(471,80273342496835),(472,574473397570296917097165570196),(473,1777731),(474,887298196832829572),(475,896305396087570564),(476,950348591616016516),(477,124804368744580),(479,1387155418434150425),(481,32038969460243922501705732),(482,17181663391),(483,11953940565911115702276),(488,131956026753228),(489,125358017388676),(490,125358554259588),(493,179225630400518),(495,1878047778421514265),(496,15385147554161062486037),(498,117661570228358),(499,126457663250566),(500,5111711973283449530799767854121013),(501,999917328870719647),(510,12101532540045589946385),(511,15089756444153048276996),(512,231454446231637),(513,1787965337627672585),(514,15053020595190753755202),(516,923326993851793540),(518,132506655137951),(519,932334193106534532),(521,6979829808),(522,986377388634980484),(523,132506655138011),(526,1477237858623922246),(527,1153054010657570978),(535,1080995317242536077),(536,76171182027723709994508341),(540,65894427121817113412665477),(541,1564844),(545,1139534415213011106),(546,108312969494662),(548,122416283436329225825755142),(551,9445795938960769785909),(553,7637744768020833730696),(554,1126017567943016582),(556,8080529676185585819798),(557,1076479072627450006),(558,14499438108649850052614),(564,1002837821204430753408714555423),(570,911230263721344433026392399889),(571,15369682996),(580,76473782525628771802038429),(581,517249969057418876661654349337364661649452),(582,65289927088808932613865604),(584,117112150016204),(588,711649014467035166),(589,1711436584253612092),(595,1044962122311327879),(596,8523224508507888689204),(598,207266331369517),(599,193520556744781),(601,1842040974185308206),(607,1878069770868662313),(609,3080233),(611,9298122845599056699433),(625,1013431426018943109),(626,67103463518287554891948182),(627,8302016734450324480084),(628,419248647384129168389729448956387878027268),(629,138548733771828),(630,1013428677844287623),(636,20771459326487225480858085001590751248),(637,13577312605487772336169),(646,139103321694260),(664,8892402627247877898409),(666,1139532216122646624),(667,5192920848324896140774745310879897),(672,1576312102623756318),(675,7969952822025702842501),(678,990910679572783251),(684,13577366650333441073193),(686,9298140911131769929789),(689,8080529675635695755414),(691,828757449729155124),(697,5903665250101810143293),(700,1531279404347858969),(701,10920927384338698674184),(702,76171218979794942963597436),(703,3837202013051022352392),(704,140752186753183),(705,594281042514392541241344729220),(706,101166211055668),(707,7342632892738548441140),(709,1002763471934474052088797610015),(715,1013428677709635731),(716,104465953898548),(718,15436906723),(726,123709487784083),(727,968389381894430870),(728,9335020892328060756020),(729,11364221286678826614837),(739,619042261483807790925434208406),(755,9298240002418871074913),(762,89471357805394803795492870),(763,9445818464106941096017),(766,549707644132933932576710770832),(769,9297906693159451525150),(770,555403963680349886941672969790262272868396),(771,8191322758105713942663),(772,986407079945412756),(778,479138177808791629217784604360470814015516),(779,1603350193800781901),(780,175930249535519),(781,1085492319665905854),(782,139104395567156),(783,1040455223410811033),(794,1711436583985127484),(795,4868350302091661362178905274310806),(796,62124084871185),(798,68010231742054406217244806),(806,68725181227033),(808,1080995317645164718),(816,9335178533711067709628),(818,1441220607818932253),(819,468400752277372953),(832,117658214178877),(835,1080987620459790493),(845,126037305659656299185086516),(846,1153060608331669711),(847,1139542661952815261),(848,103366442385460),(850,1139542661952872654),(858,4868332968511709939883488708722821),(860,851275997957562420),(874,1751936540138848260),(875,10671562804),(876,1769950938648330244),(877,1787965337157812228),(879,1751958533056086060),(880,1823994134176776196),(881,1819512527466668073),(882,6936777507566152359988),(884,1697903792789823493),(885,231453372358724),(887,3547445),(890,1139534965237276850),(891,940911810001746959790855135324),(892,828760199582089268),(893,3481873),(894,591788537418144567137638875270),(895,1139514621251829812),(896,11807069267783719944254),(897,3318037),(898,3350805),(899,139104395968702),(901,152464114477134587713712420648475194359824),(902,262470492037476332793191841836),(904,9445872480361213345844),(905,9445813951710079991958),(906,3514649),(907,3547417),(908,3547421),(909,828756900309024820),(910,846777896961876020),(911,3219749),(912,3252517),(914,9224304386441984860310),(916,3910993494594822594566),(918,186923151433795),(919,31433842382078812268707848),(920,3547433),(922,14352044320389790793794),(923,1783483730447679532),(924,14499618272979467206722),(925,1819512527466643500),(926,1842030525603495980),(928,968361341596360756),(929,8560320698775009263749),(930,68725651185700),(931,9445872508950931800237),(933,8486430124843791220886),(934,307041168527758110209454997532),(935,207266331320373),(937,1139532216055480348),(938,13577312604388730732561),(940,2629745),(943,3547457),(944,3187015),(945,1139543211775377460),(946,3252549),(947,262463237929012188375112933380),(949,57176282529800),(953,8744698052668835012676),(954,7637807818416556523665),(955,8449455560357066211380),(956,3514697),(957,9335137987015602331700),(958,14942340130748496445506),(959,14610298737421724516418),(960,8117535783463230349364),(962,3318111),(963,175934679261237),(965,563009333223923780),(966,196277657444437),(967,32040039506528530462162974),(970,208915598762037),(971,64382089098034530724585524),(972,80273342496875),(975,1026900988382969956),(978,959348643239198748),(979,7584096350),(980,954843394345042004),(982,3416421),(983,118209849319476),(984,9335137996365679403184),(985,139104395993295),(986,1391669466240679972),(989,3837377681477190844452),(990,101166076821556),(991,1134987379439861884),(992,72844311508854062303027252),(993,7859209280796557885492),(994,4095654608808867905580),(996,3481969),(997,117657543164036),(998,126453636186244),(1000,1013431976379195590),(1001,57176282546196),(1005,684627416702812184),(1006,1008886589873487968),(1007,57177356312596),(1008,3416373),(1010,103365435752500),(1013,725163654659670032),(1015,96217536315444),(1016,657604719426961424),(1018,139098758258740),(1019,91269733990452),(1020,8264825944947502260245),(1026,57178631512081),(1027,1008859096579031064),(1032,1878069770868924493),(1035,702645110458195989),(1036,76473413554725100480798930),(1037,5608481308422950846488),(1044,6979829820),(1048,12101519022650443505689),(1049,13134644792564009181269),(1052,548905),(1053,500916249433740747871160036878566971506754),(1060,963856092365234197),(1065,8855121764102300934165),(1066,175930249560117),(1067,12349366422),(1073,138551283908638),(1074,68726456565813),(1077,125906699231284),(1079,68727060791341),(1080,7047417433565053485108),(1081,277318820447446740839849852944),(1082,55617007907890002828402740),(1084,9335137994716478775348),(1085,83572547723273),(1086,1139543212379357236),(1087,5192923328738667914020240177209492),(1089,139104194666718),(1091,860291444220592181),(1094,77380587593326032367927348),(1095,55617155432282650738925620),(1097,7859159753297231028276),(1098,137454121795636),(1099,851272699623800885),(1100,4624924244112600370573806167687221),(1102,139103389237300),(1104,1387164214594281513),(1111,702645114753835061),(1114,1130504672546816052),(1115,138548934582325),(1116,963854442897129524),(1117,8117540287063797243956),(1118,1035951624051941529),(1119,127558852731087),(1120,846777894947946533),(1121,104463873523764),(1122,208915598770235),(1123,229256563433492),(1124,77380144799411770892738717),(1126,1878056573977665577),(1128,1445714860993978404),(1134,140753462059223),(1135,972894630654484501),(1136,17614238573113873849913672600012554271),(1137,140754468700333),(1138,193529013575777),(1140,633901773527669425848832401556),(1142,3925075450783760369066426662858031348259635206),(1148,202326246514729),(1155,3910970977696532979718),(1161,1080948030725062686),(1165,1134975282261426206),(1166,1040384843726528537),(1169,968378385436033177),(1170,1878056575655387177),(1174,10920940892388331790341),(1176,118207768854580),(1178,120410818732189),(1179,114861382656086964934451244),(1180,1603372184033337429),(1181,633901773564607956040912707746),(1182,563009333559468052),(1183,1878069770600489013),(1184,1387155418501259289),(1185,1153058959533637794),(1186,3416445),(1189,1071984270166614182),(1190,140753462083795),(1191,828760199515095190),(1192,4888573270623716088259826576039988),(1194,1130524467246309524),(1195,59152755433118627762520994345885483044),(1196,140754468831452),(1197,169328347684889),(1203,1139534412461129885),(1204,101166211129494),(1205,1153043562746863769),(1206,3416405),(1208,9335137996365948010692),(1210,3514721),(1211,436900847075950640),(1212,34088887427108),(1214,140754468831420),(1215,1085491219684073617),(1219,1335449),(1220,972895730300870806),(1221,9445872508951536042172),(1222,9224457526423246438562),(1223,968375086901174407),(1226,1044962122311327951),(1227,6003850754157854623380473691291652),(1228,1387137825308483604),(1230,1711543788650594349),(1231,21476401200),(1233,9335025395928627650713),(1235,101715093651496),(1238,9445872508949925167261),(1240,454910295165706260),(1242,59847953106111429574983815),(1243,12819202210),(1245,32988905996324),(1246,3514709),(1247,725163659088871452),(1248,1153060607593250925),(1250,2629736),(1253,116010826121366),(1255,139103322153148),(1257,68725181423645),(1258,563003283292266521),(1259,626473226191728006767756697757),(1263,68725986803741),(1264,954842291477291049),(1266,175930249445405),(1268,140754468847838),(1270,1085495069049110694),(1276,563003286044246076),(1277,563003285909930044),(1280,12102532343011962634308),(1282,9335097462319832735908),(1283,1531292598890307652),(1284,13134550210373489172521),(1286,57181114957904),(1289,89464348029142593159110694),(1293,132506655170758),(1294,563005484933226556),(1295,208924121587765),(1296,1387177410411536409),(1297,563003285439946777),(1298,169333179719700),(1299,34088887427092),(1301,193521630584924),(1302,9335133491666540486862),(1304,9445818464106941382829),(1305,138000387637410),(1306,68726725001276),(1307,68726724927536),(1308,14647012049144898576388),(1310,153941761531912),(1311,1751958533391613983),(1316,1139543211775852706),(1322,1711436584387780685),(1323,139104395911375),(1325,1387177408666705956),(1333,12101573076292473503812),(1334,137454927200319),(1336,16107995241),(1338,1783483730783207455),(1339,12101573074642400837702),(1342,186923755413524),(1343,8560320698774472466596),(1346,71333560125763489279221905),(1352,1585320401457291293),(1354,1126026915335233695),(1357,140754468847806),(1358,1657456611449176112),(1359,122060220833945),(1361,118209849376915),(1362,208915598770229),(1363,137454927200415),(1364,1261037035473543173),(1365,139104060407996),(1367,8781695141208057888974),(1368,62870636653085369849487502),(1369,105007387418644),(1370,270245116378267668),(1372,8449599696438547423365),(1374,10920927384338228887577),(1376,117108659953811),(1377,113260906021007),(1378,4868332964280174423327107244474504),(1379,594278926303732231058777817224),(1380,186926976696405),(1381,131951194325124),(1382,175925887311889),(1388,972895731307806868),(1389,1711436585461653564),(1390,4612172464368527114300),(1391,175929444237329),(1392,9445818464106941358256),(1393,113260906135695),(1394,10920940892388331929625),(1395,10920981424784978264089),(1397,72845455265533977341075592),(1398,1044962122512515238),(1399,66497856833787026402869393),(1402,8523409190731657134287),(1405,1153058958661370015),(1407,562996686692261913),(1409,109413756452999),(1411,567044850418962585529831628948),(1416,1035946126090641542),(1417,77380144799408473029337248),(1419,8892402629996791070865),(1421,1013431976379195542),(1423,1044962122310688903),(1424,76473265944715673285705885),(1425,1071983720276738214),(1427,5192923331761425220963724154306720),(1428,1013428677844189334),(1431,131956697014313),(1434,14020088505352013185053),(1437,1153060605177249967),(1439,1013428677844287638),(1440,131951059410985),(1443,72846082459336082153635976),(1447,69823804902881143901438114),(1449,153941761663001),(1451,140753461821619),(1455,7969961830870466764935),(1456,9445818455308029493410),(1457,138553901416509),(1458,1085494519158980814),(1459,1842030525804879918),(1461,1130533264211607716),(1463,1135032458745126981),(1466,125354929627166),(1467,125358553505876),(1468,1080989269122424916),(1471,77380144799411770892746909),(1473,138553766936681),(1476,1878069771674361916),(1477,1139534415213011140),(1478,132506655146153),(1479,132506655170729),(1480,193528878342238),(1481,972894631259168916),(1484,12101573076292473487368),(1485,140754468716734),(1486,123314603042287727034376258),(1487,1261030437598470149),(1488,1585320401323122719),(1489,307042983687519092713074475052),(1490,7464798320405253933127126865420336),(1491,175929444237353),(1492,175934544945193),(1493,14966202465),(1494,12752191651),(1497,229254953140309),(1498,2435105338364073656324),(1499,57181383393365),(1502,8191327264456402321558),(1503,123709488152729),(1504,1531277205727518788),(1505,1153060607257723039),(1506,1585320401255964703),(1507,1261054626988498963),(1510,89464348029139843910148101),(1512,8449622214436684669076),(1513,207993875794555023565875363844),(1515,59153161093694333277679636634717765660),(1517,1153060609606656188),(1520,1153058959735447742),(1521,25300533296),(1522,6979813424),(1523,7583793193),(1525,132506655170726),(1526,1585329197751640141),(1527,119996218156275477900419097),(1530,153934379556886),(1531,13135216812939207835715),(1532,1585335794821406800),(1533,208924121587772),(1534,990910129817288852),(1540,208915598762076),(1541,1135025313731870844),(1543,1085495069048881318),(1544,208915598639163),(1546,1261054627659587589),(1547,67103352950414751847989380),(1548,1022438075987951764),(1551,1135029716073283614),(1552,8892375605650248040624),(1553,168797668150216573936684183442075429158916),(1554,968378385436033183),(1555,130857119236286),(1557,8486515704233505497222),(1558,3080305),(1561,139104395952316),(1566,999917329072046230),(1567,981897982155882520),(1572,1004420928631373854),(1573,122609975451678),(1574,118209849475231),(1577,1585335794821480533),(1578,1585335794821480477),(1579,1139537714419056815),(1583,1878069770600489028),(1588,8855509139100794634438),(1591,66498484090639526938181777),(1592,139104395894989),(1596,53198639737299335484866695),(1597,12987985065750416711748),(1598,186931204554819),(1599,130307430326404),(1602,16108011625),(1605,1585320400517718047),(1613,193520556818449),(1614,9445872513900143747292),(1616,114856513184054455839531061),(1618,1153060608801079458),(1623,62870636653085369849487496),(1629,972895731307823254),(1632,9445732866023583219874),(1634,12101573076290526978065),(1635,1013427027301343385),(1636,1441220604396478512),(1637,972895731307823239),(1638,1531276106215890964),(1639,990910679573217413),(1640,1531292599292960835),(1641,1261037034668236822),(1644,76473413523137769741950997),(1647,169330495365149),(1649,1013431976379072665),(1654,1153054009651085471),(1655,9335178530960543547549),(1657,8449599695888791535749),(1660,972895731106570390),(1661,972894631594926228),(1663,237502900961340),(1664,1040450275608510671),(1665,77380144857964063606808745),(1667,175926021529617),(1668,77380144799410672119259281),(1670,1080994217999245484),(1671,2515281262251981731506388558430236),(1674,72846340682231216505757705),(1675,9335137996365948010660),(1678,1531292599561445461),(1679,153933305790481),(1680,193520556695583),(1682,7584096323),(1683,169328347684884),(1685,1139528917520195737),(1688,8781695141205238923414),(1689,116561924366501),(1691,9445746396616225120464),(1696,193520556802065),(1698,1657386792662138897),(1702,13577312605488242360361),(1703,13577880060690558484521),(1704,1711436585126035509),(1705,128108541542441),(1706,9445818460806795878576),(1708,69521425955105635693084806),(1709,1013431426018992285),(1711,120411020517526),(1712,1657456611449176161),(1713,8560329705974331129990),(1717,126457663250599),(1720,139104396026076),(1722,1026938374059368485),(1725,1134986279256858705),(1727,75566055071195379098886291),(1728,8892402627796626940069),(1730,13577312605488242499632),(1731,1333122667058069521),(1732,139104060448988),(1733,139104060448981),(1735,1153060607592603709),(1736,1008926177124515936),(1738,1153060608667254963),(1739,1130524467044843668),(1745,127558852845743),(1749,1126030763625906338),(1754,139104396026044),(1759,968375086901149849),(1760,7969822190145161552008),(1763,309519165997544756919495245870),(1764,65289853400915678338285701),(1768,1085495069049110726),(1769,1126030763625349168),(1770,21476401329),(1772,1135026966690889852),(1773,1711436585126027349),(1774,126458468614348),(1775,130870057134768111030018056),(1781,277331515939669825596911108140),(1782,12102005474083972915225),(1783,1697925785773842473),(1786,1477237858758156356),(1787,13577312604388730732585),(1788,1441214007326769193),(1790,1711436585125765173),(1794,11363685297294435385397),(1796,13429788191944442781740),(1797,111225344864159682288812109),(1800,13577312605488242360365),(1801,2292174755704676234238832587186220),(1804,11843877110563008741424),(1815,53199193144132843315757192),(1817,1153060607727730850),(1819,2150158270771006118244576347389983),(1820,1085469776657326242),(1826,141302344679536),(1827,9335178522163913654445),(1828,1657456062096015377),(1829,1335320),(1830,139104396042409),(1832,12101532533448654258181),(1839,549697972062271710891632468118),(1840,93098061459254595310223364),(1841,105016045478050),(1842,467996952005378106702003716232),(1843,8264843990133075779605),(1855,13577312604388730724400),(1856,1531270603892400133),(1859,139103724904655),(1860,633901772937351095292698001564),(1865,619042563678369192688057835670),(1866,7342632901535245418628),(1868,13577744987886713684072),(1869,229253879078941),(1872,175929444253713),(1874,137453852942447),(1875,102768140539741981528203284),(1876,8523413693229088104591),(1879,9445872503452903686301),(1880,140754468593854),(1881,1076464776895651990),(1883,1139543212782575778),(1886,1026943871617933408),(1887,1139543212447031458),(1890,1139543209560785053),(1892,123709488275609),(1894,9445872503451293073565),(1895,75566055071188231870718099),(1896,9445872508401847091374),(1898,9445872513899338244253),(1900,13577871053491303743529),(1903,14906410425567597281333),(1904,75566719199019674828529817),(1905,71334740861516989099909265),(1907,9335092956520309342367),(1908,153933305774097),(1910,138001461330070),(1911,111225344864159680141066285),(1913,123709488275606),(1916,1035913686403424277),(1917,1842034377115516977),(1918,1026913084621266974),(1924,15436906601),(1928,139104194666711),(1934,2751668244),(1935,14905446626656480796713),(1936,68726456565789),(1940,9335083949870810767524),(1942,9445872501254350430382),(1943,77380587548292787960299677),(1944,9335092956520309342365),(1945,1819512527667970077),(1946,125358352932996),(1949,126457864577158),(1950,1031444175731146949),(1952,10921224649951651635225),(1954,9445872508949924954269),(1956,139104396050663),(1958,7584096348),(1960,8265100695865148883040),(1961,963854442695893129),(1962,104464745939091),(1963,101166211129497),(1966,139103389237435),(1968,1040435979473903751),(1969,193522435891277),(1972,262470492037476332793191866409),(1973,1585329197751574557),(1974,193520556679197),(1975,9445818464107209818161),(1977,11806479219254102499369),(1979,57178765828125),(1981,14905446650295980785710),(1982,175926021627933),(1983,12101532525199028715525),(1985,15302156393),(1986,1080994767486828734),(1991,153934245339143),(1992,933473892937211103989964546073),(1993,995412629462950021),(1995,77380144799408472895103136),(1996,6936696433976968110220),(1997,1333091880732491801),(1998,207266330877972),(1999,122406174444903459155132420),(2005,123622995615119364350681094),(2011,1040450275608535175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2748102 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9744e287870049 0xa9e435801e84bb 0x1f3a12ec25d1049 0x178c12e42c7927e) (w 0x2e3c2f4801e84bb 0x974415882503b6 0xbfe27886f6859f 0x12440d82d1037a)) (q (w 0x7d43678ab1019e 0xd16406808f090a 0x23821adcd2108d1 0x185c0d9c1b31a42) (w 0x206c4c7881e86f3 0x2034409833f10e2 0xb5c1bc43858602 0x1d7c3d689750756))) (q (q (w 0x1a0c3ec87cf0fae 0x10021bcc82906ca 0x19bc3f1881d0c16 0x12143678345016e) (w 0xe1400f83791042 0xe3c4138003101a 0x26dc14683a1101e 0x94411863f059e)) (q (w 0xe64177881f104a 0x2de409825d1056 0x277c3058b171041 0x1ae405b421b8436) (w 0xe3c177821b101a 0x18fc4098399073e 0x2de12e882b104a 0x91400f806d0afd)))) (q (q (q (w 0x2714683421b8476 0x88c19f8268868b 0xd1400f85ef1c72 0xe3c05b87e90436) (w 0x20ac40989b70732 0x219441282cf04ba 0xffa05bc38f059e 0x761fd83f5003a)) (q (w 0x72e1b381cb1099 0x26f43f38ca10949 0x3fc18987490dde 0x1044299421b86de) (w 0x11cc3aa425d880e 0x49603f8124859f 0x30cc63883510179 0x147c24e888101ca))) (q (q (w 0x1b440b340e58da2 0xd162ee868282cf 0xd460b389010f9e 0x399419c807d0419) (w 0x83c6ba8343047e 0x1abc6ca831106fe 0xde62938881089e 0x26b43148193083d)) (q (w 0x3a6c41f8ec506f2 0xd443f086d11102 0x3960b380e511de 0xc041a08b3b1119) (w 0x22043d9818f01ca 0x1d7c03440e58da2 0x25d43e789450fb2 0x8ac00f40698fae))))) (q (q (q (q (w 0x8ae0a387ee831f 0xd46257878f0ad5 0x2bac3e08caf0605 0xde633c83208607) (w 0x19ba03bc077003d 0x9b400f43858c4a 0x1adc681843a84db 0x18fc2aa85311b22)) (q (w 0x1f921cac5ef117e 0x20a41af836f0446 0xe546d58c27071e 0x243431f88850bba) (w 0x245c5c68675171e 0x10ea1cac8ff1c9a 0xcf41a686b70bee 0x1f5c3bc88ff0982))) (q (q (w 0x166c75e867d003e 0x18fc2e883d7072a 0x166c1ca8ebd0d06 0x1b0c6ea8ae0869b) (w 0xc9406f88f08793 0x83c14b838706be 0xeac1d68a131082 0x234c48889e504aa)) (q (w 0x85406f81fa87eb 0x10dc2d380cb1832 0x23c430581bb0866 0x1cdc2418bef0cda) (w 0xb8416b82dd0ffe 0x245c30c83f505aa 0x1cc43d683c90d96 0x1f643e7875f0e2e)))) (q (q (q (w 0x21745718d910d06 0x244445f855f0aaa 0x19d400f863f11a6 0x24341ca8ebd0cfa) (w 0x20841a6823b0b36 0x37b46c0434d91fe 0x37c19583250ba2 0x1cdc5f788f10f2e)) (q (w 0x1c5c3bc83ab05ae 0x1f643eb88410ebe 0xd7c1b7837506ca 0x1b2c4148683122e) (w 0x217413d828d071e 0x2a9c6d58c270112 0x19f42cd8ebd069a 0x234c44289110cea))) (q (q (w 0x20841ca801f0c7e 0x51c1a0871a8657 0xd963138d90869b 0xe5627084370179) (w 0x2e6c75886a90d56 0xd7c340890b0d0a 0x138429480bc87eb 0x23c7cc81b487ff)) (q (w 0x199a0dac27f0702 0x1b94565440185c6 0x397c35c815f030e 0x154c10481cd03ba) (w 0xe847b0839d0386 0x2dbc48d41cd8602 0x3bf40128860873b 0xeac70c897c8817)))))) (q (q (q (q (q (w 0x10ec31d838f0706 0x102c78886cd05f2 0x21a419f801f05c6 0x25f415486a08817) (w 0x1b3417c843b0e22 0x102e434840b109e 0x175c430802510bd 0x194c42781d48823)) (q (w 0xe3c147859883ab 0xb8c1af83ab0e3a 0x1d7c0ea801f17ce 0xc0420886830fb2) (w 0x247443041d58ca6 0x21740ea833f003e 0x75642d88690816 0x219c427887d10c1))) (q (q (w 0x2eb20eac86903aa 0x3ac41ca415782ae 0x30cc365876312fa 0x1874205c8810876) (w 0x3c7407a83c28823 0x1554002836481eb 0x1c1c6da897d05f2 0x187452b843b0d96)) (q (w 0x106e5f7873686cb 0xf74265832f0ba5 0x2f6a197c5490c82 0x18ec77744298d0a) (w 0x14e429d86c90e1a 0x11b44ba87c90ad6 0x28343eb87d508ce 0x156c1e844358d06)))) (q (q (q (w 0x2e7464544378aaa 0x10fe1b58b670e1a 0x25c2056c1210159 0x1b2c56541218be2) (w 0x377475b895888bf 0x10542078acb08be 0xf042d4878d0812 0x7c3cf82150bbe)) (q (w 0x11a6267848c88bf 0x117e3e5845f0f52 0x8245658beb0f99 0x101224bc3b508db) (w 0x128450384f91f56 0x12863678d36893f 0xf4c79a84cd0a3a 0x1f2c565849707aa))) (q (q (w 0x1f2c0ca83d4892f 0xfda0cac3b51136 0x6943bc801f1a2a 0x2ac1eb87d70fe2) (w 0xeec56585cf0d06 0xed41048445077a 0x121eac4970fba 0x17bc00f84c31bde)) (q (w 0x6543cf8acb07aa 0xed47c184970fba 0xf5624d82fa832b 0xed472581950f99) (w 0x11161af806a832b 0x6561da846d0329 0x4be3df812f1c95 0x132a1dac7cb08d2))))) (q (q (q (q (w 0xa0a234c3b9076e 0x15b427b846307e2 0x3db423485390ad6 0x4c403387ad12ea) (w 0x1f4c3b587cf0fae 0x21e43cf85dd0d06 0xeec3cc8f1d003e 0x4bc1da87db075e)) (q (w 0x645c587dd1596 0x1f2c3df81950b62 0x15ac29c87628507 0x2b2c34187d712ea) (w 0x13c43e58b8b0fba 0x1efc14180eb096a 0x11a60ca812f0772 0x17542ee80830f3d))) (q (q (w 0xa0c07584b508d2 0x1f2c5c58409081e 0x6543df812f0772 0x225c6da40839596) (w 0x2b2c09086210b76 0x12d2141c1950776 0x11a607580f70ea6 0xd7c1b687531865)) (q (w 0x1a0c3ec86ef0626 0x2b2c141879f0bba 0xed43ed808308d2 0x1efc09783b9081e) (w 0x157c60b4083832a 0x103c2048415017a 0x25d401c8499025e 0x1a0c3ec87d70e2e)))) (q (q (q (w 0x136c3d483af0f32 0xed62b2808302b2 0x177400f81210f3d 0x6541dd8acb0bd2) (w 0xed63df83b50243 0x1efa141c2830f7d 0x10541da8c3f08be 0xa0c097840f0812)) (q (w 0x11b60a085ae88bf 0x11c43f881f10249 0x129407580f3003a 0x126469084af080a) (w 0x25d45e0801908da 0x1f5c4b68e9b0ef2 0xf0422f86830f9e 0xebc3cc82830f3e))) (q (q (w 0x1ea405e83b9076e 0x30fc3df81210106 0x103c2048415076a 0x2243e64019825e) (w 0x105405e86850a96 0x1b44097840f0812 0x1efc00c87dd1596 0x20e1e083de8033)) (q (w 0x4ba090c4f11865 0x152c0c94125802a 0x5260a98148825f 0x10e20bac6cf02e9) (w 0x5bc0b541938246 0x38620380e082d7 0xad20b7cd5b0c79 0xd042c342838bc2))))))) (q (q (q (q (q (q (w 0x4161a08104856b 0xb9a1dac3410951 0x39c2c142e78d9e 0x10e630087c487bf) (w 0x223a22fc5ff1bd5 0x17745db449786de 0x2600480348933 0xca01ac28f03fd)) (q (w 0x7c402a40338bc6 0x7fe005895080ab 0x8d2252c6cb1275 0x3f474042358bba) (w 0xc0442b894e81fb 0x1be404383788953 0xbc400f40878cf2 0xbce179801e85e3))) (q (q (w 0x7a112c225003d 0x17c400f42238446 0x12ae2f6801e86f3 0x7a25ac5ef003d) (w 0xbb400f42f785ee 0xbae175801e85db 0x7a03fc07f003d 0x1ec00f407d80fa)) (q (w 0x1d603a801e80f7 0x7a114c229003d 0xcfc00f43438686 0x996132801e867f) (w 0x7a11fc23f003d 0x91c00f42418482 0x916122801e848f 0x7a113c227003d)))) (q (q (q (w 0x90c00f422d845a 0x9a6134801e8487 0x7a133c267003d 0x9ac00f426f84de) (w 0x936127824c803f 0x8da11cc24f0471 0x93c2fc4237849e 0x206127808084d7)) (q (w 0x2272127c24f068d 0x6409283b90776 0x83c03540198f7e 0xd1e27a8ba080d7) (w 0x1f341db8a1b1595 0x13e60c785b889c3 0x8da282c2c70d05 0x8de2da85b90552))) (q (q (w 0x1f32297cb570669 0xedc1dd8acb1ba2 0x14c656587cd096a 0x14c2246c48d0f95) (w 0x392c2464531930e 0x14ce0ac87cb099e 0x14fe18083411125 0x1e7c1e085dd0f75)) (q (w 0x45c193820f031e 0x269c207835f0aba 0x56472584150812 0x14cc3d480190d22) (w 0x13e61bc84f88a87 0x14cc3d485431439 0xeec27c879f0032 0x12322a1cacb032a))))) (q (q (q (q (w 0x13fc3ee80bd09a2 0x6429987a90a86 0x392c20784150812 0x1344151440982b2) (w 0x1f3a151c7cb02b2 0x1f74341840f82e6 0x14cc3d485df0546 0x1e7a204c4090032)) (q (w 0x564725840909c2 0x56472584e08813 0x14143ee44158f3e 0x6420a85df0546) (w 0x14c420485330f52 0x10262ee879e8547 0x1f3412284b513d9 0x172a20ac3bb1596))) (q (q (w 0x2b2c31f81df076e 0x10c14841df8776 0x2af4141857b14b6 0x1f32141c06f042a) (w 0xa0c3cf82370bd6 0xebc78e8bf501de 0xeec0ca8acb0f32 0x1f3c4a286ef0e62)) (q (w 0x1a0c3ec87171552 0xa8c3ed80190bd2 0x2b2c25a81de846f 0x8de11b841483bf) (w 0x17a478e84451051 0x215c19e833f071e 0x132c1dc82070412 0xc0415187db0a96)))) (q (q (q (w 0x13e42044207846e 0x65456586830986 0x6920cac2370776 0x215c3cf833f0336) (w 0xf5c1db87a906ae 0x4c42a582071636 0x25143bc816302c2 0x1f643e787d70e2e)) (q (w 0xa8c3ed8019032a 0x1bc20a4019846e 0x6615187db0032 0x1f3c4a2849b00d1) (w 0x1f5c4ba856f0882 0x1f3448e81de8337 0x1f7415187db046e 0x8263e582078032))) (q (q (w 0x7a148c1f5168d 0x24a21d7c245096a 0x81a1ddcb8317d6 0x81e1a1807d1546) (w 0x36fa1ddc3bb04f9 0x1c7c73044098686 0x25b407e8e50882b 0x11163eb87790f9e)) (q (w 0x70c1d083590bf9 0x1ec067448d82a6 0x82224dc08d05e2 0x9141dd44f98486) (w 0x58c1d6868304a6 0x1f8438a87570f9e 0xdb469389290e92 0x126c057425381ee)))))) (q (q (q (q (q (w 0x16241f183b703c2 0xfac2c68457049e 0x1b2405c80b5098a 0xc2454a81cf15f6) (w 0x180c776867d0cfe 0x6fc44d8969067a 0x941ce40af8742 0xcdc0d2824f123a)) (q (w 0xfac0d583d70cf2 0x2bc12283a1037e 0x1794200439d905a 0x19dc0e78afb1c8a) (w 0x8ec1d0882d073a 0x338a1cec0af048a 0x73e0e786c90b92 0xbd431584830cd9))) (q (q (w 0x5dc7c28dd9091a 0xcdc2e485c507ba 0x28cc05a84c507d6 0x73c33b86790d16) (w 0xe840578249073a 0x192c7c240af9136 0xbb414541778746 0x31ec1ed424985e6)) (q (w 0x10403886f10ec2 0x2332020c46f07f6 0x3b62038cbb30ae6 0x354217acaab08de) (w 0x1b2c7a2439d89fe 0xf6e04f824c876f 0x12606780490195 0x37040c181430411)))) (q (q (q (w 0x32c03b82088197 0x1006010821e87f7 0x30fa246c22504cd 0xcea282c5110a3a) (w 0x1d2a28ec24302aa 0x14c62478cbb19f2 0x18b450282271641 0xc5607783148a67)) (q (w 0x23fc2478d01121d 0x51c6af454391e2 0x208447f85431b22 0x4642478cfa8a87) (w 0x153e12284088a93 0x208447f85490a85 0x51c298454391e2 0x152621586ae8a63))) (q (q (w 0x7f22a8c2d5003d 0x5fe0c0817f00fe 0x47c28e836d1565 0x51c0bf80eb1ea2) (w 0x1d0a0bfc8410686 0x7f6255859b045a 0x102413783070491 0x3724065451d8686)) (q (w 0x46c11483268aaf 0x15860258b5e8abb 0x9ba103c245040d 0x30e19d83390186) (w 0xc1c19d823f0515 0x1ef22b9c94f136e 0x12d41374577831e 0x1d941e3426f848a))))) (q (q (q (q (w 0x15ee12285cc878f 0x15fe12284ab15d9 0xd041808497174d 0x23c03a8c788b07) (w 0x30c136458785e2 0xcd473182688187 0x19a4252854884db 0x18fc2aa8d910c4e)) (q (w 0x1a7434288850112 0x221443e890e894b 0x10ac0e84549922e 0x189c21486a70dfe) (w 0x22448741d18d0a 0x10a634288ff0aaa 0x12942f589b11219 0x31c44788101121e))) (q (q (w 0x23fc52b84291b22 0x12941db8840894b 0x22142a484291b22 0x10a648b88ff14ae) (w 0x49600580110249 0xf9c61e84db0991 0x15261078266894b 0x19c22c6c0050691)) (q (w 0x9a217ec64505fa 0x8fc29742698446 0x5c00c452f8c8e 0x148c289800d0026) (w 0x345c3d88d328a27 0xd5433a82490b6a 0x1a44092898b193a 0x24c21aac3790c42)))) (q (q (q (w 0x1dcc33842b5856a 0x190c17685d10cd6 0x38ca176c4b50482 0x164e34e85238a26) (w 0x16962a58691024a 0x16be003807b0df9 0x4b60c6812d10fd 0x15f20c6c747083d)) (q (w 0x134445e84a1040a 0x189417986728943 0x16c620f857d86f2 0x14da01bc0371099) (w 0x63c2de453788f2 0x13b46ac45b586f2 0x188c2da45bd8a96 0x7cc5bf45b59e7a))) (q (q (w 0x134429b884d1bb2 0x242c47e82c50202 0xb02080c8fd1362 0xb0631f8c211462) (w 0x192c145822714fd 0x724363868d07a2 0x7262cd80e70d8a 0x18c411983cd16d5)) (q (w 0x1b1c22b85bc8467 0x152c24784cd0fa2 0x19c41c28d52879b 0x16521c2c4790c8a) (w 0x822288c5110a8a 0x3600b8013001a 0x18ac337401388f2 0x4411b401788fe)))))))) (q (q (q (q (q (q (q (w 0x4a45c945bf8016 0x542df41298612 0x17067cb800c8b7f 0x17021edc0a307b5) (w 0x7162668b13038a 0x3b7a2e0c55f1dc1 0x1e9c3be853914da 0x170e2578bc51a42)) (q (w 0x171631782270b6d 0x1f603b807d046d 0x255a2e4ce490b85 0xe4c1c88a010b46) (w 0x1db432c865d1076 0x1df439c863b1dbe 0x137c27e853d0b86 0x1eb43bc89750f92))) (q (q (w 0x1f5450687a70ebe 0x11bc3ec87cf0fae 0x249c43088f50d06 0x1a4464285c1121e) (w 0x56400186d30d0a 0x172443045c384ee 0x21140f881e51006 0x1d7c4ba87c90a02)) (q (w 0x1f643eb87d5141a 0x249c47a868308de 0x321413b85c3121e 0x56400186d30d0a) (w 0x1726184807c8b87 0x1a822e1c5c31205 0x12a437f85cb8446 0x12a64d381470fde)))) (q (q (q (w 0x42e09c810b0635 0xc044d3802b07f5 0x1fdc08d84f88057 0x46e4d3810b0636) (w 0x8241fdc2290645 0xac08d814302ca 0xc0425484d50216 0x1b4c07385c3134e)) (q (w 0x157c1d08e9289f3 0x20942bc89188b87 0x1b8476f45cf91ea 0xe443045d18ece) (w 0x174e46d88f5104a 0x1f643eb871712ea 0x1f4a2ebcc850d06 0x175c47888210ff2))) (q (q (w 0x10722ecc13102a6 0x175c487441d87ae 0x115c1a984a48bb7 0x131455384c90cfe) (w 0x1a142ed855f0742 0x321413b85d909b6 0x23ba27cc4f90da6 0x240a2ecc8cf0072)) (q (w 0x5542c244f989f2 0x172a2edc33f0486 0x8221c1c33f0706 0x90c38e832101ae) (w 0x10ec19a823f0dfe 0xcfc18083830ae6 0x35e07386d309f2 0x1df45cd838f1dbd))))) (q (q (q (q (w 0x1e9c2578bc50a72 0x10f42a044f99a42 0xc64506878507a2 0x20bc23787a71dbe) (w 0x1f643af80e710ce 0x13e449345418d06 0x3540ac80030a82 0x9ec768838f04fe)) (q (w 0x337c3eb89750ebe 0x321434187d90dde 0x7c4047845289f3 0xc643fd83d100fe) (w 0xb5447d883d1d42 0x20a41d584f906da 0xe8434187d90ebe 0x9ec13f8ed1071e))) (q (q (w 0x39c1a181470ae6 0x9dc06b80d5190a 0x3b7a06ac903121e 0x21a41c78d210efa) (w 0x14e427f84df0e26 0x1d7c23787a7141a 0x1f5c4ba84af0fb2 0x348403444f98d06)) (q (w 0x219c1b7863509fe 0x1f3c4a284f91266 0x321434187d712ea 0x1a60a381590006) (w 0xf5430c8f631c25 0x21641b78d21075a 0xc03488fd11f6 0x51c2b9828d02b2)))) (q (q (q (w 0x1f643af80e70686 0x1f5c4ba87cf128a 0x25aa034cc850d06 0x35c1a180690abe) (w 0x240c487827701aa 0xe0c153811480d3 0x51c08d40d58e22 0x1a64818069022b)) (q (w 0xa5430c83930365 0x1c4a27ccf6310aa 0x15062af83a102a6 0x35c13b890f0bae) (w 0x352034c90300d2 0x35619f80e70d0a 0x23ac1a4803910d1 0x172e77d840481af))) (q (q (w 0x7ac31d8d450ffd 0x50448a8e930d92 0x12a22ebc8ff0abe 0x2e446ca44a9930e) (w 0x1b2c38383370a72 0x20a41af86a88bc3 0x15cc31485e1071e 0x25d44c38343028e)) (q (w 0x1b2c34286830fae 0x66c4fc45e19206 0x24a4341836f09fe 0x56400185e10bdb) (w 0x12a4388840a8bc3 0x269c4c386cb0c3a 0x88c43a88428817 0x261c1a6822b054e)))))) (q (q (q (q (q (w 0x32a254c173134e 0x1354340807f03e2 0x15746a084a90ffa 0x15ac0cd835f06ea) (w 0x269c20584eb09fe 0x1f3c3eb89750bc2 0x56400180690d06 0x87c39087b88197)) (q (w 0x14e423085b0843f 0x211404c8a910ade 0x35c46da84f11d8a 0x3c244c386cb0816) (w 0x5a40b2802a8817 0xd0c2bb811b0216 0x1f8c1f786ea8057 0x13fc1b7869913f6))) (q (q (w 0x3c24015840b1252 0x32015c0690196 0x116400640cb99da 0x3b54422410b86b2) (w 0x295c06d800d0b9e 0x1f3c4b686cb0d0a 0xf14065411b8d06 0x20fc42d83b70742)) (q (w 0x9dc08d881f0bb2 0x1f5c4ba87d90e2e 0x1a4409286cb0d06 0x1bbc26d806919be) (w 0x32e01586830fb2 0x36c08dc1d10019 0x1a4409286cb14ae 0x1a4065890302d3)))) (q (q (q (w 0x17b2065c02b09b6 0x1a0c3e7896d0402 0xcfc3d743ef8196 0xcfc3d785d28817) (w 0x25d413b87d90e2e 0x240222cc6830fae 0xd441af82a71a3a 0x2fe427f84410336)) (q (w 0x241446785d918a6 0xfbc22c881f1216 0x1c5c4b689750196 0x1a0c3ec87cf0fae) (w 0x14e45b040cb8056 0x15f41bd80991522 0x3476a842b108a 0x1b2c6b88db514ae))) (q (q (w 0x4f478485d50d0a 0xd4651188248133 0x24a448180db0131 0xd3c22f409986a2) (w 0x68c1498427056e 0x1c640d383a9075a 0x33fc49e88450ebe 0xd7c11f80eb0d72)) (q (w 0xc04153826d0aee 0x63c2ee85d5067e 0x5a449484ff1e12 0x136c04c813d0ca6) (w 0x1a401580cb1206 0xa140cd856a8057 0x1f5c4ba88cb06ce 0x243c01588f480d3))))) (q (q (q (q (w 0x3c440a3845a8057 0x20a204cc4d1145a 0xcdc0f9838f116e 0xd0c0a3867f0306) (w 0x1f4268854b016a 0x321404c80cb8b5a 0x165204cc02b1206 0x28b4788852708a2)) (q (w 0x1c0206dc54b0d9a 0xbe4054838f0c5e 0x39c3668685145a 0x20b4129884c82d3) (w 0x24a40b485ce8347 0x25b43ec875f0056 0x321404c86830f9e 0x69e155884482d3))) (q (q (w 0x5a448142939252 0x5a4042882482d3 0x321404c86830f9e 0x1b3477c8ea6810b) (w 0x1f3c4b689290556 0x39c2a581150d06 0x2140158903190a 0x5a604281148133)) (q (w 0x33404880a107a1 0x176c0af40a18092 0xcfc2bb8918869f 0x1a0c3e78b89069e) (w 0x2bfc4228927190a 0x1a6c48c434f904a 0x1a0c3e7833f054e 0xc9a1a8c35f190a)))) (q (q (q (w 0xa9c0af891f1272 0xd4442585db067e 0x321434187cf0f5a 0x5a41a7837506be) (w 0x23d44818099010a 0x2661c78f7c810b 0x24a415582f9108a 0x5a634187d90ebe)) (q (w 0xaa153c7b30a25 0xa9c1aa416982d2 0x2143678f091252 0x5a648181690056) (w 0xf9a155c5250019 0x338c29b867f1606 0xd3e2688343016a 0x1a0a10fc21f126d))) (q (q (w 0xd3c4128351813a 0x5a434880850d9e 0xb9a0b4c02b0a96 0x214015816904e2) (w 0x24a20b4c9030b7e 0x4942a583558ec6 0xb0c2c0800c86cf 0xd9c015437b8d9e)) (q (w 0xd3a1b3c169010a 0xac2a580850d9e 0xac21a7c3670d22 0x1a2c006862b012e) (w 0xb0c5b086c50446 0x35521f3c54b0d9e 0x63c0a7800d08f2 0xf9a0a7c6cf06f2))))))) (q (q (q (q (q (q (w 0x20a4422838f0702 0x621bcc2f315fe 0x2d8c1938567021e 0x88c412837906be) (w 0x176c19f815705ce 0x1a440b480850056 0xb9a087c34f06ce 0xac0878271027a)) (q (w 0x12540c5402b810a 0xbfc0ba40858d16 0x21400684790c8a 0x152c36781e91192) (w 0x2c0088018821f 0xac4814019802a 0x1c5c01c402b91ea 0xe63eb89750fb2))) (q (q (w 0x322a09ec63b1c21 0x172c1d6415788ce 0x3b7c1c98391087e 0x1d7c5f681570efa) (w 0x1f3c4b682010fb2 0x5a63eb8975178a 0x6320bac1e71005 0x3b1400685550a36)) (q (w 0x62e3658a57076e 0x7ac2b187750019 0x24405280bc831b 0x2460f780cf019a) (w 0xcd438e823f0dfd 0xe0c4a7843b051e 0xc9a052c301067e 0x33041af82231592)))) (q (q (q (w 0x13fc2b585390336 0x25b432980e719a2 0xc043eb89750f9e 0x193442040cd867e) (w 0x336066868283d7 0x49609280a51265 0x2efa0f7c3010de9 0x197a00cc019056a)) (q (w 0x9c66ed8e7f0916 0xad641f86811669 0x5400580110411 0x4603486828017) (w 0x99a00ac6cd01a9 0x23f206ac3331cc6 0x1554006406980d2 0xcce18784a2864f))) (q (q (w 0x114c158842d090d 0x30a1a7c08f019e 0x9140a38343040e 0xd9e255859b094e) (w 0x1a1434f89d7101d 0x337c406882d02d2 0x1f643e786ef127e 0x20ac1bccc2d1056)) (q (w 0x12ac6d1899506ce 0x29da1f3c2770b36 0x40c1e0846f0082 0x1d7c0b48ea110be) (w 0x1bbc3eb89750ef2 0x15242d540418fb2 0x12bc2098ba305aa 0x24fc1e08bc11a42))))) (q (q (q (q (w 0xa34020891f10ce 0xcec2b9807d071e 0x51c1a189691546 0x1eb44b6800304ee) (w 0x1a0c3eb89750f9e 0x54c4c4404194e2 0x5a453b880f07ae 0x136c415882308de)) (q (w 0x1a0c3eb87790082 0x91400583e714e2 0x1ffa020c2770056 0x1a7c0ef84730d6a) (w 0xf5c1ee83e314ee 0x9141a18aa3122a 0x3df448b88410c6e 0xe3c117875f0ef2))) (q (q (w 0x1f643e787d700fa 0x2a8c19d867d121a 0x10241b38c2d1396 0x208448a81470686) (w 0x10601582450082 0xc546c2820f0aa1 0x17413b8169026e 0x1bbc3ea87c9007a)) (q (w 0x1a7c29943e78fb2 0x1c241f384311096 0x256c07e83d1082a 0x4c4377896d1abe) (w 0x1dac3e987d90f9e 0x3fc0ac800b0d06 0x18ec45f8da30b3e 0x166c12284ab0b9a)))) (q (q (q (w 0x3b405c43e78056 0x368c2cd85c50876 0x3b612284ab15da 0x3b4511827d07cd) (w 0x245a13ec00b0056 0x3b413e8915014e 0x56426d802b0016 0x79c178834e814f)) (q (w 0x20042d9885f06fa 0x1e9c7748a7d0a72 0x1f3c4b687170016 0x1f4c098876b00ba) (w 0x1f64377831306be 0x83c07f8a710d06 0x9dc0b48bb5062a 0x1f3c4b680fd0402))) (q (q (w 0xf434187d90dde 0x29c407f876b0fa6 0x15e448f403d814e 0x1a0c3e7896d007a) (w 0x243201ec0a714e2 0x1f3c4b6803d14fa 0x3fc0538a710d06 0x209c1bc403d8082)) (q (w 0x15c06183431056 0x17346b18649163e 0x166c2558da315da 0x3d5c42d4041848a) (w 0x242440f81690686 0x1045388683120a 0x2402020c24511fe 0x1de409d8df50782)))))) (q (q (q (q (q (w 0x216c29c878f107e 0x13cc28084fd0fae 0xe43d385e309e2 0x24243428f4d185a) (w 0x288c48588cf120a 0x10447f80a78016 0xf6015800b007a 0x2132020c6cd0b49)) (q (w 0x247a07ec843045e 0x162424d427d8106 0xc2405c84c509c2 0x152c122833d0cfe) (w 0x166c25584a71b46 0x164474c801e869f 0xa3c25e822d00f6 0x35143f481f5069e))) (q (q (w 0x7243ea816f0f92 0x2dc61685e3101a 0x152c416882b13a6 0x22fc57680ed06ce) (w 0x12ac2e6863b094e 0x174200fc59b048a 0x1dac3e9831700c2 0x1d7c2f180ff178e)) (q (w 0x30b43ec86ef0e2e 0x21a40a980ae82df 0x23ac0b7c16f0393 0x30b42f1809d088a) (w 0x65421d8f54869f 0x86c1168227051e 0x129c1a78933013a 0x12ac57683d70b36)))) (q (q (q (w 0x2c076801f048a 0xf42a582770056 0x32e02080ca803f 0x137424c80c10cb1) (w 0xc640f1800d0c16 0x3a6c1cc863b101a 0xbe47888e8718ae 0x32c411882d0d9a)) (q (w 0x1f543e4854b04ee 0x1a0c3e7896d0402 0xd0c03e81828183 0x7cc2d684d1028e) (w 0xdbc5c480fd1046 0x1f3c060869113a6 0xd0c5de40c18d06 0x20aa065c4d1028e))) (q (q (w 0x9142a580cb0182 0x16bc09640c194e2 0x7d404782f1001a 0x210c4008ecd0632) (w 0x8c1cc89b70106 0x3c441438e8718ae 0x2c366868505f2 0x20e122854b0196)) (q (w 0x804490810302dd 0x25b413b8083144a 0x3ba4377895b0f9e 0x1c5c00580c101fe) (w 0x7c53886830fb2 0x9f401e802b0a96 0x30453886830f9e 0x2c015803d003e))))) (q (q (q (q (w 0x36404e890a803f 0x30c1a184d7103e 0x1c58f805700a6 0x17346b18649001e) (w 0x9142cd84ab15da 0x14e4848c2d0056 0x20fc74380231e5d 0x8bc4858e9b0d9a)) (q (w 0x30b43e780531202 0x2c01e801f1212 0x38c6b8401f8056 0x14e1228bea807b) (w 0x32041c02b003e 0x1f6446e875f0792 0x1a0c3428a570d96 0x9144a58408813b))) (q (q (w 0xac25a863f0183 0x20b42ee809c81c7 0x12d431f80e31046 0x130419e409d8056) (w 0x303c2e6894b184e 0x27412280c1016e 0x7c25a863f0106 0x14c01540838056)) (q (w 0x21a401c868280a7 0xe3475f88eb1706 0x9142e6894b0656 0x56425a863f04ee) (w 0x288c195857a8073 0x20c0ac80530072 0x7c25a863f0016 0x3cb455740398056)))) (q (q (q (w 0x19c4335847d072a 0x25d464d87fd05ee 0xf042ee82ed0fae 0xf429c8901068a) (w 0x23fc365820313d2 0xac25a863f1216 0x1f4124826e80a7 0x34c419a81390732)) (q (w 0x12d4122894b0686 0x288c40f80838c7e 0x23fc029802b0016 0x3201cc039003e) (w 0x19d4160899508fe 0x105c367854b0112 0x4bc179801680a7 0x173433a86c11286))) (q (q (w 0x1b3c25a863f048a 0xac00f8039013b 0x294275401f8016 0x72a01cc01f0016) (w 0x245c4db8f4d0ace 0x2a8c0528035066a 0x136c180833f048a 0x494015800b0072)) (q (w 0xc042a74035803e 0x334326884a8073 0x26dc05b856703d6 0x176c19a8a7103be) (w 0xcfc12280251546 0xac00580390602 0xd434886d3003e 0x182c1de878a806b))))))))) (q (q (q (q (q (q (q (q (w 0x166c0c785b70b72 0x74446e800c8183 0x1a82066ca570d96 0x176c0ef822904da) (w 0xc0419f82451546 0x2c01a80e3896a 0x33a01ac01f0056 0x3f60f3808f05e2)) (q (w 0xcd2060c4ab0181 0xcfc12283830876 0x7c015890b0602 0x103c1a24103806a) (w 0x7c27f80c11202 0x23fc08180350056 0x1b342914035806a 0x7c01240c18a96))) (q (q (w 0x1b342c941038056 0x6d44db41258a96 0x102c19c833502be 0xc0419f82450bb6) (w 0x1d40a889b4825b 0x4b209cc3e3048e 0x3314426880b03ea 0x1f5c4b68779030a)) (q (w 0xd244908c2d0f9e 0x40c538893316de 0xac00f8035024a 0x1a6c3e7412d8016) (w 0x1a0c421884b02bf 0x26dc05b85670c9a 0x176c01c833503be 0xc0419f82451546)))) (q (q (q (w 0xac00f810314e2 0x5201cc12d0016 0xd12081c035003e 0xcfc012890102be) (w 0x40c485801f0056 0x46a00fc0391212 0x7a01cc6cf0f66 0xd4015800b013a)) (q (w 0xac00580ec803f 0x20f201ac01f11fa 0x3df417880b3158a 0xe7c3fd83dd07c6) (w 0x1f423a8637071e 0x19fc4b4833b0ae6 0x10240a38aa30cfa 0x23ec478800b0686))) (q (q (w 0x25d43ec875f0d0a 0x1a0c3ea87c90fae 0xac122801f16f2 0x40e2d183148167) (w 0x1e4c1fc86590806 0x143c6fa84470896 0x1e9c26f82b91a1e 0x2cc40e8f4d12b6)) (q (w 0x23cc47e88cb11ee 0x1f3c3d687d90dde 0x1f243eb89750ef2 0x11bc5bc86830faa) (w 0xd400f88f111f6 0x14f428185ca806b 0x28345f2839109be 0x11bc2f188290f4e))))) (q (q (q (q (w 0x23dc2a088590167 0x1b4c00f88fb1196 0x23c401a869106de 0xd600f88ef003e) (w 0x1d7c4a2897509f1 0x1f643e787d711fa 0xe343418ebf10b2 0x9145f5894b16ee)) (q (w 0x23c446588f70016 0xac01a84b50c7e 0xd600f88ef003e 0x30a065c54b0195) (w 0x2bb46b1804f00ae 0x13e122859b0956 0x7c01a80cb11dd 0x101202bc02b048a))) (q (q (w 0x137439e846b08ca 0x182c1e882db0cb2 0x1f240f183190756 0x1f5441e83610ebe) (w 0x3ddc414828d0fb2 0x26dc31d8b79185a 0x3b462b838f0732 0x23bc2a582f91e22)) (q (w 0xac00586cd1d0e 0x23ec01a88cb11ee 0x2b6c20040cb803e 0x29d439083110626) (w 0x178c1b782951052 0x25143ec86ef0ebe 0x126a08dcc2d0f9e 0x21418481df09ce)))) (q (q (q (w 0xe8461281390512 0x20f40fa811b10b2 0x1bbc56f895b0ff6 0xdbc61687d90ebe) (w 0xd447b800b0a96 0x2074015824511f6 0x7c06588fd00ae 0x23ba02bc01f11de)) (q (w 0xd402b84b500a6 0xd600f802b0016 0x26dc14785670021 0xcd419c8b7911fa) (w 0xcfc1228025014a 0x7c015800b0602 0x23bc00f88f1006a 0xbac1694011803e))) (q (q (w 0x192c12083a30146 0x159c790883c80af 0xe3c0128b79051e 0xcfc1228301066a) (w 0xce447e89b711de 0xcfc00a8245066a 0xd4015800b0602 0xd40718011003e)) (q (w 0x9a2008c00b0056 0xcd41cc89b70492 0x12d4180833f048a 0x7c00888ee802b) (w 0xe7c7598daa8023 0x3c7c414401f84f6 0x1b8c7bd402b8826 0x1df401583910726)))))) (q (q (q (q (q (w 0x20e45e284af1a42 0xd634187d712ea 0x243a042c2630625 0x442f48277006a) (w 0x1a1455388608147 0x1f2417184fb0c76 0x32e2f486830faa 0x32e065855f10c1)) (q (w 0x219c42581e50b81 0x1bbc3428cdf0196 0x38e2f486830fb2 0x38c42e83a10bad) (w 0x1f543e486850146 0x28e00885e90d06 0x20ac41081690195 0x32e2f4868304ee))) (q (q (w 0x32c071c0ff1e39 0x1a0a051c0110146 0x240a065c5e502d2 0x32c49340a38146) (w 0x150449f8868825b 0x1b4c2f286830f9e 0x219a09cc277025a 0x9dc09681390a82)) (q (w 0x28c00889030da6 0x2fc60f40a3921e 0xf6c56140bf8a72 0x170c1ac81e11dda) (w 0x116c252412d82a6 0x19dc33f83530d92 0x4b209cc4c50992 0xb2c126412d8742)))) (q (q (q (w 0x57e1a986c9067a 0x37e4494836d034d 0x19fc0af838f1ee6 0x2efc05a81470cee) (w 0xa4a0b4c9270a96 0x5a44128a2119be 0x1a0c3ec875f0dde 0x28c00889270bca)) (q (w 0x37e4305844e8147 0x2e6c31d838f0cb6 0x5a636682e31106 0x240a0b7c2c90499) (w 0xaf421c40a38146 0x60e27d828104aa 0x18ec32d860b1555 0xccc0c141859f0a))) (q (q (w 0x182c55584f10ad2 0x1f64398846f1bee 0x1f5c4ba87cf12da 0x179434187d50f92) (w 0xdac1af801105c6 0x1a7c0c2418386c2 0x26fc42083a106b2 0x196a0c1c18310ba)) (q (w 0x18ec3db8d4d1c12 0xe441088f850dbe 0x2284188838f0726 0x1a7a0c7c2e31bf2) (w 0x267c7c281850c92 0x32c420818f06be 0x9dc3ea87c90ebe 0x1f643778cdf05c6))))) (q (q (q (q (w 0x28c00885e50d06 0x2e9c1af8182830b 0x1d7c1718cdf030a 0x1f543e487d90dde) (w 0x51c00885e50d06 0x196c1bf89c08307 0x61631d864b0d66 0xf8c1258b231219)) (q (w 0x42607581091362 0xd720c7c1f118dd 0x361c16782d9042a 0x1064084818f0ffe) (w 0xdb4420869f030a 0x2e9c1af836b06c2 0x1d7c051800b0196 0x1f543e487d90e62))) (q (q (w 0x3413b85e50d06 0xb8c0c1855b0aaa 0x1f2417a41098022 0x1794341885d0faa) (w 0x20bc34f8ba706be 0x1bbc3af810919be 0x442f286830fb2 0x4260c1855b0abe)) (q (w 0x51c06580af10d1 0x60c0658c1e8307 0x440518109122e 0xe3c389410984ee) (w 0x1d7c3488f730da6 0x51c2f286830fb2 0x25d406580be8307 0x9dc2f286830fae)))) (q (q (q (w 0x18c1ec83f8817f 0x1c34042818588ca 0x21741c9839114ea 0x12b47b98635017e) (w 0x1f64377875f06de 0x8043eb8779128a 0x179434187cf12da 0x3420c869104ee)) (q (w 0x60c2ad855f0aaa 0x3e1205fc0110212 0x13ec31d8bab133e 0x1d7c084c01105c6) (w 0x1a0c3ec87d50f92 0x6aa0c1c0110bca 0x31340cac9690cfe 0x266419841a78742))) (q (q (w 0x54c0d341ab85c6 0x93c0d5885d0abe 0x1c5c3af80a30d0a 0x25b410087d90dde) (w 0x442f286830f9e 0x60c3fc882104ee 0x1d7c0d541a7817e 0x1f3c4b682010e2e)) (q (w 0x1a0c3ec86ef04ee 0x2fc3fc88210bca 0x150205fc1830022 0x2fc42e81ab8da6) (w 0xd205fc183034e 0x245449580110bd2 0x3ac4d84035817e 0x4ec04b891f00e2))))))) (q (q (q (q (q (q (w 0x79434f810b1cbe 0x1f3c3778cdf1096 0x19242f486830fb2 0x157c1d08aa7152a) (w 0x2c0a3803510ce 0x24cc34280a30022 0x29d40154071817e 0x1bbc36d86e1062e)) (q (w 0x4cc09a80650ebe 0x1a0c3e9876b0fb2 0x214c78e882a80cb 0x1c605f801100e2) (w 0x1a4401a81ab10cd 0x2e9a01ac0bf00e2 0x357c0068093116e 0x6fc268861f028e))) (q (q (w 0x73c49140718eb2 0x42e1b78be6817f 0x2ba038c0710021 0x4ee2a588690282) (w 0xe8404989d3105d 0x19dc33f800d017e 0x187c0a380b51abe 0x4ec0a0c4d10a96)) (q (w 0x10426883df00e2 0x10601a854b0146 0xb8c6fc8d8f0cb5 0x1f643ea875f0f92) (w 0x144c31d838f0d06 0x1b347438f1105f2 0x442f280350146 0x30543b383aa80e3)))) (q (q (q (w 0x1d7c17183170fa6 0x1a0c3ec86ef0e2e 0xb14497813b8bca 0x44038882d11d6) (w 0x6146e341838082 0xe4453a8271010a 0x804042c6350726 0x25143bc87c91992)) (q (w 0x12b43af86ef12da 0x1f643e787d70faa 0xdbc17185e50d06 0x442f286830e9e) (w 0x1c40e441838306 0x60c01a854b0146 0x54c33c819480e3 0x25044074185989a))) (q (q (w 0x1bbc7b9838f030a 0x93c34187d90ebe 0x442f2854b06de 0x10401a80a300e2) (w 0x24c09540418306 0x5046af81bf001a 0xf7c499861f028e 0x42038c54b09a2)) (q (w 0x49403840938bd2 0x28c01a800b0082 0x1c41a8882a80e3 0x10409289330126) (w 0xd6051800b006a 0x5dc72f837f1c8d 0x1a141d087250d3e 0x14e43d388fe8083))))) (q (q (q (q (w 0x158c392800d0082 0x28c005813f0742 0x32c42d81e50d0a 0x1bbc66f883f120a) (w 0x23fc2f286830fb2 0x242a020c0350022 0xd447f8041058e 0x10600885e50d06)) (q (w 0x207c47f80a70145 0x3622020c0350082 0x282448040718c5a 0x5a40978071014f) (w 0x1f543af87ad0f92 0x179434187d90f9e 0x8e74380110046 0x1de43e480851991))) (q (q (w 0x12b43af86ef128a 0x1f643e787d70faa 0x241446785e50d06 0x8c485836f05c6) (w 0xd400880410146 0x1ff47a98090810b 0x17946a68d4508c2 0x8cc7b082368123)) (q (w 0x24431d8aa70cf2 0x3e7407581bd0542 0x1f2434380bd012e 0x13942f286830faa) (w 0x3aa472f81dd030e 0x78426389010b36 0x242c4e9883f0742 0x2c09f80a30046)))) (q (q (q (w 0x216c020855303da 0x24601a8011010a 0x24414f82e50ff9 0x28c01184c71202) (w 0x216c1d0813f0082 0x17943418035010a 0x231c48540238022 0x1d7c3e4855302d2)) (q (w 0x1f643e787d510b6 0x207c07f86830276 0x233c48280410046 0x242401a80110bca) (w 0x267c19b4023806a 0xd61808341028e 0x1a0c3ec875f05c6 0x10601180110bca))) (q (q (w 0xd040a383b50635 0xe4c0ea880e810b 0x18ec32d829d0e9a 0xeac1c7834b0d92) (w 0x1f643af82e3174e 0x179434187d50f92 0xb8c7528d848123 0x179434187d50f92)) (q (w 0x1a1404880110d0a 0x1a0c3ea87c911f2 0x4401180410bca 0xacc21a82788123) (w 0x182c356825d0ca2 0xe3c364863b0cb6 0xdc41d5835f06c6 0x67c2808c7d174e)))))) (q (q (q (q (q (w 0x1f643af82e30122 0x1f2447c87cf12da 0x442f286830faa 0x2f5a048c90f0d0a) (w 0x196c0028823057e 0x13c4555860b0c5a 0x25d43e787ad0ad6 0x1f543e488f90fae)) (q (w 0xb8c1d5834b06be 0x1a0c3ec875f174e 0xa5c7cd40a38bca 0x234c410885d0662) (w 0x2e9c398871705c6 0x179434187d90ebe 0x32c54880a28197 0x24429c855f086e))) (q (q (w 0x1f5c4ba80410046 0x1a0c3ea87c911f2 0x24649480110bca 0xb8c5d3835f1749) (w 0x1f543e487d90ebe 0x28e34187d712ea 0x4ae34280110bca 0x13c434f8e670945)) (q (w 0x192432d860b0d5a 0x25b43428f850c76 0xd7c3ea87c90f9e 0xb8c1d5838f174e) (w 0x179434187d90ebe 0x24442af80ca8277 0x24402080110276 0x247404840cb8256)))) (q (q (q (w 0x32c41689170046 0x371a048c0110082 0x3332065cbc50726 0x9e415d825500d6) (w 0x19e434a80cb0f1e 0xe3c29c84410d8a 0xeac2b58a0d06be 0xb8c4378a55174e)) (q (w 0x25d43ec87310ebe 0x30244b68cd10fae 0x1a0c3e789451822 0x8c36984ff0bca) (w 0x1ae04886910022 0xdcc2a0833110b9 0x1a441718ba70da6 0x1d7c410891111a6))) (q (q (w 0x243a065c7d90e2e 0x32c341412b80d6 0x24403580110bca 0x1ae0958023010a) (w 0x29d2040c081018d 0x2fbc5d383ab06e6 0x246412808585c6 0x1c5c3af82771252)) (q (w 0x32e2f286830fb2 0x32a095c3810eed 0x36c02080111072 0xfc39440db80d6) (w 0xb8c57282130756 0xd24012806f1242 0x9c201fc2770bca 0x186430683730726))))) (q (q (q (q (w 0x944118ba70756 0xfc09dc2e3010a 0x1cc44a287790f92 0x1f5c3ea875f0e2e) (w 0x20e434187d90f9e 0x9dc02080110bca 0x8c03580db024a 0xa6c494403f8016)) (q (w 0x1a0c3ec875f05c6 0x3e478e40db8bca 0x1ac06d801081f3 0x1d7c41c82770122) (w 0x10434187d90e2e 0x208a048c0110bca 0x2034012850b0932 0x3e442640db905a))) (q (q (w 0x1f2406d813b01f3 0x1f543af8717128a 0x20e434187d90f9e 0x9dc02080110bca) (w 0x1ac0488125007e 0x218201fc00b0046 0x1ac2a5803f025a 0x347418240918022)) (q (w 0x203c0ea885f06e6 0x54c0e6412d8696 0x21a4419885e8283 0x1f3c3d680250282) (w 0xfc00885e50d06 0x8c0358091024a 0x8ec1c641418016 0x2e9c096816995ca)))) (q (q (q (w 0x4b618082e30756 0x25b44a287c9004a 0x1f3c3ea875f0e62 0x20e406d86830fb2) (w 0x9dc02080110bca 0x1ac0488125007e 0xfe0a0800b0046 0x7a4407813b0195)) (q (w 0xbe44168375101a 0xb8c5d383ab071e 0x1c5c3af8839104e 0x1f243e789450fb2) (w 0x2462f286830faa 0x143441c80cb026d 0x34c02186d90e12 0xc7443d816102c6))) (q (q (w 0x3054398883903ea 0x1a0c3ec87170122 0x3be478e40cb8bca 0x10401f80910196) (w 0x32e008802300d6 0x4dc1d582730e51 0x1cac3848043047a 0x34c02180f10db2)) (q (w 0x21ec54e816102c6 0x1d7c0fa831d1682 0x36e38b8c150e62 0x3e401280850259) (w 0x1c5c3af883904ee 0x25144b687d90e62 0x1a0c3ea87c90f9e 0x32c09280db0bca)))))))) (q (q (q (q (q (w 0xfc011800b0122 0x1f543e487d91072 0x1ac2f280410d06 0x19dc0af403f8022) (w 0x1062a58b3f1652 0x24ca035c03f124d 0x24641587f502e6 0x212c280835b1e65)) (q (w 0xeac1d482d70122 0x1f5c1c7875f12ea 0x1a0c2cc87d90f9e 0x247c4898341028e) (w 0x2474012882b165e 0x24ac473802300d6 0x1ae008803f122a 0xd5c11a8045093d))) (q (q (w 0x1bc1e0883102c2 0x25b44088779008b 0x1f643e787d70e2e 0x24c499891f0d06) (w 0x2c4938125004a 0x442b2892b11ce 0x8c03580191056 0xed4190403f807e)) (q (w 0x24741af881f0682 0xc04171890317ca 0xfc47f85e50046 0x230412a406b8022) (w 0xcd40a1823b1172 0x24618083410b32 0x17c11084490e45 0x196c12c82550d26)))) (q (q (q (w 0x9e415f82bb0ab2 0xd2c171808506e6 0x1b3428683f4810b 0x207c60a80851216) (w 0xeac1af838f0122 0x1cc44b687c9174e 0x1f3c3ea875f0e2e 0x233c2f286830fb2)) (q (w 0x8c00882e3120a 0xfc484803f00d6 0x377c02f86da8047 0xeac0328a7501de) (w 0x1f6438b8aa90ebe 0xfe5f2836b0d06 0x1f643af810911e1 0x179434187d50f92))) (q (q (w 0x17e008802311f6 0x4e2032cf630365 0x116c060406b89b6 0x2fc02040859e22) (w 0x21447e8f73071e 0x51c05a86770cfe 0x23ec00584d10032 0xb8c4cf40418a96)) (q (w 0x52c47e408585f2 0x4447d805f010a 0x3d0419e40858046 0xc041d5838f16a6) (w 0x1cc438b82e3010a 0x1f643af8041103a 0x23ec02f85e50d06 0x23ba020c0230022))))) (q (q (q (w 0x1df2011c0410046 0x1065e284af1a42 0x17e48b8203121d 0x1f5c4ba80030081) (w 0xe441c9873b0d06 0x5e4485408584ee 0x17c0498084817f 0x8a02fc38f0046)) (q (w 0x8444dd40858e0e 0x482065c01106d6 0x25d45f2856b06be 0x4434184290fae) (w 0x14e404980230d96 0x17c0658349010a 0x25b4100405f871e 0x44341803f0f9e))) (q (q (w 0x1cb201fc2770126 0xcc43a688d30a02 0xeb43e7896d0e2e 0x302a065c7d90ebe) (w 0x2134180833d015a 0x245a056cdb51216 0x2b400288ff06ca 0xdc414b82550476)) (q (w 0x1cc41d6835f0196 0x8c34187d90ebe 0x24c01f801104ee 0xe3c1c8839300be) (w 0x7f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,548888),(2,1026874044844417049),(4,544759511712617055186221998213),(5,163),(6,14631420108),(8,1736744),(9,1085491219885859020),(10,1085494514661359656),(11,77380144857960215316136109),(12,123709487783988),(14,1012734087889932557149410598930),(15,9224371937138867191958),(17,1966292),(18,15504023604),(19,207993875794555024665588318212),(20,623994324093756107127457480757),(21,14905446650296584806441),(25,8117288054691828277265),(26,1441270088526626864),(27,126039814556467958842564661),(28,9335137992516918591540),(30,1139543212379906260),(31,67707667876399573899804703),(32,122416726221243987983351839),(34,31060567496631268444801082368746101887536676020249),(35,8117540287060575985716),(36,7674638256168252833927),(39,1040457422366769192),(41,8892375605650248097954),(42,4381522934052627903213456376086673),(43,1040427731861512232),(45,127008761307271),(50,7139717697535322519705594347487263),(52,13909980055241801605204),(53,569520126108496104895290736790),(56,1139536614907412685),(58,79723788034088),(59,84121834545192),(61,79723788017704),(62,689131016530862120),(63,84122371432488),(64,34564106462974735689266079849654550569),(65,8892371064112636403752),(66,139103120818366),(67,9261094283002015547444),(68,1153058959735447774),(72,6004123138448621684820564878164009),(73,1736809),(74,64987622045090663359455365),(76,175934678671389),(77,534854479835226631924347887669),(78,1085494518890119208),(80,4868318109604165922084120947654791),(81,9335178463333262827561),(82,9335133483415974084648),(83,107602810624827108671004713),(84,9445872508400303440034),(85,468427692124086289),(87,76170850031401017267110012),(88,64986551926765506207555719),(89,37783101304552711313129503),(90,1013431976379170969),(91,105013562023960),(92,1017928976185000098),(93,673467491848248150193405566984),(94,119861130412236),(95,132505514000508),(96,1139534415212953762),(97,8560118003802200670248),(99,515045321926098099812703469702),(102,9335137999663542845492),(104,68010268680586249578455185),(106,472950223541132554774550478888),(107,7140101503075544167536940607512628),(108,139103322202328),(110,1441220602986995729),(111,117108525670452),(112,8892371100950639321293),(113,46732801286169),(114,1139543211977130137),(115,1966243),(116,15436669071),(118,9335092958719466815528),(122,32038969460243922501738521),(124,9297861642866909323289),(126,62870525909568882736169000),(128,348491019297526066037649785086875707809833),(129,93091309955436014207180819),(130,125906833317940),(133,68727060471849),(135,940907275939523994187988181117),(137,117107988783156),(138,118207768068136),(139,86321931657268),(141,4612194983462954139679),(143,117108257234996),(147,117107988668468),(148,534854479835150058086298845237),(149,8449410521610939695156),(151,15101321420),(158,13577880060690558484525),(162,633894519419322388763752284212),(164,10671546500),(165,1441220607819030569),(167,72846230253996941488062504),(171,1585329197751590943),(173,9445818456959042052256),(179,1139543212245655766),(180,732925489587506428817600487449),(181,7859002109165579575348),(182,122060220711059),(183,1035919733113798697),(184,117108995465268),(185,1878069770869022805),(186,1035916435652845584),(191,4543794606302567288159172419125288),(194,8523395679381341274271),(196,67102393593621030745907342),(197,1139543211305615517),(198,61662227279252760223203473),(199,66498484090637877402304657),(200,11807051246229122359344),(201,8043753310768690602117),(203,77380144799411771899355281),(204,207259619737608),(205,113945870621598623935774780),(208,1139533316036747426),(209,1134992878205894709),(210,38487470710809),(212,67102393467518591308046478),(215,8892344075504718160017),(216,9298118361792853803060),(217,58488567378209362450399145763029745695),(219,623988277066311086771828523061),(220,626464157218677831915835392145),(221,138554371768461),(224,1072093857122443868022692323348),(225,97867676246166),(226,9445818456958974992544),(227,10330604557878645956628),(232,9445872508949924954164),(233,933473892937211103989964414984),(234,711636914335367193),(235,2150158270771006118226982751887364),(237,125354526973976),(239,1040411787265081384),(247,1139534965237276724),(254,1040457422299242536),(255,596749666750392611810372001844),(256,186922681524277),(257,139104396042430),(258,1085491220020134095),(259,8523364120095532040232),(260,9798992004),(261,1139534415615606868),(262,10268893316),(267,4807446121387851603921227706597510),(268,1387164214124453908),(270,1130504672009945140),(271,7707625168251068642908011262943236),(273,95118829191208),(274,95118829854760),(275,125905692565544),(276,90718635196456),(277,118209245290548),(278,125905155432488),(279,1878069771674361909),(280,125905692565556),(282,12101519022650376617992),(283,80273342496821),(284,1026915284114505769),(287,11745419304),(289,11208286248),(290,15503515688),(291,127004801294376),(292,1085469776657268776),(294,1035923583015108649),(295,101715026550825),(297,1134975279375294489),(301,123709488275615),(303,1080981019094589574),(304,1387177408666705940),(306,128105520898088),(307,6789194543930004275240),(309,131957033582633),(314,933516806482952131245741875241),(315,107),(316,3910993502291873857566),(321,34714098604284611795312093153019641677493777350660),(322,954848891298807869),(323,16980385951),(325,102266259734690),(327,131955824976004),(328,72846082459334432886194312),(330,1711543788650274861),(332,4132561611055247695909),(337,84122438516868),(339,1139543211977187543),(341,1013431426824650909),(343,1441220607818833937),(346,14020489352109812973653),(348,13135667104731418599501),(353,132506252337342),(358,32522336530565199693055217815095060357337705889820),(360,131402243891334),(371,1085491219684229282),(373,97318524297256),(375,1085469776657268881),(376,97318390079528),(377,132503030833192),(380,139103322169534),(381,563003286044237884),(382,77380144830933670420930736),(383,940911810001746966939828617341),(384,1466420),(385,4888575746503794659020376374313012),(389,8301994186211859808392),(390,1013430326977044532),(395,1441321209106374676),(397,101165137297460),(399,846777896962129972),(401,828760198978109492),(402,846774597487591476),(403,122609976590540),(404,1139543211977121844),(407,596756922740577786780687392953),(408,53174799168554637821224831493932834841),(415,12415565864),(416,12416393268),(417,12416393256),(419,1585335794821455903),(420,138546787024920),(422,968368488757534772),(425,109414159106183),(426,8892366593498962427956),(435,1040457422433624104),(436,1711436584052023325),(440,175924880678941),(445,1085491218946179231),(446,67101729398243836627697809),(448,103915459944500),(450,633898146381262179789945806889),(451,5679337158002905140103077129609241),(452,851282595698409525),(453,812186592599971418775486529540),(454,118209446723743),(459,105014904504479),(461,8191196629828961018006),(462,14020088505352818696245),(467,108306593292313),(471,8892371071809956675624),(472,574473397570296917097165570196),(473,1777731),(475,1139543210634526877),(476,950348591616016516),(477,138549606187113),(479,1387155418434150425),(481,32038969460243922501705732),(482,17181663391),(483,14647165200672710238212),(486,9445768917363073917118),(488,131956026753228),(489,125358017388676),(490,1711436584387829820),(496,15385147554161062486037),(498,117661570228358),(500,5111711973283449530799767854121013),(501,999917328870719647),(509,6789203541231573303336),(510,12101532540045589946385),(511,9335056925524334649550),(513,1787965337627672585),(514,15053020595190753755202),(518,132506655137951),(520,1139543211238719540),(521,6979829808),(523,132506655138011),(525,46525129998359798723265975957856706585),(526,1477290086164570189),(527,1153054010657570978),(532,9445818456403111313449),(535,1080995317242536077),(539,131956362371276),(541,1564844),(545,1139534415213011106),(554,1126017567943016582),(558,14499438108649850052614),(559,33853944789819433645621292),(564,626462042926857258339456458773),(566,968389381894430873),(570,911230263721344433026392399889),(571,15369682996),(580,76473782525628771802038429),(582,55617081735400891926749224),(584,117112150016204),(587,6789203543979815764029),(592,623994626066979144740195475580),(594,569520126108496101594205700230),(595,1044962122311327879),(597,128108608659496),(601,1842040974185308206),(602,132506789404712),(607,1878069770868662313),(609,3080233),(611,9298122845599056699433),(625,1013431426018943109),(628,419248647384129168389729448956387878027268),(630,1013428677844287623),(642,8302030245798761136152),(646,139103321694260),(648,9445746396066267922592),(654,596757224565938579297472151592),(663,9445818437715440820264),(664,69521204589672050697109657),(666,1139532216122646624),(671,117110606078004),(672,140753596244127),(673,8265114208859497070616),(675,7969952822025702842501),(678,990910679572783251),(683,7969952807728964640904),(688,972895731307323527),(697,828756900309024808),(702,9445818459157528158248),(703,127008962560040),(705,96719710835868970565140521),(706,101166211055668),(707,52291945372594961009139752),(709,1002763471934474052088797610015),(710,9298185902040885395497),(715,1013428677709635731),(716,104465953898548),(718,15436906723),(730,596756317982466026143079628840),(734,8486515702584238031054),(739,619042261483807790925434208406),(740,806228455133192232),(741,279806488733480985624857493553),(744,3568273057008357681250120187246526333985013764),(749,118206560108584),(755,9298240002418871074913),(762,89471357805394803795492870),(770,555403963680349886941672969790262272868396),(771,8191322758105713942663),(772,986407079945412756),(778,479138177808791629217784604360470814015516),(780,175930249535519),(781,1085492319665905854),(782,139104395567156),(796,62124084871185),(806,68725181227033),(816,9335178533711067709628),(818,1441220607818932253),(832,117658214178877),(850,1139542661952872654),(860,851275997957562420),(874,1751936540138848260),(875,10671562804),(880,1823994134176776196),(881,1819512527466668073),(884,1697903792789823493),(887,3547445),(892,828760199582089268),(893,3481873),(897,3318037),(898,3350805),(899,139104395968702),(901,152464114477134587713712420648475194359824),(902,262470492037476332793191841836),(904,9445872480361213345844),(906,3514649),(907,3547417),(914,9224304386441984860310),(916,3910993494594822594566),(919,31433842382078812268707848),(920,3547433),(922,14352044320389790793794),(923,1783483730447679532),(925,1819512527466643500),(926,1842030525603495980),(928,968361341596360756),(929,8560320698775009263749),(930,68725651185700),(943,3547457),(945,1139543211775377460),(949,57176282529800),(954,7637807818416556523665),(956,3514697),(957,9335137987015602331700),(958,14942340130748496445506),(959,14610298737421724516418),(960,8117535783463230349364),(967,32040039506528530462162974),(970,208915598762037),(971,64382089098034530724585524),(978,959348643239198748),(979,7584096350),(982,3416421),(985,139104395993295),(986,1391669466240679972),(993,7859209280796557885492),(996,3481969),(997,117657543164036),(1000,1013431976379195590),(1001,57176282546196),(1007,57177356312596),(1008,3416373),(1013,725163654659670032),(1019,91269733990452),(1026,57178631512081),(1027,1008859096579031064),(1032,1878069770868924493),(1035,702645110458195989),(1036,76473413554725100480798930),(1044,6979829820),(1052,548905),(1060,963856092365234197),(1066,175930249560117),(1073,138551283908638),(1074,68726456565813),(1081,277318820447446740839849852944),(1086,1139543212379357236),(1089,139104194666718),(1091,860291444220592181),(1098,137454121795636),(1100,4624924244112600370573806167687221),(1104,1387164214594281513),(1111,702645114753835061),(1114,1130504672546816052),(1115,138548934582325),(1117,8117540287063797243956),(1121,104463873523764),(1122,208915598770235),(1123,229256563433492),(1124,77380144799411770892738717),(1126,1878056573977665577),(1128,1445714860993978404),(1134,140753462059223),(1135,972894630654484501),(1137,140754468700333),(1138,193529013575777),(1140,633901773527669425848832401556),(1142,3925075450783760369066426662858031348259635206),(1155,3910970977696532979718),(1166,1040384843726528537),(1170,1878056575655387177),(1174,10920940892388331790341),(1178,120410818732189),(1179,114861382656086964934451244),(1186,3416445),(1189,1071984270166614182),(1190,140753462083795),(1194,1130524467246309524),(1197,169328347684889),(1203,1139534412461129885),(1204,101166211129494),(1206,3416405),(1210,3514721),(1211,436900847075950640),(1212,34088887427108),(1215,1085491219684073617),(1222,9224457526423246438562),(1227,6003850754157854623380473691291652),(1230,1711543788650594349),(1233,9335025395928627650713),(1243,12819202210),(1245,32988905996324),(1255,139103322153148),(1257,68725181423645),(1258,563003283292266521),(1264,954842291477291049),(1280,12102532343011962634308),(1284,13134550210373489172521),(1286,57181114957904),(1293,132506655170758),(1295,208924121587765),(1299,34088887427092),(1301,193521630584924),(1304,9445818464106941382829),(1305,138000387637410),(1306,68726725001276),(1307,68726724927536),(1308,14647012049144898576388),(1310,153941761531912),(1311,1751958533391613983),(1316,1139543211775852706),(1322,1711436584387780685),(1323,139104395911375),(1325,1387177408666705956),(1333,12101573076292473503812),(1336,16107995241),(1338,1783483730783207455),(1346,71333560125763489279221905),(1357,140754468847806),(1359,122060220833945),(1361,118209849376915),(1362,208915598770229),(1363,137454927200415),(1364,1261037035473543173),(1365,139104060407996),(1370,270245116378267668),(1372,8449599696438547423365),(1376,117108659953811),(1379,594278926303732231058777817224),(1381,131951194325124),(1382,175925887311889),(1388,972895731307806868),(1389,1711436585461653564),(1390,4612172464368527114300),(1394,10920940892388331929625),(1395,10920981424784978264089),(1399,66497856833787026402869393),(1402,8523409190731657134287),(1407,562996686692261913),(1411,567044850418962585529831628948),(1416,1035946126090641542),(1427,5192923331761425220963724154306720),(1447,69823804902881143901438114),(1456,9445818455308029493410),(1457,138553901416509),(1458,1085494519158980814),(1466,125354929627166),(1476,1878069771674361916),(1484,12101573076292473487368),(1485,140754468716734),(1487,1261030437598470149),(1491,175929444237353),(1492,175934544945193),(1493,14966202465),(1498,2435105338364073656324),(1499,57181383393365),(1504,1531277205727518788),(1505,1153060607257723039),(1510,89464348029139843910148101),(1512,8449622214436684669076),(1513,207993875794555023565875363844),(1520,1153058959735447742),(1521,25300533296),(1522,6979813424),(1523,7583793193),(1525,132506655170726),(1527,119996218156275477900419097),(1530,153934379556886),(1531,13135216812939207835715),(1533,208924121587772),(1534,990910129817288852),(1541,1135025313731870844),(1543,1085495069048881318),(1544,208915598639163),(1551,1135029716073283614),(1552,8892375605650248040624),(1553,168797668150216573936684183442075429158916),(1555,130857119236286),(1557,8486515704233505497222),(1558,3080305),(1561,139104395952316),(1566,999917329072046230),(1572,1004420928631373854),(1573,122609975451678),(1574,118209849475231),(1577,1585335794821480533),(1578,1585335794821480477),(1583,1878069770600489028),(1588,8855509139100794634438),(1592,139104395894989),(1597,12987985065750416711748),(1598,186931204554819),(1599,130307430326404),(1602,16108011625),(1613,193520556818449),(1618,1153060608801079458),(1632,9445732866023583219874),(1635,1013427027301343385),(1637,972895731307823239),(1639,990910679573217413),(1640,1531292599292960835),(1641,1261037034668236822),(1644,76473413523137769741950997),(1647,169330495365149),(1655,9335178530960543547549),(1657,8449599695888791535749),(1661,972894631594926228),(1667,175926021529617),(1668,77380144799410672119259281),(1670,1080994217999245484),(1671,2515281262251981731506388558430236),(1679,153933305790481),(1680,193520556695583),(1682,7584096323),(1683,169328347684884),(1685,1139528917520195737),(1702,13577312605488242360361),(1703,13577880060690558484521),(1712,1657456611449176161),(1717,126457663250599),(1720,139104396026076),(1725,1134986279256858705),(1727,75566055071195379098886291),(1728,8892402627796626940069),(1731,1333122667058069521),(1733,139104060448981),(1739,1130524467044843668),(1745,127558852845743),(1749,1126030763625906338),(1754,139104396026044),(1769,1126030763625349168),(1770,21476401329),(1773,1711436585126027349),(1775,130870057134768111030018056),(1786,1477237858758156356),(1787,13577312604388730732585),(1790,1711436585125765173),(1794,11363685297294435385397),(1797,111225344864159682288812109),(1815,53199193144132843315757192),(1819,2150158270771006118244576347389983),(1841,105016045478050),(1860,633901772937351095292698001564),(1866,7342632901535245418628),(1879,9445872503452903686301),(1880,140754468593854),(1883,1139543212782575778),(1890,1139543209560785053),(1892,123709488275609),(1895,75566055071188231870718099),(1903,14906410425567597281333),(1905,71334740861516989099909265),(1907,9335092956520309342367),(1908,153933305774097),(1910,138001461330070),(1913,123709488275606),(1924,15436906601),(1928,139104194666711),(1934,2751668244),(1936,68726456565789),(1940,9335083949870810767524),(1944,9335092956520309342365),(1949,126457864577158),(1950,1031444175731146949),(1956,139104396050663),(1958,7584096348),(1963,101166211129497),(1966,139103389237435),(1969,193522435891277),(1972,262470492037476332793191866409),(1973,1585329197751574557),(1975,9445818464107209818161),(1982,175926021627933),(1983,12101532525199028715525),(1986,1080994767486828734),(1991,153934245339143),(1992,933473892937211103989964546073),(1993,995412629462950021),(1995,77380144799408472895103136),(1997,1333091880732491801),(1998,207266330877972),(1999,122406174444903459155132420),(2011,1040450275608535175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2748102 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2c5e1818b105d 0x191c028824c80bf 0x19dc33f86c9071a 0x144074846c80a3) (w 0x51c0f281e1015e 0x307c434884d105a 0xf14006405180be 0xedc09f81e50e4a)) (q (w 0x20fc42d86850d96 0x2c028890b103e 0x17e1b68be480a3 0x24c02f80e300a1) (w 0xfc008838f0046 0xd7c7448c32815b 0x1b2c042853912ee 0x1441a48501033e))) (q (q (w 0x2160088023100e 0x36d4065c91d1251 0x8c0028be506be 0x1dec42e40db8022) (w 0x36a071c8ff122e 0x2b404280e30126 0xe3c011800b007e 0xfc1b78be4807f)) (q (w 0x162a042c0110bd2 0x334452a8c53068e 0x25b44a289750e76 0x2f943e787d706e6) (w 0xe441c985e90d06 0x2f02056c2770022 0xaec3c7825907e2 0x29542b582790882)))) (q (q (q (w 0x33446088a0d133a 0x1cc44b6894512ea 0x1f643e787d70ebe 0x9dc27f80110d06) (w 0x442f4803f015a 0x20841b98330815b 0x1d7c38b8035075a 0x243206dc91111a6)) (q (w 0x38e2ef890f004a 0x5a440340f18d06 0x38c47f80db10ba 0xc0407887d90e62) (w 0xfc0088085015a 0x2160a388c2807f 0x1c1c52b81d1064d 0x108c22f40ad8d96))) (q (q (w 0x1a5c284845e81b7 0x18fc49440f18d32 0x1b3c17c854b0d8e 0x2fc01f838f0046) (w 0x209205fc38f0046 0x163c26883b317de 0x2d4412410989e2 0x42463e8bef0243)) (q (w 0x1f6438b827714ea 0x42634187cf12da 0x4245b188c910c1 0x11fc348868317c6) (w 0x19dc345863f001a 0x1b3c2a586c50d8e 0x8c01f82c30022 0x207a084c0bf071e))))) (q (q (q (q (w 0xd7c1b7809117de 0x23243408be28123 0x49642d855306f6 0xeb4467838f0121) (w 0x1cc4092827714ea 0x1a0c3ec875f0e2e 0x4401186cf071e 0x24601f80bf0212)) (q (w 0x2fe367854b16c1 0xedc48088170431 0x15140b380e50072 0xa34367841f025e) (w 0x242c1b983ac8073 0x2fc3af86ef0072 0xfc0498091051a 0x1f640058023071e))) (q (q (w 0xe620980930d06 0xfe21486cb122d 0xe2048c0cd0b19 0x242a01cc0110bd2) (w 0x35c205fc00b10fa 0x1cea066c70711ca 0x142084c3910082 0x42413b8279077e)) (q (w 0x25d416e82d704ee 0x25b466f82010fae 0x4263ec86ef0f9e 0x10402880ff0fbd) (w 0x25d413b80230056 0x25b466f82010fae 0x1a0c3ec86ef0f9e 0x33449440518022)))) (q (q (q (w 0x1a0c3eb8975007e 0x36a066c0230022 0x13fc1ce8c5f1822 0x167c329890f128a) (w 0x1a0c3e782dd05ae 0x25d4020802a81b7 0x1f3c4b682010fae 0x62c431402b8d06)) (q (w 0x10601583a1105e 0xfc0668cdf071e 0x9dc011800b01b6 0x1a0c3ec86ef0072) (w 0x2b449440cd8022 0x2b601180cd0016 0xe844db861d01ad 0x8c005803f015a))) (q (q (w 0x25d43ec871704ee 0x33400886830fae 0x15bc2318604815b 0x13fc608873d14aa) (w 0x35e4a2896d19a2 0x1ae0a9855f00d5 0x217406dc6190835 0x414035c82100d6)) (q (w 0x234c3ec87170ebe 0x1f3c3eb897501ae 0x167c16b82dd0d06 0xe400880230ca6) (w 0x21041af8a8481ff 0x3c8441486250462 0x1ffc07f838f136e 0x25d406680ad01ae)))))) (q (q (q (q (q (w 0xb7434187cf0fae 0x4400582e105ae 0xe416a80230ca6 0x210a056c59f04ee) (w 0x142066c9210316 0x1bbc07fc8a1074a 0xe400886830fb2 0x33445083a50082)) (q (w 0x9dc011800b19be 0x1a0c3ec86ef0072 0x7bc00640418022 0xd243658a5703a2) (w 0x2c01f8041000a 0x2b42ce80230022 0x9dc0b980d68083 0x25d43e782dd05ae))) (q (q (w 0x243206bc6830fae 0x2140354105897e 0x1c5c3af82dd05ae 0x4446986830fb2) (w 0x2c4126406b8072 0x45c1a081f10fee 0x210406d8821028e 0xe841cf8f2110ba)) (q (w 0x1ffc082806b071e 0x1c5c02080d711a6 0x1a0c3ec87cf0ebe 0x4417082d705ba) (w 0x9dc01c80230ca6 0x442f48903015a 0x1ae1c781088083 0x1ac015886300a1)))) (q (q (q (w 0xe4011803d004a 0x4434182770082 0x120c5048800807b 0x237400686270cde) (w 0xb5400886cb14ae 0x146011863f0072 0x1eb402880ff1241 0x1bbc01e804105c2)) (q (w 0x4434187cf0fb2 0xac431406b8072 0x248445083a500d6 0xb8413b804100a2) (w 0x1eb43ec86ef0072 0xf400886830f9e 0x18fc008800b0122 0xae01e80230082))) (q (q (w 0xf401580a7017d 0x4434187cf0f5a 0x4401f80230082 0x35c008402b8046) (w 0xac01c80230ca6 0x94403184e8807b 0x231c07983e107ee 0x941eb836f0dd2)) (q (w 0x1f3c48888d31436 0x1f5c3bc87d90dde 0x7c435c8aee804b 0x146115834d022e) (w 0x210402880451041 0x234c00584f10a16 0x1c5c17087ff1222 0x20443eb877912da))))) (q (q (q (q (w 0xe4012890d097e 0xac34187cf0fb2 0x10401186530022 0x24345db803d11fe) (w 0x1a0c0158039004a 0x4401e80410046 0x68a012c0110bd2 0x35c440584a1035e)) (q (w 0x1454155402b8a96 0xac27882a7006e 0xb8436782d5070a 0x8c17380390022) (w 0xbe2015c00b004a 0xac49080cd0132 0xae01180250016 0x3e478e80eb0255))) (q (q (w 0x1d8c18089210692 0xde00880230016 0x1f643e7875f0055 0x2c17380370d06) (w 0xae012854b0046 0x14c78885eb1241 0x8c005802b0c7e 0x59c485402b804a)) (q (w 0x94011802b1202 0xd5449287ce8057 0xac00880230016 0xde34180250a96) (w 0xaa419780eb1169 0x20b4337800d1e3a 0x2d40808485002e 0x253433a880b136e)))) (q (q (q (w 0x105c0448f110d8e 0x2c2a580370c7e 0x8c01286cf05aa 0xac01c801105c2) (w 0xefc1af84108057 0x2fbc1c387371052 0x1a0c3ec87170dde 0x394143881f10b6)) (q (w 0xb7401588cf1216 0x44011803905ae 0xae049802504ee 0x23c02484e30101) (w 0x12140fa8197021e 0xe14401884512fe 0xb8401186cf05aa 0x1f3c4a2854b0072))) (q (q (w 0x274c00880250d06 0x8c00582e70056 0x3c743f44037804a 0x4ac15880eb011e) (w 0xdd4078403d8702 0x106406850b06d2 0x2d8c0208aff1089 0x194c0a28625007a)) (q (w 0xb7416b86910d9e 0x6400582e70a96 0x1a0c3e789450602 0x94015801105c2) (w 0xdc011803905aa 0x210c087885e807b 0x235c411864d01b6 0x251401b8019007a))))))) (q (q (q (q (q (q (w 0x1f643e7875f0e2e 0xac16a80230d06 0x4401c82dd05ae 0x203201bc02504ee) (w 0x13c428587e9035e 0x194c41c8bb7008a 0xe417085650046 0x20444b687d90e2e)) (q (w 0x1f5c3bc802b0f9e 0x6400880250d06 0x1a0c3e78019897e 0x9dc2a580110056) (w 0x208a01bc037004a 0x103405a885f01b6 0x152c367863f129a 0x1f3c3af87170032))) (q (q (w 0xac34188390fb2 0x9dc00882dd05ae 0x14c2f5854b0072 0xdc011800b004a) (w 0x240c00cc0110bd2 0x1c3402e8234806f 0x231414888110782 0x6ec48082b51bb6)) (q (w 0x308433785eb0c16 0x25143bc80370c7e 0xb5434187cf0fae 0xb5c01586910d9e) (w 0x1214467890505ba 0x4417080190ffa 0xae01180250072 0xac2ea8c211205)))) (q (q (q (w 0xb8400c87fd090a 0xe416a80230022 0x18640324019804a 0xae00c88f4804b) (w 0x61c0678079046d 0x25c24182ef013e 0xe6c0f0837d03ba 0xde0f3813f031a)) (q (w 0x20f201cc13f0319 0xe3c4778f7d0316 0xf6005887d0406 0x93a020c3910365) (w 0x10442c8185006e 0xe3c16b86990a06 0x2c14a882917ca 0x1f3c4a288cb11ee))) (q (q (w 0xdbc56687fb00d2 0x1f5c4ba803d11fa 0x1d7c47880230056 0x6400886830fb2) (w 0x216416b8024806f 0xd3436b8035051a 0x23bc01b891d103a 0x23f446588f70016)) (q (w 0x1d7c3eb8975007a 0x23c401586830fb2 0x9600c80110046 0xa54414839300c9) (w 0x232c47b8c490c32 0x1f5c4ba87cf128a 0x1f643af88f106de 0x23f447780190d06))))) (q (q (q (q (w 0xac3ec875f007a 0x6401286830046 0xd402889e0806f 0x2c477891d103a) (w 0x15ac27880110032 0x1a40128539006e 0x1f5c3af8975007a 0xac47886830fb2)) (q (w 0x1aba012c0190046 0x82c00680171cc6 0x1ecc1018eb7194a 0xd620b863f0d9e) (w 0x6ba01bc54b11dd 0xa1416a848505fe 0x341c41483ab0ff6 0x1d7c36786c7071e))) (q (q (w 0x1a0c3e789450fb2 0xd447e863f0022 0x2c01180250056 0x9400c80370032) (w 0x75a008c0110bd2 0x1c5c5fa8d211ec6 0x1f5c4ba83470fb2 0x9609e86c88033)) (q (w 0x1b24611863b1c15 0x1a14348838f038e 0x1dfa015c53909be 0x4c451c84cb083a) (w 0xfb451e8c3c806b 0x1ec565403787ae 0x2a7c412403d80ea 0xd0c29840458022)))) (q (q (q (w 0x1e9c4154049899e 0x22dc1138f2880a3 0x464414867d0be6 0x6041c78e950186) (w 0x332c2b082430ae6 0x12408a800f000e 0x2c442678343028e 0x3e64280e70022)) (q (w 0x11429c843700a2 0x2a7c0078436808b 0x114410400f8022 0x3e7c0ae4045801e) (w 0x19c01580351dbe 0x11bc26f81d300c2 0x123c69287a71456 0x1f6438b875f0022))) (q (q (w 0x55c3ea87c90ef2 0xae34187d712ea 0x321407380a504ee 0x1a60d488ae80c7) (w 0x1a45fe83bd14d5 0x3a422b86a5094a 0x54c1f58aa707ae 0x123c03188610742)) (q (w 0x321434187d70ef2 0x39c05280110d0a 0x3e022800f124e 0x1b8416f8a751dbd) (w 0x1094077865f0806 0xd41298d0f02ba 0x1d7c13b81570236 0x1f243bc87d90e2e)))))) (q (q (q (q (q (w 0x1e9c26f8d250faa 0x1843eb89751456 0x1a0c23781d300ce 0x123c24e8861006b) (w 0x141c0e040638022 0x1be407587a50362 0xc0419f85db1982 0x1f6413b801100c6)) (q (w 0x1b4c2a089270d06 0x11464280e7001e 0x3c5d58926801f 0x1f4c09985d0801f) (w 0x1f64377875f062e 0x9453a40458d06 0x100c3708edf071e 0x184033804501de))) (q (q (w 0x1d7c008848f03a6 0x1a0c3ea87c90fb2 0x4d40338044804b 0x1f6438b87d302c6) (w 0x3c48740458d06 0x292428b800c801f 0x66a031cc7114ae 0x25d41ba8c550a0e)) (q (w 0xdc7bf40678fae 0x5843b581d3004e 0x1c5c008848f093a 0x1a63eb87790fb2) (w 0x1ae008848f0241 0xa3c180833f07f5 0x1ae035800e80eb 0x68c31c80d11015)))) (q (q (q (w 0x2e24400408182b2 0x21629080d11572 0x2140ae80f71089 0x1c5c3e7836f0c72) (w 0x133404086830fb2 0x34442540818262 0x20468f8cd31012 0x1a0c3ec8717051e)) (q (w 0x3bcc098806b190a 0x1f4422b8883089a 0x44266848f0b7a 0x1f0c03a406b801e) (w 0x133427687d100d6 0x44247800f1de6 0x2c060406b8016 0xef40888bfc8103))) (q (q (w 0xf5c1f18a6b03be 0x216247828f0996 0x1e9c50684df0599 0x21404a880f02ae) (w 0xc13b849d033e 0x1de43e787ad08de 0x1fa407688230d4a 0x1f5c4ba868508ea)) (q (w 0x1a0c3ea87c9105a 0x4454f806b1056 0xc240ef40858016 0xa3c265833d07c6) (w 0xb445634089848a 0x38146fa408f83f6 0x1ec04781bf0f1e 0x18ec32c8089000e))))) (q (q (q (q (w 0x2f941c782d51f0a 0x28341b683a909be 0x2144068f6b0f4e 0x3b423a88230fd2) (w 0x9dc247882d0d0a 0x1d7c415846f0006 0x25d43bc87d90dde 0x1a0c3ea87c90fae)) (q (w 0x4454f882100d6 0x150440740858016 0x1a441b786d30166 0x2084415800304ee) (w 0xf4246828e811f 0x132c3f4832d05e2 0x11d47c28dab02da 0x214342864907ba))) (q (q (w 0x25d43e4808f105a 0x20ac34187d70faa 0x1ac122848f1042 0x2160058011153e) (w 0x18cc5fe8d7f07a1 0x77c1af8aab18fe 0xe3c4db83e31052 0x123c14780890996)) (q (w 0x1a9403580ed0d0a 0x217a048c00b0022 0xac5158c7b059a 0x1f3c3d68011093a) (w 0x1a0c3eb89750ef2 0xf2c1e884dd126a 0x9dc0918bfd077a 0x1bbc035895b01da)))) (q (q (q (w 0x333c1d986830fb2 0x1a9424780850122 0x1b52049c00b0022 0x1e446fa86590206) (w 0x2a9c287878f0c76 0x20bc15c84df00c2 0xac51587a703a6 0xecc049884308de)) (q (w 0x256c048801b199e 0x21413b848f093a 0x1f3c3d687d90dde 0x1f243eb89750ef2) (w 0x3b434286830faa 0x2c00886a500d6 0x77c3198ece8037 0xe7c4db83e30912))) (q (q (w 0x123c14780890996 0xae00586a50d0a 0xdc3bf840307ed 0x94077846508d6) (w 0x137449a885d008a 0x2ff41de83cb07a2 0x256c420802b0246 0x1a14352801b11a6)) (q (w 0x1c5c042827700d6 0x1f5c3bc87d90dde 0x21a200dc0110d06 0x1b4c48b8541006a) (w 0x44247849d0036 0x85c686401b810a 0x13bc06381ad1556 0xf442438809126a)))))))) (q (q (q (q (q (q (q (w 0xf2c018802d07fa 0x1c0918bfd077a 0x1a1407686a51096 0x2454499895b0122) (w 0x1bbc035848f0036 0x1a0c3eb87790fb2 0x1e0058011010a 0x2b6c5fb80b310bd)) (q (w 0xdbc1c7808903fa 0x9dc035848f10aa 0x25143d687d90ebe 0x150400886830f9e) (w 0x19200dc6910da6 0x215415b8619052a 0x6c473819110ce 0x25143ec875f04ee))) (q (q (w 0x1a0c3eb89750f9e 0x6e34886d30a82 0x9648a811b10b9 0x1a4436985410036) (w 0x174133401b84ee 0xae1d5816105aa 0x1f5c4ba86151419 0x1d7c015402d8d06)) (q (w 0x89434187d90e2e 0x26dc1968131051e 0xf747c284cb071e 0x21400d80070c92) (w 0x440358245091e 0x141466740078016 0x2132015c0110037 0xa3c266848f0a8e)))) (q (q (q (w 0xd600880811de6 0xdbc08d8b8910bd 0x1842a3884a80c3 0x1f3c377895b006a) (w 0x7f413b86830fb2 0x96c779828f0056 0x2a7c00384cd15ea 0x1e008848f00d6)) (q (w 0x77c35d83090b8d 0xa3c04484a70b9a 0x175453881fd0b36 0x1ac2478245000e) (w 0x49c03a40078022 0x176c551858503be 0x1c015c245067e 0x24a2003c01100d6))) (q (q (w 0x2c008800700c6 0xadc0208860806b 0x1d7c14a8be51052 0xdbc3e789450fb2) (w 0x1a0c3eb89751ec6 0x243c01a88db04ee 0x2114055817480c3 0x8410f85a3104a)) (q (w 0x9e452d82611bfa 0x1d7c3778945052a 0x20a43ec87cf056e 0xdbc341806717ca) (w 0x2a7c0038653037e 0x78426283b304ee 0x4424783eb01d2 0x243c01a81530742))))) (q (q (q (q (w 0xc3c0b1403580c2 0x182c1d785a700ba 0xb4230866d1b02 0x1eb44ba8d210572) (w 0x1f643e787d70e2e 0x248441482530d06 0x245c4758869105a 0xe3c43282f3096a)) (q (w 0x19d4613838d1b56 0x9145f585cd1296 0x127401a863f096a 0x4454f800700c6) (w 0xcf201ac00b04ee 0x263432283071ad6 0x28ca02ec00b1b56 0x2c02e8eed047e))) (q (q (w 0xcf43228d6a80bb 0x89c2db867d184e 0x176265805d0c4a 0x33cc3a1861b1f25) (w 0x2ad40758237045a 0x1740988155029a 0x251410f405d891e 0x289c14687570042)) (q (w 0xe3c4db885512f2 0x27541b7884500ba 0x243c2ee8f09104a 0x1c03186531252) (w 0xd42ea8011153e 0x168410f405d8016 0x25e45138a350042 0xa3442a8757128a)))) (q (q (q (w 0x309c1b78dab071e 0x9142e683bb0cea 0xd42ea805d0c7e 0x4400380630ca6) (w 0x8a460540358016 0xc040d8831b0646 0x132a02ec5db067e 0x2c247831b0f86)) (q (w 0x82409383fa80c3 0xcfc2ed8061029a 0xd600880350602 0x14e00584b500a5) (w 0x2264046807b0191 0x2a7c124857d03f2 0x3bcc1cc89b70742 0x3a436783cd038a))) (q (q (w 0x14843e884ed1e76 0x123c02985bd040a 0x322030c00b099a 0xbf413283d30062) (w 0x87456c81f9029e 0x1a343e18ec90492 0x1b04290806103b2 0x3cec2038645040a)) (q (w 0x16f461583cd01d2 0x13b43e881c500a6 0xd43678ef3099a 0x2c008848f000e) (w 0xc62378f90800f 0xb8c6a6863b1ba5 0x1f24416868508de 0x4454f86830faa)))))) (q (q (q (q (q (w 0x1a0c2478031000e 0xd600385e90022 0x336401b83a717f9 0x20ac78e8f9101d6) (w 0x1f6438b848f1266 0x17a40088a9f0d06 0x3c7201ac035000e 0xb8c029c06f1bbe)) (q (w 0x245441086830fb2 0x2a7c00385e9006a 0xc404740358022 0x17a43418035091e) (w 0x1860038011153e 0xb5c7b1804110cd 0x64414a88550a82 0x18434882770da6))) (q (q (w 0x1f5c3af894512ea 0x1a0c41c87d90f9e 0x18601a80070bd2 0x1f643af814b0069) (w 0x1c48a85e50d06 0xa0c1e3403580c2 0x3bc23181a50efe 0x3e4401b8f6307aa)) (q (w 0xdbc5fa8f1d1552 0x17a4008848f093a 0x1f6437787310e2e 0x1f5c4ba87cf128a) (w 0x1cda030c0070986 0x1961e18a3906c2 0x784057803b02dd 0x218c5da896903ce)))) (q (q (q (w 0xb5c16e806510d2 0x14c09880ef1af6 0x2fd478e8aa91f22 0x9dc247824f0346) (w 0x1c5c2f4882d1072 0x2a7c00384c30fb2 0x4401a80630022 0x184412403b8016)) (q (w 0x1c01d883904ee 0x2f92029c011153e 0xd1c30c8f631ed2 0x6141b7880f1a42) (w 0xec41c8277016e 0x1f643af85e9049e 0x1c26187d712ea 0x1840298011153e))) (q (q (w 0x1c01d883904ee 0x14e55483c28077 0x1c5c469891110ba 0x18641084c30fb2) (w 0x16400f81850499 0xfac62689690cf2 0x93c03083a102a6 0x1c247836f153e)) (q (w 0xd4031803b122e 0x28a00fc00b0022 0x17a41a4882b0d0a 0x130c0188926806b) (w 0x2a7c2478035123a 0xc600385e90022 0xc403180cb0691 0x7c00580070022))))) (q (q (q (q (w 0x1e3c1de8c7a8063 0x15b427884f50f02 0x3d8c3bc8011141a 0xd634187d712ea) (w 0xee0f381ff0129 0xec10481510c0d 0x11c43f481e70606 0x2c3a0848f08c2)) (q (w 0x41c38287688077 0x34c01b80010716 0x3c747c88bf500d2 0x44247849d00ce) (w 0x11bc6a786c680b3 0x1862f4882b0da6 0x2f941d583930965 0x3484202877d0dc6))) (q (q (w 0x1d7c2f483470c32 0x1f5c4ba8f630fb2 0xec01a40638986 0x1f240308063101e) (w 0x130c03387d5101a 0xc00385e904ee 0x7c3488a9f016e 0x16201ac0310022)) (q (w 0x142cf806f0bd2 0x1f5c3bc87d90e2e 0x1c41c80070986 0xc600f8031006a) (w 0xa5c7c787291769 0x3e6c1d5892d01a6 0x3c745d3816115ca 0x24443b1891505c6)))) (q (q (q (w 0x1cc438b875f11a6 0x1bc07186830fb2 0xa6446240358016 0x95c38182e30dc6) (w 0x10c08381a515ca 0x1a406980370002 0x127478e8f9102c2 0x1c5c4698911091e)) (q (w 0x1f3c4a287d90e62 0x245c03780e30d06 0x4454f8821006a 0x60188007003e) (w 0x10c34b829904ad 0x34c01b8bb5034a 0x5845cf8ba701ea 0x12741ba8f1d1f22))) (q (q (w 0x1d7c4698911091e 0x25143ec87310e2e 0x1bc07186830f9e 0x2a7c4108035122e) (w 0xc4003801f0022 0x2c22140018002 0x48457a801a803f 0x3bcc0a68209153e)) (q (w 0x4266848f09da 0x664261401b8022 0x4c4003801b00de 0x600080111de6) (w 0xa8a003c119031d 0x91419d401b823a 0xc61a181470092 0x238a01ac0511041))))))) (q (q (q (q (q (q (w 0xc1c6348b4f0d66 0x12e425d833d0cfa 0x3429481a118e2 0xde005855b0aaa) (w 0x97c14781290679 0xdc2588ccf1f6e 0xc4007824501da 0x123c63885290342)) (q (w 0x1554006854b0022 0xde00580010ab6 0x1e9c49980831251 0x42a589170a72) (w 0x2ff201dc00b006e 0x15340ef40499e7a 0x303c25c83e30326 0x14ac49484b5048a))) (q (q (w 0x1e9c499803b0346 0x155400685390022 0x152c01b89170ab6 0x31c405240378002) (w 0x156c2aa800d0022 0xdc02e800b0002 0xa540d940378022 0xe443af894512ea)) (q (w 0x1f643e787d70726 0xee1b786831052 0x3cf42dc82270171 0x17545388da30b36) (w 0xea028c00b0022 0x219a02cc7a711ce 0x3c02880591756 0x10642af8539091e)))) (q (q (q (w 0xdc2ad8555001a 0x44000854b04ee 0x42af854b004a 0x2c42012c277006e) (w 0x76a028c00b0106 0xec02cc82501c2 0x1dc28e405d80a2 0x3400885d500b2)) (q (w 0x90c000855b0aaa 0x106401d80598016 0x42ad8555001a 0xc0128277006e) (w 0x3420c801100ba 0xdc000855b0aaa 0x176001802504ee 0x1441c780591051))) (q (q (w 0x174407836f0062 0xdc000855f0022 0xe4c4394031804a 0x20a45f28619052a) (w 0x1f643af836f0076 0xee34187cf128a 0xbec15b84630e15 0x20a45f282950ada)) (q (w 0x3420c8c4b06de 0x9dc01b855b0aaa 0x1f643af80250ca6 0x25d464d87cf128a) (w 0x429c86830fae 0x3bc09a88ec80a3 0xea02cc16302c2 0x1a0c3eb89751936))))) (q (q (q (q (w 0x1d7414a89368077 0x1edc3878715128a 0x34841f9873500b2 0xdbc17d85dd0ada) (w 0x2a941c9845e80b3 0x251442a8619052a 0x1763d587a10ebe 0x18646d80e111ad)) (q (w 0x1842ee805d00b1 0x3420c803b0bba 0x384430403b8ca6 0xc401d805116ea) (w 0x342af85390022 0xdc000855b0aaa 0x5fa018c02504ee 0x127441084cf0a86))) (q (q (w 0x42af854b0022 0x347c07d8a388077 0x28fc39f82e91dd2 0x25141d6829514ea) (w 0x1f3c1c9875f0e2e 0xdbc34188290fb2 0x1774070890c80a3 0x217401d8051121e)) (q (w 0x152c008803111a6 0x156c2aa800d0abe 0x194c13b80370002 0x47c67d4025804a) (w 0x3a018c48f099e 0x4012854b0056 0x49c104400f8022 0x1664297814d010e)))) (q (q (q (w 0x167444a86bd0d62 0x16d419f85db002a 0x1554006848f001e 0x4401280010ab6) (w 0x3ac693400f8016 0x13c469584b11096 0x123c3d3856b1266 0x1f6437780010a72)) (q (w 0x17a434187d712ea 0x5600884cf001e 0x20e43d3806310cd 0x1a0c3ea87c91ac2) (w 0x14e400a80258bd2 0x5600780010abe 0x11a41af843319dd 0x219c1e1884b0d0a))) (q (q (w 0x1e9c55480f71266 0x1c5c41c80111e3a 0x1f543e48d610fb2 0xd401285e90d06) (w 0x14e4008848f002a 0x1554006855f0a96 0x5600780010ab6 0x3ac49985290091)) (q (w 0x1478e87a7004a 0x4400a8031006a 0x342af854b0a72 0x3c000855b0aaa) (w 0xd7c4668920802b 0x3408c80070092 0xdc416b8e36800f 0x1f643af805f1efa)))))) (q (q (q (q (q (w 0x1c42684f70d06 0x202c2b58d2109e2 0x20b460f892f1936 0x5463884190a72) (w 0x42ad8555001a 0x25d43e780030022 0x3c2f486830fae 0xdbc3718be4800f)) (q (w 0x1cd43be87b704ea 0x31c43298419143e 0x156c2aa800d002a 0x1f3c4a280030022) (w 0x15ac27a856d08c6 0x17a434187d712ea 0x1c0008539001e 0x960018062800f))) (q (q (w 0xc4407800f104e 0x31c400383490abe 0x156c2aa800d002a 0x265a003c0110002) (w 0x307c4908135042a 0x2fd4398883900de 0x3bc3ec87171552 0x13c478e80eb0092)) (q (w 0x14e43eb89750ad6 0x3c2f480070d06 0x1554006801518e2 0xae00880010ab6) (w 0xac00c828310bd 0x54638855f143e 0x1bbc3988839001a 0x2aa45fa87cf128a)))) (q (q (q (w 0x12407787d90e2e 0x15ac2788f1d01d6 0x1c34187d712ea 0x155429c800f0bd2) (w 0x5600880010ab6 0x3ac27880490009 0x25d478e856b002a 0x4400386830fae)) (q (w 0x42aa855b0a72 0x2102003c00f0bd2 0xdbc1b689171a56 0x231c0758cfa802b) (w 0x545d38915007e 0x1d7c3e784cf091e 0x3401886830fb2 0x17a4008855b0aaa))) (q (q (w 0x42a58007001e 0x42a580071042 0x243410a85f4802b 0x117429587270092) (w 0x3ac07b81351082 0x340088f1d02c2 0x2174469855b0aaa 0x1cc438b806f0abe)) (q (w 0x17a400a86830fb2 0x42a58007001e 0xa5c15d89068033 0x2b947cd83ab0696) (w 0xae2f482e3174e 0xef401085a91219 0x14ac3c08bd30092 0x234c006849d033e))))) (q (q (q (q (w 0xdd407a402181d6 0x245401f80211082 0x58406981350056 0x15542ad80111e3a) (w 0x157c42e88d31222 0x1cc438b875f00de 0x1a0c3e787ad0fb2 0x1c00785e9002a)) (q (w 0x600c80010a96 0x1e10a87b51141 0x1f200ac245181d 0x12d4122851d1546) (w 0xe442e540198016 0x11ec240800c8043 0xc61758e2e8057 0xd631184831dc5))) (q (q (w 0xde29585190019 0x1c4201dc00b0515 0x2c1dc403f8016 0x16600587968093) (w 0x259a02ec00b072d 0x2c1be405f8016 0x1960058ec480c3 0x3aba034c00b1dcd)) (q (w 0x2c798406b8016 0x1de00581b880eb 0x15203dc00b083d 0x2c05440558016) (w 0x11e00580468103 0x352041c00b0105 0x2c04e40858016 0x661a180188017)))) (q (q (q (w 0x16ec583802f036d 0x97c5658029079e 0x22604d81c2810f 0x166c12284ab0b99) (w 0xd4c33a8454811b 0x30ca047c5cd1296 0x1f40bd406580ca 0x1cc03c804880fb)) (q (w 0xce42e480c28093 0x1ce1a184b5048a 0x1f200dc10d0035 0xd0c09f81e51582) (w 0x14b403b40798232 0x196296806480ef 0x1f60fb807f0aad 0xc4050842f05a5))) (q (q (w 0x1740c4803b05d6 0x79c2c3809f03ce 0x1914518843a8063 0x3dc78e403b8586) (w 0xc412f807680bb 0x1dc2018c93500ae 0xb42108a01003a 0x216c022815701de)) (q (w 0x14e42a6803d0062 0x1e9c278883f0ffa 0x9147a6895b08ea 0x127400086851206) (w 0x1f64377846f1a4a 0x35843eb89750ef2 0x178c61687d50f92 0x426c890b0046))))))))) (q (q (q (q (q (q (q (w 0x52404487ca803b 0x37d40c9800d077a 0x9145608935087a 0x4481883f0f1e) (w 0x426c8023037e 0x1f246b087791a4a 0x3d8c4ea85e30faa 0x25d451584f50f4e)) (q (w 0xb600e8c2d0fae 0x3584000811b10b5 0x178c61687d50f92 0x4484801d005a) (w 0x3c7446f8a2a803b 0x13640118b99077a 0x25d43bc806f0002 0x742f484c30fae))) (q (q (w 0x23fa00ec0011212 0x207c00e802d8002 0x3e74616401d8002 0x11403a88488063) (w 0x178c485806910b6 0x11600088cf120a 0xc600e80230062 0x1840db808b0291)) (q (w 0xac560803d01fa 0x1a4400080330ffa 0x14840f480eb0aa6 0x3cf2015c023126a) (w 0x83c2dd808700b6 0xb8c4808f9b0b36 0xac56084c70052 0x21240f48521126a)))) (q (q (q (w 0x1f64398803101d6 0x1143488001185a 0x46a014c01d0046 0x3c74015c001120a) (w 0xf0a018c00110b6 0xc407d802b06de 0x240c022802910b6 0x233c4828023003a)) (q (w 0x4484401d8002 0x207a00ec01d0047 0x7600e80298002 0x242a007c00f1205) (w 0x3c25a80011e92 0xc600089028057 0x42015c02b0039 0x44854033893a))) (q (q (w 0x1b2c035883e807b 0x74008800100ba 0xae01e80310056 0x23a022c00110b5) (w 0x431f80150742 0x5601884b5048a 0x18fc2ee808d1201 0x194c48288cf00a2)) (q (w 0xc400a80450002 0x79c0988774802b 0x240441f8bf516ca 0x1ff41d088cd00ba) (w 0x1c5c01880450002 0x1f3c1b7875f159a 0x7400a84c30fb2 0x25143ca80530056))))) (q (q (q (q (w 0x130c3ec87cf0e2e 0x741b780151072 0x11fc00940158056 0x7600088ce8027) (w 0xea00ac0150051 0x1b3c5b285eb08f2 0xee00089008057 0x29c400c85dd1201)) (q (w 0x1467848019802a 0x2424039814307c9 0x2342bf836708ae 0x178c0288031002a) (w 0x23fc072890a8063 0x2424005890280a3 0x1ff2005c00111fe 0xd0c03e883f055e))) (q (q (w 0x1d5c56e83bd198e 0x134c306822f06de 0x59419e4053802a 0x6c5938887048e) (w 0x14d433f82ad0232 0x1a1440c89cf11d2 0x14c4858d8b0d9a 0x4426989010ca6)) (q (w 0xc4481801511fe 0x13a005c0010016 0x5448180318686 0x52005c0010016) (w 0x81c0c0404f8106 0x112029c343028e 0xdbc2f380b300f2 0x540ac80030d22)))) (q (q (q (w 0x845f240458046 0xae4687836d1efa 0x34842b6856f0a76 0xc0228f5710b6) (w 0x541a1803b02b2 0x13c011846f048a 0x1eb43ec875f093a 0x1a0c3eb89750f9e)) (q (w 0x3edc00d80528043 0x5400c8021099e 0xd9c018401984ee 0x440058019002a) (w 0x16747ae400b9206 0x12446b888e30712 0x2a6c75883ff0cc2 0xdb41d4838f1736))) (q (q (w 0x31c43658065107e 0x400540198d0a 0x5402889088017 0x80c00c401b8002) (w 0x20a43ec838f0ebe 0x19441f836d0d06 0x4477890b1212 0x182c5d48aaa8033)) (q (w 0x1d7c296846f1bee 0x1a0c3ea87c90fb2 0x447f800b1216 0x6400088ef107e) (w 0x841b68be68043 0x17a00cc00b0032 0xc2c026833d073e 0x2433f820d0412)))))) (q (q (q (q (q (w 0x331c2cb89a30c12 0x5426981f30232 0x4477890b0a3e 0x85448040098032) (w 0x20405e80711376 0x1b346c580d9055a 0x2441f836d139e 0x147c00d805105c6)) (q (w 0x23bc00c856509a6 0x4485800b002a 0x201400540098066 0x9200cc00906de) (w 0x2414005801502b2 0x3cf401a401b8002 0x1dd449a8039006e 0x216c09f81f10742))) (q (q (w 0x242400c87fd0036 0x540008009107e 0x6446689008033 0x400586830f9e) (w 0x23fc008800906de 0x42c00540198002 0x124200cc0190012 0x4645e884b1040a)) (q (w 0x6e00a84d30a42 0x1e1b780070015 0x16c0ce826b0761 0xfa4026827f0386) (w 0x12443e580550616 0x1824106867f0cf6 0xf3c00d84b10b2e 0xef4003890117a2)))) (q (q (q (w 0x464663852109a6 0x7cc00486910016 0x400a8019107e 0x19c34140078022) (w 0x2400a81590006 0xac4814019800e 0x242400c88ff0002 0x34243fe401b8002)) (q (w 0x1d1436780dd09e2 0x240410a88cd0eae 0xddc00589090036 0x23fc2698009000e) (w 0x6e00a80010032 0x1bec18980bb0d31 0x1d5c3ad87e1128a 0xddc06e847300da))) (q (q (w 0x2c1718009000e 0x5f424980488043 0x3ac278820d0962 0x16ec1898699079e) (w 0x83c30587e1128a 0xeb44dd8a370eae 0x7dc481859b002a 0xb8c48080210ffa)) (q (w 0x23fc269801b098e 0x400580150032 0x2400383770d22 0x144400640078022) (w 0x26367815b1f2e 0x1e00585e9000d 0x22ea005c00108ee 0xc7a006c0070a42))))) (q (q (q (q (w 0x1c1914015800e 0x6e00383248033 0x44a010c00701bd 0x1c0934025800e) (w 0xc600383008057 0x1be2019c0070dad 0x1c01f4035800e 0x9e0038026806f)) (q (w 0x162002c0070009 0x1c1944039800e 0x116003831a807f 0xd22024c00702e1) (w 0x1c0b5404d800e 0x146003830c809f 0x47a029c0070681 0x1c0ea4055800e))) (q (q (w 0x11e003804680af 0x88a02cc007067d 0x1c29f405b800e 0x17e003858280bb) (w 0x822003c0070a19 0x8e2012c0250056 0xae0058019006a 0x64042804b0049)) (q (w 0x4421d805b002a 0x3c1228339066a 0x312007c0590062 0xb5416487ed0fd6) (w 0x2fec5f2833500c6 0x361c21d804f005e 0x1140158039092e 0xcc02e820f054a)))) (q (q (q (w 0x17a4018804900a6 0x1f3c4a287d90e62 0x3c010819f0986 0xc032804d0052) (w 0x1b2c01b4015805a 0x3d8c020882e8033 0x640268bfb00ce 0x2f9441482dd05ae)) (q (w 0x14c019805d06be 0x1f3c4a285e90006 0x3c26187d712ea 0xe01680150052) (w 0x2c00180050059 0x140074003801e 0x42002c02d0016 0x22001c0230006))) (q (q (w 0x4c023807b0aea 0x1442698053006a 0xa4367803100aa 0x20fa00ac0030022) (w 0x25341c7800d1e42 0x19ba006c0010d8e 0x12dc2198be11baa 0x342ba812f12aa)) (q (w 0x4c31f86cf0012 0x14840d74009882e 0x3c84683883f0ffa 0x436786c7071e) (w 0x3dbc12c400d801e 0xcf46cb823b0866 0x3c31f803117c2 0xeac16a80168033))))))) (q (q (q (q (w 0x15c400c838f0876 0x4c004800d025e 0x1b3c481863f082e 0x17a43b580eb0002) (w 0x58409887310ebe 0x1bc26187d90e2e 0xc01f803d002a 0xe0118011001e)) (q (w 0x6a004c5e5001d 0x1c54107875d1752 0xb8c00481610e5e 0x273c01e400d801e) (w 0x2e005803a8027 0xa45f3835f00b9 0x440028003001e 0xdc029881e800b))) (q (q (w 0x134366801f139e 0x17c10788d0802b 0x183400480290092 0x4400a80030016) (w 0x20fa00ac00f000a 0x1c1af805701ea 0xf400e8013050e 0x600782770002)) (q (w 0x2b9c5e68043004d 0x1d7c398800d0cca 0x7478e87d901d6 0xc41718009185a) (w 0x54000800b00de 0x3c00180050022 0x11093a 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h16 h28 h32 h36 h44 h58 h59 h60 h64 h91 h100 h122 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2748102 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3910,(R u1 Z3 1),(R u1 Z3 1)⟩,Z830,(R u37 Z1876 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z191 u100 100),(R Z3998 u43 43),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1064 85),Z2052,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z478,(R Z4125 u43 43),Z478,Z478⟩,(R u121 (R u91 Z1265 91) 121),Z2342,Z3417⟩,⟨Z615,Z1543,Z2474,Z3666⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3931,(R u1 Z43 1),(R u1 Z43 1)⟩,Z908,(R u37 Z1910 37),Z2790⟩,⟨⟨Z333,Z4021,Z333,Z333⟩,(R u85 Z1104 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3193⟩,⟨⟨Z502,Z4146,Z502,Z502⟩,(R Z1337 u122 122),Z2368,Z3491⟩,⟨Z689,(R u127 (R u91 Z1598 91) 127),Z2554,Z3759⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3952,(R u1 Z92 1),(R u1 Z92 1)⟩,Z969,(R u37 Z1960 37),Z2838⟩,⟨⟨Z388,(R Z4043 u51 51),Z388,Z388⟩,(R u85 Z1156 85),Z2214,(R u127 (R Z3258 u123 123) 127)⟩,⟨Z545,(R u91 Z1423 91),(R (R Z2408 u43 43) u63 63),Z3551⟩,⟨Z736,(R u36 Z1726 36),Z2626,Z3821⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z3974 u51 51),(R u36 Z150 36),(R u36 Z150 36)⟩,Z1030,Z2011,Z2887⟩,⟨⟨(R u65 Z446 65),Z4092,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1199 32),(R u101 Z2304 101),Z3325⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u32 Z1501 32),(R u127 Z2428 127),Z3620⟩,⟨Z775,Z1810,(R u36 Z2663 36),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3914,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z270 u5 5),Z4002,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1069 85),(R Z2060 u100 100),(R u121 Z3138 121)⟩,⟨⟨Z486,(R Z4129 u43 43),Z486,Z486⟩,(R u121 (R u91 Z1277 91) 121),Z2346,Z3424⟩,⟨Z647,(R Z1547 u96 96),Z2478,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3935,(R u65 Z63 65),(R u65 Z63 65)⟩,Z923,(R u101 Z1932 101),Z2794⟩,⟨⟨Z343,Z4026,Z343,Z343⟩,(R u85 Z1109 85),Z2148,(R Z3206 u122 122)⟩,⟨⟨Z506,(R Z4152 u51 51),Z506,Z506⟩,(R u91 Z1368 91),Z2372,Z3501⟩,⟨Z698,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R Z2565 u49 49) u58 58),Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3956,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z980 91),(R u37 Z1970 37),(R u127 Z2849 127)⟩,⟨⟨Z402,Z4048,Z402,Z402⟩,(R u85 Z1167 85),(R Z2221 u123 123),(R u127 (R Z3263 u123 123) 127)⟩,⟨(R u91 Z550 91),Z1447,Z2413,Z3569⟩,⟨(R Z745 u16 16),Z1755,Z2639,Z3829⟩⟩,⟨⟨⟨Z158,Z3979,Z158,Z158⟩,Z1037,(R u36 Z2022 36),Z2906⟩,⟨⟨Z455,Z4096,Z455,Z455⟩,Z1205,(R u101 Z2316 101),Z3331⟩,⟨Z595,Z1510,(R (R Z2456 u44 44) u64 64),Z3641⟩,⟨Z807,(R u36 Z1819 36),(R u60 (R u36 Z2667 36) 60),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3920,(R u65 Z26 65),(R u65 Z26 65)⟩,Z894,(R u101 Z1895 101),Z2766⟩,⟨⟨Z288,Z4007,Z288,Z288⟩,(R u21 Z1078 21),(R u121 Z2096 121),Z3158⟩,⟨⟨Z492,Z4135,Z492,Z492⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2356,Z3434⟩,⟨Z656,(R u32 Z1556 32),Z2483,Z3742⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3941,(R u65 Z68 65),(R u65 Z68 65)⟩,Z927,(R u101 Z1936 101),Z2798⟩,⟨⟨(R Z350 u69 69),Z4030,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1128,(R Z2166 u122 122),(R u127 Z3240 127)⟩,⟨⟨Z512,Z4159,Z512,Z512⟩,(R u91 Z1381 91),Z2376,Z3515⟩,⟨Z709,(R u37 (R u1 Z1666 1) 37),Z2583,Z3780⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3963,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1001,(R u101 Z1987 101),Z2855⟩,⟨⟨Z406,(R Z4084 u43 43),Z406,Z406⟩,(R u85 Z1171 85),Z2256,Z3304⟩,⟨Z556,(R u85 Z1475 85),Z2417,Z3608⟩,⟨(R Z749 u16 16),(R Z1760 u100 100),(R Z2645 u123 123),Z3860⟩⟩,⟨⟨⟨Z162,Z3984,Z162,Z162⟩,Z1041,(R u36 Z2029 36),Z2910⟩,⟨⟨Z463,Z4115,Z463,Z463⟩,Z1220,Z2329,Z3351⟩,⟨Z600,(R u32 Z1514 32),Z2462,Z3651⟩,⟨Z814,(R u36 Z1831 36),Z2686,Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3926,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z901,Z1905,Z2771⟩,⟨⟨(R Z296 u69 69),Z4013,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1083 21),(R u121 Z2109 121),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z498,(R Z4141 u51 51),Z498,Z498⟩,Z1325,Z2362,Z3458⟩,⟨(R Z668 u69 69),(R u127 (R u91 Z1592 91) 127),Z2487,Z3750⟩⟩,⟨⟨⟨Z87,Z3947,Z87,Z87⟩,Z932,(R u101 Z1941 101),Z2804⟩,⟨⟨(R Z378 u16 16),Z4039,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u21 Z1132 21),Z2201,(R u127 Z3251 127)⟩,⟨(R u91 Z541 91),(R (R u91 Z1391 91) u123 123),Z2382,Z3522⟩,⟨Z720,(R u101 (R u65 Z1703 65) 101),(R Z2591 u122 122),Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3970,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1014 u28 28),(R u101 Z1997 101),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z437 65),Z4088,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1190 32),(R (R Z2274 u100 100) u124 124),Z3319⟩,⟨Z565,(R u85 Z1490 85),(R u127 Z2424 127),Z3616⟩,⟨Z756,(R u36 Z1772 36),(R u36 Z2659 36),Z3864⟩⟩,⟨⟨⟨Z178,Z3992,Z178,Z178⟩,(R u21 (R Z1059 u5 5) 21),Z2045,(R u121 Z2941 121)⟩,⟨⟨Z472,Z4119,Z472,Z472⟩,(R Z1229 u96 96),Z2335,Z3390⟩,⟨Z611,Z1525,Z2469,Z3658⟩,⟨(R Z824 u96 96),(R (R u36 Z1843 36) u44 44),(R (R Z2698 u100 100) u124 124),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3911 u51 51),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 (R u1 Z836 1) 21),(R u37 Z1885 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z192 u100 100),Z3999,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1065 85),Z2053,(R (R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60) u64 64)⟩,⟨⟨Z479,(R (R Z4126 u43 43) u51 51),Z479,Z479⟩,(R u121 Z1268 121),Z2343,Z3418⟩,⟨Z616,Z1544,Z2475,Z3668⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3932,(R u1 Z44 1),(R u1 Z44 1)⟩,Z920,(R u37 Z1911 37),Z2791⟩,⟨⟨Z334,Z4023,Z334,Z334⟩,(R u85 Z1106 85),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3199⟩,⟨⟨Z503,(R Z4148 u51 51),Z503,Z503⟩,(R Z1338 u122 122),Z2369,Z3495⟩,⟨(R Z694 u16 16),(R u127 Z1599 127),Z2560,Z3760⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3953,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u91 Z970 91),(R u37 Z1961 37),Z2839⟩,⟨⟨Z396,Z4044,Z396,Z396⟩,(R u85 Z1157 85),(R Z2217 u123 123),(R u127 (R Z3259 u123 123) 127)⟩,⟨(R u91 Z546 91),(R u91 Z1428 91),Z2409,Z3564⟩,⟨Z740,(R u36 Z1727 36),Z2627,Z3823⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3975,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1033,(R u36 Z2016 36),Z2888⟩,⟨⟨(R u65 Z447 65),Z4093,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1200 32),(R u101 Z2307 101),Z3326⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u32 Z1503 32),Z2430,Z3632⟩,⟨Z776,Z1811,(R u60 (R u36 Z2664 36) 60),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3916,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R u65 Z873 65) 85),(R u101 Z1891 101),Z2753⟩,⟨⟨Z284,(R Z4003 u51 51),Z284,Z284⟩,(R u85 (R Z1075 u69 69) 85),(R Z2062 u100 100),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z488,(R Z4131 u43 43),Z488,Z488⟩,(R u121 Z1280 121),Z2348,Z3427⟩,⟨Z648,(R Z1548 u96 96),Z2479,Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3936,(R u65 Z64 65),(R u65 Z64 65)⟩,Z924,(R u101 Z1933 101),Z2795⟩,⟨⟨Z344,(R Z4027 u51 51),Z344,Z344⟩,(R u85 Z1110 85),Z2152,(R Z3207 u122 122)⟩,⟨⟨Z507,Z4154,Z507,Z507⟩,(R u91 Z1372 91),Z2373,Z3505⟩,⟨Z699,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2567 u58 58),Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3957,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z982 91),(R u37 Z1972 37),(R u127 Z2850 127)⟩,⟨⟨Z403,Z4081,Z403,Z403⟩,(R u85 Z1168 85),(R Z2222 u123 123),(R u127 Z3292 127)⟩,⟨Z551,(R u21 Z1449 21),(R u127 Z2414 127),Z3570⟩,⟨(R Z746 u16 16),Z1756,(R Z2641 u123 123),Z3830⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3981,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1038,(R u36 Z2023 36),Z2907⟩,⟨⟨Z459,Z4099,Z459,Z459⟩,Z1214,(R u101 Z2320 101),Z3333⟩,⟨Z596,(R u32 Z1511 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3642⟩,⟨Z808,(R u36 Z1822 36),Z2674,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3921,(R u65 Z27 65),(R u65 Z27 65)⟩,Z896,(R u101 Z1896 101),Z2767⟩,⟨⟨Z291,Z4008,Z291,Z291⟩,(R u21 Z1079 21),(R u121 Z2100 121),Z3178⟩,⟨⟨Z495,Z4136,Z495,Z495⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2358,Z3436⟩,⟨Z660,(R u32 Z1561 32),Z2484,Z3745⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3942,(R u65 Z69 65),(R u65 Z69 65)⟩,Z928,(R u101 Z1937 101),Z2799⟩,⟨⟨(R Z352 u69 69),Z4032,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1129,(R Z2167 u122 122),(R u127 Z3245 127)⟩,⟨⟨Z513,Z4163,Z513,Z513⟩,(R u91 Z1384 91),Z2377,Z3517⟩,⟨Z710,(R u37 (R u1 Z1672 1) 37),Z2586,Z3782⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3964,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1008,(R u101 Z1988 101),Z2859⟩,⟨⟨(R u1 Z408 1),Z4085,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1180,Z2262,(R (R Z3316 u96 96) u124 124)⟩,⟨(R u91 Z557 91),(R u85 Z1481 85),(R u127 Z2418 127),Z3610⟩,⟨Z751,(R Z1761 u100 100),(R Z2646 u123 123),Z3861⟩⟩,⟨⟨⟨Z172,Z3989,Z172,Z172⟩,(R u21 Z1044 21),(R u36 Z2030 36),Z2911⟩,⟨⟨Z469,Z4116,Z469,Z469⟩,Z1221,Z2330,Z3352⟩,⟨Z604,(R u32 Z1515 32),Z2464,Z3653⟩,⟨Z816,(R u36 Z1837 36),(R (R Z2694 u100 100) u124 124),Z3900⟩⟩⟩,⟨⟨⟨⟨Z35,Z3927,Z35,Z35⟩,Z903,(R u37 Z1906 37),Z2776⟩,⟨⟨(R Z298 u69 69),Z4014,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1084 21),Z2112,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z499,Z4142,Z499,Z499⟩,Z1326,Z2365,Z3467⟩,⟨(R Z669 u69 69),(R u127 Z1595 127),(R u121 Z2516 121),Z3752⟩⟩,⟨⟨⟨Z88,Z3948,Z88,Z88⟩,Z936,Z1957,Z2806⟩,⟨⟨(R Z379 u16 16),(R Z4040 u43 43),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u21 Z1140 21),Z2203,(R u127 Z3252 127)⟩,⟨Z542,(R (R u91 Z1392 91) u123 123),Z2386,Z3524⟩,⟨Z721,(R u101 (R u65 Z1704 65) 101),(R Z2592 u122 122),Z3816⟩⟩,⟨⟨⟨Z139,(R Z3971 u43 43),Z139,Z139⟩,(R Z1015 u28 28),(R u101 Z1998 101),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z4089 u51 51),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1191 32),(R (R Z2275 u100 100) u124 124),Z3321⟩,⟨Z567,(R u85 Z1493 85),(R u127 Z2425 127),Z3617⟩,⟨Z771,(R (R Z1791 u43 43) u51 51),Z2660,Z3866⟩⟩,⟨⟨⟨Z179,Z3995,Z179,Z179⟩,(R u85 Z1060 85),Z2046,(R u121 Z2942 121)⟩,⟨⟨Z473,Z4120,Z473,Z473⟩,(R Z1230 u96 96),Z2339,Z3395⟩,⟨Z612,Z1532,Z2471,Z3661⟩,⟨(R Z826 u96 96),(R (R u36 Z1844 36) u44 44),(R (R Z2699 u100 100) u124 124),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3912,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z193 u100 100),Z4000,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1066 85),Z2057,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z481,(R Z4127 u43 43),Z481,Z481⟩,(R u121 Z1271 121),Z2344,Z3420⟩,⟨Z617,Z1545,Z2476,Z3670⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3933 u51 51),(R u1 Z45 1),(R u1 Z45 1)⟩,Z921,(R u37 Z1913 37),Z2792⟩,⟨⟨Z335,(R Z4024 u43 43),Z335,Z335⟩,(R u85 Z1107 85),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3204⟩,⟨⟨Z504,(R Z4149 u51 51),Z504,Z504⟩,(R Z1339 u122 122),Z2370,Z3496⟩,⟨(R Z695 u16 16),(R u32 Z1608 32),(R (R Z2562 u49 49) u58 58),Z3761⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3954 u51 51),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z971 91),(R u37 Z1962 37),(R u127 Z2840 127)⟩,⟨⟨Z400,Z4045,Z400,Z400⟩,(R u85 Z1158 85),(R Z2219 u123 123),(R u127 (R Z3260 u123 123) 127)⟩,⟨Z547,Z1434,(R u127 Z2411 127),Z3566⟩,⟨Z741,(R u36 Z1728 36),Z2630,Z3825⟩⟩,⟨⟨⟨Z155,Z3976,Z155,Z155⟩,Z1035,(R u36 Z2017 36),Z2897⟩,⟨⟨(R u65 Z449 65),Z4094,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1201,(R u101 Z2310 101),Z3327⟩,⟨Z592,(R u32 Z1504 32),Z2435,Z3635⟩,⟨Z804,(R Z1813 u100 100),(R u60 Z2665 60),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3918,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R u65 Z875 65) 85),(R u101 Z1892 101),Z2764⟩,⟨⟨Z285,(R Z4004 u51 51),Z285,Z285⟩,Z1076,(R Z2063 u100 100),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z489,Z4133,Z489,Z489⟩,Z1288,Z2353,Z3428⟩,⟨Z651,(R Z1550 u96 96),Z2480,Z3712⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3938,(R u65 Z65 65),(R u65 Z65 65)⟩,Z925,(R u101 Z1934 101),Z2796⟩,⟨⟨Z346,Z4028,Z346,Z346⟩,(R u85 Z1111 85),Z2161,(R Z3209 u122 122)⟩,⟨⟨Z509,Z4155,Z509,Z509⟩,(R u91 Z1373 91),Z2374,Z3510⟩,⟨Z700,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2573,Z3776⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3959,(R u65 Z117 65),(R u65 Z117 65)⟩,Z985,(R u101 Z1985 101),Z2851⟩,⟨⟨Z404,Z4082,Z404,Z404⟩,(R u85 Z1169 85),Z2250,(R u127 Z3293 127)⟩,⟨(R u91 Z554 91),(R u21 Z1455 21),Z2415,Z3602⟩,⟨(R Z747 u16 16),Z1757,(R Z2642 u123 123),Z3854⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3982,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1039,Z2025,Z2908⟩,⟨⟨Z460,Z4100,Z460,Z460⟩,Z1215,(R u101 Z2322 101),Z3337⟩,⟨Z597,(R u32 Z1512 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3644⟩,⟨Z810,(R u36 Z1825 36),Z2677,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3922,(R u65 Z31 65),(R u65 Z31 65)⟩,Z898,(R u101 Z1898 101),Z2768⟩,⟨⟨Z292,Z4009,Z292,Z292⟩,(R u21 Z1080 21),(R u121 Z2102 121),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z496,Z4137,Z496,Z496⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2359,Z3437⟩,⟨(R Z665 u69 69),(R (R Z1579 u27 27) u63 63),Z2485,Z3746⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3943,(R u65 Z70 65),(R u65 Z70 65)⟩,Z929,(R u101 Z1938 101),Z2802⟩,⟨⟨Z353,Z4036,Z353,Z353⟩,(R u21 Z1130 21),(R Z2168 u122 122),(R u127 Z3246 127)⟩,⟨Z517,(R (R u91 Z1389 91) u123 123),Z2379,Z3519⟩,⟨Z718,(R u101 (R u65 Z1692 65) 101),(R Z2588 u122 122),Z3783⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3967,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1011 u28 28),(R u101 Z1995 101),Z2862⟩,⟨⟨(R u1 Z411 1),Z4086,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1182,(R (R Z2270 u100 100) u124 124),Z3317⟩,⟨(R u91 Z558 91),(R u85 Z1482 85),(R u127 Z2420 127),Z3613⟩,⟨Z752,(R Z1762 u100 100),Z2647,Z3862⟩⟩,⟨⟨⟨Z173,Z3990,Z173,Z173⟩,(R u21 Z1046 21),Z2031,(R u121 Z2939 121)⟩,⟨⟨Z470,(R Z4117 u51 51),Z470,Z470⟩,Z1224,Z2332,Z3372⟩,⟨Z607,(R u32 Z1516 32),Z2465,Z3654⟩,⟨Z818,(R (R u36 Z1839 36) u44 44),(R Z2695 u124 124),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3929,(R u1 Z37 1),(R u1 Z37 1)⟩,Z904,(R u37 Z1907 37),Z2777⟩,⟨⟨(R Z323 u5 5),Z4017,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1085 21),Z2117,Z3188⟩,⟨⟨Z500,Z4143,Z500,Z500⟩,Z1328,Z2366,Z3488⟩,⟨(R Z670 u69 69),(R u91 Z1596 91),Z2537,Z3755⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3950,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z962 u27 27) u51 51),Z1958,(R (R Z2832 u51 51) u63 63)⟩,⟨⟨Z382,Z4041,Z382,Z382⟩,(R u21 Z1142 21),Z2205,(R u127 Z3253 127)⟩,⟨Z543,(R (R u91 Z1393 91) u123 123),Z2391,Z3525⟩,⟨Z723,Z1712,(R Z2593 u122 122),Z3817⟩⟩,⟨⟨⟨Z141,Z3972,Z141,Z141⟩,Z1019,(R u101 Z2000 101),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z441 65),(R Z4090 u51 51),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1193 32),Z2276,Z3322⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1496,Z2426,Z3618⟩,⟨Z773,Z1808,(R u60 (R u36 Z2661 36) 60),Z3868⟩⟩,⟨⟨⟨Z181,Z3996,Z181,Z181⟩,(R u85 Z1061 85),Z2047,(R u121 Z2943 121)⟩,⟨⟨Z474,Z4122,Z474,Z474⟩,(R Z1233 u96 96),Z2340,Z3399⟩,⟨Z613,Z1533,Z2472,Z3663⟩,⟨(R Z827 u96 96),(R u37 Z1873 37),Z2700,(R Z3908 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3913,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z247,Z4001,Z247,Z247⟩,(R u85 Z1068 85),(R Z2058 u100 100),(R u121 Z3137 121)⟩,⟨⟨Z484,(R Z4128 u43 43),Z484,Z484⟩,(R u121 (R u91 Z1274 91) 121),Z2345,Z3422⟩,⟨Z645,Z1546,Z2477,Z3689⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3934,(R u65 Z62 65),(R u65 Z62 65)⟩,Z922,(R u37 Z1915 37),Z2793⟩,⟨⟨Z336,Z4025,Z336,Z336⟩,(R u85 Z1108 85),(R (R Z2143 u44 44) u58 58),(R Z3205 u122 122)⟩,⟨⟨Z505,(R Z4150 u51 51),Z505,Z505⟩,(R Z1340 u122 122),Z2371,Z3500⟩,⟨(R Z697 u16 16),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z2563 u49 49) u58 58),Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3955,(R u1 Z104 1),(R u1 Z104 1)⟩,Z972,(R u37 Z1969 37),(R u127 Z2841 127)⟩,⟨⟨Z401,Z4046,Z401,Z401⟩,(R u85 Z1166 85),(R Z2220 u123 123),(R u127 (R Z3262 u123 123) 127)⟩,⟨(R u91 Z548 91),(R (R Z1446 u96 96) u124 124),Z2412,Z3568⟩,⟨Z743,Z1737,Z2632,Z3828⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3977,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1036,Z2019,Z2903⟩,⟨⟨(R u65 Z450 65),Z4095,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1202 32),(R u101 Z2311 101),Z3328⟩,⟨Z593,Z1507,Z2437,Z3639⟩,⟨Z805,(R Z1814 u100 100),(R u36 Z2666 36),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3919,(R u65 Z25 65),(R u65 Z25 65)⟩,Z883,(R u101 Z1894 101),Z2765⟩,⟨⟨Z287,Z4006,Z287,Z287⟩,(R u21 Z1077 21),(R u121 Z2093 121),(R u121 Z3150 121)⟩,⟨⟨Z491,(R Z4134 u51 51),Z491,Z491⟩,Z1305,Z2354,Z3433⟩,⟨Z654,Z1553,Z2482,Z3713⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3940,(R u65 Z67 65),(R u65 Z67 65)⟩,Z926,(R u101 Z1935 101),Z2797⟩,⟨⟨(R Z349 u69 69),Z4029,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1112 85),(R Z2164 u122 122),(R Z3210 u122 122)⟩,⟨⟨Z510,Z4158,Z510,Z510⟩,(R u91 Z1375 91),Z2375,Z3512⟩,⟨Z703,Z1659,Z2579,Z3778⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3962,(R u65 Z118 65),(R u65 Z118 65)⟩,Z989,(R u101 Z1986 101),(R u127 Z2852 127)⟩,⟨⟨Z405,(R Z4083 u43 43),Z405,Z405⟩,(R u85 Z1170 85),Z2253,(R u127 Z3298 127)⟩,⟨(R u91 Z555 91),(R u21 Z1461 21),(R u127 Z2416 127),Z3604⟩,⟨(R Z748 u16 16),Z1758,(R Z2644 u123 123),Z3859⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3983,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1040,(R u36 Z2028 36),Z2909⟩,⟨⟨Z462,(R Z4114 u43 43),Z462,Z462⟩,Z1218,Z2325,Z3339⟩,⟨Z599,(R u32 Z1513 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3645⟩,⟨Z812,(R u36 Z1830 36),Z2680,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3923,(R u65 Z32 65),(R u65 Z32 65)⟩,Z899,(R u101 (R Z1904 u69 69) 101),Z2770⟩,⟨⟨Z293,Z4010,Z293,Z293⟩,(R u21 Z1081 21),(R u121 Z2106 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z497,Z4139,Z497,Z497⟩,(R (R Z1314 u28 28) u58 58),Z2361,Z3439⟩,⟨(R Z666 u69 69),(R u91 Z1591 91),Z2486,Z3747⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3944,(R u65 Z71 65),(R u65 Z71 65)⟩,Z930,(R u101 Z1939 101),Z2803⟩,⟨⟨Z369,Z4037,Z369,Z369⟩,(R u21 Z1131 21),(R Z2169 u122 122),(R u127 Z3247 127)⟩,⟨(R (R Z538 u27 27) u43 43),(R (R u91 Z1390 91) u123 123),Z2380,Z3521⟩,⟨Z719,(R u101 (R u65 Z1698 65) 101),(R Z2589 u122 122),Z3810⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3968,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1013 u28 28),(R u101 Z1996 101),Z2869⟩,⟨⟨(R u65 Z434 65),Z4087,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1187 32),(R (R Z2273 u100 100) u124 124),Z3318⟩,⟨Z560,(R u85 Z1488 85),Z2421,Z3615⟩,⟨Z753,Z1765,(R u60 Z2658 60),Z3863⟩⟩,⟨⟨⟨Z175,Z3991,Z175,Z175⟩,(R u21 Z1048 21),Z2035,(R u121 Z2940 121)⟩,⟨⟨Z471,Z4118,Z471,Z471⟩,Z1227,Z2333,Z3382⟩,⟨Z610,Z1519,Z2467,Z3656⟩,⟨Z821,(R (R u36 Z1842 36) u44 44),(R (R Z2697 u100 100) u124 124),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3930 u43 43),(R u1 Z39 1),(R u1 Z39 1)⟩,Z906,(R u37 Z1908 37),Z2778⟩,⟨⟨Z331,Z4020,Z331,Z331⟩,(R u85 Z1103 85),Z2135,Z3192⟩,⟨⟨Z501,Z4144,Z501,Z501⟩,(R Z1336 u122 122),Z2367,Z3489⟩,⟨Z671,(R u127 (R u91 Z1597 91) 127),Z2541,Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3951 u43 43),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 Z967 91),(R u37 Z1959 37),(R u127 Z2837 127)⟩,⟨⟨Z384,Z4042,Z384,Z384⟩,(R u21 Z1144 21),Z2211,(R u127 Z3257 127)⟩,⟨(R u91 Z544 91),(R u91 Z1422 91),(R (R Z2403 u43 43) u63 63),Z3545⟩,⟨Z724,(R u36 Z1724 36),Z2624,Z3818⟩⟩,⟨⟨⟨Z149,Z3973,Z149,Z149⟩,Z1020,Z2009,(R Z2885 u64 64)⟩,⟨⟨(R u65 Z443 65),Z4091,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1197 32),(R u37 Z2278 37),Z3323⟩,⟨(R (R Z589 u28 28) u44 44),Z1500,(R u127 Z2427 127),Z3619⟩,⟨Z774,Z1809,(R u60 Z2662 60),Z3874⟩⟩,⟨⟨⟨Z184,(R Z3997 u43 43),Z184,Z184⟩,(R u85 Z1062 85),Z2051,(R u121 Z2944 121)⟩,⟨⟨Z475,(R Z4124 u43 43),Z475,Z475⟩,(R Z1234 u96 96),Z2341,Z3412⟩,⟨Z614,Z1536,Z2473,Z3665⟩,⟨(R Z828 u96 96),(R u37 Z1874 37),(R u37 (R u21 Z2710 21) 37),Z3909⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
