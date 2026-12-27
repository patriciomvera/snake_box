import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2601274 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1433763) (lf 5839151123) (lf 141304358756543)) (node (lf 6493974569610265067656) (lf 12819308723) (lf 1810525) (lf 3522881)) (node (lf 10268893319) (lf 106115557073053) (lf 1843297) (lf 117657945423896)) (node (lf 35736342732825) (lf 5839052807) (lf 2023635) (lf 16644472884))) (node (node (lf 10000343173) (lf 4228259887) (lf 121510599237829) (lf 141304224751841)) (node (lf 14161240211) (lf 12416622761) (lf 68725718491165) (lf 3539287)) (node (lf 119307817394325) (lf 8523341871) (lf 9445746397716005191888) (lf 15436316700)) (node (lf 123705863905425) (lf 1695939) (lf 16577781975) (lf 14362894422))) (node (node (lf 11208417415) (lf 4362477585) (lf 119311441649815) (lf 3514795)) (node (lf 86321931657363) (lf 136902151184553) (lf 121510330736797) (lf 3391869)) (node (lf 119857237680274) (lf 106115691421857) (lf 9076870067985174806694) (lf 14362632278)) (node (lf 95119098552453) (lf 15906480269) (lf 16980598971) (lf 138552693194836))) (node (node (lf 756683911430455428) (lf 1532083) (lf 136904298930389) (lf 3227941)) (node (lf 6641530511650192507012) (lf 35738221977645) (lf 69825364451415) (lf 105562780467216)) (node (lf 4228079639) (lf 581699) (lf 1957999) (lf 1597608)) (node (lf 15503515783) (lf 663631) (lf 139104127525053) (lf 1925350)))) (node (node (node (lf 1597573) (lf 1417261) (lf 14698602707) (lf 9445881521099734106334)) (node (lf 7674638256168252850312) (lf 12416508055) (lf 68725718605909) (lf 3244363)) (node (lf 14429642887) (lf 139100905971885) (lf 12986944728738600452128) (lf 15771828248)) (node (lf 53330676293661) (lf 963883583311200390) (lf 2056371) (lf 116561118134336))) (node (node (lf 13221601413) (lf 12819243183) (lf 990909030104334484) (lf 1157564759124213952)) (node (lf 46730922074131) (lf 12953526425) (lf 139103322218715) (lf 3408225)) (node (lf 6789122479188201341064) (lf 17114341567) (lf 15906414757) (lf 1376291)) (node (lf 1008911880453062800) (lf 1053962173398220994) (lf 140754200477912) (lf 1884355))) (node (node (lf 1122313) (lf 106114751766697) (lf 9076798002144061571270) (lf 3358995)) (node (lf 117108525670547) (lf 4228341787) (lf 8265136760400524181660) (lf 3539325)) (node (lf 51129237069845) (lf 106115557105825) (lf 1941739) (lf 1884323)) (node (lf 11342749829) (lf 5436465167) (lf 9372081034554964132026) (lf 14362173526))) (node (node (lf 95118293082253) (lf 1387141674136125476) (lf 1117015867454570708) (lf 3309867)) (node (lf 7822230220957683957892) (lf 68723839311901) (lf 6376054863) (lf 15436218384)) (node (lf 10551960982613844508686) (lf 1728707) (lf 140203773452463) (lf 1884328)) (node (lf 6789194545579406164104) (lf 6510223377) (lf 1139548160517701820) (lf 2031723)))) (node (node (node (lf 1335443) (lf 12685025453) (lf 1744981) (lf 9445881518900173848766)) (node (lf 10134659219) (lf 12819161239) (lf 68725987057749) (lf 3375445)) (node (lf 10330320810210796666888) (lf 9298023808194401697964) (lf 123710025212065) (lf 10469269532)) (node (lf 53330676293649) (lf 5436383241) (lf 1126035161941164210) (lf 12885778496))) (node (node (lf 1105927) (lf 11745419407) (lf 1540282755446358038) (lf 3187075)) (node (lf 46731190542357) (lf 16711622809) (lf 139103053766813) (lf 3539297)) (node (lf 7969822190145161576584) (lf 1144019871287689390) (lf 129757540286628) (lf 12885426211)) (node (lf 811043) (lf 14027432133) (lf 140754200232120) (lf 16913031292))) (node (node (lf 84122371432583) (lf 797232803100295312) (lf 9076798002144061472918) (lf 3424537)) (node (lf 117108525703317) (lf 16845873339) (lf 69825498701915) (lf 3441023)) (node (lf 88521223397525) (lf 7121298999747529801888) (lf 1941613) (lf 2031779)) (node (lf 6641602578041397330052) (lf 14966989007) (lf 1711436586065559612) (lf 139652339056726))) (node (node (lf 112710479093893) (lf 1387141674136010772) (lf 14967087323) (lf 3424565)) (node (lf 47830433718291) (lf 106115557187741) (lf 140202833862875) (lf 10200834072)) (node (lf 6509830173) (lf 5704818693) (lf 7449976913) (lf 16912810108)) (node (lf 828759099802173576) (lf 123709085556881) (lf 1720444884832075838) (lf 17047576702)))) (node (node (node (lf 4630585349) (lf 15906218149) (lf 1531270608053633044) (lf 141304359002305)) (node (lf 10403111059) (lf 1107986675349635222) (lf 68725987057693) (lf 3539285)) (node (lf 1261025489527668744) (lf 4362592303) (lf 141302345474265) (lf 105563585773596)) (node (lf 106113677893777) (lf 1695949) (lf 2040055) (lf 139650862661696))) (node (node (lf 10134560903) (lf 16040452239) (lf 119311441748167) (lf 3326211)) (node (lf 29139004465157) (lf 101716973658265) (lf 139103322218701) (lf 3252619)) (node (lf 120407060603027) (lf 11806208975238779502624) (lf 1108016365720846534) (lf 1597603)) (node (lf 1859747) (lf 14832738501) (lf 8523833435) (lf 123159530176596))) (node (node (lf 92918464454789) (lf 3557187603) (lf 119311441764505) (lf 3391773)) (node (lf 99516339626117) (lf 9224227824150620029082) (lf 6510338135) (lf 85771570872336)) (node (lf 8117414157133615939724) (lf 9445602264933327044768) (lf 16980484269) (lf 17046986878)) (node (lf 15503532199) (lf 16040845519) (lf 139105067180253) (lf 16644833376))) (node (node (lf 96216999387271) (lf 846777897163571348) (lf 16846151899) (lf 3375425)) (node (lf 5838659603) (lf 139100906021021) (lf 140202699612375) (lf 105563317338136)) (node (lf 4362346513) (lf 14295801989) (lf 679987) (lf 117659824472116)) (node (lf 1433773) (lf 5839167571) (lf 141304358985919) (lf 1433773))))) (node (node (node (node (lf 1106053) (lf 1532079) (lf 14430150867) (lf 140204578824415)) (node (lf 7674566190327676371080) (lf 12416606375) (lf 53332555817045) (lf 3547567)) (node (lf 118207768879239) (lf 139101174472877) (lf 1585320401457348688) (lf 123155503644696)) (node (lf 53328528777241) (lf 127008023109831) (lf 2023603) (lf 138550545711156))) (node (node (lf 11074084997) (lf 3288719375) (lf 990910679573217476) (lf 141304224751809)) (node (lf 7748434236364146507923) (lf 12416622745) (lf 105180088500219139439820828) (lf 3178845)) (node (lf 119307280490633) (lf 12953575611) (lf 9445746397716005191840) (lf 16644276252)) (node (lf 123708011454617) (lf 1794255) (lf 2023655) (lf 15033172035))) (node (node (lf 13355901063) (lf 106114751783081) (lf 122609976631495) (lf 3547567)) (node (lf 99516071190675) (lf 136902151184537) (lf 139103053717661) (lf 3416479)) (node (lf 119859250954395) (lf 141300197744829) (lf 893035) (lf 15033172003)) (node (lf 11611218085) (lf 8707854109071898083468) (lf 17114816731) (lf 139652204838996))) (node (node (lf 756688309476966532) (lf 1466515) (lf 123709622493337) (lf 3309861)) (node (lf 7822122132367603810436) (lf 35738221977629) (lf 6376087639) (lf 13087408144)) (node (lf 6375563287) (lf 680003) (lf 8523735119) (lf 14228455508)) (node (lf 8486285992611741450374) (lf 6510223439) (lf 1153060609606910172) (lf 2031846)))) (node (node (node (lf 1204359) (lf 3288703013) (lf 14430134419) (lf 9445881521099734106302)) (node (lf 7674638256168252833928) (lf 12819259559) (lf 51133398294557) (lf 3293515)) (node (lf 963853893275631750) (lf 139100905971869) (lf 1585320401457250336) (lf 16644243480)) (node (lf 35736342700049) (lf 1035941177349128326) (lf 1859795) (lf 117660629778496))) (node (node (lf 11074183301) (lf 11879702671) (lf 990910679573102740) (lf 1157564758855778496)) (node (lf 29139004465171) (lf 16711688377) (lf 123709890977949) (lf 3440993)) (node (lf 7969714099905612644488) (lf 140200686117039) (lf 15839543492) (lf 1376419)) (node (lf 1335331) (lf 6241787981) (lf 140754200477880) (lf 1925187))) (node (node (lf 1677795335) (lf 97318390276241) (lf 8191327264458147414166) (lf 3178773)) (node (lf 117110136283283) (lf 12819341499) (lf 9298167940976811278492) (lf 3359103)) (node (lf 85835946946058649289785356) (lf 141300197728433) (lf 1958123) (lf 1925155)) (node (lf 12148121765) (lf 5302181903) (lf 2072701) (lf 15772336214))) (node (node (lf 112710479126669) (lf 1387141674136125460) (lf 1008925627905638552) (lf 3326251)) (node (lf 7822230220957885309060) (lf 68723570810925) (lf 8523604055) (lf 16644177936)) (node (lf 10551960982613844475918) (lf 1859779) (lf 131407143362735) (lf 1376363)) (node (lf 828759099802173604) (lf 663569) (lf 1153060608667254972) (lf 2031851)))) (node (node (node (lf 1597587) (lf 15906250925) (lf 51132995510293) (lf 9408965512754617893054)) (node (lf 10403094675) (lf 855785096216887446) (lf 53332555767837) (lf 3391829)) (node (lf 10330320810210796666888) (lf 1564735) (lf 123710025179345) (lf 10940022812)) (node (lf 88521223381137) (lf 565257) (lf 17114800375) (lf 15772155968))) (node (node (lf 1543577607) (lf 16040452263) (lf 1540278906820018198) (lf 3227907)) (node (lf 29138736029701) (lf 106115288703145) (lf 123709890928845) (lf 3539313)) (node (lf 7969822190145161560200) (lf 1581121) (lf 15839297700) (lf 12886237248)) (node (lf 1351843) (lf 14832771277) (lf 2056315) (lf 17046683715))) (node (node (lf 92918464454791) (lf 864788446912544912) (lf 9076798001593970114710) (lf 3490073)) (node (lf 99516071190661) (lf 16845889723) (lf 6510338139) (lf 3506559)) (node (lf 103914654638235) (lf 9445602264933595545776) (lf 8389501005) (lf 16912449571)) (node (lf 11745435815) (lf 16040730831) (lf 1711436585126035516) (lf 15436873824))) (node (node (lf 112711552966797) (lf 103916265447589) (lf 16846135515) (lf 3506485)) (node (lf 1677910023) (lf 139101174472891) (lf 123710025162959) (lf 10939990040)) (node (lf 2214797329) (lf 14295867589) (lf 1657385143260282928) (lf 17047027838)) (node (lf 828759099802157192) (lf 123159329751244) (lf 1720444884831944766) (lf 16913465468)))) (node (node (node (lf 2483134469) (lf 15906349229) (lf 1531274456545656852) (lf 141304358969569)) (node (lf 12013723795) (lf 1107989974287171734) (lf 68725718556749) (lf 3359063)) (node (lf 119307280507029) (lf 69823350956079) (lf 123709890961569) (lf 13087506460)) (node (lf 123705863938193) (lf 1679555) (lf 17114783975) (lf 14227767363))) (node (node (lf 11208302727) (lf 1450033) (lf 119311441748119) (lf 3350935)) (node (lf 46732801187861) (lf 136901614280873) (lf 123709890863261) (lf 3449251)) (node (lf 120409073885339) (lf 1441187619047604256) (lf 1108016365720846502) (lf 14227767331)) (node (lf 1351717) (lf 15906480325) (lf 8523833403) (lf 15436775508))) (node (node (lf 92919001325701) (lf 1482931) (lf 136904298930391) (lf 3490077)) (node (lf 117108525670533) (lf 1548349) (lf 69825498701903) (lf 9663963152)) (node (lf 8117414155484147122316) (lf 9445602263833815416992) (lf 15906480301) (lf 12080971828)) (node (lf 127004935774343) (lf 14966972559) (lf 139105067180221) (lf 138553498501216))) (node (node (lf 113809185431687) (lf 828761849185206420) (lf 14698569883) (lf 3408193)) (node (lf 5838659591) (lf 106115557138605) (lf 140202699579599) (lf 10201096216)) (node (lf 6509830161) (lf 954875284410613892) (lf 1666398938913718322) (lf 123157382692916)) (node (lf 1417379) (lf 6107603027) (lf 141304358953199) (lf 1417379))))) (node (node (node (node (lf 1204357) (lf 1532067) (lf 14698586323) (lf 140204578824383)) (node (lf 7674638247921714299016) (lf 12416606359) (lf 68725987057755) (lf 3424585)) (node (lf 14429659287) (lf 139101174472861) (lf 12986944728738600452128) (lf 15436283928)) (node (lf 35736342732817) (lf 127007486173319) (lf 2056419) (lf 139650057355316))) (node (node (lf 13221568645) (lf 7449600047) (lf 990910679573217428) (lf 141304224555201)) (node (lf 1220629) (lf 16711622837) (lf 105181121517887267174711324) (lf 3318163)) (node (lf 119309428072601) (lf 140200686117051) (lf 9445746396616225063072) (lf 138548935098396)) (node (lf 123708011454609) (lf 1925327) (lf 2023639) (lf 15033983072))) (node (node (lf 13356032135) (lf 97318524493969) (lf 118211661586583) (lf 3383707)) (node (lf 117108257235091) (lf 136901614182553) (lf 139103053652125) (lf 3441021)) (node (lf 119859250946194) (lf 141300197744801) (lf 909419) (lf 15033720928)) (node (lf 99517145063557) (lf 1695823) (lf 17114816699) (lf 123159664394326))) (node (node (lf 9887797121270329483268) (lf 12550824083) (lf 136903762026649) (lf 3162411)) (node (lf 7822230220957885309074) (lf 68723839311925) (lf 8523604059) (lf 116557896908816)) (node (lf 6375858199) (lf 1614019) (lf 8523735087) (lf 14362673238)) (node (lf 101716168335525) (lf 6510223437) (lf 1153060609606910140) (lf 16913318012)))) (node (node (node (lf 1335431) (lf 7315234829) (lf 14698569875) (lf 9445881521099733975230)) (node (lf 1543675923) (lf 12819259543) (lf 68725718605853) (lf 3342667)) (node (lf 1253401) (lf 139100905906333) (lf 1585320401323032608) (lf 138548666662936)) (node (lf 53328528744465) (lf 1035945575395639430) (lf 1859763) (lf 123158187999296))) (node (node (lf 13221666949) (lf 16040468655) (lf 1761367) (lf 1157563659344150720)) (node (lf 46732801122323) (lf 12416524441) (lf 139103053766869) (lf 3490145)) (node (lf 7969822190145161576596) (lf 17114325179) (lf 15839543460) (lf 12080021539)) (node (lf 303139) (lf 7315628109) (lf 1153058410315055288) (lf 2031683))) (node (node (lf 1677795333) (lf 106114751766673) (lf 9076798002144061571222) (lf 3375385)) (node (lf 86321931657349) (lf 12685107379) (lf 1826911) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 141300197728417) (lf 1925347) (lf 1925283)) (node (lf 11611185285) (lf 7449731087) (lf 1711436586065690716) (lf 16644751446))) (node (node (lf 112711552868493) (lf 1387137825643986964) (lf 1117012018962530456) (lf 3375413)) (node (lf 1237015) (lf 68723570810909) (lf 8523604047) (lf 139647641436176)) (node (lf 1318945) (lf 1613893) (lf 1076488969238724782) (lf 1925288)) (node (lf 792726454291169416) (lf 6510223377) (lf 2089087) (lf 16912449643)))) (node (node (node (lf 873787397950718084) (lf 12684992677) (lf 1531274456545771588) (lf 141304359002361)) (node (lf 12013707411) (lf 1107989974287270054) (lf 68725987057741) (lf 3424597)) (node (lf 1261025489527685140) (lf 4362592315) (lf 123710025179297) (lf 11275567132)) (node (lf 106113677893785) (lf 1477224662940811272) (lf 16712130791) (lf 16644571200))) (node (node (lf 1543626759) (lf 12819226767) (lf 1540282755446259734) (lf 3252619)) (node (lf 46730922074117) (lf 106115288703129) (lf 139103322218709) (lf 3359091)) (node (lf 1946378259) (lf 1441187619047702576) (lf 127008828350631) (lf 1597475)) (node (lf 1368227) (lf 15906513101) (lf 8523849851) (lf 17047249022))) (node (node (lf 92919001325703) (lf 1466419) (lf 123709622509781) (lf 3522841)) (node (lf 117108257235077) (lf 12550824091) (lf 53332690001999) (lf 3539327)) (node (lf 6936696433977169445004) (lf 9445602264933595545760) (lf 8389500973) (lf 16912769148)) (node (lf 127005338443943) (lf 14966972615) (lf 141304224768237) (lf 15033262176))) (node (node (lf 918828891648401540) (lf 101716973625493) (lf 14832853147) (lf 3522869)) (node (lf 5838675991) (lf 103916399665309) (lf 140202833862871) (lf 11275534360)) (node (lf 4362346521) (lf 117111747289221) (lf 1007699) (lf 105565196386356)) (node (lf 385069) (lf 114912791199888) (lf 1720444884026638398) (lf 17047683198)))) (node (node (node (lf 2483200005) (lf 15906218125) (lf 119311307530437) (lf 141304358969537)) (node (lf 14161207443) (lf 1107989973884518550) (lf 51132995575837) (lf 3424599)) (node (lf 119307817394327) (lf 8523358271) (lf 123709622460577) (lf 116558702215196)) (node (lf 123708011454621) (lf 1794253) (lf 17114783959) (lf 14228676692))) (node (node (lf 13355786375) (lf 4362477615) (lf 122610110881991) (lf 3416479)) (node (lf 46732801122309) (lf 136901614280857) (lf 139103322218653) (lf 3187075)) (node (lf 120409073868947) (lf 1441187618913386528) (lf 1108012517094375590) (lf 14228414548)) (node (lf 1315075282931302404) (lf 13758931085) (lf 17114833147) (lf 14227955796))) (node (node (lf 92919001391241) (lf 12550840499) (lf 123709622509721) (lf 3359007)) (node (lf 117110136348821) (lf 35738222026805) (lf 6510338127) (lf 10939924496)) (node (lf 8117414157133615890572) (lf 1597507) (lf 139104127393965) (lf 12886278208)) (node (lf 11745419399) (lf 16040714383) (lf 141304224653533) (lf 139653010145376))) (node (node (lf 113261375783055) (lf 846776247694688404) (lf 16846119067) (lf 3440961)) (node (lf 10268893331) (lf 106115557138589) (lf 1144037465621479630) (lf 13087473688)) (node (lf 6510092321) (lf 1630279) (lf 2056439) (lf 15436513332)) (node (lf 1532077) (lf 5704933395) (lf 141304358887647) (lf 1532077))))) (node (node (node (node (lf 1335429) (lf 1053944579064430754) (lf 14295916691) (lf 140203773386943)) (node (lf 7674638256168252850316) (lf 12819308711) (lf 53332555816989) (lf 3162443)) (node (lf 14429642899) (lf 103915996946589) (lf 1585320401457348640) (lf 10201423896)) (node (lf 53328528777233) (lf 127008023044231) (lf 2056403) (lf 13087801408))) (node (node (lf 11074117765) (lf 11879702695) (lf 972894631594852500) (lf 141303956119745)) (node (lf 29138736029715) (lf 12953526441) (lf 123709890978005) (lf 3375457)) (node (lf 119309428007049) (lf 12953575599) (lf 1892579) (lf 139648446742556)) (node (lf 1008894837687255184) (lf 1794243) (lf 141303956054201) (lf 1884227))) (node (node (lf 7305658333200028598407) (lf 106114751783057) (lf 122609976533143) (lf 3293453)) (node (lf 99516339626131) (lf 9150449853405299277976) (lf 9298167940976811344076) (lf 3506557)) (node (lf 1286173) (lf 106115557171361) (lf 1007723) (lf 1884195)) (node (lf 12148088997) (lf 7449747535) (lf 16846119099) (lf 15436791894))) (node (node (lf 86321394720901) (lf 1482805) (lf 136904298930329) (lf 3244331)) (node (lf 7822230218758660702340) (lf 68723839311917) (lf 69825364418639) (lf 123154966773776)) (node (lf 10551960982613844508694) (lf 1630403) (lf 140203773452495) (lf 15033761888)) (node (lf 101716705222793) (lf 794705) (lf 1153060609606779068) (lf 17047535742)))) (node (node (node (lf 1597575) (lf 11879686309) (lf 8043744303020015894674) (lf 9445881521099197104318)) (node (lf 82814444134824463330082835) (lf 12013854871) (lf 53332555767885) (lf 3359055)) (node (lf 18143619768341) (lf 7084401006900703232156) (lf 123710025212121) (lf 139648178307096)) (node (lf 53330676293657) (lf 581701) (lf 1728691) (lf 15436611648))) (node (node (lf 13221798021) (lf 12819226791) (lf 1540282755446358086) (lf 3162371)) (node (lf 29139004497941) (lf 16711622825) (lf 121510733455517) (lf 3514795)) (node (lf 7969822186296669536392) (lf 17114325167) (lf 15168209060) (lf 12080930868)) (node (lf 417827) (lf 7315496973) (lf 136905708208312) (lf 2031811))) (node (node (lf 1677860873) (lf 864788446912544936) (lf 9076770979996205891734) (lf 3408153)) (node (lf 99516339658901) (lf 12685107355) (lf 53332690034775) (lf 3408255)) (node (lf 85837127663781805736230924) (lf 141300197630113) (lf 2056427) (lf 2031651)) (node (lf 12148056197) (lf 100949364644900102929432590) (lf 1711436586065690684) (lf 138552827412566))) (node (node (lf 95118293049477) (lf 11363464594523139899412) (lf 1117015867454570648) (lf 3391797)) (node (lf 1677910035) (lf 106115557187765) (lf 123710025195735) (lf 85772107743256)) (node (lf 4362346525) (lf 5704884293) (lf 1144045712696787118) (lf 2031784)) (node (lf 828755251310133384) (lf 123709085573265) (lf 1720444884832075870) (lf 17046683755)))) (node (node (node (lf 1089541) (lf 11611185293) (lf 1531274456545771540) (lf 141304359002337)) (node (lf 14161191059) (lf 1107989974287270038) (lf 53332555702301) (lf 3490133)) (node (lf 1261025489527685128) (lf 69823350956091) (lf 141302345490593) (lf 98966515908636)) (node (lf 123705863938201) (lf 12175328519692063703106) (lf 16712130775) (lf 138551351017536))) (node (node (lf 4764917767) (lf 16040583343) (lf 122610110882003) (lf 3293443)) (node (lf 46732801155093) (lf 136902151184565) (lf 123709890928797) (lf 3391859)) (node (lf 10404369013426366930962) (lf 1441187619047702560) (lf 131407143297191) (lf 1335363)) (node (lf 1466531) (lf 14027432077) (lf 8389615707) (lf 117661971955796))) (node (node (lf 84122371432581) (lf 3959857203) (lf 136903762043093) (lf 3326235)) (node (lf 117110136316053) (lf 16845856923) (lf 69825498701911) (lf 83572547584016)) (node (lf 8117288054694580748428) (lf 9445602264933595480224) (lf 16980484301) (lf 17046683683)) (node (lf 11342766215) (lf 16040714439) (lf 141304224768221) (lf 15772418144))) (node (node (lf 918828892453707908) (lf 846777897163571364) (lf 14967070931) (lf 3350935)) (node (lf 47830433718279) (lf 139100906021045) (lf 140202833862863) (lf 98966247473176)) (node (lf 6509830169) (lf 13758931077) (lf 1007667) (lf 116560312827956)) (node (lf 10994736881380318609442) (lf 1728595) (lf 141304358985967) (lf 139654889193596)))) (node (node (node (lf 9463472261) (lf 8707709976289488437388) (lf 117112149942421) (lf 141304358772929)) (node (lf 12013756563) (lf 12953526453) (lf 68725718556701) (lf 3490135)) (node (lf 119307280507017) (lf 8523341883) (lf 141302345441441) (lf 123155772080156)) (node (lf 106113677861009) (lf 1925325) (lf 2089207) (lf 14362001475))) (node (node (lf 11208351879) (lf 4362477613) (lf 122610110881943) (lf 3449251)) (node (lf 83418980732527781374738436) (lf 106115288604825) (lf 139103053717709) (lf 3375485)) (node (lf 102265051635858) (lf 106115691421873) (lf 1108016365720617126) (lf 14362001443)) (node (lf 99517413531813) (lf 15906611405) (lf 16980599003) (lf 16644735060))) (node (node (lf 684626317392527492) (lf 12148170899) (lf 136903762043033) (lf 3178789)) (node (lf 117110136283269) (lf 68723570860085) (lf 8523620447) (lf 11275468816)) (node (lf 4228128791) (lf 565315) (lf 1135037413930401964) (lf 1376323)) (node (lf 15503581351) (lf 6510223439) (lf 141304224653501) (lf 1884267))) (node (node (lf 113261375774854) (lf 846777897163456660) (lf 9224371956933029675162) (lf 3506497)) (node (lf 118207768879251) (lf 139101174472885) (lf 1144036915530088654) (lf 116558433779736)) (node (lf 18143888220177) (lf 5839118407) (lf 2023651) (lf 12080472116)) (node (lf 1925293) (lf 6107619411) (lf 141304358887615) (lf 1925293))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa4e14985830535 0xa6e32886bb0d55 0x9fa3fcc25b052d 0x17ca3fdc0d9038a) (w 0xfe421847fd8b6a 0xc9419582068fff 0x20062ba85f2864b 0x1934322869b0869)) (q (w 0xef403a4803822e 0x201626c843480eb 0x201e17e82b504f1 0x20262ce84fb0891) (w 0x1b02405c6cd0d35 0x203e354880d8d86 0x204e28388118b9a 0x20561de83b902b5))) (q (q (w 0x205e2c1858d0a75 0xea403b807b0109 0x16042c3860880f7 0x544049813e9033) (w 0x57416781448127 0x202c326415182ae 0x10c240ec4311037 0x32400a481f8af2)) (q (w 0x20862118425005a 0x105a411c5bd0bc5 0x34c00a482587f2 0x16841c548278186) (w 0x1b2a414c44b089a 0x1604228482b8d9a 0x2bc135444b8896 0x20b62bc82e308a3)))) (q (q (q (w 0x1d72402c0f51009 0x208a417c795058a 0x18843c648318c2a 0x189c3cb48338c46) (w 0x196241ac8330fb6 0x18642f346598d86 0x1b3434848378b7a 0x1b0c33d48398d36)) (q (w 0x20f6161882e9077 0x20fe30e86150f2d 0x20fc3fb86230f31 0x20f415f876e8fef) (w 0x16f42f3482f905e 0x20fe36686a6907b 0x210e28588418d96 0x1ad632286b50af5))) (q (q (w 0x211615c82bd0edd 0x19c2423c6150b51 0x18643ca48498d76 0x212e3fb87f30fea) (w 0x1aa4426c6c30d25 0x20fe41f869a909f 0x1abc3564851885e 0x142c429c67f0d5b)) (q (w 0x215e41d866e90ab 0x1c2a42cc6ad0a11 0x20bc37a86f90582 0x216e35d8694905f) (w 0x10bc42ec5750bdd 0x2186427850490bf 0x21143ad82c50f01 0x218e2de85e4908b))))) (q (q (q (q (w 0x20f2432c6cd0cf1 0x92410348678c2e 0x21ae2cc85ae90d3 0x1a2a32dc6410cb5) (w 0x7dc1cb86690d4a 0x21be2cb85ac90db 0x16b2438c1d70531 0x32c00a48738b32)) (q (w 0xf2c1e6885e90eb 0x217e0df827e8797 0x19aa43bc2ff0bcd 0xa5a335c1f70c76) (w 0x75c14948798b3e 0x21f6131829690f7 0x81a43fc30b0bcd 0x130c21248818b82))) (q (q (w 0x2216429833a9107 0x19ba443c20f040d 0x1ebc00a48898d86 0x1abc33947af8ea2) (w 0x9b4446c6971117 0x213c286488f8832 0x14fe2d1853e9123 0xa4a449c30b04f1)) (q (w 0xcb4103489583a6 0x219643286ca865b 0x215c19e48978676 0x226e448841a9133) (w 0x16aa44ec6af0d2d 0x16aa44fc5930c2a 0x145c2f348a18576 0x6cc0da81ee8a2f)))) (q (q (q (w 0x22962dc85f29147 0x16062c0858f0531 0xa62453c5bf08fd 0x12c41d448a98b3e) (w 0x22b62bc84189157 0x16b2334c66903ed 0x12f443f48af8b26 0x103409c847e90ff)) (q (w 0x1b2c4008430881b 0x22c635386450d36 0x6dc459c5a50531 0x96c44948b5836a) (w 0x654182835a9127 0x22e61bc8014916f 0x1744424c8490d89 0x21d245ec2711177))) (q (q (w 0x12642e8487581be 0xec41da852a917f 0xa9437b48c187e6 0xdcc21148c38562) (w 0x175e2eb83a9118b 0x231e117822706a1 0x23263c4861d0f85 0x1b02465c1d90de9)) (q (w 0x334099483b9076 0x233e1dd855e919b 0xbb424c88bb04d1 0x23462bc826a9177) (w 0x10ba469c2830b21 0x24400a48d589b2 0x108c212844d005a 0x235e201847308f2)))))) (q (q (q (q (q (w 0x14b246cc17d0a0d 0x1aec34e48db8376 0xcea46fc6d111bb 0x1aec34248e1863a) (w 0xa1c30846858d56 0x23962de860891c7 0x199c473c6b90c65 0xdb429548e98002)) (q (w 0x14bc10c855e91d7 0x8640f948ed8a56 0x81a477c55f0426 0x1a22184c2f70612) (w 0x239e1cb800111ce 0x164414b82d30b91 0x204428148f184c6 0x23ce40785d09023))) (q (q (w 0xde447648f58a1a 0x23e612d827a91ef 0x105247dc4d7085d 0x142a47ec50d109e) (w 0x155c29648ff89be 0x9942e085909203 0x240e0e5827684cb 0xc3617c830d040d)) (q (w 0x1fa455c4c51155 0x21042f949058462 0x242626f850b120f 0x2422485c31d02fa) (w 0x18ec31c4909863a 0x18ee12f80a28c73 0x7cc2978213119d 0x233e15d81c70a5a)))) (q (q (q (w 0x171c486c2610b21 0x1ab428145c78812 0x23ac20a490f8da6 0x17442e985750aa2) (w 0x17ba475c6930d82 0x1b4428185cd0ae2 0x191431f86a70d7e 0x10bc2b8c69b0d3a)) (q (w 0x1a7e357869e8d3b 0x81a35fc0c71125 0x364449491184c2 0x1bdc46187f89227) (w 0x245e2df8590922b 0x246624980bb082d 0x17041d4855d040d 0xc342f585e70b7e))) (q (q (w 0x11ac2d4491b9156 0x247e1b6852e923b 0x142a490c5570751 0x203c286492387ce) (w 0x16ac21e88e2924b 0x214428349278b52 0x24a6427850690a3 0x24ae1358857066d)) (q (w 0x141a496c3e70a19 0x20fc283492f91e6 0x24ce0bb88051263 0x16ac1c483d511c5) (w 0x1822471c04506ce 0x249c4714935887a 0x249e22b85a891c7 0x238e29b859511c5))))) (q (q (q (q (w 0x173a49bc5c5040d 0x24e6172833d1076 0x201249dc1d90ec9 0x242249ec6450d36) (w 0x1d742da818f07ce 0x24260ec87730556 0x195246dc8db04d1 0x7643b146558c86)) (q (w 0x238c48488ca927f 0x25061f6850a9213 0x24244a1c5950b55 0x1c5e05887169213) (w 0x106c4a2c85b0d89 0x14bc2a8836d0b9a 0x15d420b49478a5a 0x190436286970ba2))) (q (q (w 0x190633886730c7e 0x19c631a86330001 0x15e431f8695082d 0x19042e8826b0d8a) (w 0x252615585aa8d2f 0x6ec299494b8b2a 0x89c1a9494d8aa2 0x89c1ab494f845e)) (q (w 0x6342864951845e 0x254e15285aa831b 0x255605b82e50d2d 0xa5a4abc0ed0229) (w 0x25660da81df1222 0xdec1ce839f11e1 0x14ac296802f002a 0x256e12d827691e3)))) (q (q (q (w 0x256413082d30b21 0x25760ef81b5040e 0xe5628686850729 0x81a342c25f0029) (w 0x2dc3ad495f83aa 0x15244ae8219128e 0xfdc2d7844111e2 0x1140da859506ce)) (q (w 0x16d42f685cb0a6a 0x23c24a3c1d90822 0xd9c2d784410872 0x1b142e6855111e3) (w 0x251c20a86950c7e 0x14d402281b50b2a 0x10442da85ed0b96 0x110421c895c928f))) (q (q (w 0x14bc2d785490432 0x16544a3836d0a56 0x19d24a3c4910a6a 0x23a40fb46438c86) (w 0x172c15586288ceb 0x232c28089470bda 0x73c34248e99212 0x256a4a3c27f04f2)) (q (w 0xeec1bd49618396 0x233c296852f004a 0xa9447848cf838e 0x23e2478c045036a) (w 0x41c4ae4963854a 0x73c00a840b054a 0x6d42ca852f0396 0x106c052896292cb))))))) (q (q (q (q (q (q (w 0x1a544b2836d0a52 0x15442e686c50c7e 0x14d402283670a92 0x23c447485b50922) (w 0x14d42ca85ed11d2 0xe5234ac5cb0822 0x63c36f83e7009e 0x8c411380850eba)) (q (w 0x23c42e2861d040e 0xe7c1d883bd0b22 0xdec031840b04be 0xbc0e381cb002a) (w 0xd9c295852d06da 0xe5602281b506fa 0x632474c18f1259 0x21447486e107ce))) (q (q (w 0xf041da8231044e 0x18742e2855f040e 0x1aa43b98549036a 0x16cc2e686c10c7a) (w 0x18c205825f0b22 0xd9c0e581cf002a 0x15442e58045036a 0xdec0168962831b)) (q (w 0x233c0c6852f0776 0x172c1b383950a92 0xe56320826a831b 0xb9405b85c58aee) (w 0x1d743ad88cf92aa 0x76424887730c3a 0x14d42ca8695031a 0x242424884111196)))) (q (q (q (w 0x1a5633381f6831b 0x81a344c689072d 0xbd410342ef85de 0x71434242f5860e) (w 0x174a342c27f04f2 0x15d42e8483b9076 0x1a4c360841511e3 0x24d42d449558c7a)) (q (w 0xc144a849358b7a 0x60c3cc87271236 0x1fc40da816d031e 0x1e1415d868492cb) (w 0x1dc24b3c0a5016e 0x102c132496983b2 0x7240e18015040e 0x1c9c249889a84cb))) (q (q (w 0xa42c882d502b6 0xea41bd8409005a 0x155c1b68967040e 0x177c2ee85d50ab2) (w 0x754132852d0a5e 0x63c3f883e70ee6 0x16541b387f70c2a 0xe0c29a8045036a)) (q (w 0x226a4b3c41112d2 0x2dc1b6849307ce 0x246c3c2852f0e4e 0x6d40ea88a103ca) (w 0x25943f885950b56 0x25a44b389350ee6 0x14d429b859506ce 0x8540e849358706))))) (q (q (q (q (w 0xdec1dc85eb04e6 0x10440da852b005e 0x16fc46941e583ca 0x7942a485570752) (w 0x16a421c85ab06ce 0x7961c185350b2a 0x19bc34988ad04d9 0x13f441446938c7a)) (q (w 0x17b402285010512 0xe0c465818d126a 0x16542c885bf06ce 0x79414185a70a6a) (w 0x54017852a91a7 0x6d41b388d30816 0x2482469c535008a 0x15242ea85910812))) (q (q (w 0x16541b3828311a6 0x234e0f283830a6a 0x9e2490c331052d 0x98c49049658056) (w 0x7f41b381cd002a 0x6d43b681df12ba 0x110421c86230bda 0x79446985950b5e)) (q (w 0x14d4465818d126a 0x85413c41e5808a 0x15241bd852a91a7 0x16541b38265073e) (w 0x104429a8045036a 0x7960f281c903aa 0x1c5a132c0b704d9 0x17542964717816e)))) (q (q (q (w 0xea249ac5911243 0x247c44d49679202 0x25ae033815c923f 0x1c5424980b1123d) (w 0x256a48fc3e7031e 0x15642f4496d854a 0x24841b3876d1156 0x16bc220843912ba)) (q (w 0xd9c1c1891b0b2a 0x14d448f81df061a 0x259a455c1b50eda 0x24d43b683670812) (w 0x77c455891b0506 0xe0c0da859506ce 0x22ae3b68535123e 0x1d7248dc1770a15))) (q (q (w 0x7640f288cb1156 0x22ae0bb88fe83cb 0x252247fc04f0dbd 0x16540f2891f8c46) (w 0x46414d850c83cb 0x24d615287f89243 0x1c624b3c5590a59 0x17ca4b7c18f0306)) (q (w 0x213432749718aee 0x18c4317800092e7 0x6340f289688c5f 0x79623585ae831b) (w 0x10442808595054a 0x20161be88048c63 0x24d24bac0ed0869 0x24ca4bbc0ed0626)))))) (q (q (q (q (q (w 0x153c49b493389b2 0xfe42488850926f 0x105c4b9811492f3 0x6b40d7826492e7) (w 0x12441be893284cb 0x165415581e492f7 0x1e2c20881e58a02 0x6344bd8491119e)) (q (w 0x18c43bc497d9196 0x6344b4897b12fa 0x7643ae46319196 0x25f6318862312f7) (w 0x18544bfc1d90ee5 0x10641c8850a9303 0x193434886a70232 0x135c47d869b0c8a))) (q (q (w 0x63c1be83f91302 0x1aec3284391816e 0x45435dc67d0d23 0x24ea4c1c33b1303) (w 0x7643ad43918722 0x1afc4898014930b 0xd9c0ec82a50e2a 0xe444c28045036a)) (q (w 0x232c0c6863112fa 0x135c49888fa8723 0xe4424989328c63 0x63449d88cb06fa) (w 0x1afe2de860a8723 0x2472489c3f911f5 0x1654208818d0722 0x1a9c491418d8a02)))) (q (q (q (w 0x24761b383888723 0x24c6059804d0231 0x18cc31f80010ca2 0x199c28586350d56) (w 0x1ca43ad81f707ce 0x17042a282070412 0x17bc18b831b0a9e 0x100440080f70b22)) (q (w 0x10d41b183f70aea 0x191434d86cb085e 0x14d41be84d70722 0x16ac0da8283054a) (w 0x1dcc465818f0b2a 0x16ac0ef82870d7e 0x18ce3ae85950a6e 0xf9c285893d0d4d))) (q (q (w 0x18ce0ec86328c6b 0x7643b184570ec9 0x16542d4818d0c66 0x18ce2ca85ab0556) (w 0x200231fc18d127d 0x1b2c47d843512ee 0x20a2328c4d70d36 0xa243b283830806)) (q (w 0x1142ca83670b5e 0xdf431a466783b2 0x17544864635831e 0x188c3ae46ab840e) (w 0x137c22b87650c6a 0x76446586330c7e 0x1c5426188208c6b 0x19bc47d882d07ee))))) (q (q (q (q (w 0x1aa4322863d0d36 0x1d6c1f3850b0d4e 0x1d741b3837d031e 0x153c2df85d68d97) (w 0x1d941ea84430b22 0x6d41b386cb0cce 0x137c3118535008a 0x76446586330c7e)) (q (w 0x165431a85af0506 0x175e18e83368887 0x25fa31ac4d90fa1 0x110e31986150886) (w 0x75415d83090d09 0x18543f88773036a 0xd9c0da804510ea 0xee425683a88ccf))) (q (q (w 0x115c2018427084a 0x1942342c3670712 0x135c28586a70d9a 0x1a141f383830eca) (w 0xdf43ae876d031e 0x6d402288750b2a 0x110c33381d906ce 0x232c31986230c7e)) (q (w 0x101c0e780148887 0xde429746338b22 0x81c16886328ca3 0x85422b8389074a) (w 0x96c4b185af04f2 0xd9c43a81df054a 0x14d402281b50b2a 0x4620c6c18d127e)))) (q (q (q (w 0x11448e46338166 0x1a1603480868ccf 0x1742365c4d90a15 0x1b043b6c26b0aee) (w 0x9aa3e8c63d0cde 0x142a3f8c6531116 0x1364414c435107e 0x20b61be83e70eca)) (q (w 0x5dc41680f50ec9 0x165415585af08ae 0x1d740ec863f1196 0xde4215482d83b2) (w 0x764221877090eb 0x24bc24088c49117 0x153c2d988d70752 0xa0c2268591099a))) (q (q (w 0x115c20185af0512 0x6d42ca83670706 0x63c31f8535008a 0x20b444582e51196) (w 0xd9c4108714918b 0xcda410c045036a 0x193c33d811502ca 0x174449786c10c7a)) (q (w 0x2084172818f0902 0x7f42fc85c89043 0x161c2a7895d052e 0x10cc3b245f98b12) (w 0x1a6c337826b0af2 0x193432786450c7a 0x169c2fc80ed022a 0x14d42ca837d1042)))))))) (q (q (q (q (q (q (q (w 0x16cc2c382e5031e 0x222c46286670746 0x110c31f81d9105a 0xf9c41444339196) (w 0x1d94076837d09b2 0x1aa44964645831e 0x1b0431ec63d0d37 0x169c21284810ba2)) (q (w 0x10cc05286450bf2 0x161c2d986670746 0x18fc22185350b2a 0xb94465818f03b2) (w 0x10ce462882d1116 0x16bc2c8841d11d9 0x18a430982870516 0x255a145c3330a02))) (q (q (w 0x169c36185f90c9e 0x132c2e884230d82 0x10cc0a380af0932 0x165414585870b66) (w 0x110c28085370a6a 0xe8c1cc83a50c7e 0xb94465818f07aa 0x135c3b9428b9116)) (q (w 0x63c34d45f98eca 0x154446d46459196 0x1b042e885d30aee 0x14d432286c30cde) (w 0x1642322c88b05ca 0x22e4333c40704c6 0xa2c32284990866 0xd9c2ca81b51116)))) (q (q (q (w 0x1d6c31f8535008a 0xa2e0ec882d031a 0x24242d582af0ee1 0xa2e22185950516) (w 0x16bc46282af0eb5 0x6341b3838908ae 0x1654022863f0516 0x1b1c339876c831b)) (q (w 0x10ce15885ae8517 0x6342ca844388ca 0x1916429850c8c7f 0x103a337c2b10319) (w 0xb443fc859101fa 0x9e410a82070596 0x209c12d81df12c6 0xe241d283a3130a))) (q (q (w 0x6d433785af08be 0x14d402283670b2a 0x16ba31fc63f031a 0xac42ca86c188be) (w 0x103c355476d831a 0xbc002852d12ce 0x103c2c846ab86f6 0x81c0e88261000a)) (q (w 0x14ac29785d50ab2 0x99c0da89690d56 0xe241d1839903be 0x14d43b6804506ce) (w 0x16ac2ca863f03b2 0x18fe0c682b10b2a 0xe22355c4650b5d 0x1aac31f83a50d82))))) (q (q (q (q (w 0x1141b385950562 0xedc1f9463f831a 0x24621dbc0890102 0x1b061fc84931122) (w 0xe5617680bb0729 0x24ba320c64104dd 0x244a410c2ed02e2 0x15c624885b50ae2)) (q (w 0x1132416c2c50d55 0xb542c848538806 0xbac2e742d785ae 0x15c43b1488b8aaa) (w 0x76426f863f06fa 0x6342ca82b10d56 0x10ca2b8c1d90eca 0x16542b8889188be))) (q (q (w 0x23742174571831a 0x13640be88509173 0x15c62b8897e90a3 0xdf41fc885112f5) (w 0x18fc24885710c3a 0x5f431e88ea90a3 0x14d4428878b05ca 0x18fc24885710c3a)) (q (w 0x18f611880808ae3 0x24fa188c2cf0621 0xac40c685950d56 0x16544488571031a) (w 0xaf42d74571831a 0x5f426c897890a3 0x1aac3bb863f06fa 0x1de42ca818d0cde)))) (q (q (q (w 0x1a72448c5710eda 0x18743c285b509ae 0x12441fc88910eea 0x18fc1be87790eee) (w 0x19bc355876d0ae2 0xbba2b8c595031a 0x73c13d42ef85f6 0x1a760da89468c7f)) (q (w 0x16444ac809d081d 0x85410382d10596 0x16540da825b12c6 0x1a740ef853506ce) (w 0x209c1c483a50746 0x1db433786ab0ae2 0x1141b38595036a 0xac42d54389831a))) (q (q (w 0x6361c4818d0b2a 0x14b21c4c8e312fd 0x21421d2c52f0776 0x260419e453588ce) (w 0xba40c0833c8ae3 0xe5624f83948cdf 0x25fc30d81d90ecd 0x17ca1c4c18d0712)) (q (w 0x174234ec4eb063a 0x127c412876d928a 0x16ba413c2ed0176 0x34085489188ae) (w 0x91c17748c58022 0x2092465c35906aa 0x9341924825893e 0x21ba46bc35506b6)))))) (q (q (q (q (q (w 0x1db420b486f88b6 0x236e2da876d893e 0xcc2471c49f082d 0x14f2475c1f903fa) (w 0x24ce2ca89098a4e 0x24ee00280030215 0x9424a3c569040d 0xd641aa822d0422)) (q (w 0x2576313886e92af 0x259612d896512d9 0x113a4b4c1070f5d 0x105a4bbc4530a2a) (w 0x81a41cc7ff1072 0xa624bcc2f10602 0x15ba4bdc043008a 0x149c29d497d87ae))) (q (q (w 0x260601d813092ff 0x34c099802304f5 0xd6c1938978930b 0x41445a498786b2) (w 0x89c08081e2916b 0x262614a8297036a 0x15844c5c37d0a81 0x4c4010812c931b)) (q (w 0x26462ca85ae931f 0x89c1ac499388ce 0x265e0ef8294932b 0x179c25a84bd01c5) (w 0x2666001800b0c4a 0xa524cdc323040d 0x11324cec59f0652 0x1154429499f8a36)))) (q (q (q (w 0x1eec1fc87c69343 0x221e11488869347 0x9da4d2c0250a5d 0x163413d49a78b1a) (w 0xd64116860a9353 0xed429249ab864a 0x18e631c8000935b 0x265619389950529)) (q (w 0xcc24d7c1e10531 0xcbc19649b18596 0x26ce1198294865b 0x167c2de832f0c16) (w 0x1fe41178298936b 0x21942fa49b784b6 0x26ee2d189969373 0x26c24dec5a30ff1))) (q (q (w 0x9ea4d8c7f9136e 0x34c31f48d391a6 0x1a063418680937f 0xa4a19cc6d50672) (w 0xcb43fc4683844e 0x1a7446f84309383 0x93a46fc5b509d6 0x26c413c49c3841e)) (q (w 0x167c4e049b184b6 0x271610c85ea9383 0x26d612d89b50611 0x2024e3c62710e5) (w 0x236a4e4c03b007e 0xa5246dc0b107f2 0xfac36b49cb8082 0x273625a842487d7))))) (q (q (q (q (w 0x273e18182f3040d 0x1afa4e8c0bb11c5 0xd624e9c9cf045a 0x20e2341c3270d06) (w 0x16d4413483987f2 0x1b4427588b893ab 0x16d419c869c9173 0x16d42f84339863a)) (q (w 0x27662da869c93af 0x225e4ec831d112d 0x18424edc5850a61 0x1d2307c60f0afa) (w 0xfc48240758052 0x153e2a785c88c23 0xe2a2b6c54b0ad9 0xda4207438b86ce))) (q (q (w 0xdee1b2837a881f 0xe320f1c1b503c5 0x152c2b7438d86ce 0x157e2a4855e8adf) (w 0x24d20e8c1b303a1 0x165c49345c98b32 0x249e2cc8952920b 0x221a448c5971121)) (q (w 0x152c4be48878366 0x201e0678806926b 0x25920dec1ad0379 0xadc4e34953854a) (w 0x25662d18958856f 0xf2a477c54911dd 0x126441043cb89ce 0xd2e1a589d29043)))) (q (q (q (w 0x203dc00f00f5 0x192404740018c6e 0x7de33281f6811f 0xe5a31bc687072d) (w 0x1a341cb46498d16 0xf3e34783ce872f 0x19722bdc6b70af5 0x1b34047465d8d9a)) (q (w 0xf3e36683ce811f 0x194a2bdc6c30af5 0x1af40fb46538d5e 0x18de35e863683ef) (w 0x191a330c6b90cc1 0x1a9400046478d4a 0x192635286488003 0x5232bc6770cad))) (q (q (w 0xda400a43a18742 0xd961b2801486d3 0x52332c7350029 0xd9c00a435d86ba) (w 0xdae1b5801486cf 0x521cdc39b0029 0x1d8400a43a7874e 0x1a1e3ce80148cef)) (q (w 0x52345c7870029 0x1ed400a468d8f62 0x1a963d080148d1f 0x52357c7a90029) (w 0x1e9400a46b78dfa 0x1af637180148d73 0xea200ac71b0029 0x1ce41d440138026))))))) (q (q (q (q (q (q (w 0x2600483a88d87 0x1b0a007c00f0751 0x6ac33243a98e9a 0xd7639b835c8ccb) (w 0x19da1b5c1b906d5 0x1cf434346778e56 0x1a2e399868a8d0f 0x1a3a346c7550d19)) (q (w 0x1d04352468f8eb2 0x1abe3a486ae8d4b 0x1ae235bc6f30d6d 0x1b7435e46b98e8a) (w 0x5638980148d7b 0xd2a361c9590525 0xc03d433f867e 0x96412b867480f7))) (q (q (w 0x3c00987ae8697 0xd9233ac7eb0012 0x1eba366c10101fa 0x14f236ec10101fa) (w 0x1bf60ec86e38b46 0x1c4e27884f7001d 0x94a38dc21b0bcd 0x97c13d42538452)) (q (w 0xcb443c4735838e 0x10041c086708e73 0x9ea3a6c431086a 0x23a3b0c25b038a) (w 0xd62047c259026a 0x4d64e7833f0656 0xd54123824d1335 0xc9c1ac432b86b6)))) (q (q (q (w 0xcac4e78247067f 0x4d609a83548f0f 0x9da3cec9c90531 0xfec47347a18056) (w 0x22b413547a587fa 0x22023d4c889109a 0x1ec62f585e70426 0x18322e2c5c50d2d)) (q (w 0x91c10346978b7a 0x134445247b5849a 0xf8c1f2839690f3 0x22062c3844e87c7) (w 0x1baa269c4d30a0d 0x22963a887eb0f6a 0x452269c48309a5 0x256a456c0a901de))) (q (q (w 0x200420b48e7853e 0x1aa4353884d1056 0x13e433a49598a0e 0x25f62e085e692cb) (w 0x179a03bc3bd00ed 0x12b433a499b877e 0x16f443185e7077e 0x3c009868a9393)) (q (w 0x186434b468b8012 0x277614f829693a7 0x17ca1f2c3e50a19 0x3cc08b49df863e) (w 0x25a6084896893c3 0x278e12d829f04f1 0xbfc4ad49e585fe 0x16242f349e7853e))))) (q (q (q (q (w 0x884111816a93d3 0x27ae20184288447 0xd924eec25b13b9 0x77c14e49ed805e) (w 0x27762d289dc93df 0x27b24f8c3130be5 0x1e4c34549ed8366 0x109c1dc84ca8d17)) (q (w 0x2400786a48997 0x11323c9c7cb0026 0xcda3e5c5a512d2 0x19f419b49f38d02) (w 0x1aec08c49f58d22 0x26e64dc833a8d77 0x17ca4fbc5c10bd1 0x15842f749f99056))) (q (q (w 0x27f62da892e93f7 0x134432449ff89be 0x115c21244d189b6 0x185443144db8806) (w 0x280e1eb86129403 0x28160db81b304ed 0x281e08c829b0a15 0xb9c2aa883b0679)) (q (w 0x20ee427841a85cf 0x2826283884f082d 0x15b23d0c7a104f1 0x266c5004a0b846e) (w 0x283635685069337 0x17ba507c40b06d1 0x17ba420c5071082 0xc744dc4a118b6a)))) (q (q (q (w 0x13742854a1389be 0x285e0e98294942b 0x14ea50cc4f90891 0x17b450dc5390712) (w 0xb942e74a1d8b26 0xf54223891c943f 0x117c2d644478086 0xf9c2814a218b2e)) (q (w 0x289631085ac9447 0x1afa513c61b115d 0x144428b4a298b3e 0x119c2cc8a248a2f) (w 0x3a400580609457 0x167c09a4a2d8262 0x41409641358652 0x28c62338a26945f))) (q (q (w 0x1422457c61d115d 0xec0974509901e 0x15d42184a338532 0x141c41f8430946b) (w 0x28e62ac85e4946f 0x208626f85b51041 0x24ba51dc5590bd5 0x21344e882ed0aea)) (q (w 0x274624885070d52 0x78a09ac6190269 0x14de02282330a6e 0x4ca51ec6190d7d) (w 0x29060668a3f80ae 0x290e05d849312b1 0x29160828581089d 0x26ae18089ab12f1)))))) (q (q (q (q (q (w 0x1134523c3d50715 0x165c205844f1493 0x4b401c81329497 0x249649285d2949b) (w 0x1b02527c6a70a05 0x63429d4a518312 0x5f43654a538a72 0x295640584308d97)) (q (w 0x295e06680570251 0x26ca52cc5270a55 0x37c31f49b3846e 0x2976201844e94b7) (w 0x172252fc1e11265 0x272e12d85991396 0x242c353857514a9 0x1040f1490b8a16))) (q (q (w 0xc14261883694c3 0x241e483850694c7 0x29962ca852714a5 0xd4a533c5630bdd) (w 0xf2c1e74a698426 0x20ac405856306fe 0xf3e2c986968797 0x183c30689b3126d)) (q (w 0x36431f4a6b865a 0x256c191888694db 0x29c625a85ea94df 0x234a3c3c1a50f0d) (w 0xc1c4b04a73814a 0x133c1ff8a3692c3 0x203c2e94a75890a 0x29de24a8553125a)))) (q (q (q (w 0x109253cc5270b21 0x233253dc423005a 0x158453248cd80b6 0x1e9c53fc5f514fb) (w 0x2502540c69f0da6 0x5c451b4a8382f6 0x71c13f4a8589b2 0x1c40a84a878572)) (q (w 0x2a2605d826a80e3 0x742545c5a1089d 0xc142f54a8d8432 0x2a4618285e6951f) (w 0xacc13f4a938c32 0xc0c2f24a95838e 0x6f254bc5590b7a 0x16f443f4a998cc2))) (q (q (w 0x21fe310887e9537 0x2a7622683d5089d 0x2a7e2cb84570899 0x2882550c2bd04f1) (w 0x18541e74aa38586 0x2a962ca85a8879f 0x2a9e21283b9084d 0x2022265c4cb0849)) (q (w 0xb0c4e34aa98706 0x12cc21549c788ce 0x1124021844c9557 0x165c2018457155b) (w 0x2ac61bd852e955f 0x742559c041089d 0x2dc20c4ab58ab6 0x45a55bc35f06c6))))) (q (q (q (q (w 0x282c3064ab9809e 0xb3c2f346098c12 0x26b64d685ea9417 0x157a55dc175066d) (w 0x149c2974abd843a 0x2b0627788a6957f 0xd9a561c62510ed 0x161c2f14ac5955a)) (q (w 0xec41da8423158f 0x2b262048aac876b 0x10ba53cc59514f1 0x135c1b183611502) (w 0x2b2e17282689503 0xcda421c8430be9 0x13642834acd8312 0x2b46204844c959f))) (q (q (w 0x162c2978a8d0a55 0x2b5615887ac95a7 0x1eb256bc1d903dd 0x28ca435cad510d6) (w 0x7242974a338202 0xd743d3875f0a4e 0x1b0a1aec10101fa 0x2b663d58737065a)) (q (w 0x296456c82190a5d 0x149c1ae87ad0562 0x1b0c1898a8095b3 0x14bc3d1879f0432) (w 0xac4233845f14b2 0x149c1ae886b0f56 0xd763d68ad90f66 0x23523d9c5a50539)))) (q (q (q (w 0x1e9a435c36306c2 0x18542d6435d86ba 0x2a06194829291ab 0x208a56cc4b50845) (w 0x2b7625a8adb8c2e 0x9ea56fc1d90531 0xf45224ae181ae 0x110a571c5a50076)) (q (w 0x169442944438b32 0x29a6534886290a7 0x1eb2572c6ab0f59 0x2b9656a8ae50b32) (w 0x1d7a573c5990865 0x2ba6012802f15ae 0xa4c1308237040d 0x1cdc0ec81c30532))) (q (q (w 0xeec296875f0f56 0x149c57486cd06f6 0x119c3d187a714ca 0xd7439b859915ce) (w 0x28a1aec7ad15ca 0x2b541ae47378272 0xa840e388f886bb 0x1eae17283368f47)) (q (w 0x2b5606180d30d0d 0x112c2268387141d 0x3343434a0f8b42 0x8b42b74ae58182) (w 0x71c12e827695d3 0x21a6121886895d7 0x24a2576c5a30529 0x24a6249891902e2))))))))) (q (q (q (q (q (q (q (q (w 0x2432577c59b0a71 0x11842d4490d8b46 0x12442da881295e3 0x2bce01781d09027) (w 0x210257ac5270df9 0x27da57bc4910b6a 0x18e24fbc207061a 0x255257cc0ad017a)) (q (w 0x4c35b4afb8922 0x1c263848009001e 0x2b0625484091581 0x81a514c32d1451) (w 0x179c2f1821b0596 0x9c00f81e895fb 0xac01081e895ff 0xd2e1a5826a9603))) (q (q (w 0x28662ce84091431 0x22fe2da82ed117d 0x2652581c4690259 0x6bc56549958b12) (w 0x1ad45274acb835a 0xf9c1fc84d70922 0x117c232873f0e76 0x293e2da81b1035e)) (q (w 0x3f4332805b0e51 0x65409681330072 0x19941a68984960b 0x40407e89e304b6) (w 0x2c1438888bb0e5a 0x26160d681af0b6a 0x261409683450b91 0x2c1438888bb0e5a)))) (q (q (q (w 0x1d0c3a985b5149e 0x189c31182c30eae 0x22ee0d681af0c3a 0x20ac3a3831d14fd) (w 0x1b2c39884d70d4e 0x1cc422f873f07ce 0x25024c2c0a51176 0x1b6c18e8241110a)) (q (w 0x1cb2442c16d0326 0xcec17183130b92 0x248a53fc681067a 0x22143888a7f0d62) (w 0x135c158812d02da 0x1b6c02e8728910b 0x4bc4428a7f8482 0x221639880a50562))) (q (q (w 0x2c1615885970b5d 0x261458288850e7d 0x2b2a442c0a51176 0x226639682e51132) (w 0x294096816d10a2 0x1ca24c2ca7f0ea6 0x17436d4a7f858a 0x1ab428687290322)) (q (w 0x1cd43324b058ce6 0x1cb4394805500b6 0xf9c2488b051596 0x29fc4c284650e76) (w 0x164c05288bb0e62 0x22143ab86150ea6 0x1cb45438728930b 0x190c19e8acb05b6))))) (q (q (q (q (w 0x124428686b10d02 0x4a439d816d07ce 0x22ec39885a708ca 0x5b415e889894ff) (w 0x1cc453f812b025e 0x71c39648999176 0x7cc39d87110176 0x4bc09484650326)) (q (w 0x90436d8729058a 0x1d4c4c288990476 0x1cc444287570c2a 0x1d1a36dc0a51176) (w 0x1d0c23382b11322 0x283433946db8db6 0x242a442cacb0922 0x1d4c30a875707ce))) (q (q (w 0x1cec0be84d9110a 0x119c232873f0e86 0x22ec3988ae708be 0x73c332488581da) (w 0x1cb408080fd12c6 0x1b6e05286db110a 0x1992442c7a30e51 0xc244a982790122)) (q (w 0x17244e5829503a6 0x166412d874b0356 0x2c043b04899854a 0x261601c81f08ec3) (w 0x261433280910e69 0x199239ac2a50ec2 0x96c08080fd137e 0x8a439a87288ec3)))) (q (q (q (w 0xa942cc89b7045e 0x9dc0e38728845f 0x1d2c0d5822f0612 0x1ca2117c2a504b6) (w 0xcb2117c22f1132 0xfe446f875712c2 0x19944e581090e7e 0x6ac06e80d90e76)) (q (w 0x8bc3a982a50e96 0x45206ec09101da 0x294076873593ea 0x37438882e902ea) (w 0x272c189822f0ea6 0x23c44714899854a 0x454327884d101a 0x37c39d849f05d2))) (q (q (w 0x37438888990cca 0x1d4c052809102ea 0x37644280ed045e 0xe40208a6f03e1) (w 0x9e404886651396 0xa9412d874b12a6 0x19961938a1681bf 0x1cc439480df05de)) (q (w 0x96c3a581ab01ba 0x1d1a06ec2a50b32 0x96c06e829903b2 0x37639482a50b32) (w 0x21344e08a73082d 0x136446c86a90ec2 0x1cec39f849107f2 0x1d2c0d5846508be)))))) (q (q (q (q (q (w 0x8bc3a982a504b6 0x187439880dd0de2 0xa942cc85af124e 0x37c518874281bf) (w 0x37e06e86f1054a 0x1bc429ac5990a69 0x293c2d7476181ba 0x8bc3a982a50b32)) (q (w 0x37c3ab80dd0de2 0x113a06ec7610e86 0x42443840df820a 0x1d860e389e6845f) (w 0x42e0eb80990215 0x2002438c16f066d 0x77c4bf48859056 0x124c0b889589133))) (q (q (w 0x217642e843091b3 0x4c206ec0dd0e9d 0x72c4b3495395c6 0x26161dd837a92ff) (w 0x16aa4dfc45b144d 0x15ea4fac5930c36 0x28360d881af07f2 0x285e2f78a7d0e8d)) (q (w 0x28c62da84d70bdd 0x34413782ed0e21 0x1cb40d681af014a 0xf5c48e426f81ba) (w 0x1540944a4f8a76 0x2bd43a34a738202 0x119445d887294ff 0x2b2c39882a90e9e)))) (q (q (q (w 0x1cb4444873b04de 0xf9c487426f81ba 0x1d5c3a184d7142e 0x10944578481096e) (w 0x10d4087850a9177 0x1b4c1be88dd0d5a 0x1d1c50b8af50da2 0x1d5c1f384d70e52)) (q (w 0x11843a185ab0c3a 0x29405787111176 0xfdc44481ad04da 0x6c406e872d0af6) (w 0x1cb2087c599035e 0x1cc22bdc0dd1596 0x43e444857b021e 0x1d3a368ca4f0df9))) (q (q (w 0x9bc378873b021e 0x43c1538728821f 0x43e444857b0e62 0x2b3a137c4d7142d) (w 0xb0439448bb82ee 0x23762c9861d0b56 0x25222bdc8890af5 0x15ec398890f8c3a)) (q (w 0x1d3c2da87570b26 0xabc394410f821e 0x1cc2543c74f0af7 0x28c43ab88dd0d96) (w 0x1d0c1f38a650ac2 0x1aa42ca85af08c2 0x1d3c543810f0d9e 0x9ba087c7470e76))))) (q (q (q (q (w 0x16aa137c6cf0b6a 0x9bc3ab86cf8c3a 0x2742137c9c70e86 0x6543a1871109b2) (w 0x374396816d0346 0x2ec24f864091bb 0x1cb40d681af05da 0x6bc3204a3181ba)) (q (w 0x190606e872d035a 0xca430e89ab06a9 0x1c442d985b50eae 0x9bc46e8a31141a) (w 0xac4087874b0356 0x16aa0d5c74f0b32 0x1d3c158826f8b32 0x124436d86408e23))) (q (q (w 0x1cb417284670e86 0x43c0d5873101ba 0x16642d7874f0e22 0x16ba0d5c74f0562) (w 0x1c462cc8641855e 0x1d0c39482af13e9 0x19cc44e84170922 0x37439680b707f2)) (q (w 0x1bc406e872d04ca 0x1cb433682648e97 0x1d2c3ab48dd81ba 0x6bc46e86b50b6a) (w 0x6ac37883f90362 0xf92087c74f021e 0x16644a441ab891e 0xf9615785aa8363)))) (q (q (q (w 0x1d2e39486b58b32 0x1b6c37848dd8e9e 0x6b40d7826504da 0x1c420d6c0dd0e5a) (w 0xdf453f41af88d6 0x6b4336880b1226 0x18543a187570e52 0x1d4c3a788dd0c42)) (q (w 0xac451546db821e 0x18842cc8af091bb 0x43c3a986db0e76 0x1d4c31181b09357) (w 0xdf447d41b1821e 0x1d1c50b8af50aea 0x1a9c405882b0e52 0x1d5c26b83e70a16))) (q (q (w 0x43c3a9874b0c2a 0x1d0c0d88731031e 0x110c378410f9356 0x43e36d873b021e) (w 0x12920d8c3d10a49 0x168c44c44a58756 0x1d2e4028af48db7 0x2172087c10f0e9d)) (q (w 0x16aa402c435131a 0x2266087873f0b2e 0x99606e82650e59 0x43c39f84570e21) (w 0x1c44394498d8e52 0x1cfc2cb83e49357 0x137c3ab43e5821e 0x12443a983e50c2a))))))) (q (q (q (q (q (q (w 0x63c1f388e90a16 0x116c22f87430de2 0x1cec087873f1356 0x1ca433986ad131a) (w 0xdb452c874687cb 0x117c37880b70836 0x12442e685510b5e 0x1d5c3a987430b6a)) (q (w 0x226430e86230c4e 0x43c39f85970582 0x374396898d0e76 0x190c3648673113a) (w 0x37639483e50e62 0x1cea1f2c2ab0b5d 0x6b606e898d035a 0x3744c682650e75))) (q (q (w 0x1cfc2bd8a2081bb 0x37437881ad021e 0x43e017837a81bb 0x27320d6c4b91359) (w 0x4b2132c40308aa 0x354265457b8552 0x4c41a282928de3 0x37606e874e8e53)) (q (w 0x2af21aec35d0df5 0xa944e546fb8782 0x1cc62018a9e8e5b 0x2a5a39dcab706b9) (w 0x35c56a473f8c32 0x1d1e2c988d48e87 0xed23a7c59514a5 0x169411743b58766)))) (q (q (q (w 0x1d4e1568a72845f 0x2912047c0ab011d 0x2c52547578b4a 0x23562de899a9133) (w 0x1e1a4c6c17d1425 0x8fc17347878c4a 0xf2e27383ca85cf 0x242a4cdc59f14d5)) (q (w 0x14075490b89ae 0x185446a40e581ca 0xf2e1f083ca81d7 0x23921f0c1bf13cd) (w 0x223413848d58c2e 0x26b61dd85ea9357 0x1ffa439c2a510e5 0x238a40dc1151036))) (q (q (w 0x15dc2bc85d1128a 0x16f42cf859091c7 0x272e0788430928b 0x283602a81d703dd) (w 0x284e08180ff0d1d 0x4ca50bc0d3147d 0x18d2518c4630346 0x17dc2c8463589be)) (q (w 0x5ec36c45fb8bf6 0x152c4a34a3f82e2 0x148a4a3c59b0a82 0x15d453341b18362) (w 0x292e22a8ad8948b 0x294e02080450895 0x13862dc84e10bdd 0x141a2dcc5590bc5))))) (q (q (q (q (w 0x18ba1d5c50b0756 0x3743d2462f81ba 0x18e606e86388f4b 0x2338c0dd0ce1) (w 0x374334400181ba 0x19ae06e866a8cd3 0x7da34ac0dd0d29 0x3743a641f781ba)) (q (w 0x21b606e886c8e9b 0x2be21a5c0dd0695 0xc7455d40dd81ba 0x1c2c22c87cc94cf) (w 0x115c232870094d7 0x3043d7470194d6 0x1540eb81f094d7 0x1edc22f86fe94e7))) (q (q (w 0x30406687ae94ff 0x25c40be892a950f 0x9a254bc31d09be 0xd431c485790ae) (w 0x524055816702d2 0xd40b44a9f8172 0x37409b803582ce 0x1a8c54f84a5015a)) (q (w 0xf1c1cb86370cae 0x1514283850b0756 0x19fc35686790cba 0x4de23884fc81bb) (w 0x5f419b87ad01b9 0x16ec43c87fd0bea 0x2a5c18e84df0be6 0xf1e000866882cf)))) (q (q (q (w 0x136a252c70114fd 0x141c3cf879b0902 0x2134356886b0e76 0x19ec33f80dd1016) (w 0x2940b383370cf2 0x21e42f985bb152e 0xc742fa817d0ffa 0x205c14c40dd89be)) (q (w 0x149c0ec853a82cf 0x3744f986d48a0f 0x198a06ec17d063a 0x28922a2c1bd0002) (w 0x120c504465788b6 0x16543f344cf899e 0x3c35c46d58b26 0x1e7e3eb80130012))) (q (q (w 0x1132435c639072d 0x21e620585a5020e 0x7aa4d6c3b91359 0x1c724f9c1f10046) (w 0x15dc1ca4a7f815e 0x86c0ae4827904e 0x6d44af421d843a 0x2a5e15189b692bf)) (q (w 0x128a429c10510a5 0x1512251c6370d46 0x1516134826b003a 0x206a31bc1cd0a65) (w 0x2a7e0ba86a381ea 0x2ade0fc8203061d 0x256a55dc0f30ce1 0x74c488495b8542)))))) (q (q (q (q (q (w 0x18fa488c2930e72 0x184a55ec0d30546 0xb8c5444acb865a 0x2b3e1b7886a9513) (w 0x14b256ac5a315bd 0x15241cf852b021e 0x168c283410f8a9a 0x2b7e01e891c873f)) (q (w 0x4ca57cc1050531 0x21b2580c1310122 0xaac4374b058aaa 0xa54530829690df) (w 0x28c606a8a3094c3 0x25d2583c0d50265 0x15044bac29d06fa 0xb41bd4b098b46))) (q (q (w 0x14b4579852a9617 0x15342a481ff15e7 0x1526066812883ff 0x260251ec59b1479) (w 0xaa451740418082 0x3fc062812e9303 0x2c3622d891c945f 0x29ea525c4031495)) (q (w 0x1132587c4b50806 0x185435a4b118b02 0x2c5605b8a9e9627 0xa4a58bc491119d) (w 0x9541344b19820a 0x2ace0228ab29637 0x7fa58ec0450715 0x9bc49381ff855e)))) (q (q (q (w 0x152c3a787e0924f 0x189c3ebc7d70a9a 0x18843eb4b1f924e 0x8fc43647d7924e) (w 0x7fe15281fe9643 0x1f82591c2e501b9 0x152e2a6854b143a 0x2c7c49384610c51)) (q (w 0x16bc2a5810f0fae 0x140a087c1ff0b32 0x152e1f381ff89ae 0x4b22a6c0b70f51) (w 0x3b452a47a981a2 0x1aee35d833c8faf 0x7423f0c0510261 0x19ac1f149278056))) (q (q (w 0x29560bb892287c7 0xcd258fc0431239 0x29144364335847e 0x1eae0c787aa964b) (w 0xc5e18d83170cd1 0x1522593c0db10e9 0x354097454980b6 0x2cae012837a9653)) (q (w 0xcea3d4c1950f51 0x43c3f54b2d8482 0x1fae30b8696821f 0x27944f3802b01c5) (w 0x1ec44a8829c965f 0x18942f383570afa 0x185c54d4951821e 0x1c0c38786ef0e1a))))) (q (q (q (q (w 0xa8c4494a9b8dee 0xa8c4544b31819e 0xdc41bf886a9153 0x2cce1548a8090d7) (w 0x2cd617f862506b5 0x2cde1548329052d 0x14f2549c5bd1525 0x27c414b4b3983c2)) (q (w 0x81a59dc57d0b66 0xa641918327036a 0x22a259ec10f052e 0x68c59a4b3f84b6) (w 0x16ec4ef4b35856a 0x25464f489508b77 0xa724efc59f166d 0x1ccc19649e98b3e))) (q (q (w 0x1a2259bc10f0652 0x1a525a0c49b0912 0x14c25a1c3150632 0xe0443545e18bc2) (w 0x13643ed486b86de 0x167c19489d2968b 0x6dc0da829493a7 0x167c194860c968f)) (q (w 0x2d2e154899c9693 0x23525a6c1010d19 0xc925a7c59b0ad2 0x43c1034325821e) (w 0x1ee087807a840f 0x1b0a47bc10f11ed 0x43c18646c3821e 0xbd608782f4861b)))) (q (q (q (w 0xbba476c10f11d9 0x43c4bc42ef821e 0x261e087898692f3 0xcb2443c10f110d) (w 0x43c4e7432d821e 0xc260878308939f 0x27024dac10f1369 0x43c46549c1821e)) (q (w 0x1ce608787389197 0xcaa004c10f0011 0x43c46b432b821e 0x1ec608787b091af) (w 0x3a3dac10f0f69 0x43c009400f821e 0x1c4e08787128027 0x266a09ac10f0269))) (q (q (w 0x43c3c3499b821e 0x29be0878a6e8f0f 0x28a257ec10f15f9 0x43c4344a29821e) (w 0x27de08789f690d3 0x257a565c10f1595 0x43c488495f821e 0x24460c3850c821f)) (q (w 0xc925a8c2fb0649 0x2d4e1aa835b0492 0x2d560db81b304f5 0x2d2a5abc32906a1) (w 0x19da5a5c1b7036a 0xd625acc0090026 0x21a25adc32510d2 0x2d761ad83550646)))))))) (q (q (q (q (q (q (q (w 0xbcc4e78869067d 0x1564431433f96ba 0xb64085829496bf 0x167c087820704c2) (w 0x2d8617285d28217 0x19a25b1c57704d1 0x17425b2c2dd05c2 0x2ec37b4b6396c6)) (q (w 0x183a5b3c7170dde 0x1740994b698ac2 0x2db6186883c96d7 0x2afa4adc1c712b5) (w 0x231414c4b6f838e 0xbd442f48c5836a 0x22a242fc32f065a 0xc045ad48a983ae))) (q (q (w 0xbc630f8b5305e2 0x2bf25a9c61716d9 0x185c5adc60d065e 0x40443d4b6d8b7a) (w 0x4d65a5813490f7 0xd4c12182490215 0xcb4087410b8652 0x1c54598875a821f)) (q (w 0x2dc610a85ea9697 0x1bbc06380d90d6d 0x22a612d88a881b3 0x2d625b9c26315a9) (w 0xc8c1034b59801e 0x2dde249872696eb 0x2de63cb88930e31 0x1d525bdc1d915d9)))) (q (q (q (w 0x81a5bec1b313ce 0xc9c5ba4b7f85b2 0x2e062d18a9696eb 0x18e2567c371159d) (w 0x141a5c1c0a9016a 0x141e2d18af5126a 0x25e25c2caf50fbd 0x2d765ae89870486)) (q (w 0x258c3a84b87832a 0x14f25c4c1b30e5e 0x24d429d4a4f949e 0x1ad25c6c53d1717) (w 0x8441964b8f8c42 0x2e462cf829503d2 0x2e4e38f80b10e05 0x237e1fc80ed11bd))) (q (q (w 0x202c35383e70d95 0x2e5e11b8934972b 0x26c25ccc6dd1381 0x2e6e12d88d3167a) (w 0x1db25cec61d0d69 0x10623b6c5b505d2 0x4040714b9f959e 0x242a071c0910006)) (q (w 0x25025d0c17d07ce 0x20f241fc7ff107e 0x2e5c37e483d8c2a 0xa642c68293102e) (w 0x22e44ec49418b32 0x20e624988389173 0x2e5e2f78a7d0ef9 0x19d25d1c1c312cd))))) (q (q (q (q (w 0x1eba5d2c3ef07e2 0x5dc51b4ba780aa 0x2eae2ac82069753 0x2a1639184931509) (w 0x2bac4d38967040d 0x7bc0f982270612 0x14b41dd855e95d7 0x26142964bad8a5e)) (q (w 0x33c17a827e975f 0x1ace34086b29763 0x2ece2f885610a75 0x14b25dac84f0a95) (w 0x26a613f89a90bbe 0x2bae0e388a315d5 0x14bc296802d1309 0x15fc2c1827b130b))) (q (q (w 0x2ede01880008b07 0x2ee63c7861d0fcd 0x4a582c5531609 0x2ea25ddc4ab0976) (w 0x186c2d44ba989b2 0xdec4764bbd8b26 0xade23382b6977f 0x22825aec19d16b9)) (q (w 0x19d2450c1c70b06 0x26125e0c4f109ee 0x22824d3ca95134e 0x5d408a48a18576) (w 0x2f160ec89409787 0x9aa5e3c5671239 0x764527481f903e 0x10c2cc85271793)))) (q (q (q (w 0x17fc40b4bcb95ea 0x2f360ec8ad50526 0x2a7a5e7c97b06cd 0x2f4e05b8bd189b2) (w 0x127c544884916c1 0x2f5613187ae9513 0x2d0a540c2a71501 0x19c45a14a999532)) (q (w 0x24641f4886097af 0x6540cf87230dd6 0x213c281486182da 0xa9c5ae484f882e) (w 0x2f66278867496bb 0xbc25e4c5991791 0x8dc14942f1833a 0x7645edc39f0a0e))) (q (q (w 0x2c0c2a48a6a97bb 0x24a43914549832a 0x29ae0c88b2c9253 0x21561f6819110aa) (w 0x212c31284d70fb1 0xcf2581c5cb0f2a 0x1a9c52a4b2d847e 0x2d4a52ac7ff1016)) (q (w 0x13ac54f4b53897a 0x13ac4e987f497bf 0x13c0894be1899a 0x2dc3ff86a10caa) (w 0x16f4085411381ea 0x20fc375410b854e 0xa9c19f816d0332 0x1c8a350c4d90ea2)))))) (q (q (q (q (q (w 0x136407a86a11072 0x8f44c646a1816e 0xb7400086690aca 0x1ffe06e80fb05c2) (w 0x1b2a41cc2af1789 0x2636405883f8d4e 0x2e7a5e2c93514c9 0x1a9c42683cb0e76)) (q (w 0x133c1f3850b0d52 0x23743e944cf87f2 0x2e7e07a8bc28e77 0x1ec25e1c30d0bcd) (w 0x250c3e94be38452 0xfe45da841697cb 0xc925f3c493176b 0x2fae3068be98e7e))) (q (q (w 0x16f430583d90d2d 0x2f9e05d8be697db 0x206e07a81771035 0x2b3a5f7c46b0b59) (w 0x136440d435f86be 0x9e2567c0b71037 0x2de25f8c589054a 0x172c05280b1054a)) (q (w 0x4045e4481b9036 0x1d745bcc5271072 0x1be43c785ed085a 0x20bc2d54bf3923e) (w 0x1fde2e58bf30fee 0x206c3fb4acf959e 0x1fde48f8acf0eea 0x1fdc41986b50eb9)))) (q (q (q (w 0x8540e847f7923e 0x1fde2cc87f69037 0x20dc1df84710ce9 0x2fb42b489cf10c6) (w 0x1cfc1928697147a 0x7843d743258ea2 0x65424987228d2f 0x166c192483390c2)) (q (w 0x1a9c3eb812c864b 0x12045da8503014a 0x22dc1aa82290f62 0x2f9c1f38723060a) (w 0x135c3a883f91066 0x104423483250fea 0xd523ebc42d0a02 0x218617f8b3514de))) (q (q (w 0xc9642583250fe9 0x1f640d1833f0edd 0x1d44385882f0fae 0x1542a447d78fee) (w 0x1c8c46686dd0262 0x20cc5f3876f105e 0x189458187d908d2 0xfe421684110fae)) (q (w 0x172c19287f70e16 0x2612192c7f70fc6 0x1dbc2938a95038e 0x1f8c192878105fe) (w 0x7c2192c7f70822 0x28f22a4c8a310d2 0x1f5e5f489cf0ad2 0x1b6a417c5690a75))))) (q (q (q (q (w 0x44c3754833845a 0x1f640b681a509d6 0x44e15386a1067e 0x2822350c55710c5) (w 0x44c3b748638926 0xc943fb87510f02 0x3c40bb84ce8227 0x1f6405b8a5501ee)) (q (w 0x1fdc3f487811606 0x44e0898625064a 0x1dbc15981c7134d 0x1fdc08982ff0822) (w 0x42c3eb87e28227 0x1d44086842d0ede 0x1fdc2e5884b0fea 0x20ba089c113064a))) (q (q (w 0xace2cd820712be 0x44e3fb81130f29 0x59a192c4b10bcd 0x21944b841678b46) (w 0x16a4158846a8fef 0x1c12417c5990b56 0xac42d6473b8e76 0x15a451448a38b32)) (q (w 0x1afe2b686be916f 0x178a466c5c11755 0x2bca4afc557098a 0x44a4b8c5e30b0a) (w 0x104441749a797be 0xc34192482f885a 0x257c2b3856916b2 0x1c542de872b14ca)))) (q (q (q (w 0x1da408983e714a2 0x119c55243258ee6 0x28f60cd80889453 0xc342f388cd0bd5) (w 0x17ae5f686be861b 0xc3a35fc48115f9 0x7e445b430f8596 0x1afa466c72b16a6)) (q (w 0x13344b983cf169e 0xfe40c08b1501ea 0x233438a85bd0e56 0x1bd21e7c1130ece) (w 0xf3e3b383cf1452 0x1da235fc8dd0de9 0xf3e3b98325079e 0x1d9c1e780b70d7d))) (q (q (w 0x78448e4325864a 0x259a1e7c53b0a72 0x14c235fc55916e2 0x2f7c37a48cd842a) (w 0x20ba192c113064a 0x1da4192882f9452 0x2dc41786f4864b 0x2d92192c3250ed2)) (q (w 0x3ec267482f847a 0x1dac0be890b01f2 0x18543b9811309ae 0xc94310876707ce) (w 0x5f43ff890a81f3 0x3e405e80ad01f7 0x1d7c3b9876707ce 0xc9431086150ed6))))))) (q (q (q (q (q (q (w 0x43446140f98226 0x3e607c875a864b 0x25aa267c5690db5 0x1fdc49547ff819a) (w 0x18345f68bd88fef 0x178c55b855715fa 0x185c2de875110ce 0x25ae07c876e9187)) (q (w 0x286050847b081d 0x11ee130890d05b2 0x2b9203bc02900ed 0x165c32b4a2981a2) (w 0x214e22c88528caf 0x2c3a52ac25b1579 0xab443d4a6f88aa 0x28361568a0c90f7))) (q (q (w 0x29ca517c459145d 0xd8c3d24a73855a 0x1e962cf8aca86c7 0x231254ac5a51621) (w 0xabc5e648c5836e 0x2b2e1548b86957b 0x242a19fc2a7067d 0x127c471490b82fa)) (q (w 0xd861b0886a91c7 0x2c1242fc2a110bd 0x162459d45438a86 0x42e30c810a90d7) (w 0x2b3e31084610b61 0x2ea209ac2a90269 0x227c3b94ae581ea 0x2822582c0f9054a)))) (q (q (q (w 0xa945f74b0f87f2 0x6244314b118b32 0x1044235899090c7 0x218c5a54b15885a) (w 0xfe43b384d7162a 0x18844a148638226 0x1da4152826710c6 0x11aa431c0f9160a)) (q (w 0x10b42088711171e 0x2de43f34b05821a 0xabc44f842d0e1e 0x2c564318b05960a) (w 0x62e0c5804f0231 0x1b2a59ac62108d5 0x1b2e089884d0d52 0x10641c7898d1225))) (q (q (w 0x44c1fc83e70d96 0x1c442358b790e76 0x17b420889a7085a 0xe3e4318b15171e) (w 0x26a42d781231669 0x2bac0e388a10b06 0x2f7c3fa46cb8576 0x1cee1c7870b0226)) (q (w 0x218e2be85890539 0x133c3ec8b531185 0x167c24087e317a6 0x3d40ba87f512e6) (w 0xccc3a883f917be 0xe3c3c0870b0226 0x247411b887a9143 0xe7c57a85070ad6))))) (q (q (q (q (w 0x22844b5842d0fc6 0x10c087487b871e 0x2bd45d18567123a 0xab43f18527073e) (w 0x228443d88c38ea2 0x21ee1c7842d12d6 0x1a5a450c1750e15 0x26c414c87a10186)) (q (w 0x1f8c5c085a30612 0x96c3a8843101da 0x7841b446978546 0x26c414c85910186) (w 0x295429386dd10d6 0x1a7c3f186d30b46 0xccc3a883f90d2e 0xa8c3fa811304b6))) (q (q (w 0x13ac1c7887b0e76 0x2caa34bc38f0fea 0x71c5b78aeb1202 0xc24481469f8a4e) (w 0x1c2c1518a971382 0x1d4412d859f01ea 0x3b434b887b071e 0xe3c5e8870a8da7)) (q (w 0x2cc4542473b8226 0x1b4c43d83f90e76 0x2a7c38546d3871e 0x270239dc113071e) (w 0x26d436e82770396 0x1d4439d82a314aa 0x185c43d825b071e 0xc245af42778d2e)))) (q (q (q (w 0x1334306832f065a 0x1b4c3ec861704ee 0x16f443d87510b3e 0x45213bc38f0d2e) (w 0x1a7c3f1438f8302 0x1a7e3fb83368d2f 0x224c369c0b10e29 0x124c51b473b814a)) (q (w 0x1cec38786ef09ae 0x1cee052889307f2 0x1cec0c4818f0ddd 0x224c4d880ed1726) (w 0xccc0528599054a 0x1cee13b80f90226 0x10b431a8b950861 0xccc4d880ed07f2))) (q (q (w 0xac405285990226 0x1e8452a86b88f43 0xccc4d880fd0202 0x9dc052811301f2) (w 0x1dbc39d82b10b32 0x10b430a8b108e77 0x1e8639d896b0822 0x25ac3d082bd0b55)) (q (w 0x1cee39d86150b26 0xa742a084470f49 0x11ec10381df0ad2 0x1e86196859f0a4e) (w 0x29aa39dc73b0edd 0xfb60c883ed0c8a 0x96c52a88d31731 0x2872322c7510546)))))) (q (q (q (q (q (w 0x1bd23d2c5270ace 0xc2c5f846d38da6 0x9dc05286d310fe 0x1cec46e80f90e76) (w 0xc2e2b289b881f3 0x211a07cc0f90edd 0x10b40d746d38b26 0x3e239dc0f90822)) (q (w 0x1cee39d86210d6a 0x3ea3fbcb0501f1 0x2de43e940fb87ce 0xd7407c842d01f6) (w 0x2b4089873b021a 0x1fdc2f68277017a 0x211c5bc87de908f 0x17b439d80f9085a))) (q (q (w 0x2de43be47f78fee 0x10b43fb82c5113e 0xb1451580f90e76 0x1b2a39dc0f90e76) (w 0x3e439d8411085a 0xfb61f686ea8d97 0x19aa39dc2a101f1 0x1fd2335c23f047a)) (q (w 0x1f643d687e901f6 0x1e8207dc0bd015a 0x16f415982f904c2 0x1e0405d872301f6) (w 0x1d4413b8411085a 0x1f8c2938ba30226 0x2943d186cb01f2 0x247207dc0f904ee)))) (q (q (q (w 0xe7c28381138ad6 0x1f8c461875315ea 0x1c2c05d8723032e 0x29407c80fb016e) (w 0x1b2c3c0842d04ee 0x3ec34b873b01f7 0x3e636580f90822 0x3ee2bf858d052d)) (q (w 0x17d213bc2ad021d 0x16342b0829d0626 0xdf4076853d0a7e 0x202c41588fb0862) (w 0x81a17cc4d70b46 0x179a2bfc30912fa 0x98415946978b0a 0xcb4576858d0d97))) (q (q (w 0x8dc283473b83b2 0x2e7c07a881c8ea7 0x1fde40e81148f43 0xc2e18b830b0cd1) (w 0x3c620080f10fed 0x20bc16e82e10615 0x1fde3108af08617 0x20763b787630ece)) (q (w 0x9aa423c4051219 0x15dc18d800116ca 0x17bc2fa80f7009a 0x190c41581150232) (w 0x3c435886a70caa 0x10b43b985f90a16 0x3c60c7876b0ebe 0xc6e25684bf16b1))))) (q (q (q (q (w 0x155c103884716b1 0x185418d85e30d7e 0x3c42de84cf0f4a 0x20743a7856107ce) (w 0x1dbc39587630b2a 0x1bd43ad852701f2 0xc6e311894a81e3 0x101c44145f98f12)) (q (w 0xaac3c6481d8192 0x16542fc85ab15e2 0x2b3a41ac5cb106a 0x1dd43bd88478556) (w 0xa6c08a486b8eee 0x3d443fc50b10f7 0xf9c449c17709b2 0x3c407c88351187))) (q (q (w 0x23ee2618a8e906b 0x1be241bc7d7106d 0x3c42ca8835123e 0xac21540f18ede) (w 0x1ec241ac3790ca2 0x22ea1abc357048e 0x1c6c411429b8536 0x6d414c471b8b7a)) (q (w 0x1ed404348bb836e 0xcdc417833a8f6b 0x14c2481c317105f 0x2dd2489c55706e6) (w 0x2f8c1ad491f8ab2 0x13ac51a435b86aa 0x6bc3df496b8d3a 0x25020d7c0f9085a)))) (q (q (q (w 0x25f60ec82af157a 0x25bc07a829b0229 0x201214dc4810986 0x454326880b1056) (w 0x1ad43ca87f5031e 0x179c26c85bd01ea 0x20160ec85a30d2e 0x26365e480430df9)) (q (w 0x269e2168bcb12f9 0x454326880b0e95 0x269c3ca818f01ea 0x3c40d7829b100a) (w 0x12b425f8674835f 0x9ac2bc87a08537 0x136435a87950e97 0x269e1148206900b))) (q (q (w 0x177c4d4c5270a59 0xb6c13881bb100a 0x1e520d7c0f1035e 0x201635a85df973e) (w 0xc4c26b880105f1 0x16340c782951096 0x25f4076898d022a 0x7642d1842d055e)) (q (w 0x194c40285df1056 0x172c0d7866d0ce6 0x2f2c4a041af81e2 0x6bc3ec82af113e) (w 0x6be07881d9085a 0x3b41f384d710fd 0x63c44f89410f0a 0x1e043ba877b055e)))))))))) (q (q (q (q (q (w 0x6be07881d9035e 0x202c415856110b9 0x142c1be86a70a7e 0x1d2a339c4d71052) (w 0x1d2e08a864f1112 0x1b460ec85a30da1 0x1a743fa48058a4e 0x12d42f388670b66)) (q (w 0x1d2a34ec0f90f7e 0xc4c2de860d099a 0xb6c53387350fea 0x194c415867f0d3a) (w 0x3d45cf81750c9a 0x2e3c3c087950b46 0x1d2e18e869e8d3b 0x2e7c3d088850c99))) (q (q (w 0x185c3fa831d09d6 0x6bc5c787950d3a 0x188c35a41af81e2 0x1e861f386728d3b) (w 0x764216810b0fea 0x2012085c69d0ea2 0xbcc0d3854900a6 0xa9c19f810b060a)) (q (w 0x1a743ec875103b2 0x1e84425410b885a 0x76419985cb0216 0x3d40bb869d0fb2) (w 0x24d2085c69d0fb2 0x162429d86fd1366 0x7642d185e70d2e 0x27cc01c8bd4834f)))) (q (q (q (w 0xd242a48895052a 0x69c17989cf0682 0x20dc0ec85a3054e 0x1d44312833f096a) (w 0x1a743df810b0d3a 0x42e07881af01f2 0x7b20d3c23f062d 0x72432841af8426)) (q (w 0x205c4ba42f38a4e 0x17bc18985610a7e 0x135c17c85751002 0xbe6415880b0b46) (w 0x17be1b583670df9 0xe7a34bc1c115ad 0x1c6c45b47538ea6 0x1e8625a861716a6))) (q (q (w 0x69e19b81a70679 0x240c0d381f516c9 0x202c415896a834f 0xcb4130829c83eb) (w 0x15042c68aec900b 0x20041be85610626 0x20ac218843510ba 0x10ba21ac5a31016)) (q (w 0x17d440085611316 0x21fe0768ba090cf 0x25f4381870f0df2 0x1ad45c7889f0d3a) (w 0x3c4085870b055e 0x9c4105833c81e3 0x1184552410b85c2 0x1afc4b8420b8c42))))) (q (w 0x22162618bc28d7f 0x15f42c285b31765 0x16cc4fd8b089207 0x20ac4f885850b12) (w 0x2d9c5b31016 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(26,10551960982613844508679),(32,7969822193993922060423),(56,544759511306622050728527675525),(58,108313439240333),(59,108313439338637),(61,4422080338314117699579800034803847),(71,15237379929192538488851),(73,102265387180181),(80,117661972979867),(108,6678405983748827086872),(110,572010483352567861),(111,9076770979996205891737),(113,954848893044170887),(114,954862087519273109),(117,1148557009912176828),(120,9335092931777203462164),(124,16979255381),(125,124807321944214),(133,96725429056282854917668884),(135,9408668234492650209430),(137,8818584116408188526726),(154,1148557006153711769),(155,1144037465621504206),(168,66498963579883003948712076),(179,1071983717256577174),(197,1261043631469527057),(198,1121523314164293729),(211,122113314269300151913193504),(213,1585320400853245984),(214,77380587521266241387331744),(215,8744535906593736523912),(216,9445746396616225054880),(222,160531650748420),(232,810742502202318980),(241,1035923583082487942),(242,75264155630659601381392481),(250,1860056470931382294),(251,1751958533056086060),(255,12987079838376689066064),(259,102266259734690),(261,1139547610426384597),(270,8744747577974843482260),(273,10551960975468025610262),(279,968375086901174407),(297,864796143695265936),(306,1139534415213011092),(311,17181909176),(315,9408614189647384486038),(325,15790975927630359339028),(329,104465954029718),(333,1139547059999383758),(345,77077544414110445611589794),(347,1121520015226871961),(363,1108009767241474203),(371,563000535318634528),(375,869298644079460514),(376,77077322904561673680732317),(377,127007888580741),(378,851279847053607069),(380,15238051027666000945239),(388,1139514621721690274),(389,1000293939048493144324409040928),(390,9445872497402972487837),(391,7084410015749225414812),(392,9298023808193998979227),(395,14905541226988472623148),(397,139104932913345),(402,136901614051380),(405,77378373745326614956474513),(406,140200551743650),(410,1441187619047702573),(412,38388006850631809420886048),(415,9445872482559229968544),(421,51177427936563469212387987540404125700),(427,5192923322692747408753945948192913),(429,633901772789642016570379354272),(430,548888),(431,32039855016569794759639046),(432,32039855025580842439712786),(433,32039670540121858879045636),(434,887298196832829572),(435,896305396087570564),(436,950348591616016516),(437,124804368744580),(445,116561924366468),(452,1121523314164293758),(453,126457663250566),(454,126458200121478),(455,10330469431197724491796),(456,226505905651744),(458,562996686222671901),(459,15053020595190753755202),(461,923326993851793540),(463,15973802153),(464,932334193106534532),(466,15168282788),(467,986377388634980484),(468,119860593524899),(469,1585320401457225760),(474,9445872495206566863053),(475,67707446749699107198189704),(483,262463237744553761983627837444),(485,227057674674255),(487,9076870067985174937806),(496,1139516820744937641),(497,262472608100405034161413668908),(498,136905708208321),(501,83572548050968),(502,9150233632238767448126),(518,9224371956933029240979),(519,981902380739747986),(537,136905708208281),(538,1022608294704956338390071697430),(545,16711852185),(547,14966907031),(549,999917878962077846),(552,11363464594523139842073),(573,619039843447665090482360778939),(593,2150173130585465956269840052797468),(594,1121515609998917656),(613,623989487689483388551901184148),(615,17114652847),(616,122408425186410819356295234),(617,1585320401255964704),(621,1121517267924459668),(624,1720444884026613847),(643,139653480300713),(644,14056855885013754445856),(651,9335178524913900683425),(666,136904298635417),(667,131404995559591),(671,130857387475110),(673,37782953658532082238308398),(674,762591013689665897835383635974),(676,7121280983148990349448),(677,1585336894333091927),(678,15384967400829514850329),(679,1144052860663316666),(687,138554371571884),(694,131407076245678),(695,139654017433774),(696,19647258394216945212899348),(701,7969862722541807911060),(703,77380587498728999716487330),(704,116010826121366),(705,1112505668542570660),(729,124830852181158246394609751),(732,1153060609606779053),(733,210015244501051),(738,4612100396326377136148),(739,1108009767845683387),(740,136901949825174),(747,1441221704109490208),(751,10331293679543891730452),(752,9335070436322008604836),(757,77380661434359820144066734),(759,8523156959461079302276),(764,9335174024612069146688),(765,9482775003198496850098),(772,77380661420849021262217422),(775,1153061708313116862),(776,13825794191),(791,1751936540138848260),(792,38386973855493775927328800),(793,10330415389651463372805),(794,139652338819167),(795,129755526832261),(796,1842008532686258180),(797,7748447747163028619411),(798,53199193175658590463164552),(799,828761849185075333),(800,136905708208297),(801,3547445),(802,1148554256569278612),(803,3318029),(804,14942340130748496445506),(808,124259109470341),(809,3514649),(810,3547417),(811,1139547610023649464),(812,3416349),(813,3514653),(814,3383583),(816,3252517),(818,9076667380160198467753),(819,1126035161941188755),(820,1819512527466643500),(821,1842030526073356337),(823,11806479192864883712025),(824,1787965337157812228),(825,571978473257269585834351525910),(826,136354073264332),(827,92368775725188),(832,3547457),(833,9445602261634188050582),(834,62870636653085369849487502),(835,954843394345042004),(836,14610298737421724516418),(837,981897982156210240),(838,1134987379439861884),(839,1143994578694602878),(840,3449113),(841,15384967400829044949012),(842,1783483730447679532),(843,8523224519504347332741),(845,228704928890912),(846,139104932602025),(847,314465182133603519358027694100),(848,1153061709319610556),(849,3468379745756368805908),(850,963850593599782998),(853,1121531561441165465),(854,3514721),(855,126453636186244),(857,3023169),(858,17181909161),(859,684627416702812184),(860,1008886589873487968),(861,19647258394216945212882952),(862,657604719426961424),(863,77380587570811335853113512),(864,29319661241973535297241117),(865,1040435979876663446),(869,77077544414106597320892578),(870,887298197302730884),(871,1148554810687496376),(872,1040455773099204742),(873,140204713124056),(874,16712130686),(877,15973802159),(878,136349710737540),(881,127008761233574),(888,5111721883152247919017174500581509),(893,16913375373),(894,127008761233577),(896,119311306506264),(900,981897982155882520),(904,16711876777),(905,1148541615004549255),(907,810733700538114069),(909,1153061709319733421),(916,636366469308216617326641070216),(918,136901949825159),(920,1121518367436087446),(922,19647332235236435579551764),(923,66196437058138960729112723),(924,9408668237791386419350),(925,9408879910272407773346),(927,140204712665261),(929,815235655193903188),(931,1148557009912266936),(933,38386863053417298377572372),(934,119998505593084561080893444),(935,1121527164602957921),(937,139653480439977),(939,7969961822626411495577),(944,139101174407337),(950,38388006841633956350369812),(963,9335065917328412917905),(969,981902380337037398),(974,4989928378236460891655544213962887),(975,1008926177124515936),(976,77078356093389130196861085),(977,12148088980),(978,140204444541135),(980,65289853441461269392728214),(981,96718677692073663508422681),(983,136349240836228),(984,77380587498732848208527522),(985,968378385436033174),(986,515041393876433066745964642444),(997,9150584978438899777668),(1000,15385147558008749203476),(1003,9408979015304142626978),(1008,65288783381669163635449991),(1013,9408979023552627589310),(1016,1265544484197122068),(1019,1139547611433017557),(1020,1107989974287294614),(1021,6936804533563372576901),(1022,1720444885033271358),(1023,66497856775238581711151237),(1024,1720444882952806462),(1025,28412966809682178847457288),(1026,77078097640784574446583958),(1027,869294245831483545),(1028,9408812373322977894598),(1029,3383639),(1030,3416445),(1031,3121505),(1032,37783433354953239219109968),(1033,38388006945224996063715360),(1034,7564052382712138514580),(1035,130857387319462),(1036,1153061708313116883),(1037,851279296895164548),(1038,1139529467276009619),(1039,846844077627690166491336065044),(1040,572025878662783005),(1041,1153061709319864540),(1042,12544348967910376710164),(1043,562997787881807901),(1044,29319919505397767626555414),(1045,3383679),(1046,1121531561441042585),(1047,122113314174702019548717088),(1048,1148557009912430812),(1049,15503597743),(1050,1017934476562047109),(1051,9408979015305954599074),(1052,1144051210053296278),(1053,1589821251701473300),(1054,1148557009912299708),(1055,1855536378629718081),(1056,38387896273767753061204000),(1057,38387453493361538668937248),(1058,12416393268),(1059,1139547610023633089),(1060,3121461),(1061,141295700901952),(1062,3416405),(1063,29319919527918515348176916),(1064,1121531561642467481),(1065,122060220833945),(1066,436900845264027665),(1067,1445688469291941924),(1068,15827743316089871400992),(1069,3449173),(1070,115465033918161135642271766),(1071,77076068471913219095765140),(1072,633901772974109455108250271897),(1073,138001461330070),(1074,3137857),(1075,63477573991950504935607605853692813374),(1076,869296994543542434),(1077,76473745379874717779361844),(1078,262470492037476332793191841836),(1079,1153058408905760961),(1080,1441187619047702557),(1081,140754200232117),(1082,990910679572709509),(1083,9445872513898734166197),(1084,122060287959187),(1085,1589788262325731348),(1086,1107989974287040659),(1087,680113369231581249),(1088,9261373529272213880982),(1089,9335025395928627650708),(1090,77380587633854580723564701),(1091,105015844151461),(1092,3416373),(1093,1711436586065240109),(1094,2793781),(1095,25692699239112873404039188),(1096,136903627808952),(1097,436896997979660308),(1098,855785096015585430),(1099,4686035992508765700128),(1100,9187514495383337353363),(1101,29319845709414273399390228),(1102,3514709),(1103,140204713124024),(1104,136349642924065),(1105,140754200232089),(1106,1116998822943662096),(1107,9335052421375286984858),(1108,9408654722043426816135),(1109,1585336894332993561),(1110,1261054627055607827),(1111,1148554808674230456),(1112,13023973324874504978454),(1113,968375086901149846),(1114,118209849352345),(1115,77380661434351570115723426),(1116,4686035992509906731073),(1117,135252279582870),(1118,37783433282875301464145940),(1119,14020097521897922011165),(1120,124259848036558),(1121,53332152623124),(1122,1108003168426680472),(1123,7121289990348647751840),(1124,9482747966750613733440),(1125,633883637795502616463772221585),(1126,1062973770028261549),(1127,4612100396326712680473),(1128,1387154318989631508),(1129,828761849185280148),(1130,9408979023553500029150),(1131,633902376256405123706014400657),(1132,38386973864499874327928852),(1133,38388006850642804537008153),(1134,139104932864153),(1135,5571488736138276544577),(1136,1441221704109391904),(1137,4612068857384486019092),(1138,9445881522749001547998),(1139,106115490029732),(1140,1585320401322909721),(1141,139650863194285),(1142,138553633374404),(1143,9298226478423836270728),(1144,1711436584052219964),(1145,1589839396126556220),(1146,37783433305410893599178784),(1147,1135031365207163013),(1148,101167217803412),(1149,9445872506201683009693),(1150,29319845709415373716619296),(1151,92368640614409),(1152,139103389196452),(1153,14094443002825301549118),(1154,140754200223957),(1155,38387896215219308503482400),(1156,135255433986214),(1157,4685909891720206098454),(1158,1126026915603955899),(1159,140204444664001),(1160,12986944727638283100177),(1161,1139534964834541732),(1162,75264708924862433375715352),(1163,9335160511064878760114),(1164,12544222866021097578525),(1165,1585320401457250329),(1166,117661570228358),(1167,1139541010806202530),(1168,29319845686869884097691656),(1169,193520556818464),(1170,37782916796576829731733536),(1171,810742502202318997),(1172,74959156637158852818255925),(1173,19647332235247982129446932),(1174,193520556802080),(1175,37783433305411993916112928),(1176,1261037034869563397),(1177,136904701427878),(1178,139654017376430),(1179,1148555905367113890),(1180,37783433354935644281241632),(1181,117657945956485),(1182,1860039978257006617),(1183,127007821455444),(1185,140754200355000),(1186,1148557008368713906),(1187,631419243840446821342454792354),(1188,140754200477889),(1189,140754200355009),(1190,13154230309),(1191,9445602263833815408807),(1192,42540427871886547525338012638814404758),(1193,65289927187891973176606855),(1194,15385147558010427047996),(1195,633897540553135672388972970128),(1196,314466089898014508338383159316),(1197,12617949353),(1198,1121520016703365304),(1199,1153060609606656157),(1200,101167217877149),(1201,136901345706132),(1202,9408956492909435797708),(1203,139103388934308),(1204,136353871487108),(1206,136901815607460),(1207,864776896871931929),(1209,27808430166941764950343700),(1211,74357239909522245437104278),(1212,869298643609600157),(1213,1107994922089595015),(1214,1157562008935407766),(1215,139103388999853),(1216,7969961819876021706900),(1217,19647332181193240051105812),(1218,124259042361493),(1219,77378373727307818400481437),(1220,609136019573626444637395026073),(1222,9187519004480455909527),(1223,7969822190145161576581),(1224,136904701575352),(1225,1121523315909263513),(1226,77380513828852892930793632),(1227,9076838520244976107695),(1228,626473226044032464684051505287),(1229,77380661294714143345311906),(1230,1148524020201046182),(1231,609134509597110200597730304150),(1232,9076811516241478590614),(1233,126458200227923),(1234,124255820914821),(1235,860289795288826018),(1236,15839584420),(1237,1535760461839237140),(1238,1153060606586691772),(1239,9076838516946038341767),(1240,76775866208405513366061204),(1241,1108016912322150575),(1243,1107986675551035542),(1245,1040435979876712623),(1246,1040435979876737174),(1247,1148554809278390456),(1248,9408668239440653861014),(1249,864788446912512165),(1250,9445872497403912102053),(1251,136904298733721),(1252,77380661434360918514974908),(1253,12617996332616565071891),(1254,9335065929974743187604),(1255,1139516821281816738),(1256,37782510954692559136620573),(1257,140204712902849),(1258,4686035992510107918365),(1259,1720444885033402430),(1260,1720444885033214017),(1261,138004548583588),(1262,968380035508904086),(1263,1148524019798188182),(1264,1261025489527570439),(1265,106115490029716),(1266,139101174407316),(1267,139101174407332),(1268,1148522370530853014),(1269,990910129817288852),(1270,108312969494662),(1271,9076838520244573429910),(1273,828759099802173573),(1274,140204444491960),(1275,76473265944715673285705885),(1276,1860056473280430142),(1278,38388006895683750760775712),(1279,4686035998008135876640),(1280,1148557009912430780),(1281,77078245480477032680317118),(1282,103366442524835),(1283,29319919473846178935898120),(1284,29319919527918515347783700),(1285,9445872513898734117019),(1286,92919739654279),(1287,69823657410009289765077124),(1288,1720444885033402462),(1289,9371914347487110922366),(1290,1585320400517718048),(1291,65288783476248604302254213),(1292,1148538315999994054),(1293,9187586565073077551230),(1294,1148554810150936802),(1295,14020088513050138124341),(1296,1153058408234418329),(1297,193520556818524),(1298,9335174032859279851704),(1299,1148554809278398648),(1300,707149264137011284),(1302,2408769071464351407880812881322639820602867844),(1303,7933059319581075726472),(1304,68009936535594184767242373),(1305,74356907728499735010640007),(1306,1540298698834763798),(1307,29319919527919614859411478),(1308,1153060609606516909),(1309,1153060607593250989),(1310,68009751991577410062631048),(1311,85771571437601),(1312,65288783381671362860032133),(1313,314466089897982970496003866653),(1314,1720444882952806479),(1315,126458804101254),(1316,609136020532996765652402487430),(1317,1139534415213011140),(1318,7969822190145161560199),(1319,9076838540038198575238),(1320,29319661241973536102719517),(1321,999917878961823879),(1322,12147957893),(1323,55616491367525793297211525),(1324,15839584452),(1325,959367887847833733),(1326,9076770979996407218326),(1327,136904701427847),(1328,74357424264358696855126184),(1329,1148557007496159389),(1330,136905171460193),(1331,1441221704109490201),(1332,633902378470036933849577357485),(1334,828761849185149061),(1335,1139534415213011077),(1336,9445872506202488479932),(1337,96768365895815),(1338,4612122917624860639254),(1339,563003284903133216),(1340,1126036811544150194),(1341,990910679573217413),(1342,136904700715105),(1343,7822122094977765023765),(1344,1148524019194314902),(1345,193520556818449),(1347,1116979029519540358),(1348,37782916742518788984291357),(1349,8523368657784919343254),(1350,1067452079008948356),(1352,9445872513898734166173),(1353,1148557007965921437),(1354,8191327264456402321558),(1355,1107985025880760470),(1356,3911002512239773392900),(1357,45943830283361617287807000),(1358,9076770979996205965462),(1360,9187325324955051303060),(1361,1153058408234492057),(1362,140754200355032),(1363,972894631594926228),(1364,9408879927867479834831),(1365,8302007727800557535380),(1366,9076798002144061571207),(1367,1121518367436087431),(1368,1017930077709828228),(1369,9076770979996205637767),(1370,8744680027829260558468),(1371,864795044384989340),(1372,1261025489527685137),(1373,14647012045846229434372),(1374,9482775008696390197398),(1375,15503753380),(1376,1139534415481462938),(1377,9335178524913699397813),(1378,4990022473165680938140083596443780),(1379,1153060608667254995),(1380,9076798003793396162695),(1381,9445602253386978402457),(1382,11806353092076257116189),(1383,1139547610023633080),(1384,9076798003793396162710),(1385,950367285595668612),(1386,1040432680939102358),(1387,1040432680335081608),(1388,9335065929974743187652),(1389,1148557009039925468),(1390,1148557009039925461),(1391,117661570228361),(1392,7859141737249454194841),(1393,7969961814927749488775),(1394,436899747228958745),(1395,16711876761),(1396,139654017433777),(1398,1040435979876712614),(1399,1148548762367180998),(1401,1062973768954380456),(1402,15503769769),(1403,38388006954232195318456352),(1404,9076766459352000544921),(1405,15385147560759206117436),(1406,77380587633858430155210914),(1407,6789194545579405975685),(1408,7969822190145161552008),(1409,9482766000938252165184),(1411,65289853400915678338285701),(1413,116561924366485),(1414,9187491977934352736390),(1415,29319919527919615060738068),(1417,140204713124009),(1419,4612122914324849532953),(1420,968378385838686361),(1421,1387207095547764772),(1422,126457663250599),(1423,117661570228375),(1424,2150158270771006118245676664365102),(1425,572025878662881333),(1426,519972560299795235629874907678165122269228),(1427,990910679572783237),(1428,65289853400911829846261893),(1430,1441187618913361952),(1431,76472380379406792505098386),(1433,1148524018992881814),(1435,140200551743552),(1436,1108012517094375559),(1438,9076667380160198443158),(1439,1148517421923115158),(1440,119688268305299409180672066),(1441,1783483730917580844),(1442,1135030259721953367),(1443,135252682408099),(1444,1153061709118423233),(1446,9297848146915528573052),(1448,9408708777335999340706),(1450,101167217795220),(1451,9408708775686396313760),(1453,633902378470293669816945049762),(1454,9445746381769663594653),(1456,14020088505352482988085),(1457,114859316620739711664037924),(1458,14905446628856040955950),(1459,810733705034899477),(1460,1153061707239112815),(1461,65288783422205408773832849),(1462,77078356160943125211873442),(1463,127006747828393),(1465,1040432680334966931),(1466,106115691282594),(1467,9371648620262064889941),(1469,1040435979876712617),(1470,106115020120188),(1471,619027450555899340452879679642),(1473,15089819494548301324294),(1474,13288939627),(1476,10939957300),(1477,76775866384068989785850022),(1478,9372054001961546399910),(1480,5172482445883181336213251081650312),(1483,945861452287701431453890625588),(1485,9372053976120003051668),(1486,140204444229801),(1488,572010484829003798),(1489,139103388934313),(1490,1117016417277452433),(1491,9150346253019401756804),(1494,138553633112228),(1495,1017930077240066180),(1496,55617266207344130883035289),(1499,1824032070549258244),(1500,1157562008867946560),(1501,1013431426018943123),(1502,140204444491992),(1503,1135031365140054148),(1504,1148554259522642124),(1506,9372067512758616572001),(1507,9408915964910768808070),(1509,1121523315170943127),(1511,74356280539201229489848452),(1515,262463238002884740209226858500),(1517,9371986422124787318934),(1518,1144041311294529686),(1520,1139547058119368791),(1522,1153058408838398048),(1524,1148557006153965730),(1525,633902378470293669816944828578),(1526,9445881522749001294014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601274,get4 s2601274 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601274 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea4007801306c9 0xe424a0c37906e6 0x76417c496b831e 0x25d6021829292e3) (w 0xe0602583811005 0x40d381f50cf1 0x13ac07a81750702 0x2cc3f487ad0f2a)) (q (w 0x14f20fac0f1014e 0x2dd41ab41138226 0xc140ae821d00ea 0x1d40ce846e80eb) (w 0x179c2c384291106 0x1c8c18284c311f6 0x3e421687510f7e 0x7d407880af014a))) (q (q (w 0x3d421a839080eb 0x1f640ec82a702ee 0x1d43128b030ede 0xe0203ac1f50666) (w 0x1d43c040f781ee 0x7d60ef85b280eb 0x2f2c1abc97d0d69 0xe4603a842d0703)) (q (w 0xe4403a820b0ecd 0x135c53e885c8b67 0x200e07a882b1016 0x200c26b896b0eb9) (w 0xc6c2d9839100ea 0x3e43b1407580ea 0x1d61c880750637 0x1f643a887a10fe9)))) (q (q (q (w 0x3c405780750e46 0x22121c8c0f90f7e 0x16f4261871b116e 0x1c6e03a87f48b67) (w 0x1dba3d0c0af0e45 0x1364414837d15ea 0x1e541f3818f01ea 0xe4438d87a114c6)) (q (w 0xe4607c87bf01e2 0x20a41be8af50ee5 0x5dc07a842d0c6a 0xe4410587dd07ce) (w 0x1cac2d9471b80ea 0x185435a80af0e2a 0x3c61c880f10e36 0x1f0c30a86b50ec5))) (q (q (w 0x3c407c839100ea 0x1d6a1c8c78101e3 0x1e142d9c6150d6a 0x1d6078839100ea) (w 0xd74317864b017d 0x3c603a870a817f 0x1a744b8883f0df1 0x1bfc105870307ce)) (q (w 0x3c438786f501f2 0x1ad437a420b80ea 0x1d410580f10c2a 0xab436e8bda80eb) (w 0x1d406a876f03b2 0xab451986d081e3 0x1b7a105c5a3085a 0x82c3b743918482))))) (q (q (q (q (w 0x118c212858f0b16 0x3f45b9420b896a 0x82c3ec464b855a 0x11a078c0f100ea) (w 0x82e1c2854107ba 0x2e9a129c8eb04a5 0x1e404046dd80b6 0x2065ba86c280f3)) (q (w 0x3c603a844301e1 0x2a9236fc0f90f7e 0x1ee436f84670c42 0x1b7e03a80f901e2) (w 0x108a2d8c2bd0b61 0x2fb238dc4ad080a 0x6c0de472b97d2 0x1fc63f881148f43))) (q (q (w 0x1934444880b103d 0x2bc401c1150c9e 0xfa4374481f81ea 0x220e02786ea90bb) (w 0x16aa442c4050b21 0x23ee3ad88b78582 0x3c1b480e10851 0x25041d480130012)) (q (w 0x130c548496b8aae 0x16c623285b092e3 0x10a24bec5870845 0x2ae2493c531124e) (w 0x3d4401417f82fe 0x14602880789317 0x1e623181a30361 0xd924dac09101c1)))) (q (q (q (w 0x1dc062824700a2 0x25c42128a7b139e 0x101438d85e70b72 0xed41fa86750b7e) (w 0x118c0d180790a4a 0x228a028c751096a 0x15f43fb407788ca 0x25ac5638ad880f3)) (q (w 0xda21dac4b51282 0x257c007871b8752 0x2b6440e8b270b0e 0xed625a8941076a) (w 0x1e625a80790bcd 0x60e39081830e09 0x1cba3fbc97d0bcd 0x29c31c48a3940a))) (q (q (w 0x1d438246398166 0x22c618988b092fb 0x2b82466c8cd124d 0xb8c43849278546) (w 0x100620089ca90e3 0x15fe18489c50afd 0x7a24dcc2ad0e75 0x7145d882450c7a)) (q (w 0x1740c9800700ce 0x2af435a42458572 0xa4c2ff89428573 0x117c57349c5902e) (w 0x27c615889909397 0x27ee3f782b90ed5 0x1daa502c45b1779 0x2c5c3c84a2b855e)))))) (q (q (q (q (q (w 0x224430e87ed0f7a 0x1f545158943113e 0x27ec0828707140a 0x10ec2e447078fde) (w 0x250c53285ff0bf6 0x26fc3ea85271322 0x1c1c3bf825b054a 0x1f7c3f487ef0f92)) (q (w 0x100c22a84488e0f 0x1b243408a668eff 0x108a3c8ca1f05ca 0x2e143b547d59282) (w 0x1fbe46884168fdb 0x7643a984410525 0x17b415787110fbe 0x1c1c3f487ed0ed6))) (q (q (w 0x123405f47078f92 0xd7433886891682 0x1961d78064817f 0x2641678153027d) (w 0x15ca1d7c5e702a7 0x81409f448d8d66 0x112c005838a840b 0x179c1678153027e)) (q (w 0x15ce144853a82a7 0x54c2d083af15a1 0x12a429185bf0746 0x66c1fa41539582) (w 0x148c1ce83a302a6 0x1f1a0a9c4a90a42 0x3e40a987cd154a 0x11fc167809282a7)))) (q (q (q (w 0x12a42df8405139a 0x1efc2cc85a88127 0x148c2df85e70126 0x2252049c1530952) (w 0x6e42c84153854e 0x5cc37043af836e 0x44102417382ea 0x116022829c840b)) (q (w 0x16fc290ca0b027d 0x2dd44f782068b53 0x1acc18185e68d67 0x4f404f84530716) (w 0x8142d4800b0132 0x2b0425483a3033a 0x13bc20485bf0b4a 0x1acc1c542058c4a))) (q (q (w 0xe8c005813d013e 0x4fc1678950827b 0x11042dc8b75027a 0x2b0404985bf0b4a) (w 0x4f627784a90c4a 0x4f422981070a41 0x10242d28ac10b7e 0x2a4431284ef0952)) (q (w 0xebc25486250b7e 0x81420485a50b7e 0x1ddc07c8778827b 0x8162788b48827f) (w 0x189409e826f0f99 0x13e02786e484df 0xb3e3918acf0e39 0x14863858acf0dfd))))) (q (q (q (q (w 0x148440f886b0f01 0x179c16d82cf09d6 0x12a443b83330a02 0x68c0b686250b7e) (w 0x1f0a167c26f01f2 0x3e416787f5159e 0x18942df820504de 0x8141a385e6840b)) (q (w 0x81631285bf0952 0x18943a0833f0ec9 0x1dba137c205027a 0x1d8a167c751067e) (w 0x11844628347867e 0xb3c2cc82ab144a 0x81409e810d0c4a 0x1efa09ec26f01f2))) (q (q (w 0x146312870b00a2 0x14446e82ab0a41 0x2a4413780f9027a 0x4f631285bf0952) (w 0xd52102c625068d 0xa7c17f81cb16ea 0x11843f1426f93ce 0x25c42f1896b0362)) (q (w 0x9bc03a8205096a 0x1afa102c625027a 0x9bc2c2833f0bb6 0x1f8a167c4b50c4a) (w 0x9bc03a82cf00f2 0x189419f87630c4a 0x211c3a84079840a 0x7d42bf42058e7a)))) (q (q (q (w 0x1f8c0788ac313ce 0x274c3fa817f0c9a 0x1bac25a86250a2a 0x3d40ce8723034a) (w 0x211c2808be10e16 0x29c429487f681e3 0x12d431289e705fe 0x5fc03a87e282ff)) (q (w 0x21a41a9417f908e 0x1e4078817e834b 0x1ad43df4079840a 0x1e43b180790c4a) (w 0x2444cc86a480f3 0xa54149857d0b4a 0x2dd41a98251129e 0x96c17f86250396))) (q (q (w 0x1e1c4f289e70056 0x1e42e58b7d053e 0x29bc07089cc81e3 0xea20bfc40308aa) (w 0xc140ce89ad0362 0x1154525817f096a 0x189400887410e7a 0x1edc43787be82ff)) (q (w 0xed20fac0790c4a 0x115453787cb09e6 0x2b12102c7cd0806 0xed4279877f10f2) (w 0x1694201845514de 0x7d4312813d0eca 0x1e409e80f102fe 0x18943b0820481e3))))))) (q (q (q (q (q (q (w 0x211c0788079027a 0xa9c32b87be82ff 0x2cbc0838b3c83eb 0x1eda102c25b07c2) (w 0x1e4078817f03ea 0x1694153820480f3 0x28c191814281e3 0x98c2058107052e)) (q (w 0x146c51d417f8b4a 0x25dc58e84f3089a 0x7d6312833f0b4a 0xd040fa85871471) (w 0x2b5414b8b3d0532 0xa9c312833f0b4a 0xd0444a89ce83eb 0x267c2f34205854e))) (q (q (w 0x16242c782050a2e 0x189419f85a503ea 0x98414681a483eb 0xb6443441a5854e) (w 0xa9c2f2891f06a6 0x69409e8b5d0282 0x2bfc10f41418c4a 0x176422483670382)) (q (w 0x28ec2c385110a36 0x21a41a98b750522 0xa9c2d281410b82 0x5fc0848625067e) (w 0x4f43128b5d054e 0x27cc3d7414183ea 0x5041a489cf03a6 0x3940bf81f50212)))) (q (q (q (w 0x18945ae833f01e2 0x195c03c8411027a 0xa9c32b8751054e 0x3c631286b481cb) (w 0x3c40a0c0f90f99 0x2bca072c0e500f2 0x1d92078c52d042e 0x1e603c80f901ca)) (q (w 0x1dba0bfc62510dd 0x1e603c817f01ca 0x3963a080f90e79 0x13fa06fc5a501bd) (w 0x6b44e78683020a 0x148c0d8852507ea 0x68c09a813d0c4a 0x4f603c82a90f0e))) (q (q (w 0x50403c88dd0f7d 0x1e446e813d08ba 0x39645a80e4827b 0x4f603c82a9027a) (w 0x43409e841100a1 0x1d92028c07911ba 0x39419f813d81f2 0x18941548051096a)) (q (w 0x21820bfc0790346 0x1e40d186250552 0xc6c0bf87b6834b 0xaa40728625067e) (w 0x1e40d18051096a 0x15ec4c78a2c82ff 0x6940bf845d020a 0x12f4072833f0f0e))))) (q (q (q (q (w 0x68c1548051096a 0x2352028c62500f2 0x13bc04940798b3a 0x3962be88808127) (w 0x112c227847709f9 0x6961e983f282ff 0xa6c0ed81af0abd 0x11fa0d6c91d15be)) (q (w 0xb3416a89c90bfa 0x7b4109855f0566 0xdcc3a88529035a 0x170c2c8803d070e) (w 0x76c29d8941080a 0x1b2a0d6c5270b36 0x6b40d7c52d0386 0x149c2e185910ea2))) (q (q (w 0x6b64a084050b36 0x13e4507842108fd 0x1ebc48e809b013e 0x10142e18591035a) (w 0xbcc29387511282 0xe0c577409f8b36 0x21a419841ad8ace 0xa4c14c822904c2)) (q (w 0x167427a87ea8363 0x1654293853883eb 0x85e2c78aa6840b 0x105c019801906c5) (w 0x6608a81190836 0xe641e8824f00f5 0xd1427e88eb0352 0x75c02086010812)))) (q (q (q (w 0x1d0c5298ab315c6 0x26dc2e48a21019e 0xac412d81050532 0xcb45cd407b8b32) (w 0x4142e4807b11a6 0x166439e87b7094a 0x14d412d82b1021a 0x87e2cc885080f7)) (q (w 0xa64196811b11a5 0x1eea114c25b052a 0x166439e8229127e 0xbba114c21f0562) (w 0x242c3c48b75132e 0x234c5508b9b01da 0x1f0c03d825b0e7a 0x166415887bb0452))) (q (q (w 0x1ee29a87b907ce 0x1ec08d89af0e85 0x166412d821f0f76 0x2b543b1407b8562) (w 0x27e433c421f8562 0x9be17180dc8453 0xb4015858d0a5d 0x98c03d814701d2)) (q (w 0x19b413640e9843e 0x12940dd87b905f2 0x7844c8898508ce 0x434074871d1452) (w 0x29403d87770562 0x3a610f858d04aa 0x3a43e182b90ec5 0x3a408d899081d3)))))) (q (q (q (q (q (w 0x1a5c34340e98562 0x192c4dc8101023e 0x1f0c158873d06ae 0x2e8410fc76313e2) (w 0x9b608287b701da 0x19cc1a881df04a1 0x9c0bd8b7515ae 0x1ffc0ae86e500de)) (q (w 0xffc34440278e7a 0x202c1e584310e9a 0x152c40886a70aa6 0x205a037c3e70b6a) (w 0x77c14a858d0226 0x1204013834312f2 0x20841f3871d00de 0x2b9c2d5811d023e))) (q (q (w 0x166439e87bd0f36 0x1edc07680e90562 0x87c2f681050c6a 0x40407e8687002e) (w 0x9b42fc87c10f12 0x59a00bc07b0eee 0x7e40ef86c3046e 0x17b441c8762804f)) (q (w 0x1ee200bc017043e 0x1eec15880171326 0x6744bc8354802f 0x1ee1578ad680df) (w 0x17ba074c02511dd 0x7640f78a0d00b6 0x25ca089c64b055a 0x14f208fc49f07f2)))) (q (q (q (w 0x2eb210fc1b50372 0x6e40d981fb0b96 0xa3615888b484db 0x8040da8bc51265) (w 0x24cc3698b8a8537 0x1d5407c868708ca 0x1d043a4859504da 0x6e40da8751051a)) (q (w 0x1c00886f30402 0x34527426d801a 0x1e2146c1b9036a 0xdcc2af407989ea) (w 0x214c523844e859b 0x116420185a5020a 0xb561fe8416859f 0x228a179c5930d9d))) (q (q (w 0xe9217cc2db05ca 0x1eba18dc1b90366 0xc8e0068011000e 0x3400380110d5d) (w 0x6e40da853a8663 0x1b4c21c83ae867f 0x87c49a83418b7a 0x1a942cb8331067e)) (q (w 0x34003801109b2 0x1d62198c7510402 0x17d4146821f0682 0x1abc2ca833f0ac2) (w 0xcc428586a71056 0xf9c00680070022 0xcc63a8826d031e 0x1c00882bb0ced))))) (q (q (q (q (w 0xbe419b4341801a 0x1a043d5872f0682 0x1d44136818f0d62 0x24d217cc3310eaa) (w 0x87c48284030bf6 0x1d242ca833f051a 0xbe449684910d0e 0x443a883310eaa)) (q (w 0x6e40068007036e 0xbe6136818f0402 0x445a382af0ced 0x1654189800d000e) (w 0xbe617c83230e92 0x6dc0088aed0d5d 0xcc60da800d000e 0x1ccc19882ab0645))) (q (q (w 0xaa445a432385f2 0x1d4414d87488663 0xbe40fd8323166e 0xa6e41d850283f7) (w 0x24d217cc4f51341 0x1654499853b177a 0x6e40da845b0647 0x6e60fd87450402)) (q (w 0x6e60dc85950519 0xdec1de83b10115 0x440dc86ae83f7 0x2b820dcc00d000e) (w 0x6de0d981b7056a 0xe2c1eb83290c1d 0x1eba100c61f09ea 0x3400880070372)))) (q (q (q (w 0x113c2cb87ae801b 0x5d4384845d020a 0xe6c1d08367074e 0x1e7a0dcc00d06d2) (w 0xe841d381b902fa 0x24120dcc00d0736 0x2c4c33a428d8c2a 0xe9c1cd83a10cee)) (q (w 0xdac476433f801a 0x341b2839b0683 0x81219fc33f0687 0x20ac2fa86af0ac2) (w 0x137c1f3850b0d4e 0xc740dc800d06ce 0x19da0dcc33f0d1e 0x6e43cf845b0c82))) (q (q (w 0x341cd83a1074e 0x20dcc7af0b2e 0x15ba054c0a9016a 0x2d629e85390466) (w 0x23b2102c457084d 0xdac33b88b70c46 0x1a2c33a85a506ca 0xe9c1cd83a10372)) (q (w 0x115421141b9801a 0x1abc5b786768467 0xd0219fc00d06ca 0x6e43c980f906ca) (w 0x341d3839b0742 0x165441680748683 0xd0434383430d5e 0xe840dc8793067e)))))))) (q (q (q (q (q (q (q (w 0x19dc00683a70736 0x170c442433f8f5e 0x1efc04f852e8683 0x225c3fa8571016e) (w 0xf41c281ed0476 0x1fcc36881d905ca 0x434293878100ea 0x1f343ca817501ea)) (q (w 0x7a204fc76f0542 0x284211dc2a103ae 0x40445443438ac6 0xd4605b898a868f) (w 0xd8e444880d16c5 0x1aa21b5c4610b5d 0x25e21cdc92d06c6 0xf7c4144247848e))) (q (q (w 0xac10243a589aa 0x81a102c403005e 0x25021d3cb3d04c2 0x283c227847107aa) (w 0x11221d4c5a10806 0xebe2d0853907b2 0xec61eb83d90895 0x221dac04b13c1)) (q (w 0x1b8a1e5c4c1095e 0x2640aa43e18a4e 0xbb413843f38122 0x11d40a243f5815e) (w 0xc440ae43fd82ba 0x61419e431182ae 0xaa44a9418585d2 0x10862778ad087ff)))) (q (q (q (w 0x10e629386d51435 0xae015809506cd 0x210a238c4d713f9 0xdcc555447789be) (w 0xe7425d807088ff 0x1df4192899080e3 0x8e403f44af88ce 0x13ae4ab860a89ab)) (q (w 0x1d227fc5b30f05 0x4fc3be85950d56 0x1d209fc783085a 0x4fc3c1877d064a) (w 0x9c49a8166827f 0xc4c23b41678882 0x14fc2c6856116f6 0x1e140ec81670dfa))) (q (q (w 0x1dd40be84ff0b4e 0x1de43be87830d3a 0x1c4435a83e7027e 0x38600180e0827f) (w 0x2a9209fc13f0eb5 0x1df403a877908b6 0x4fc3bd84af0c42 0x5d4470413f8f06)) (q (w 0x14bc1dd80e8864b 0x2e5a074c1c90a5a 0x140c257c6a71056 0xf9c09f85b50922) (w 0x4fc2da84ae89ff 0x14462488b0e895f 0x23ea281c8f30a05 0x145e3c0861d0b26))))) (q (q (q (q (w 0x1e0227fc4ff0eed 0x13fa290c75b0e22 0x12bc48d452389be 0x1e1422b85228a4b) (w 0x148e3c085210a2e 0x13fc23285250ded 0xf9c291877909ae 0x1e0429085170f0a)) (q (w 0x1df4313894a89ff 0x13fe3c084ff0ef6 0x91e4c382470655 0x25422684790b21) (w 0x26c2c840958122 0x109421384730752 0x149c2d08403012a 0x26e43d850c812b))) (q (q (w 0xe2a04ac0050129 0x1352195ca191592 0x12c33843a987ba 0x20644044427809a) (w 0x115c201844888e7 0x1c443ad44498b2e 0x145e2ce872a89ab 0x148e30c859d17d5)) (q (w 0x114a28bc6190a2d 0x7a2292c58f051e 0xe1c54545298386 0x98c08382988a6b) (w 0x2441b3453f8b4a 0x11262248aaf0e62 0x1e02070c00b01c1 0x1822290c52108ae)))) (q (q (q (w 0xde44f5454b8b86 0xf261e4886c8afb 0x136a2bfc5bd16b5 0x100c22b8a7b0892) (w 0xf7e1ef8a148893 0x246211ac23500fd 0x1ac432180bb11a2 0x10922c2c6a9109a)) (q (w 0x8dc2b745a98e02 0x16e62938ba28b67 0xa601483bd06f5 0x17663b882c50e19) (w 0x139c18b83ad0c91 0x28442f885cf0ba2 0x190c41586c909c2 0x269a18bc5b50cda))) (q (q (w 0x280a270c2cb0422 0x2f5a1eac91d07aa 0x2aea273c0ef01e6 0xc540fb45e381de) (w 0x16cc29d41f78632 0x11ec13c8287065a 0x18ea2f7c25b0b46 0x17c612d82790512)) (q (w 0x77c36d82370539 0xb2c2f745f98b46 0x168c371829d07ae 0x7f4008825b0a4e) (w 0x25c20584070b0e 0xa1c13c45ef813a 0x2eb2165c25b0596 0x11ec4de82f704e6)))))) (q (q (q (q (q (w 0x101c2c381fd0a4e 0x14ea04ec09d0816 0x25c04e82cb0bde 0x2e3204ec5270b46) (w 0x96c04e8591126e 0x80c00885a30a4e 0x9d45d6427383fa 0x9cc2f88091137a)) (q (w 0xb5c2e082d105a6 0x168c0fe809d0b22 0x261204ec25b0a4e 0x14b410d827d0196) (w 0x149c0ef82070396 0x9ce04e801104b6 0xa742c886050b65 0xf5c12d8091012e))) (q (q (w 0x149c139853b0dc6 0x86c13e40918b46 0x247213ac1cb0a5a 0x9d410385f9020e) (w 0x1b8c29d83d70122 0x2c008809d04e6 0x4612d85270b46 0x2460e789850c7d)) (q (w 0x14f405a81e10741 0x149c2d18091179e 0x15ba048c01104b6 0x14ec02183850bf2) (w 0x96c2d181e10dc6 0x3e4352409d8a4e 0x276008809d0d0e 0x26142fc830904f9)))) (q (q (q (w 0x149c04e81cf1276 0x3404882a304b6 0x157c17b82068123 0x26141bb827504fa) (w 0xd9c0e7852f0a5a 0x14e436d81b503c2 0x96c29385a30a76 0xc245bf409d8022)) (q (w 0x16f42b4832d0142 0x149c4bf8091128a 0xdea048c09d04b6 0x157c476852d039e) (w 0x24dc2c8840f073a 0x4412d85270b46 0x261413a41b58122 0x9ce12d85270396))) (q (q (w 0x149c0f089350dc5 0xe8405a42a3813a 0x149c2d182a306ce 0x6d613981b50022) (w 0x14bc29683770abd 0x24429381b5039e 0x2c7c371409184e6 0x2440ef856b0bf2)) (q (w 0x3404e825b0a4e 0x14bc32883648123 0x7841b381cf013b 0x44293853b0a72) (w 0x6d62d18091001a 0x27604e81cf067d 0x72c13a841f0a5d 0x24d4302832d0b22))))) (q (q (q (q (w 0x1b8c02185f9053a 0x96c293809d03c2 0x168c048800d0022 0x4404e4091836a) (w 0x2ce204ec00d0a4e 0x157a0dac5a3070e 0xddc13e852d05ee 0x149c1b2802d13da)) (q (w 0x14bc0e781b884eb 0x77c139820704ea 0x96c2d1853d043e 0x2440da809d0022) (w 0x176c2af421f8a4e 0x9f400484090b22 0x14bc296898506ee 0x168c1398367039e))) (q (q (w 0x6d404e801104b6 0x24410f83830a4e 0x6cc18d8ab08023 0x6d404e8011000e) (w 0x245a003c5270122 0xfc451e40118812 0x27629f81b88123 0x15ba04fc09f0e15)) (q (w 0x17a20dcc54f0746 0x72c47341cf897e 0x3a0e5cb7505de 0x26c210fc5670682) (w 0x9ce12d88d30e72 0x17a209ec13d0ec5 0x178213ac5e50a32 0x15fc2f283b91036)))) (q (q (q (w 0x155c2de86070bfe 0x244c40d81ce84fb 0x9f42a08387081e 0x251414e832d0b72) (w 0x78400385270b46 0x11a2151c5570b7a 0x26a20e7c275039e 0x3ac0e742758aae)) (q (w 0x85415940eb8b7a 0xe1c13a80eb1036 0x3ae2ab80070a4e 0x17940e785fd08a5) (w 0x7ec03e41cf8b7a 0x206c10889130a62 0x4940938047039e 0x9f439f8293058e))) (q (q (w 0x24cc2a089470ad2 0x163c13080eb15ea 0x1c29385a30546 0x11e007855703c2) (w 0x24cc2368add08dd 0x11c02181010212 0x11e00781e10aae 0xa7203ec2a916ad)) (q (w 0x238a075c5910c0a 0xf82093c3950176 0x14aa0e7c33f03c2 0x11b42ad81fb9282) (w 0x9841558569040e 0x218c14e82930c16 0x149c2d183290c3e 0x70c402820684eb))))))) (q (q (q (q (q (q (w 0x9f62d18abf099e 0x1cc0ac851d0785 0x5142ad80e1119a 0x1604130832d0852) (w 0x9f4163897b0526 0x168c23689410966 0x10c13a80070a4e 0x1ce0f0800f070e)) (q (w 0x1d8c3b883950e29 0x3c40a8875b04eb 0x18342ad85150a1e 0x16241308281040e) (w 0x250c26780eb04aa 0x1ad450e840f01ce 0x168c03984610c36 0x3c0f080070a4e))) (q (q (w 0x10c1c3800d008e 0x2962023c33f039e 0x2504039cabf151a 0x11c237846b06ae) (w 0x73c0218387000e 0x27144bd4047867e 0x10c0f085a30562 0x11c140c76f01e3)) (q (w 0x2832151c33f039e 0xa8c13bc2770386 0x340e78043008e 0x9dc14041cf867e) (w 0x9de006833f0086 0x1dba0a0c1410f7d 0x1c03942819322 0xfe4447875a80e7)))) (q (q (q (w 0x20543b2876316ce 0x6ec40d836d028a 0x17ec296890d04aa 0xb1c5528a1d0bee) (w 0x1c073840f0a4e 0x3c03982810776 0x9dc19f8387039e 0xa4c155876e80e7)) (q (w 0xcfc02181e10652 0x1304070407380e6 0x85e2c782170846 0xa74196855b14b1) (w 0x168c0398941042e 0x3c0f0800d000e 0x9dc19f8043039e 0x73e4a0827c80e7))) (q (q (w 0x9f407583bb035d 0x103c1cf85270b46 0xe1c0218073039e 0xcfc00781e1001a) (w 0x7ec55a8abe80e7 0x29620d7c5271282 0x21ca0e7c3c1077a 0x98444341fb8c36)) (q (w 0x9de2ce82f8842f 0x113a13ec2a70cc9 0x8bc2d28ad50716 0xa0625e8b6c845f) (w 0xa8e3fe82251421 0x19d2159c9ab0831 0x2a8a163c4a70966 0x83403242cb8c46))))) (q (q (q (q (w 0xae0d9802a80cb 0x72a0a9c32702a5 0x1403841b3864e 0x72e1c183ae80e3) (w 0x11ca106c10107fd 0xbb409342d189f6 0xb4e2938322824f 0xe9216bc2a90e51)) (q (w 0x2d5413942f786fe 0x6c645d81b084e7 0xe3208fc0b1023d 0x8ac03f42018402) (w 0xd8a045c08b0106 0xdb42098b61129a 0xc42115c2e5101a 0xcb210ec6fb043a))) (q (q (w 0xc03942f9801a 0x149c57a86d10016 0xcfa191c39d0732 0x71c5d743418012) (w 0x37a1b1c52716de 0x299a06fc36706d2 0xa521b2c9d910ca 0x18a14fc29f16ea)) (q (w 0x11421b3c0050016 0x13d4556436985da 0x8a42eb437f8b3a 0xaf615e85ac8453) (w 0xe2e3b883570fc9 0x1f921c6c9430fc9 0xe2e1c587711796 0x16ba1cac1a116d5)))) (q (q (q (w 0xabc1c5859708b6 0xefc52c438b8ee2 0x194c33f8324873f 0xe9648e80b4864b) (w 0x15241eb816715bd 0x98440b87110dfa 0x7645ce82af0b1a 0xebc13e8506875f)) (q (w 0x9f62cc8b9d0fca 0x43a1dcc38b0fe5 0x2d345068a73041e 0x2d12087c7550d1a) (w 0x1e5c0c786a30772 0x13ac4ca8250877b 0xca41ac83550422 0x9462ec838c8423))) (q (q (w 0xd563b8827d0fe5 0x14b401481c30621 0x876293821d14b2 0xd5a087c0c1021d) (w 0x4763b887f3023a 0x43c10e848111f9 0x3a438682670822 0x23b2087c5270bb2)) (q (w 0x474087836d0646 0x10b43f285271322 0x1b0439285d907f2 0xd541dc86290fb6) (w 0x1c343f9877104a2 0x43e1dc87db07ce 0x1f6c1aa817d0f2d 0x1f6a087c10f0772)))))) (q (q (q (q (q (w 0x43c05b83b9077a 0x43e3b887f304fa 0x1f9429380e906c5 0x43c09f82bb0822) (w 0x1f92074c7f30ee2 0x96c459410f800e 0x8761818a68823b 0x1dda0c2c2410309)) (q (w 0x10aa128c4910a42 0xe043be427d86ea 0x135215dc42d0eb6 0xaee15d877908b6) (w 0xc460be84df120d 0xaec3bd8251027d 0xc4618e831084a3 0x13fc3ba82bb0ef6))) (q (q (w 0x4fc3c285b504a2 0x1dd42da831084a3 0x1dec09f849109fe 0x135423287770576) (w 0x1e144c682b8827f 0x1d6c3be85270623 0x4fe26a845f027e 0xc462f683110eb5)) (q (w 0x1dd40c784af1245 0xaec3bd84d709fe 0x1bdc3bc83110f0a 0x2bd2128c2510577) (w 0x1d6c15cc2b90882 0x149c26a82bb04a2 0x44a09fc77d027e 0x9431b41138386)))) (q (q (q (w 0x2b5c125821300be 0x1cec0e1811303d6 0x17e0ec8af50086 0x44e10389371219) (w 0x46408b80f31705 0x22b41cb8689084e 0x6ae26981ab07be 0x6aa128c4911445)) (q (w 0x91c10841ab82ee 0x1e02108c61f05e2 0xe8c2a5413f827e 0xaee177813e848f) (w 0x1e4a177c2ff027d 0x1832178c4f109ee 0x2592188c59b0b86 0x17c3a9432389f6))) (q (q (w 0xd560ec8aed15aa 0x14d21c0c007027d 0x96c493438d8206 0x24642ba88f48773) (w 0x1434354884d05da 0x3a43e043bd8922 0x13e412343bf8f9e 0xf062488416848f)) (q (w 0x32606d80c9067d 0x25621e1c5850a09 0x135c28843ff89be 0x89401b83c68827) (w 0x2f448382eb05be 0x11c457b8a37015a 0x135c20986310b6a 0x2b4201bc49107f2))))) (q (q (q (q (w 0x132c056c59d09f2 0x896131833e817b 0xbae0848107067d 0x29fa1e3c0fd067d) (w 0xa4a20fc13f0e2e 0x55201cc03b0072 0xff6180815587fa 0x1cda220cab31665)) (q (w 0x126438e445184c6 0x24f433644698922 0x11be30e856e88db 0x14b2238c5b50f21) (w 0x7442938abf059a 0x154426f8810859b 0x11ee246833c88e7 0x2b9c221845f077d))) (q (q (w 0x7844ba8a5e891b 0x1194591870e894f 0x5c37f44af827e 0x13561bc8762897b) (w 0x13ae43c86670f6d 0x13de29381b50ec9 0x20d447b8379073d 0xe7e3b183798a4e)) (q (w 0x165427584f7067e 0x1d3c2fb85fd0e22 0x140455286290a4e 0x1c09f8b170666) (w 0x2c5c388839e89d7 0x1d8a1cfc007027e 0x13fe003813f162e 0x11b413580a70a89)))) (q (q (q (w 0x954236c2e50ebe 0x297c021837d13d2 0x82419f803103c2 0xe7c27f82cd0cce) (w 0x4fc388859509d6 0x1d3c2fb85ff000e 0x140455286290a4e 0xde419f439f8666)) (q (w 0x13ae29385950cce 0xe7e388839f0ee1 0x1bd2115c22b12a9 0xe7e3888ae7073e) (w 0x13fe1cf84650de9 0xac407886291285 0x140452f84ff08d6 0x18a2078c39f0666))) (q (q (w 0x3f44a182970bfe 0x1d3c28085950562 0x1c22158c2630a4e 0x12bc2e187a5035e) (w 0xcfc158846b0cce 0x1404003859501e2 0x3c61cf83330a4e 0xd5a158c48d0e19)) (q (w 0x3c41584357931a 0x4a078c52706ae 0x6e42e187a5035e 0x7e429385950cce) (w 0x6be00382cd03fa 0x87c12a846d0ee1 0xdf449a8047073a 0xc452f838509ee))))))))) (q (q (q (q (q (q (q (q (w 0x7e410481af067e 0x3c4086846b059a 0x1c09f859506ae 0xe7c293874f0a02) (w 0x11e2af8af28063 0x3ac301818d08a5 0x16445df83990ade 0xcfc131840b0bf2)) (q (w 0xc422b81b505d6 0xe7c293874f0b2a 0xa5c2d3860c8063 0xcb42c7843b086e) (w 0x16542678113126e 0x16d43e140eb8a4e 0x1dc40c78b171272 0x8e404286f50722))) (q (q (w 0x115c075856f15d2 0xe7c006874f08be 0x14041cc88c1039e 0x29642ad85510a4e) (w 0xddc55f81c90046 0x3c6003813f0062 0x24e419e857710ad 0x6360c7877105ca)) (q (w 0xfac172819108f5 0xe440c682b10dae 0x6ec2a8874f0ac2 0x1c09f8abf0392) (w 0x2d4089840f08ca 0x77c1bb8a590ab6 0xc1cc891d0a7a 0xe7400685270b2a)))) (q (q (q (w 0xe7c018800501e2 0x6343088084831b 0x247429e81df1386 0x2afc0e4802301e2) (w 0xe640e783771182 0xccc28085270b2a 0x1d3a078c0310006 0x21400185270752)) (q (w 0x1404293874f034a 0x1dc458b84d4810b 0x27b4012807b0dea 0x1429380f111da) (w 0x1c09f80310006 0x10541fc8764831b 0x12445b086c510b6 0x63422f848d002e))) (q (q (w 0x94296807b0aa2 0x23b447b836d13da 0x149c003813f01e2 0xc40018005073e) (w 0x1ee26781128063 0x2bd41ab82b902cd 0x149c15781d90e22 0x63629b816681e3)) (q (w 0xf9c3b9831d08ed 0x149c3a7856102fa 0x85450041a581e2 0x1b4c07589670ab2) (w 0x149c078813d034a 0xec209ec031001a 0x3c43b241a58512 0x199c41a833e842b))))) (q (q (q (q (w 0x7e457985d50bba 0x6d420181cb0ade 0x1c0788457120a 0x8520e5c5950a4e) (w 0x856003803100ea 0x110c10a828d0395 0xc4293874f027a 0x98c2058a788063)) (q (w 0x4f629381b513da 0xc601880f10eb9 0x297c47b81af0741 0x149c23789350732) (w 0x250c30e8623001a 0x129c48e41af8556 0x77c2b582371266 0xaac4c88457035e))) (q (q (w 0x129c0b3891c835f 0x77c2b582371266 0xaac4a1861d1322 0x7920b3c5270e9e) (w 0x23fc08c41cb821a 0x1d8c20c86990caa 0x2140ad8a3f083e 0x5141fb821b0426)) (q (w 0x16442968005004a 0x4f45df80291616 0xdb40dc81cb0a4a 0x11c47684c703fa) (w 0xe641d183d90a7a 0x6bc0b3846f126a 0x1d3c28080070b2a 0x250c30e86230a4e)))) (q (q (q (w 0xd52042c0310556 0x516155800d075e 0x12442da83e708e5 0x4f4252870f0a5a) (w 0xac44c8842d1396 0x11c0fe81b911da 0x1c0a2846f0732 0x1654293874f1366)) (q (w 0xaac4a186230c3a 0x103c0028bbe82b7 0x6e42c8815b02cf 0xe641d1804703fa) (w 0x1c2ca89b308de 0x1d3c0a281af0c3a 0xaac4a186230a4e 0xe6400183a482b7))) (q (q (w 0x2afc476821903a2 0x72e293859514b2 0x18d440989d10e4d 0xa3c094816d032a) (w 0x7e42a889350a7a 0xb401280470a5a 0x4fc2ca8377005e 0x188c293874f000e)) (q (w 0x51415589430c3a 0xe64013856e805b 0x72c0168bbf0d9a 0x34280800708d6) (w 0x5140d7861d1322 0x188c15885270e9e 0x9e0ad82ab1286 0x14f405a83d90a49)))))) (q (q (q (q (q (w 0x56c25e8027031a 0x18740a281af010a 0xc415589911286 0x9e29385950e9e) (w 0xaac4a186270ecd 0xc622d8766805b 0x16d413888490b9d 0x1d8c3b982e5016e)) (q (w 0x18a41c586f50eba 0xb44e58031154a 0x8140dd8551027e 0x1c52c821903a2) (w 0x116c0494085957e 0x155c00487670c42 0x1c52c821903a2 0x1eca049c383157e))) (q (q (w 0xcb41c4858f088a 0x2142f684cf0226 0x86400685270126 0x112a042ca59157e) (w 0x2a944c885fd0512 0x165429c853d01d6 0x6944c840938a4e 0x14e404980b50062)) (q (w 0x2afc10c80850a7a 0x34293859514b2 0x24d40fc8046810b 0x111400485fb0022) (w 0xa1414489330706 0x149c2ca8aa51322 0x26442b982eb000e 0x165417583770062)))) (q (q (q (w 0x18a2049c0850a4e 0x22008c0110842 0x188427e40eb86ee 0x164457981fd0a9e) (w 0xdec507840b0776 0x444a080eb067e 0x3455289910506 0x214003802d036a)) (q (w 0xe0c50e853b0126 0xc429385950a72 0x3942fb89348023 0x14b4579813d03f2) (w 0x39655280070a4e 0x11c05a81f91269 0xeec3b38621177a 0xc455283b101ca))) (q (q (w 0x165404280930022 0x4601380070a4e 0xc627581670b21 0x6e452f82830746) (w 0x7f449a82d30ade 0x1654310804703f2 0x2a9400389910a4e 0x1f1403a8628810b)) (q (w 0x2161dd80848127 0xfd413882e50e31 0x107c08c864f1112 0x13ac5df40e5827e) (w 0x15bc0dc8a5f0732 0xbc0fc81fd126a 0x1884042852d15e6 0x2b9c55285270126))))) (q (q (q (q (w 0x287a017c007005a 0x9ac2a880858aee 0x6ec32186c70a5a 0x10641598699113a) (w 0x24e17280b707f2 0x2a94017861b0ecd 0x103c03d81ca805f 0x149c4768379073a)) (q (w 0x8640e88005001a 0x1ee55f800714b2 0x3ae03a86210f89 0x4f617283650de9) (w 0x11c0fe854f0061 0xa0c48e83990746 0x14ec29c8a1d03c2 0x2644075807b005e))) (q (q (w 0x149c2ca8ae7154a 0x4f438c402f800e 0x14643b18151024e 0x164414189430a3e) (w 0x140fe840f0a9e 0xdec5858029008e 0x2c340e583990746 0x14e4003813f08c2)) (q (w 0x165429d81e10872 0xb401787670a4e 0x1ee1c587da8063 0x9d2075c3d71619) (w 0x250c28f851902a2 0x103c53c82550506 0x2c2c0fe80050372 0xe641d18047177e)))) (q (q (q (w 0x165429e80b503be 0x72c014813f0a4e 0x11a014c461000e 0x24d40fc8af30776) (w 0x1c29381cb0052 0x11c1dd81ca8053 0x149c49a81f915e6 0x1ee420e8590827b)) (q (w 0xdb40fe80930372 0xa0c1cc88ed008e 0x4f429e80b503be 0x1e34381862917ca) (w 0x149c2ca80310052 0x4fc016807b005e 0xe740394029800e 0x3ac0058003177e))) (q (q (w 0x11842938a1d0f4a 0x11e27883108063 0x1d8a075c009177d 0x1bd409f875d0126) (w 0x24dc2ad852b06da 0x186c230800d0c1a 0x12f441386ee8127 0x5cc47f80e4827b)) (q (w 0xeec29681bb027a 0x25c569808302ae 0x284207800506ce 0x180c28a859100fe) (w 0x73c04985130a1e 0xa0c143804701d6 0x186c018853d14be 0x133c3b3846113ea))))))) (q (q (q (q (q (q (w 0x165401487a5143a 0x1ec008802f0a4e 0x1c09f8027005a 0x1d9a014c0110eca) (w 0x44017802908ce 0x3e43e24029804e 0xb62338443002e 0xa401680750ec9)) (q (w 0x9c0038011005e 0x461728364800f 0x1a013c849143d 0x13440d3400781e2) (w 0x159c1c182d08053 0x15d4013826a805b 0x9aa013c2e50af2 0x674108402f810a))) (q (q (w 0xbfc4ff810e8063 0xc9c4dd404785b6 0x24e194821c810b 0x6aa04bc1750e95) (w 0x115c21140a18d5a 0x25bc08f40e58806 0x3ae07c80e90e32 0x3c600483cb04f9)) (q (w 0x47e24285b70a05 0x1244172822b0b89 0x5161f483bc827b 0x55e46b8b511195) (w 0x15fa0a8c4c502a1 0xba446d415b8c2a 0x26004871a82cf 0x12ac0b9c00f0681)))) (q (q (q (w 0x5ca0c6c4bb1776 0x116c3c540138026 0x13ec47241738f1a 0x3c00441a58ace) (w 0x6ae2b185428013 0x6be25884c50025 0x4a0dcc2dd1255 0x109a0e5c4ad097e)) (q (w 0x3a208bc117014e 0x1da20e7c0f9104a 0xbf409f41d1800e 0x7862d8813e83bf) (w 0x15f20f2c5751081 0x7443b7420581b6 0x846213863283a3 0x84e26083730855))) (q (q (w 0x1712067c0cf027d 0x172409f421585ca 0xe8c27c832a8433 0x87612f813e8437) (w 0x87e2db8485125d 0x4fa115c2b5027d 0x6fc09f4237860e 0x97e13d813e837f)) (q (w 0x4fa13ac7f9027d 0xa9409f427984f2 0x9f617d813e84f7 0x4fa06bc0d7027d) (w 0x1fec09f427f84fe 0x39e13380e68507 0x4fa063c0c7027d 0x32c09f40c38186))))) (q (q (q (q (w 0x34e069813e8197 0x4fa0e2c1c5027d 0x96c09f42858542 0x97612e813e84b7) (w 0x4fa0e3c1c7027d 0xbd409f428792da 0xa364b1813e8513 0x4fa147c309027d)) (q (w 0x26dc09f42a19382 0xaae4ee813e854b 0x4fa158c9e3027d 0x258409f42b38e5a) (w 0xae6536813e856b 0x4fa166c7a3027d 0x285c09f42d191f2 0xb7654b813e85a7))) (q (q (w 0x2ada174ca55027d 0x2cfc09f42f584ce 0xbf65cd813e85f7 0x4fa17fc807027d) (w 0x256c09f40d981b2 0xc2642f813e860f 0x4fa195c583027d 0x99c18743418c8a)) (q (w 0xd5613386de861f 0x4fa1abc26712f9 0x6dc09f4245848a 0x1d61338074836f) (w 0x4fa1b2c2671369 0x8ec09f4347868e 0x7ee0fd813e8477 0x4fa0d9c1b3027d)))) (q (q (q (w 0xd8c09f427384e6 0x38613380e086c7 0x4fa133ca5b027d 0xa7c09f42b7856e) (w 0x47608e813e853f 0x4fa087c10f027d 0x11c09f43678772 0xaf615e813e808f)) (q (w 0x1eea09fc157027d 0xdde3df8157800e 0x2f7457a80430da1 0x3e43e343798a4e) (w 0x8c4044437b86ee 0x89e144819b044e 0x1f520a1c4750285 0x19d2118c4550806))) (q (q (w 0x142445f43858766 0x35443a43898932 0xe2e1c087e281ab 0xbe444880d005d) (w 0x3b4088808f084d 0x2d0c2ef87cd04ee 0x193c0138333047e 0xbc33d83370cde)) (q (w 0x19b42a38181015e 0x1f642da87f50f5a 0x190c36485d30932 0x2a243df82e306d2) (w 0x211413f40278aee 0x3e4074408f81a6 0x2a74210894081d3 0x9fe20184551496)))))) (q (q (q (q (q (w 0x4fa1b4c0070f29 0x17c540413f8456 0xa9c3f181d906f2 0x17e3b78751085a) (w 0x1fd43918171008d 0x96c1a082ff0562 0xfc403687b4808f 0x1fc117867500c2)) (q (w 0x11742108131153a 0x7e420587510346 0x1ebc1318b3d03fa 0x1b608285a50552) (w 0x29454388d90e45 0xaa414b83130af6 0x1b43ec84df0b4a 0x1ebc13189df0fea))) (q (q (w 0x2ec46c422f820a 0xe1434242ff89be 0x1a1203fc1f900fe 0xe0c22983d107b6) (w 0x1144034815d00fe 0x4142d2812300c2 0x4a203fc7af0816 0x1c8c180807f150e)) (q (w 0xc4c4ef87f505fe 0x8bc03687d9052e 0x2cf40fc853f03c6 0x169415487af04c6) (w 0x2004494407f820a 0x1a9c094882b150e 0x22941268a8300c2 0xc4c59e81fd00fe)))) (q (q (q (w 0x137c2d282a9052e 0x277c3fa806d0fb2 0x18608287af04c6 0xaa40308ad50fc5) (w 0x18608287af04c6 0x5b40ca8a430e45 0x1b43ec84df00c2 0x277c14b87f50626)) (q (w 0xaa42d287af04c6 0x6c42944061820a 0x75c36e8a81074e 0x184005876f02a6) (w 0x41415485a50ea2 0x1b60fe83fc80c3 0x124449285510a55 0x231c16d83050fe6))) (q (q (w 0x2dd41d380fb0526 0x7c1f4817b00da 0x295c09486eb004a 0x141548751150e) (w 0x2043f140058006 0xef2036c751003f 0x5c418187f307ce 0x1fcc0a288a480ff)) (q (w 0x2c9203ec13500fa 0xc7c190836f1056 0x256414d86a707f6 0x137c1f3850b1412) (w 0x82403f807d0fea 0x5c4249806d03fa 0x1f6400287230176 0x16943d6898f08ba))))) (q (q (q (q (w 0x1603081050552 0x1794298834501f5 0xdb40e6855913b6 0x1fcc354884d0836) (w 0x5b426f88210a0a 0x24a036c4930176 0xef43f9407d8c32 0x1b43fa807d00ff)) (q (w 0x654391816d0552 0x1f640cf86eb07d2 0xc0c03f406d8346 0x1bac1f4816d00da) (w 0x1f640ca8723033e 0x184002801f0346 0x163a882a9020a 0x7e444884d0fdd))) (q (q (w 0x1fa402f80050f99 0x17e0c383bc800b 0x1f34030c0070f8d 0x1f642c828a80db) (w 0x1fe17684990fa1 0x442040c4df0711 0x1014004409382c2 0x10c0224009880e)) (q (w 0x17342ba8ae4808b 0xeac40784950aa6 0x6c13840fb89b2 0x6e32c88890296) (w 0x44627284ed0945 0x16ea091c2211641 0x13ec4a0413589be 0x52e1f38842828b)))) (q (q (q (w 0x190c18b86c91115 0x164c0ad41538b6a 0x167427a857e82b7 0x2dc0c5415d8c2e) (w 0x102409d88a682c3 0x61e41380e882f7 0x1694205810708a5 0x6c615f81d08317)) (q (w 0x4a0e6c4ef0ce9 0xab41ca42098aae 0x88612081d10dd6 0x16f42f582f50bcd) (w 0x167c1848294845f 0xc1c0e8424d84b6 0xa6e2488376852f 0xafe29d8bc70a79))) (q (q (w 0x28220e3c1c703a1 0x1ad40e841e583ca 0x1fc217fc61505eb 0x162c1054301816e) (w 0x30c10e825e8417 0x4140d982aa8607 0x4a20d9c06d0662 0xb4c37542ab820a)) (q (w 0x3fc08187ae85a7 0x97612e82d881ff 0x9e216cc19f0fc1 0x8c19f43078b12) (w 0x1ae218bca4d0266 0x86415980fd05d2 0x9f43a28b750fb2 0x11a4023431f8562)))))))) (q (q (q (q (q (q (q (w 0x77c177810f063e 0xacc1e340478562 0x2dd417480470432 0x11e158827d1712) (w 0x11941a680fd062d 0xd9c11581e10432 0x9f402381b716ea 0xaec04287e30562)) (q (w 0x8ac1588047036e 0x2143f1404784b6 0x96c11582b10576 0x11e02382b71712) (w 0x742042c1710825 0xd8c3b7405580aa 0x11c06b80d30fc6 0x2120efc2b7036f))) (q (q (w 0xdec08787bb014a 0x33c390842d01ae 0x77c3e981b3008e 0x1ba2042c1b7000e) (w 0x48409f885d1222 0x2ee436a87e7057a 0x1aa40ef87d3010a 0x43c24f81cf109a)) (q (w 0x1d241bd87bb0e42 0x33c06b81b7000e 0x6cc2168047014a 0xb0c17940478666) (w 0x1d2456581d0810b 0x1c390410f800e 0x17ca087c10f0243 0x202c415843102be)))) (q (q (q (w 0xdc1f381ff0d4e 0xd742da84d70fbe 0x12441fc8007021a 0x43c02383331772) (w 0x1c3e94037800e 0x43c01b8627027f 0x43e02389d5006f 0x21408789c70fb9)) (q (w 0x1b1c45f87e6821f 0xdc0878919113a 0x2141fc8047000e 0xb0c30e85ac806f) (w 0x22644c7833e810b 0xb0c0038105041a 0x17c376410f88be 0x43a02fc8af0e4e))) (q (q (w 0xf9c02f810f832a 0x1b422f82c3008e 0xb6419f405f806e 0xb0c0038899131e) (w 0x284a0afc19f08be 0x214393815f1482 0x1b42cb845f0586 0x49c02f819f006e)) (q (w 0x18743ee405f808e 0x1b402f8aa30c4e 0x43c390405f806e 0x1b400380471042) (w 0x1f4a02fc05f006e 0x1b402f800712ba 0x1f9201bc2c3006e 0x3a403682cb000e))))) (q (q (q (q (w 0xde2218017006e 0x1fd202fc07f0d51 0x16742204085806e 0x43e3a480df0206) (w 0xe241938afd0fe5 0x1f641f482d70526 0x4dc23c87230dd6 0x2acc54e84cd09fa)) (q (w 0x21401b8047155a 0x68c3d482d9021e 0x37c081813102da 0x11e2d28a2f0e92) (w 0x11a042c33101bd 0x11e5178085071a 0x3a042c1ef03a1 0x2c6206fc4bf095a))) (q (q (w 0x52c3fa41038552 0xa540e98288821f 0x4de142825b168e 0x52e2cf89150e15) (w 0x78c385827b0531 0x167c12d814b065e 0x9ec107879c8297 0x8dc034870b050e)) (q (w 0x57e2cf825b065a 0x1c4c0ac847d0c25 0xfc40c6856d001e 0xec034808307de) (w 0xfbc0074083807e 0x4ec12780910112 0x20c49b820704ba 0xec01f81dd0512)))) (q (q (q (w 0x96c0a5815f053a 0x1bbc199826d0b3e 0xacc15a832c801f 0x1bbc136870b04f6) (w 0xfcc0aa403f82de 0x1a60fe823700d2 0x9e44cd8513044d 0x9ec30d8a27052a)) (q (w 0x1c2c196859f04b6 0x157c299408384da 0x1c401180250b96 0x1a4381808300c6) (w 0x5b4007803f01b2 0x5f42f68a9b0e06 0x5e436b816f0dde 0x1adc04c825c801f))) (q (q (w 0x1a41418307040e 0x93413a813703a6 0x1bbc2cf80d90612 0x6fc11d4023850a) (w 0x14c14a832d0496 0x3c142802303ae 0x96c0b781790dae 0x3e136859f02da)) (q (w 0x211412581bf03e5 0xa34391402380ba 0xcfc0698245038a 0x8c15080fd02de) (w 0x3c1a3884504da 0xa4409b87228047 0x23c094828d1722 0x96c06981c500b6)))))) (q (q (q (q (q (w 0x96422859f02da 0x9ca01fc1790d79 0x3f4061859f108a 0xd1c1998025007e) (w 0x3c136802302de 0x7ec16987ae8047 0x9607e8101108a 0x9408d84670681)) (q (w 0x96007816d02f2 0x262414a863d14c1 0x19c0348057065a 0x1c7c37386b9019e) (w 0x96c08080fd004a 0x5e4422826d0b3e 0x5f4007802302de 0x119c391402582da))) (q (q (w 0x10409480cf0e3e 0xb7417d81e30076 0x2114011816f004a 0x167c0b6817d001e) (w 0x5bc00a400f82ea 0x3a011c0d30186 0x5bc391400f8702 0x1b6201dc467004b)) (q (w 0x5bc0bc801500ae 0x4b4526813301fa 0x1664012401582da 0x8c07180410532) (w 0x96c01d801501ae 0x1db200ac84502da 0x33c166402387f2 0x1ae200ac1d1002a)))) (q (q (q (w 0x40407e82e902fa 0x166417e4025802a 0x5f438f80cf0fb2 0x211400a802502de) (w 0x1c382400f801e 0x3c4508175002b 0x1c8c0c0870a801f 0x13e427d8012804b)) (q (w 0xfe1ce81508077 0x91a020c4f505e1 0x36c07840578b3a 0x19e2cd81a480c7) (w 0x3a2034c59d0435 0x16f4291407191b6 0x23e12d829e8107 0x6aa048c16701d1))) (q (q (w 0xb9401740998aca 0x6e05c801a805f 0x3ea061c59b057d 0x1c04f40cf82ee) (w 0x34e16281d0813f 0x74206bc24903a1 0x7040e840e38496 0x3ee12181d081e3)) (q (w 0x74208dc2af03a1 0xa9c0e841298582 0x4de0f381d08267 0x74202ec05d03a1) (w 0x1640e8405b80b6 0x14e02981d080b3 0x74209dc2ad03a1 0x74c0e8414b850a))))) (q (q (q (q (w 0x5560ea81d082a3 0x7420acc1db03a1 0x70c0e8415f83b2 0x5e60e481d082cf) (w 0x7420c0c1d703a1 0x7a40e8418d83d6 0x6960f881d0833f 0x14f20d5c1ed03a1)) (q (w 0x3bc21341b382be 0x6ce2d181b2836f 0x1dfa0dfc11b1121 0x7062ce84f50402) (w 0x27609d805b0139 0x70e2d2813b15f1 0x6040298167033d 0x2a416a8000838b))) (q (q (w 0x1c1401b878e8153 0x13cc0e641c9800e 0x142c11183c8839b 0x5ae0b584d31306) (w 0x142c0b5831907c5 0x1ac4269864d0cba 0x5ae0bb81150caa 0x100c1ba80db0851)) (q (w 0x57c099899c81b7 0x7462018232839f 0x4cc48e80430d85 0xe640e9c1b316ea) (w 0x156c25981d10636 0x7561b985270a56 0x16cc0a98b1b0089 0x158400580730fea)))) (q (q (q (w 0x168c0d983cf123a 0x1fcc0ea836905ca 0x155c0dd8179038e 0xe64293852b0a5e) (w 0x7443e687e9073a 0x11843d684b306e6 0x15ea022c4610fc6 0x16c5184073818a)) (q (w 0x4c4080833e82a7 0x3f403941d19602 0xc4c2c6886680e7 0x10d407682930532) (w 0x20ac40585a302be 0x74402a833e83ab 0x766060833e83af 0x6544c0898f041a))) (q (q (w 0x67a0cac1050552 0x42414940f181e2 0xb8419a41db8302 0x77e02e813083bb) (w 0x4c40968ae303b1 0x27da0ecc98f020a 0x7862ab890102ce 0x2ca20f1c5930865)) (q (w 0x60459941e780b6 0x292452e41018202 0x149c0bc865083d3 0x7b653d836483d7) (w 0x11a0f7c11b0b5d 0x100c154800315c6 0xe1c105817e808f 0x7420bfc5a1071a))))))) (q (q (q (w 0x100c0f441f1960e 0x2760af809c83d3 0xa4c14c82170349 0xa4c0a88206834b) (w 0x7ce39c832d04c2 0x3c20fdc1c705a1 0x44c19f80d700b6 0x57c2c6858f04c6)) (q (w 0x3c60d881cf0202 0x16242c683d5128d 0x4040af81f90406 0xca42cd80f1039e) (w 0x4060af83e081e3 0x2120d8c13f0fb1 0x13840c641a5834a 0x126c09141ff852a))) (w 0x138c12b87350ae2 0xc0405b821509d2 0x48e17280f506a2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1823994134176776196),(2,1116998820728315957),(3,2040039),(4,117112150016204),(6,163),(7,4362502177),(8,4686035992508765741081),(9,14631420108),(10,16711352344),(11,136903425990740),(12,56497869158019043824780075127055523860),(13,126032730542822310992363525),(15,15384998935372755279892),(17,38388006850642804872552468),(18,1116978479695929377),(19,614056042955797040141665804313),(20,53171695959888906963146080612969259040),(21,896314743211597958),(22,9445881510652360188111),(23,15385147566805177770004),(24,77078097811932906366714013),(26,10551960982613844508679),(27,16711688345),(28,104465953792135),(29,140202699579596),(31,76472121976357778191696012),(32,1148541615004549206),(34,123709622493389),(35,7969961830873352577159),(39,954842291477094409),(40,16980385985),(41,9731907719),(42,10268778631),(43,1153061707776221399),(44,9731907717),(45,10268778629),(46,10268844169),(47,13023964319322235707412),(48,16711860310),(49,8043753310768690602117),(50,1207024624592855044),(51,9445881522747994726607),(52,1148544363515281623),(54,1753174),(55,633893309312767021187264168093),(56,4685864854623078293529),(57,7969952812676766965907),(58,1139537709519003701),(59,140754200207513),(60,1148557009174143191),(61,138555176222816),(62,2535541389237231488941044099448852),(63,15385147560757058314260),(64,38388006895676051561906205),(65,9408979010357816729762),(66,101166211170440),(69,62871743399174749788635270),(71,9076667373562323288116),(72,4685864854623413837849),(73,84627131806907362793652232),(74,69823546729544850930417811),(75,38386863053417298377515028),(76,38388006958742391747002426),(77,29319845686869884097708052),(78,1040449721691349126),(79,69823362185530273906851992),(80,129667624807785148856156185),(84,1002834193910409017964586123268),(86,1148538315999994006),(90,9372054001961546662086),(94,42374254087526741196924571758930083988),(95,20771337599837721755763337266649415684),(97,9408879933364970504326),(99,86321663205428),(100,117108525670534),(101,117107988783156),(103,563003285574361113),(105,16711622809),(106,990910679572750469),(107,12953460909),(108,5608481308422950846488),(109,8117535783463834329221),(110,572010483352567861),(111,1139532216055480455),(112,702645114753835061),(113,11879686289),(114,1121517267924459716),(115,7822104116319625445429),(116,8322211925),(117,475416126771611206299850842134),(120,9408879926766491418777),(123,423386195876323335),(124,16979255381),(125,12953460911),(127,1117010915356762244),(128,1892550),(129,968380035508781209),(133,96725429056282854917668884),(135,76775939626038804164886560),(136,2576128491969815615465634470051868),(137,77077544414123639885365410),(139,983009018435173888415909462037),(141,2039993),(142,968375086095712308),(143,4612122919274396909628),(144,16711385116),(145,2535563670042060123995713290108953),(147,68725181423645),(148,16711688377),(153,1581241),(154,210015244525627),(155,12416589961),(157,1515673),(158,15385147560759206092853),(159,16711942240),(160,139104865665236),(161,121508518396059),(162,9408843900169972523205),(165,1515572),(168,1433767),(169,8301994206005149507717),(170,15503581351),(171,16711843924),(172,15503515783),(173,9408979025201693687970),(174,9408979012007419895970),(175,1892519),(176,10330559522983360274449),(179,1417381),(181,1182071540700641494101124402143220878148812820),(185,9187455935386055524416),(188,1351813),(189,76472749435906351315771549),(191,42207674657451950027520992465147461767),(192,1368199),(193,1035913686403522593),(194,1441220604597608465),(195,47834460495901),(197,122060220711059),(198,101166882275492),(202,972895729965310105),(207,828759099600830600),(210,1107986674544197768),(211,122113314269300151913193504),(213,96768164659336),(214,1148544913740849359),(215,139103053660317),(216,1835104),(217,15503999174),(218,127008761372807),(219,1787965337627713545),(220,19647332230744382502076436),(222,160531650748420),(223,16711868629),(224,77077507516134644235378822),(225,118209446723737),(226,828759100070436999),(227,1351732),(228,16710631448),(229,139103053717710),(230,1117016417613045964),(231,140203236270258),(232,7969822190145161461892),(233,69823804974949734464979106),(234,15238051037561605570647),(235,7969822190145161543812),(236,65289927187891973445066902),(237,118210252177543),(238,1441187619047645229),(239,7969822190145161576593),(240,76472897009851241659121821),(241,140204444418201),(242,314470019017617731374547206164),(243,7969952807728494854277),(244,74357424381469331945603206),(245,15503892613),(246,4462664967283387007182228157538357),(247,16712122584),(248,7969952807728964640904),(249,1148519071593283734),(250,1148557008301646014),(251,1751958533525987372),(253,12349243444),(255,74355911604319755567399074),(258,990910129816969349),(259,102266259734690),(260,139104127500494),(264,983009018435173888415909429253),(265,972894631258988692),(270,12013690932),(271,4612122919274396745760),(272,74961702823801820214206513),(274,12013584516),(276,38387896201692564689485856),(279,42540468506038256411681822661533728821),(280,8302025744948517314766),(282,113262516625542),(296,1585335794821480533),(297,1144019871287615632),(301,1466420),(303,828760198978109492),(306,1139534415213011092),(307,959367887646138420),(311,572010483352510493),(315,1148541614467752086),(317,16711622708),(318,106115557072948),(319,9335160510514854535318),(320,77078356160943125211398301),(325,15790975927630359339028),(327,1139514621251829812),(329,104465954029718),(331,1540148),(333,116556621946973),(337,1720444885033271343),(338,1107986675148177460),(341,7932928701997742456968),(348,828760198508224564),(349,869298643609600052),(355,1117016417478811854),(359,1035946126090641542),(371,563000535318634528),(372,10268745780),(373,14429642884),(378,2097401),(379,436896997912608790),(380,17114325164),(383,17114833145),(385,828752501658509364),(389,1000293939048493144324409040928),(390,9445872497402972487837),(391,7084410015748688412725),(392,9445881510652762874046),(401,1148554259388358860),(402,1265581318641942553),(405,1112505668542431284),(412,38388006850631809420886048),(415,9798992004),(417,1720444885033271375),(421,51177427936563469212387987540404125700),(426,9372085527150213128245),(427,1139494274447351832),(429,633901772789642016570379354272),(431,32039855016569794759639046),(432,32039855025580842439712786),(434,5756068781163868618805),(437,1121531562246709432),(443,1736788),(445,139103657705684),(447,9408852906269715611783),(448,1892404),(453,2031668),(454,8523368657784918974599),(455,10330469431197724491796),(459,15053020595190753755202),(461,37782510945671615986565152),(472,1076479072627450006),(474,153933775577095),(475,67707446749699107198189704),(478,37782510914157413711216669),(479,138552828133500),(480,12544348973407935283220),(481,1967626492090027840564525147619357),(495,193520556695584),(496,15503769766),(498,136905708208321),(502,9150233632238767448126),(511,38386973855492675073212436),(512,1540282755445891091),(518,9224371956933029240979),(531,1787965337627672585),(545,16711852185),(547,14966907031),(548,9187478468785342161058),(568,4686036004053637832729),(573,33249444896445931912036384),(575,1013428677710028948),(594,1121515609998917656),(613,623989487689483388551901184148),(615,17114652847),(621,1121517267924459668),(624,105016045478050),(627,262463238002884740209696759812),(651,9408979006508989161634),(666,8523368657784918950023),(671,118209849376915),(673,37782953658532082238308398),(678,15384967400829514850329),(696,19647258394216945212899348),(703,77380661434359819607441570),(706,13023838211936069525533),(724,8117526774611486359576),(739,1108009767845683387),(753,1787965337627713540),(764,127005539819670),(791,1751936540138848260),(796,15089733919008555704326),(801,3547445),(803,3318029),(809,3514649),(810,3547417),(813,3514653),(814,3383583),(816,3252517),(820,1819512527466643500),(821,1842030526073356337),(823,11806479192864883712025),(824,1787965337157812228),(826,136354073264332),(832,3547457),(836,14610298737421724516418),(840,3449113),(841,15384967400829044949012),(842,1783483730447679532),(845,228704928890912),(847,314465182133603519358027694100),(848,1153061709319610556),(854,3514721),(861,19647258394216945212882952),(874,16712130686),(888,5111721883152247919017174500581509),(896,119311306506264),(899,876630),(922,19647332235236435579551764),(931,1148557009912266936),(939,7969961822626411495577),(976,160531650748429),(981,96718677692073663508422681),(984,77380587498732848208527522),(997,9150584978438899777668),(1000,15385147558008749203476),(1003,9408979015304142626978),(1025,232759023736076107084845989908),(1029,3383639),(1030,3416445),(1038,1139529467276009619),(1041,1153061709319864540),(1045,3383679),(1047,122113314174702019548717088),(1048,1148557009912430812),(1049,15503597743),(1051,9408979015305954599074),(1054,1148557009912299708),(1055,1855536378629718081),(1061,141295700901952),(1062,3416405),(1063,29319919527918515348176916),(1065,122060220833945),(1066,436900845264027665),(1078,262470492037476332793191841836),(1080,1441187619047645213),(1084,122060287959187),(1086,1107989974287040659),(1087,680113369231581249),(1089,136349105725449),(1092,3416373),(1093,1711436586065240109),(1094,2793781),(1097,436896997979660308),(1101,29319845709414273399390228),(1103,140204713124024),(1104,136349642924065),(1107,9335052421375286984858),(1109,1585336894332993561),(1110,1261054627055607827),(1112,13024261573393068515350),(1116,4686035992509906731073),(1118,37783433282875301464145940),(1121,53332152623124),(1124,9482747966750613733440),(1127,4612100396326712680473),(1130,9408979023553500029150),(1131,633902376256405123706014400657),(1135,5571488736138276544577),(1140,1585320401322909721),(1144,1711436584052219964),(1146,37783433305410893599178784),(1153,14094443002825301549118),(1156,135255433986214),(1159,140204444664001),(1168,29319845686869884097691656),(1170,37782916796576829731733536),(1173,19647332235247982129446932),(1174,193520556802080),(1176,1261037034869563397),(1184,119861063303365),(1188,140754200477889),(1199,1153060609606656157),(1204,136353871487108),(1207,864776896871931929),(1216,7969961819876021706900),(1219,77378373727307818400481437),(1223,7969822190145161576581),(1233,126458200227923),(1234,124255820914821),(1236,15839584420),(1253,16711868569),(1254,9335065929974743187604),(1259,1720444885033402430),(1268,1148522370530853014),(1269,990910129817288852),(1274,140204444491960),(1283,29319919473846178935898120),(1297,193520556818524),(1306,1540298698834763798),(1314,1720444882952806479),(1320,29319661241973536102719517),(1329,1148557007496159389),(1331,1441221704109490201),(1335,1139534415213011077),(1338,4612122917624860639254),(1339,563003284903133216),(1341,990910679573217413),(1347,1116979029519540358),(1353,1148557007965921437),(1354,8191327264456402321558),(1356,3911002512239773392900),(1358,9076770979996205965462),(1364,9408879927867479834831),(1366,9076798002144061571207),(1382,11806353092076257116189),(1389,1148557009039925468),(1405,15385147560759206117436),(1422,126457663250599),(1425,572025878662881333),(1430,1441187618913361952),(1441,1783483730917580844),(1458,14905446628856040955950),(1460,1153061707239112815),(1462,77078356160943125211873442),(1466,106115691282594),(1467,9371648620262064889941),(1478,9372054001961546399910),(1490,1117016417277452433),(1499,1824032070549258244),(1504,1148554259522642124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601274 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x9f415d8151011d 0xca409981da811f 0x13e4104882283b7 0x80628b80830396) (w 0x15fc25c84a90025 0xb622a802c8407 0x1cc154815303ad 0x14b2039c4630346)) (q (w 0xcfa0a9c55902ce 0x21c202dc05500b6 0x75e0be810b1532 0x8262738001105d) (w 0x52c0c081090239 0x47633583968213 0x185c140895f0081 0x13427340418b7a))) (q (q (w 0x4cc018420b847e 0x203447883c08063 0x67a106c491109a 0x4a107c29109c2) (w 0x186428b80570d42 0x3ec0374057801a 0x2a52037c19d06b2 0x85622e81050276)) (q (w 0x1a8427c81af0991 0x343eb8083106e 0x6ca033c61900ce 0x30a0d7c1cf0b1a) (w 0xca414981af0086 0x73c2c6813302be 0x13d430b8202835f 0x57c08180f08367)))) (q (q (q (w 0x852081c00d0652 0x10c0d2420389ea 0x149c1f080c3007a 0x20a01ec15f0b36) (w 0x155c56d4043801a 0x1e41d881b28107 0x19c02b40798b3a 0x14c02c833e80af)) (q (w 0x166077820880a7 0x892033c205067d 0xbac22989e9070e 0xa4a061c15f0b3a) (w 0x25044f541a582be 0xbac43e833e8413 0x8665bb87c2842f 0x1c7210dc13b0555))) (q (q (w 0xd0c436422384de 0x1c2a09ac4df026a 0x6e2112c11b0276 0x6dc0b541b984ae) (w 0x47434a84dd140e 0xf9c2478483047a 0x1a44050416b831e 0x5aa050c67d0cfe)) (q (w 0x6e4050833b03ba 0x42a050c0b7031e 0x17a2085c6810c86 0x171c009416b8b12) (w 0x168426781e1040e 0x3429381ad02a6 0x6de3f184810fea 0xc742f684df021d))))) (q (q (q (q (w 0xc340aa853b0ac2 0x12040db85ed0c56 0x168429385010666 0x4a087c00d0fc6) (w 0x18ac19181ad02f6 0x54c18681e1040e 0xeda009c00d0a4e 0x8e4375870b00ba)) (q (w 0x6440c78383045a 0x43c29e853b02da 0x149c2d0801302aa 0x140419984810fc6) (w 0xc7438380a080bb 0x1f9c21687a70e0a 0x1c08d89cb113e 0x10f4453405d80ba))) (q (q (w 0xcfc21282090272 0x14f41c183870192 0x149c00985a102aa 0x1efc20187e303d6) (w 0x17428083330902 0x4c0df83768027 0x2a744a0401380ba 0x21c4273811480bb)) (q (w 0x13434086550216 0x13342858a070d62 0x2bc0c487ad0fd2 0x190c0eb82708143) (w 0x281c358804d0d02 0x2bc0c482e30a16 0x109c08e86ba821f 0x4e6344825904ae)))) (q (q (q (w 0x1cd42b883150239 0x2b3400d867a82a7 0x54c0b285e302c6 0x1fa408784dd0d12) (w 0xf9c0c482e30f5a 0x1c8c2168701015e 0x3fc056805c8037 0x100c2118a7b0b3a)) (q (w 0xd94050844c80bb 0x29ec212805d0e16 0x1fd42ce83e70036 0x1c8c13784030e46) (w 0xe3419f401b8f7e 0x6a050c403018a 0x1c8c2498497090e 0xc3a00dc0130902))) (q (q (w 0x185401d822f0aba 0x1c418815b107a 0x1c8201dc00d0b2e 0x862056c0070926) (w 0x1204199803b0446 0xee009801b015a 0x272c1b280e103d1 0x100c22b84db14f6)) (q (w 0x6c00385970076 0x1cd2009c4810026 0x8442f1401b822e 0xf7c344801b01de) (w 0x19f433f86910d5a 0x6e0c782e50f56 0x10b438580d10b51 0x2da423d403b8806)))))) (q (q (q (q (q (w 0x142c2a1811d099a 0x29c5db40ad87be 0x9ac06d833f003a 0x7612a826304d2) (w 0x27a44b4843f00c5 0x1eb419184f9003a 0x30c06d8674803b 0x1f8c0af801d0622)) (q (w 0x8fc08e8669078a 0x1ac43408643067a 0xc4c18c8315015a 0x1fa406e801b0fea) (w 0xf9c20182e50f5a 0x18b43df803b031e 0x126424a84850e46 0xccc24087f30922))) (q (q (w 0x51200dc0130a02 0x1f9c22b800700d2 0x340728449000e 0x1c3f284811646) (w 0x76009801b0536 0x1f9201dc11b0b55 0x4c00d8007003a 0x1c8406887048027)) (q (w 0x762cb81ee8037 0x18e00380130fa5 0x18c056c45b0039 0x13b409c892a80c7) (w 0x442061c31d012e 0xc742388229075a 0x1c2c3d687e91142 0x109206dc5b505ca)))) (q (q (q (w 0x3263fa837f0192 0x29bc2d282eb04fd 0x4c3ec80dd8f7e 0x51c06d40e180c6) (w 0x18c07087f30026 0x1efc20184550192 0x18c00987d90902 0x2d422385f88193)) (q (w 0x155c293816b171a 0x73434f82db02be 0x1f6424084cd09e6 0xc742f680b70026) (w 0x6aa05ac0630b4a 0xcfc4198179134a 0x169429381b5171a 0x18c3f140db82be))) (q (q (w 0xe0c0c580da81c3 0xc07340e58cea 0xe64029803f0116 0x8d4043400380d6) (w 0x14fc045829d026e 0xc005810704c6 0x2e94072839900d6 0xe0cd815f0b42)) (q (w 0x17b42df840d01b5 0x1c2c07088a1016a 0x2e03180c90902 0x1bac120832502c1) (w 0x228405a800b0006 0x104400987d901c2 0x17b4031870b0192 0x26441589d68007))))) (q (q (q (q (w 0x11c453381b90cf2 0xb9424488a1063a 0x2dc3d680030fe6 0xe031870b0192) (w 0x2e2ce842d0081 0x2c3fa403f801a 0x18c00987d90006 0x82c08c4003801a)) (q (w 0x193c19b833d022a 0x3cc39a400b8cf6 0x6f432f862f03ee 0x9c42aa837104b2) (w 0x2224017854d04d6 0x2dc3d687e90016 0xc3f982e50e16 0xe03180c91142))) (q (q (w 0x434112810503b1 0x1f64001845d032e 0x1fd2001c01300c6 0xb8c26684f5012e) (w 0x106391870b015e 0x14e006859d16d9 0x1f8a035c1ed0849 0xc020887901b6)) (q (w 0x18c2f680130fb2 0x122c24e80c2810f 0x1fa404384550f7e 0x2bc01282e30f5a) (w 0x1f6400187230e16 0x9da043c0630026 0x1efc201845500d6 0x14c3f9808b893e)))) (q (q (q (w 0x120402080870fea 0xc39180130fb2 0x6840ef404180c6 0x1334171869e810f) (w 0x1efa04bc31d02de 0x2d605280bb04ca 0x25c3f1815f0429 0x1040018723016a)) (q (w 0x25e00980630fb2 0xd42fa83cd017d 0x19e432e882b02d2 0x21c405580b90292) (w 0x13340b7831d0d3e 0x10408682e30fd2 0x1c8c04b87f30942 0x10442980630006))) (q (q (w 0x25c3f9849f0f7e 0xd603180030e46 0x3fa04bc00d02b9 0x127c3df827701aa) (w 0xd43fa80970fe6 0xc391804108ba 0x120400980630fb2 0x4e003878e8007)) (q (w 0x4c31185971291 0x1e3a01ac0030027 0xf92020c0070006 0x106020859708ae) (w 0x18e3f284910f75 0xd4020813f000e 0x36c0af853e806b 0x25e09987e30083))))))) (q (q (q (q (q (q (w 0x2ae00187950bda 0xc05ac0970f29 0x2ae01a80aa8173 0x2ac3fa884b0401) (w 0x172c01a80030f2a 0x2a4c3fa40bf801a 0x1efc24987230156 0x1e543ec8481017e)) (q (w 0x19a055c0350006 0x57c29f8527036a 0x1e5424081330fc6 0x1c8c24887bf0006) (w 0x1f6405587f30932 0xca410b4035806a 0x19e2ce813303b6 0x2ae27784f30461))) (q (q (w 0x115420182050f95 0x12040458722817f 0xc3ca80510fe6 0x34018408b806a) (w 0x2e404580318b3a 0x22e01a80030f2a 0x344c380d716e9 0xd4056808a8173)) (q (w 0x1540ac817e806b 0x22e0668a8701fe 0x29ec0628047067d 0x1efc20187010b52) (w 0xd40868481085a 0xd2061c0030f2a 0xc3ca80c3000a 0x212001c0351396)))) (q (q (q (w 0x73c2c68179134a 0x57c099804100ce 0x13402c40358fc6 0x26c08581190066) (w 0x1ac43408655031e 0x1f643ca83e711d2 0xce00187e90f5a 0xc645a18b651659)) (q (w 0xed40008671105e 0x63c01980b3014e 0x23a435886810caa 0x1fa43d687d90f2a) (w 0xc741ff40338006 0x1c2c01a80328083 0xb1c01681c08067 0x187c13b837f00d6))) (q (q (w 0xcc22a8403012e 0x1fcc0938722805b 0xb43df803300a2 0x12dc05580be805b) (w 0xc405a40358066 0xb60198795005a 0x235a018c00d051d 0x343d84051801a)) (q (w 0x19e006835a80b3 0x15fa035c00d0129 0x342704095801a 0x26e0068112812f) (w 0x74a053c00d01e1 0x3410040ab801a 0x1be006806e8167 0x23a05ac00d041d))))) (q (q (q (q (w 0x340ff408f801a 0x30e00681f2817f 0x1e2064c00d0365 0x49c3df400d801a) (w 0x29bc1b2827e80f3 0x223405440cd84ca 0xcf411f823d0696 0x2a600f867b034e)) (q (w 0xf4c28d80e30111 0x14c00683dd05f2 0x13d446a81f50192 0x13405488830fea) (w 0x46407680490096 0x1efc00f864f071e 0x1fa400185a5019a 0x2bc01280330f5a))) (q (q (w 0xb439182e30e16 0x1940268092801b 0x19843d088bd004e 0xb2433486950c8e) (w 0x6143378337047a 0x196c33d814d029e 0xa2c3e882e70ca6 0x1fa4001800d0fe6)) (q (w 0xb8c38580af004a 0xca006c02d0e46 0x7c005402581ba 0xb43d687e90006) (w 0x1a4a00fc70b016e 0x19ec27284ed06be 0x198c0d3830b037a 0x22b4025804d0002)))) (q (q (q (w 0x9e17080b70232 0xfdc13189030b21 0x105c06d852702be 0x1934426882b0fc6) (w 0x7c18e80270c9e 0x1fa400185ed0b4a 0x1c2c05b802d0f5a 0xfc3fa88a1004a)) (q (w 0x7e006802d0066 0x1fcc01a88cf0f7d 0xb4001800d003e 0x7e002800d8e16) (w 0x13f406a806b067d 0x14d454e844d0396 0x10b408687010806 0x41402382cf0b42))) (q (q (w 0x4343df87010bda 0x7e00f842d001a 0x15c26682db0785 0x5c405987bf0086) (w 0x172c00f87f51096 0xf9c3ca87230006 0x1bc407f401f8fb2 0x1c0420181e900d2)) (q (w 0x962ce842d021a 0x7ac07f80a10179 0x1fcc0b88080804f 0xb639187d907ce) (w 0x2ab405284cd00f9 0xc03480250996 0x100c2ce87f305da 0x5c4216810d0e02)))))) (q (q (q (q (q (w 0x9c39187d9001a 0x3408687010806 0x1fd43ec83e7085a 0x7c3f98079005a) (w 0x16143df401f8e46 0xc21687010a1a 0x624012c00d021a 0x1432016c3e705c6)) (q (w 0x2a7406f40338b0a 0x1efc20182cf00ba 0xd600681050b3a 0x2a742278b1d0385) (w 0x105c29883f70b1a 0x1aa4426855902ce 0x2ec44d850d06da 0x41409d80c3006a))) (q (q (w 0xf9c0c4800d0006 0x9bc3fa802d0b3a 0x38c0e240358fb2 0x79c02a81d10352) (w 0xfe09d8105059e 0x30c01f83bd0f7d 0xd43f981050276 0x3413787f5005a)) (q (w 0x7c39181890666 0x72a016c7d907ce 0x1efc201805d1552 0x100c0134035801a) (w 0x9401987bf006a 0x34001826f0fea 0x7c39182e30312 0x7e01687d907ce)))) (q (q (q (w 0x284002c0050f7d 0x4141548981131e 0x11743ca81a30fc6 0xac0cf4025801a) (w 0x16c1298387025e 0x14fc14982990eae 0x4ec0af80870406 0x11743f185a1020a)) (q (w 0x960128333001a 0x30402d401f803e 0x12013c131025a 0x6543ca800d08b2) (w 0x1600f800d0f2a 0x34442982130645 0xae00f800d0f7e 0xb61c381591211))) (q (q (w 0x1bac26f831d10a9 0x15404e40338326 0xfe3f1800d006b 0x1fd4052817d0081) (w 0xcc10d84590f7e 0xfc001800d003e 0x1063ec80050fea 0xcc01f808b0255)) (q (w 0x7c00687f50082 0xce3ec80050fc6 0xb62d0802d150d 0x7c006819307d9) (w 0xc4c0d2403f8006 0x1f8c0068125007e 0x1f8c016821a807f 0x1401f800d003e))))) (q (q (q (q (w 0x343f180350fb2 0x105c1fb8534805b 0x4ba01fc0a5150e 0x213401f813b006a) (w 0x34001850d0d52 0xac0be87e3003e 0x141f38033005a 0x9400681050fb2)) (q (w 0x137c0bb81e4800b 0x640148a44801b 0x20ac3838705082e 0x1a9c3408655109a) (w 0x14341b786b10d52 0x661f387a71136 0x7e002845702ad 0x5405b818f0031))) (q (q (w 0xc00f8007085a 0x116c09f4019800a 0x4c3f380050032 0x32009c005000e) (w 0x105c2e683fb0132 0x1aa416f884d101a 0x2dc1f3892d11ea 0x1c3f281770b6a)) (q (w 0x115c3dd87a70e0a 0x4c0028003000e 0x1422d80070fa6 0x3600280070fce) (w 0x4e30a85970075 0x1e24464819900a1 0x1f4438e82db05ca 0x2484354804f00fe)))) (q (q (q (w 0x5dc1f385ed125a 0x6600987c10236 0xf9c44d83931241 0x115c006801902ee) (w 0x55a00cc003000a 0x1422b8019016e 0x185411285aa8033 0x1be200fc0050b2e)) (q (w 0x4f437c402582fa 0x1c3428686a9121e 0x142cb8003003e 0x243c012401f87ce) (w 0x10b400c84a5003e 0x6600680050b2e 0x1f6c48788cf02e5 0x6438187b90026))) (q (q (w 0x115c2cb8003085a 0xe006800508b6 0xe001801d0009 0x360ce80b900dd) (w 0x12009c20d0d51 0x2aa001c0031396 0x2e3429d81f90ad6 0x1629385a302be)) (q (w 0x663ca80030fc6 0x1f343f980750fc5 0x443fa401d8006 0x7438580030f9a) (w 0xc0d740118032 0x763f187950022 0x200a00fc04508fd 0x3dc17b83970c72)))))))) (q (q (q (q (q (q (w 0x121426c802581ea 0xc3e687e90f5a 0xa60c782e514ee 0x24940dd85511351) (w 0x63c1f380290736 0x1f3403a87f305ca 0x1f8c385801d0006 0x2540418bc08053)) (q (w 0xa43ec8617096a 0xba015c0110b3e 0xb9400581530aa6 0x149c0af853a8017) (w 0x240b3809a805b 0xf842678567013e 0x149c00f803d005a 0x26052815f0b3e))) (q (q (w 0x4427184e90016 0xccc45080290fb2 0xac3f987ad0fd2 0xc3e6870b003a) (w 0x2c00488028017 0x1c2c00887cd1142 0xa43ec80030666 0x7401587f305ca)) (q (w 0x1c2c3e680f50fc6 0x228409140098006 0x7400487bf01d2 0xc3e687e90f5a) (w 0xd2402c40098e16 0x1742005c34f01f6 0x1a9c406880b146a 0x12008ca230d52)))) (q (q (q (w 0xc00487e30206 0x2405387e2800b 0x6600180190f2a 0x135c41f813b03a9) (w 0x243e687e307ce 0x6600187f50032 0x4ec00ec03d0fc5 0x6600180190012)) (q (w 0x1f3400c83550fc5 0xc09d801d0006 0x743fa401f8012 0x90417187f30672) (w 0x118c0f881a10dd6 0x1cc3ca816f0f9a 0x2409d80190fb2 0x1efc391801f0006))) (q (q (w 0x7f40a18424803f 0x1fcc19c87f50186 0x98c11089cd0146 0x16c062840701fa) (w 0x1c8c171816f003e 0x118c09d80030f9a 0x1f643df80730f2a 0x16a00fc0090032)) (q (w 0x65c01381f101fa 0x1f643df8463003e 0x66004813b0032 0x22e43f1837d0201) (w 0x1f3407483f90fea 0x143ca801d0006 0x2409d80030032 0x1c1405788c2800b))))) (q (q (q (q (w 0x140018061000e 0x1f4c00280070e42 0x1e3a004c005000e 0x6c4390803704de) (w 0x1f9c0048005000e 0x224a004c005000e 0xc0308357015e 0x1200cc3e7000a)) (q (w 0x6600c801d8242 0x185400c8077002d 0xc03080f90012 0x1f1a004c1b1000a) (w 0x6600280070006 0x2bc24c805f1259 0x60c00387050fca 0x260048005000e))) (q (q (w 0x7245288443002d 0x2400c83e7021a 0x140038721000a 0x16641b540098362) (w 0x7e00280178236 0x140403d862105e9 0x1c00b87ba8053 0x2400c8005030e)) (q (w 0x1eec04887e68013 0x26004801c802f 0x3d445588b106a5 0x1f9c03384d70016) (w 0x130c53186230252 0x7243c783e7060a 0x18400387d30fca 0x2e00180050012)))) (q (q (q (w 0x1c005837b0f81 0xc002806101d2 0x100449880008017 0x1a0432a880b034e) (w 0x3dc28586b10d4e 0x61f3818f09ae 0x1e9c00082ff0fcd 0x4ba000c0070fbe)) (q (w 0x1d1c02d87e710fe 0x6c0698465103a 0x1f4c3f280010e0a 0x1840048147000e) (w 0x6002800b0006 0x3a43e0800706f5 0x4001800500c2 0x4d2000c0050052))) (q (q (w 0x2034415888b0546 0x22ac53a86a90d4e 0x16d407a8177019e 0x1f7c3e983e709ae) (w 0x6400280070f4e 0x243c3f3400b8002 0x2c003878f0daa 0x136400c400b800a)) (q (w 0x1e9c3ef80248037 0x29dc00c8005000e 0xb940c7801b043e 0x12005c0010016) (w 0x52005c00b027e 0x56005800508ca 0x34c59186d50b5d 0x140e480070e0a)))))) (q (q (q (q (q (w 0x5400581b10002 0x2c0e44015803e 0xd84217400b800a 0x1a9c0468afb1016) (w 0x4408f884f0d52 0x268c1f384d904a2 0x1c3ef80630f76 0xb9400a85cb000a)) (q (w 0x1b40d880010016 0x5d409140038006 0x189c094800c8017 0x2400180070f1e) (w 0x55c002400d800a 0x1f7c0054011802a 0x1400880070f4e 0x2e00c8001001a))) (q (q (w 0x9c46f81e30fcd 0x1c14233819701a6 0x640058011000e 0x240008003001a) (w 0xe1c58001800a 0x410e80cb04bd 0x21404b8038800b 0x40c0814b031a)) (q (w 0xa5c002833f000f 0x9ec12d8267038e 0x182002c0010006 0x2c4009400981d2) (w 0x12444b78719125a 0x36000825a8017 0xa92008c0010061 0x415c40138002)))) (q (q (q (w 0x6600082e8802b 0xcaa00dc00101b1 0x41c0401d8002 0x9600080c6803f) (w 0x3a013c001038d 0x40a5400f8002 0xae00083028053 0x7ea016c001052d)) (q (w 0x4084402f8002 0x6000808e8063 0x14235801d03dd 0x50200ec11b004e) (w 0xcfa004c3bf0012 0xa401380190056 0x54012833e8033 0x56014802f001a))) (q (q (w 0x9600f80050f75 0x1f92010c0210169 0x2fc0a88011003e 0x16940068029004e) (w 0x83434d402b805a 0x9401587d30922 0x29401682db003e 0x3e0078029005e)) (q (w 0x7c00780ad0fc5 0x3c0028008801f 0x3c00e4009804a 0xb401380070032) (w 0x8c387401d8006 0xbc052806d0036 0x640048025001e 0x27d4013802d000e))))) (q (q (q (w 0x260148003003a 0x2403680170e41 0x1c00a801d13ea 0x7c002800f0006) (w 0x26014802d004e 0x4c14a802105d5 0x1694014800d02a2 0x2b4005878c801b)) (q (w 0x3400887970f2a 0x6400a86f90f12 0x142d280310002 0xb6c014802f004e) (w 0x1e32002c009005a 0x1e6407a861b01d6 0x5437c871900e2 0x4003878b0032))) (q (w 0x94001859905ea 0xb416d8009000a 0x4e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h52 h56 h58 h59 h64 h91 h114 h120 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u56 (R u52 (R u36 Z2653 36) 52) 56)
  have u60 := (R u56 (R u52 (R u36 Z2664 36) 52) 56)
  have u20 := (R u56 (R u52 (R u36 Z2666 36) 52) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2601274 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1065 85),(R u57 Z2080 57),Z3247⟩,⟨Z400,(R u91 Z1368 91),Z2329,Z3619⟩,⟨(R u91 Z546 91),Z1540,Z2435,Z3930⟩,⟨Z789,(R u36 Z1774 36),(R u121 Z2937 121),(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1131 21),Z2154,Z3302⟩,⟨(R u65 Z450 65),(R u91 Z1422 91),Z2349,Z3724⟩,⟨Z604,(R u15 Z1573 15),Z2482,(R Z3954 u51 51)⟩,⟨Z821,(R u101 Z1894 101),(R u121 Z3039 121),Z4084⟩⟩,⟨⟨(R u65 Z128 65),(R u56 Z1202 56),Z2205,Z3337⟩,⟨Z486,Z1438,Z2373,Z3874⟩,⟨(R (R Z666 u69 69) u79 79),Z1635,Z2646,Z3998⟩,⟨Z921,(R u101 Z1941 101),(R u121 Z3138 121),Z4122⟩⟩,⟨⟨(R Z190 u100 100),(R u121 (R u91 Z1274 91) 121),Z2261,Z3491⟩,⟨Z506,Z1511,Z2394,Z3903⟩,⟨(R u15 Z736 15),(R u37 (R u1 Z1672 1) 37),Z2806,(R Z4021 u20 20)⟩,⟨(R u91 Z982 91),(R u56 (R u36 Z2017 36) 56),Z3204,(R Z4149 u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1076,(R u121 Z2102 121),Z3258⟩,⟨Z404,(R u91 Z1375 91),Z2335,Z3665⟩,⟨(R u91 Z558 91),Z1544,(R Z2459 u64 64),Z3935⟩,⟨Z793,(R Z1813 u100 100),(R u121 Z2941 121),Z4068⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1157 85),(R Z2168 u122 122),(R Z3314 u120 120)⟩,⟨Z463,(R u91 Z1426 91),Z2358,Z3759⟩,⟨Z612,(R u91 Z1586 91),(R u114 Z2586 114),(R Z3981 u20 20)⟩,⟨(R Z827 u79 79),(R u101 (R Z1904 u69 69) 101),(R (R Z3099 u116 116) u122 122),(R Z4090 u51 51)⟩⟩,⟨⟨Z141,Z1219,Z2217,Z3401⟩,⟨Z492,(R u21 Z1461 21),Z2377,Z3879⟩,⟨Z678,Z1646,(R u101 (R u85 Z2736 85) 101),(R Z4004 u51 51)⟩,⟨(R u114 Z925 114),(R u37 Z1962 37),Z3155,Z4127⟩⟩,⟨⟨Z287,(R (R Z1310 u28 28) u58 58),(R Z2270 u100 100),Z3524⟩,⟨Z510,Z1516,(R u15 Z2400 15),(R Z3911 u51 51)⟩,⟨(R u15 Z748 15),(R u101 (R u65 Z1703 65) 101),Z2850,(R (R Z4027 u20 20) u51 51)⟩,⟨Z1036,(R u36 Z2029 36),(R Z3209 u122 122),(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1104 85),Z2117,Z3262⟩,⟨(R u65 Z434 65),(R u91 Z1384 91),Z2341,Z3707⟩,⟨(R Z586 u28 28),Z1548,Z2465,Z3941⟩,⟨Z797,(R u36 Z1831 36),(R (R u121 Z2945 121) u122 122),Z4073⟩⟩,⟨⟨Z88,(R u85 Z1167 85),(R (R Z2193 u44 44) u59 59),Z3318⟩,⟨Z472,(R u91 Z1430 91),Z2365,Z3764⟩,⟨Z616,(R Z1603 u79 79),(R (R u114 Z2592 114) u122 122),Z3987⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1932 101),(R (R Z3104 u116 116) u122 122),Z4100⟩⟩,⟨⟨Z172,(R Z1231 u120 120),Z2221,Z3434⟩,⟨Z498,(R u85 Z1482 85),Z2385,Z3883⟩,⟨Z698,Z1653,Z2753,(R Z4012 u60 60)⟩,⟨Z930,(R u101 Z1986 101),(R (R Z3181 u58 58) u64 64),Z4132⟩⟩,⟨⟨Z291,(R (R Z1314 u28 28) u58 58),(R u101 Z2304 101),Z3566⟩,⟨Z516,Z1529,Z2411,Z3920⟩,⟨(R u15 Z781 15),(R u36 Z1727 36),(R u56 Z2862 56),(R Z4032 u20 20)⟩,⟨(R Z1040 u116 116),Z2052,(R (R Z3233 u59 59) u64 64),Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1109 85),(R (R Z2141 u44 44) u58 58),Z3294⟩,⟨(R u65 Z443 65),(R u91 Z1391 91),Z2345,Z3715⟩,⟨(R (R Z591 u28 28) u44 44),(R u15 Z1561 15),Z2473,Z3946⟩,⟨Z817,(R u101 Z1889 101),(R u121 (R u91 Z3029 91) 121),Z4078⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1171 85),Z2198,Z3327⟩,⟨Z476,Z1434,Z2369,Z3854⟩,⟨Z651,(R Z1630 u64 64),(R Z2641 u116 116),Z3992⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1936 101),(R u57 Z3117 57),Z4115⟩⟩,⟨⟨Z179,(R u57 Z1245 57),Z2253,Z3452⟩,⟨Z502,Z1496,(R u15 Z2389 15),Z3896⟩,⟨Z721,Z1657,(R u114 Z2797 114),Z4016⟩,⟨(R u91 Z971 91),(R u101 Z1998 101),Z3192,(R Z4138 u60 60)⟩⟩,⟨⟨Z332,(R Z1337 u122 122),(R u101 Z2316 101),Z3614⟩,⟨(R u15 Z525 15),Z1536,Z2420,Z3925⟩,⟨(R u15 Z785 15),(R u114 Z1758 114),(R u57 Z2928 57),Z4040⟩,⟨(R u85 Z1060 85),(R u57 Z2067 57),Z3241,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1066 85),(R u121 Z2093 121),Z3251⟩,⟨Z401,(R u91 Z1369 91),Z2330,Z3620⟩,⟨Z547,Z1541,(R (R Z2456 u44 44) u64 64),Z3931⟩,⟨Z790,Z1808,(R u121 Z2938 121),Z4048⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1132 21),(R Z2164 u122 122),Z3303⟩,⟨Z455,(R u91 Z1423 91),Z2351,Z3742⟩,⟨Z606,(R u91 Z1580 91),Z2484,(R Z3958 u60 60)⟩,⟨Z822,(R u101 Z1895 101),(R u121 (R u91 Z3040 91) 121),Z4085⟩⟩,⟨⟨(R u65 Z129 65),Z1213,Z2207,Z3339⟩,⟨Z488,Z1439,Z2374,Z3875⟩,⟨(R (R Z668 u69 69) u79 79),Z1636,(R u37 (R u21 Z2710 21) 37),Z3999⟩,⟨(R u114 Z922 114),Z1957,(R u121 Z3143 121),Z4123⟩⟩,⟨⟨(R Z191 u100 100),(R u121 (R u91 Z1277 91) 121),Z2262,Z3495⟩,⟨Z507,Z1512,(R u15 Z2395 15),Z3905⟩,⟨(R u15 Z737 15),(R u37 (R u1 Z1677 1) 37),(R u56 Z2814 56),(R Z4023 u20 20)⟩,⟨Z985,(R u56 Z2019 56),(R Z3205 u122 122),(R (R Z4151 u51 51) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1077 21),(R u121 Z2106 121),Z3259⟩,⟨Z405,(R u91 Z1378 91),Z2336,Z3668⟩,⟨(R Z560 u79 79),Z1545,(R (R Z2460 u44 44) u64 64),(R Z3937 u60 60)⟩,⟨Z794,(R Z1814 u100 100),(R u121 Z2942 121),Z4069⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1158 85),(R Z2169 u122 122),(R Z3315 u120 120)⟩,⟨Z465,(R u91 Z1427 91),Z2359,Z3760⟩,⟨Z613,Z1588,(R (R (R u114 Z2588 114) u116 116) u122 122),(R Z3982 u20 20)⟩,⟨Z830,(R u37 Z1907 37),(R (R Z3100 u116 116) u122 122),Z4092⟩⟩,⟨⟨(R u36 Z150 36),Z1220,Z2218,Z3412⟩,⟨Z495,(R u85 Z1475 85),Z2379,Z3880⟩,⟨Z692,Z1647,(R u101 (R u85 Z2742 85) 101),Z4006⟩,⟨(R u114 Z927 114),(R u37 Z1971 37),Z3158,Z4128⟩⟩,⟨⟨Z288,(R (R Z1311 u28 28) u58 58),(R Z2271 u100 100),Z3525⟩,⟨Z511,Z1518,(R u15 Z2401 15),(R Z3915 u60 60)⟩,⟨(R u15 Z749 15),(R u101 (R u65 Z1704 65) 101),Z2851,(R Z4028 u20 20)⟩,⟨(R Z1037 u116 116),(R u56 (R u36 Z2030 36) 56),(R Z3210 u122 122),(R Z4157 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1106 85),Z2135,Z3263⟩,⟨(R u65 Z437 65),(R u91 Z1388 91),Z2342,Z3708⟩,⟨(R Z587 u44 44),Z1553,Z2466,Z3942⟩,⟨Z814,(R u52 (R u36 Z1834 36) 52),(R u121 Z3026 121),Z4074⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1168 85),(R (R Z2194 u44 44) u59 59),Z3321⟩,⟨Z473,Z1431,Z2366,Z3832⟩,⟨Z617,Z1606,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3988⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1933 101),Z3105,Z4101⟩⟩,⟨⟨Z173,(R Z1232 u120 120),Z2222,Z3437⟩,⟨Z499,(R u85 Z1488 85),(R u15 Z2386 15),Z3885⟩,⟨Z700,Z1654,(R u56 Z2767 56),Z4013⟩,⟨(R u91 Z967 91),(R u101 Z1987 101),(R (R Z3184 u58 58) u64 64),(R Z4134 u51 51)⟩⟩,⟨⟨Z293,Z1325,(R u101 Z2310 101),Z3569⟩,⟨(R u15 Z517 15),Z1530,Z2413,Z3921⟩,⟨(R u15 Z782 15),(R u114 Z1755 114),(R (R u56 Z2883 56) u64 64),(R Z4033 u20 20)⟩,⟨(R Z1041 u116 116),(R (R Z2058 u100 100) u120 120),(R (R Z3234 u59 59) u64 64),(R Z4165 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1111 85),(R (R Z2143 u44 44) u58 58),Z3296⟩,⟨(R u65 Z446 65),(R u91 Z1392 91),Z2346,Z3716⟩,⟨Z595,Z1562,Z2474,Z3948⟩,⟨Z818,(R u101 Z1890 101),(R u121 Z3036 121),Z4081⟩⟩,⟨⟨(R u65 Z117 65),Z1182,Z2200,Z3328⟩,⟨Z478,Z1435,Z2370,Z3861⟩,⟨Z654,(R (R Z1631 u28 28) u64 64),(R Z2642 u116 116),Z3995⟩,⟨Z883,(R u101 Z1937 101),(R u57 Z3118 57),(R Z4117 u51 51)⟩⟩,⟨⟨Z181,(R u121 (R u91 Z1265 91) 121),Z2255,Z3456⟩,⟨Z503,Z1500,Z2390,Z3898⟩,⟨Z722,Z1658,(R u114 Z2798 114),(R Z4017 u20 20)⟩,⟨Z972,(R u101 Z1999 101),Z3193,Z4139⟩⟩,⟨⟨Z333,(R Z1338 u122 122),(R u101 Z2320 101),Z3615⟩,⟨(R u15 Z530 15),Z1537,Z2425,Z3926⟩,⟨(R u15 Z786 15),(R Z1760 u100 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4041⟩,⟨(R u85 Z1061 85),(R u57 Z2070 57),Z3242,(R u85 Z1061 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1069 85),(R u121 Z2096 121),Z3252⟩,⟨Z402,(R u91 Z1370 91),Z2332,Z3654⟩,⟨(R u91 Z548 91),Z1542,(R Z2457 u44 44),(R Z3933 u51 51)⟩,⟨Z791,Z1810,(R u121 Z2939 121),Z4049⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1144 21),(R Z2166 u122 122),Z3306⟩,⟨Z459,(R u91 Z1424 91),Z2354,Z3756⟩,⟨Z610,Z1583,Z2487,Z3959⟩,⟨Z823,(R u101 Z1896 101),(R u121 (R u91 Z3041 91) 121),Z4086⟩⟩,⟨⟨(R u65 Z130 65),Z1214,Z2211,Z3341⟩,⟨Z489,Z1440,Z2375,Z3876⟩,⟨(R (R Z670 u69 69) u79 79),Z1642,(R u37 (R u21 Z2716 21) 37),Z4000⟩,⟨Z923,Z1958,(R u121 Z3144 121),Z4124⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1280 121),Z2265,Z3517⟩,⟨Z508,Z1513,(R u15 Z2398 15),Z3907⟩,⟨(R u15 Z743 15),(R u101 (R u65 Z1692 65) 101),(R u56 Z2815 56),(R Z4024 u20 20)⟩,⟨Z1017,(R u56 Z2025 56),(R Z3206 u122 122),(R Z4152 u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1086 21),(R u121 Z2109 121),Z3260⟩,⟨(R u1 Z408 1),(R u91 Z1379 91),Z2339,Z3670⟩,⟨Z565,Z1546,(R (R Z2461 u44 44) u64 64),Z3938⟩,⟨Z795,(R Z1815 u100 100),(R u121 Z2943 121),Z4070⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1159 85),Z2170,(R Z3316 u120 120)⟩,⟨Z469,(R u91 Z1428 91),Z2361,Z3762⟩,⟨Z614,(R u91 Z1592 91),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3983⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1913 37),(R Z3101 u122 122),(R Z4097 u60 60)⟩⟩,⟨⟨(R u36 Z156 36),Z1222,Z2219,Z3432⟩,⟨Z496,(R u85 Z1478 85),Z2382,Z3881⟩,⟨Z694,Z1648,(R u101 (R u85 Z2745 85) 101),Z4008⟩,⟨(R u114 Z928 114),(R u37 Z1974 37),(R (R Z3179 u58 58) u64 64),(R Z4130 u60 60)⟩⟩,⟨⟨Z289,(R (R Z1312 u28 28) u58 58),(R Z2273 u100 100),Z3563⟩,⟨Z512,Z1519,(R u15 Z2402 15),Z3917⟩,⟨Z777,Z1712,(R Z2855 u120 120),(R Z4029 u20 20)⟩,⟨(R Z1038 u116 116),(R u56 Z2031 56),Z3211,Z4158⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1107 85),(R (R Z2138 u44 44) u58 58),Z3291⟩,⟨(R u65 Z440 65),(R u91 Z1389 91),Z2343,Z3710⟩,⟨(R (R Z588 u28 28) u44 44),(R u15 Z1556 15),Z2468,(R Z3943 u20 20)⟩,⟨Z815,(R (R u36 Z1840 36) u44 44),(R u121 Z3027 121),(R Z4076 u60 60)⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1169 85),(R (R Z2195 u44 44) u59 59),Z3322⟩,⟨Z474,Z1432,Z2367,Z3833⟩,⟨(R u15 Z619 15),(R (R Z1628 u28 28) u64 64),Z2636,Z3990⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1934 101),(R u57 Z3106 57),Z4102⟩⟩,⟨⟨Z175,Z1235,Z2250,Z3439⟩,⟨Z500,(R u85 Z1490 85),Z2387,Z3886⟩,⟨Z718,Z1655,(R u56 Z2768 56),Z4014⟩,⟨Z969,(R u101 Z1995 101),Z3186,Z4135⟩⟩,⟨⟨(R Z296 u69 69),Z1328,(R u101 Z2311 101),Z3570⟩,⟨(R u15 Z519 15),Z1532,Z2414,(R Z3922 u20 20)⟩,⟨(R u15 Z783 15),Z1756,(R u57 Z2924 57),Z4035⟩,⟨(R u21 Z1044 21),(R (R Z2060 u100 100) u120 120),(R (R Z3236 u59 59) u64 64),(R Z4166 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1112 85),Z2145,Z3297⟩,⟨(R u65 Z447 65),(R u91 Z1393 91),Z2347,Z3719⟩,⟨Z598,(R u15 Z1563 15),Z2479,Z3950⟩,⟨Z819,(R u101 Z1891 101),(R u121 Z3037 121),Z4082⟩⟩,⟨⟨(R u65 Z118 65),(R u56 Z1191 56),Z2201,Z3331⟩,⟨Z479,Z1436,Z2371,Z3866⟩,⟨Z663,(R (R Z1632 u28 28) u64 64),(R Z2644 u116 116),Z3996⟩,⟨(R (R Z906 u20 20) u50 50),(R u101 Z1938 101),(R u121 Z3132 121),Z4118⟩⟩,⟨⟨Z184,(R u121 Z1268 121),Z2256,Z3460⟩,⟨Z504,Z1501,(R u15 Z2391 15),Z3899⟩,⟨Z723,Z1659,Z2799,(R Z4019 u20 20)⟩,⟨(R u91 Z979 91),(R u101 Z2000 101),Z3198,Z4140⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R Z1339 u122 122),(R u101 Z2322 101),Z3616⟩,⟨(R u91 Z541 91),Z1538,(R Z2432 u79 79),Z3927⟩,⟨(R u15 Z787 15),Z1765,(R u121 Z2935 121),(R Z4043 u51 51)⟩,⟨(R u85 Z1062 85),(R u57 Z2074 57),Z3245,(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 (R Z1075 u69 69) 85),(R u121 Z2100 121),Z3257⟩,⟨Z403,(R u91 Z1372 91),Z2333,Z3661⟩,⟨(R u91 Z554 91),Z1543,(R (R Z2458 u44 44) u64 64),Z3934⟩,⟨Z792,Z1811,(R u121 Z2940 121),Z4066⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1156 85),(R Z2167 u122 122),Z3309⟩,⟨Z462,(R u91 Z1425 91),Z2356,Z3758⟩,⟨Z611,(R u91 Z1584 91),(R u121 (R u114 Z2516 114) 121),Z3960⟩,⟨(R Z825 u79 79),(R u101 Z1898 101),Z3097,(R Z4089 u51 51)⟩⟩,⟨⟨Z139,Z1216,Z2214,Z3378⟩,⟨Z491,Z1446,Z2376,Z3878⟩,⟨Z671,Z1644,(R u37 (R u21 Z2720 21) 37),(R Z4003 u51 51)⟩,⟨(R u114 Z924 114),(R u37 Z1961 37),(R u121 Z3150 121),(R Z4126 u51 51)⟩⟩,⟨⟨Z284,Z1288,Z2268,Z3521⟩,⟨Z509,Z1515,Z2399,Z3909⟩,⟨(R u15 Z747 15),(R u101 (R u65 Z1698 65) 101),Z2849,(R Z4025 u20 20)⟩,⟨Z1032,(R u56 (R u36 Z2028 36) 56),(R Z3207 u122 122),(R Z4153 u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1103 85),Z2112,Z3261⟩,⟨Z429,(R u91 Z1381 91),Z2340,Z3680⟩,⟨Z566,Z1547,Z2462,Z3939⟩,⟨Z796,(R u52 (R u36 Z1821 36) 52),(R u121 Z2944 121),(R Z4072 u51 51)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1166 85),(R (R Z2191 u44 44) u59 59),Z3317⟩,⟨Z471,(R u91 Z1429 91),Z2362,Z3763⟩,⟨Z615,(R u91 Z1597 91),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3984⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1915 37),(R (R Z3102 u116 116) u122 122),(R Z4098 u60 60)⟩⟩,⟨⟨(R u36 Z159 36),(R Z1230 u120 120),Z2220,Z3433⟩,⟨Z497,(R u85 Z1481 85),Z2383,Z3882⟩,⟨Z697,Z1652,(R u101 (R u85 Z2746 85) 101),(R Z4011 u60 60)⟩,⟨(R u114 Z929 114),Z1983,(R (R Z3180 u58 58) u64 64),Z4131⟩⟩,⟨⟨Z290,(R Z1313 u58 58),(R Z2274 u100 100),Z3564⟩,⟨(R u15 Z513 15),Z1527,Z2409,Z3918⟩,⟨(R u15 Z780 15),(R u36 Z1723 36),(R Z2856 u120 120),(R (R Z4031 u20 20) u60 60)⟩,⟨(R Z1039 u116 116),Z2046,(R (R Z3232 u59 59) u64 64),Z4160⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1108 85),(R (R Z2140 u44 44) u58 58),Z3293⟩,⟨(R u65 Z441 65),(R u91 Z1390 91),Z2344,Z3713⟩,⟨(R (R Z590 u28 28) u44 44),Z1557,Z2471,Z3944⟩,⟨Z816,(R u37 (R Z1888 u5 5) 37),(R u121 Z3028 121),Z4077⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1170 85),Z2197,Z3325⟩,⟨Z475,Z1433,Z2368,Z3835⟩,⟨(R Z643 u5 5),(R (R Z1629 u28 28) u64 64),Z2639,Z3991⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1935 101),(R u57 Z3111 57),Z4114⟩⟩,⟨⟨Z178,(R u57 Z1242 57),Z2252,Z3449⟩,⟨Z501,(R u85 Z1493 85),Z2388,Z3895⟩,⟨Z719,Z1656,(R u114 Z2796 114),Z4015⟩,⟨(R u91 Z970 91),(R u101 Z1996 101),Z3187,Z4136⟩⟩,⟨⟨(R Z298 u69 69),(R Z1336 u122 122),(R u101 Z2313 101),Z3613⟩,⟨Z521,Z1533,Z2416,Z3923⟩,⟨(R u15 Z784 15),(R u114 Z1757 114),(R u57 Z2925 57),Z4039⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2064,Z3239,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1128,Z2152,Z3300⟩,⟨(R u65 Z449 65),(R u91 Z1421 91),Z2348,Z3722⟩,⟨Z600,(R u15 Z1569 15),Z2480,Z3952⟩,⟨Z820,(R u101 Z1892 101),(R u121 (R u91 Z3038 91) 121),Z4083⟩⟩,⟨⟨(R u65 Z126 65),(R u56 Z1197 56),Z2203,Z3333⟩,⟨Z481,Z1437,Z2372,Z3873⟩,⟨(R (R Z665 u69 69) u79 79),Z1634,(R Z2645 u116 116),Z3997⟩,⟨Z920,(R u101 Z1939 101),(R u121 Z3137 121),(R Z4121 u60 60)⟩⟩,⟨⟨(R Z189 u100 100),(R u121 Z1271 121),Z2259,Z3488⟩,⟨Z505,Z1507,(R u15 Z2392 15),(R Z3900 u20 20)⟩,⟨(R u15 Z730 15),(R u37 (R u1 Z1666 1) 37),(R Z2803 u120 120),(R Z4020 u20 20)⟩,⟨(R u91 Z980 91),(R u36 Z2016 36),Z3199,(R Z4148 u51 51)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z1340 u122 122),Z2325,Z3618⟩,⟨Z542,Z1539,(R Z2434 u79 79),Z3929⟩,⟨Z788,(R u36 Z1770 36),(R u121 Z2936 121),Z4044⟩,⟨(R u85 Z1064 85),(R u57 Z2076 57),Z3246,(R u85 Z1064 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
