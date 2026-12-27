import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2733671 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449468967) (lf 16846135515) (lf 3244399)) (node (lf 97317584773257) (lf 101717107875993) (lf 1892455) (lf 105564391079976)) (node (lf 10268893321) (lf 140200686117039) (lf 17114833147) (lf 10268893321)) (node (lf 810742502202318980) (lf 5436448837) (lf 3473689) (lf 810742502202318980))) (node (node (lf 7231862348606289805445) (lf 35737416572945) (lf 14832738461) (lf 3441023)) (node (lf 15944596496389) (lf 16845889723) (lf 7047274597) (lf 123157516910646)) (node (lf 8117414157133615939724) (lf 175926223028272) (lf 1139548160517701820) (lf 8117414157133615939724)) (node (lf 127005875314855) (lf 16040730831) (lf 3309867) (lf 127005875314855))) (node (node (lf 22541666164741) (lf 1482805) (lf 140202833862875) (lf 117657945423896)) (node (lf 30238247673875) (lf 139100906021045) (lf 130307497500845) (lf 1753174)) (node (lf 8191210140077751713934) (lf 1613893) (lf 141304359002361) (lf 8191210140077751713934)) (node (lf 128104447385737) (lf 123159329734800) (lf 3522881) (lf 128104447385737))) (node (node (lf 86321394720901) (lf 105015777091751) (lf 193520556818512) (lf 136349911810076)) (node (lf 118208171532435) (lf 35738356244511) (lf 1859795) (lf 138553901154406)) (node (lf 8264866511433774596240) (lf 127007486173319) (lf 3227907) (lf 8264866511433774596240)) (node (lf 3288702989) (lf 1540282755446259734) (lf 3424599) (lf 3288702989)))) (node (node (node (lf 1204359) (lf 16040468655) (lf 1810525) (lf 3252619)) (node (lf 7674638256168252850316) (lf 136902151184565) (lf 1612345848116068390) (lf 1376296)) (node (lf 120407194837147) (lf 140200551866527) (lf 17114816699) (lf 120407194837147)) (node (lf 56628003282983) (lf 15906480325) (lf 3490079) (lf 56628003282983))) (node (node (lf 10134560903) (lf 106114751783057) (lf 1826911) (lf 86871082516496)) (node (lf 86321931657363) (lf 1548349) (lf 8121032805) (lf 136351656640566)) (node (lf 10551960982613777367054) (lf 141300197744801) (lf 210015244632126) (lf 10551960982613777367054)) (node (lf 127005875298439) (lf 13893165199) (lf 3391797) (lf 127005875298439))) (node (node (lf 1677860873) (lf 103916265447573) (lf 140202833862815) (lf 1245208)) (node (lf 30238247673863) (lf 139101174472885) (lf 69826438291535) (lf 125359358771296)) (node (lf 123705863954589) (lf 15369609413) (lf 141304358969537) (lf 123705863954589)) (node (lf 8560081976655523119240) (lf 14698602707) (lf 3342661) (lf 8560081976655523119240))) (node (node (lf 112711552966797) (lf 855785096552530086) (lf 9445746397716005126304) (lf 98966650126366)) (node (lf 118209782145159) (lf 69823350956087) (lf 1024121) (lf 138555109113976)) (node (lf 24741763391493) (lf 7047094281) (lf 3326211) (lf 24741763391493)) (node (lf 15906250925) (lf 122609976533143) (lf 3277149) (lf 15906250925)))) (node (node (node (lf 9463472261) (lf 12819226767) (lf 53332555702301) (lf 3506553)) (node (lf 1812111379) (lf 136902151184553) (lf 131407143297191) (lf 105565196386356)) (node (lf 981886983818403986) (lf 140200551768223) (lf 139105067180253) (lf 981886983818403986)) (node (lf 56628540137479) (lf 1695823) (lf 3309863) (lf 56628540137479))) (node (node (lf 13355901063) (lf 106114751733905) (lf 69825498701911) (lf 126453501706256)) (node (lf 12147925139) (lf 35738221977645) (lf 128108608659625) (lf 123158187999296)) (node (lf 122606352326807) (lf 141300197728417) (lf 141304358756543) (lf 122606352326807)) (node (lf 1384489) (lf 1712209) (lf 3473719) (lf 1384489))) (node (node (lf 92918464454791) (lf 846776247694688404) (lf 140202699579599) (lf 92369446043676)) (node (lf 47830836371463) (lf 103915996946589) (lf 140203773452463) (lf 138553498501216)) (node (lf 106113677910161) (lf 1630279) (lf 141303956119745) (lf 106113677910161)) (node (lf 163831125229612) (lf 1810629) (lf 3490121) (lf 163831125229612))) (node (node (lf 87420906365063) (lf 855784546461073558) (lf 130307497681093) (lf 123155906297886)) (node (lf 1253401) (lf 69823216672799) (lf 1024053) (lf 1253401)) (node (lf 99517413531813) (lf 1477237857751449608) (lf 3514795) (lf 99517413531813)) (node (lf 12684992653) (lf 1761433) (lf 3408225) (lf 12684992653)))) (node (node (node (lf 11074117765) (lf 1450033) (lf 14832853149) (lf 3391869)) (node (lf 7748434236364146507923) (lf 12685107355) (lf 1071984270166769830) (lf 126455917625396)) (node (lf 10478164998020038557708) (lf 9371810785588751483038) (lf 141304224522429) (lf 10478164998020038557708)) (node (lf 100617059377319) (lf 7449731143) (lf 3522857) (lf 100617059377319))) (node (node (lf 13745036271623) (lf 12148170899) (lf 69825364451415) (lf 92369177608216)) (node (lf 99516339626117) (lf 106115557187765) (lf 128108541542568) (lf 138551351017536)) (node (lf 8191075032088930599054) (lf 9445602264933595545760) (lf 1153061709118554302) (lf 8191075032088930599054)) (node (lf 10920940892388331913224) (lf 12396644407632502292496) (lf 3375425) (lf 10920940892388331913224))) (node (node (lf 92919001325701) (lf 170428463505430) (lf 9371954918371161194702) (lf 117658213859356)) (node (lf 87421443301511) (lf 7084401006900703232156) (lf 139654017433774) (lf 136354743648356)) (node (lf 106113677893785) (lf 6912794631) (lf 1157563659344150720) (lf 106113677893785)) (node (lf 12483674284) (lf 1761367) (lf 3293515) (lf 12483674284))) (node (node (lf 96217938911367) (lf 136901614297269) (lf 1062977070778040516) (lf 138549069316126)) (node (lf 1261021641035644936) (lf 106115691372719) (lf 17249018089) (lf 1261021641035644936)) (node (lf 125906229469349) (lf 1794253) (lf 3277077) (lf 125906229469349)) (node (lf 1433647) (lf 136354475983000) (lf 3539297) (lf 1433647))))) (node (node (node (node (lf 141838207991812) (lf 7449600047) (lf 14967070875) (lf 3285391)) (node (lf 6493974569610265067656) (lf 136901614297257) (lf 61029808136231) (lf 117659019165736)) (node (lf 6789122479188201341064) (lf 140200686117023) (lf 16980599003) (lf 6789122479188201341064)) (node (lf 1026915284316102788) (lf 6241787981) (lf 3490073) (lf 1026915284316102788))) (node (node (lf 1006706695) (lf 11215841098488869093392) (lf 16980353181) (lf 3506559)) (node (lf 29139004497941) (lf 12550824091) (lf 8121032807) (lf 125356540198966)) (node (lf 8117414155484147122316) (lf 175926223011888) (lf 1153060608667254972) (lf 8117414155484147122316)) (node (lf 127004935774343) (lf 14027448463) (lf 3326251) (lf 127004935774343))) (node (node (lf 1677795333) (lf 33538661720085) (lf 140202833862871) (lf 123155503644696)) (node (lf 47830433718291) (lf 139100906021021) (lf 130307430383788) (lf 136353804124246)) (node (lf 88521357631641) (lf 6778626117) (lf 141304359002337) (lf 88521357631641)) (node (lf 128105521160329) (lf 1761491) (lf 3547567) (lf 128105521160329))) (node (node (lf 95117487743109) (lf 105015777091735) (lf 193520556802128) (lf 138548935098396)) (node (lf 118209782145171) (lf 69823350956091) (lf 1859763) (lf 2031736)) (node (lf 8265006124671624773784) (lf 127008023044231) (lf 3252619) (lf 8265006124671624773784)) (node (lf 7315267629) (lf 1540282755446259734) (lf 3473751) (lf 7315267629)))) (node (node (node (lf 9798992004) (lf 12819226791) (lf 68725987057755) (lf 3375481)) (node (lf 7674638256168252850312) (lf 101716973658265) (lf 13208364209916567142438) (lf 138549740404776)) (node (lf 102815008776339) (lf 105015642808479) (lf 1144052860663316666) (lf 102815008776339)) (node (lf 56628540153895) (lf 13758931085) (lf 3522847) (lf 56628540153895))) (node (node (lf 11208302727) (lf 106114751766697) (lf 53332690034775) (lf 92368640737296)) (node (lf 99516071190675) (lf 35738222026805) (lf 7047258153) (lf 138550679928886)) (node (lf 88521357615247) (lf 106115557171377) (lf 210015244501054) (lf 88521357615247)) (node (lf 819750800968704134) (lf 16040845519) (lf 3506485) (lf 819750800968704134))) (node (node (lf 2751602697) (lf 846777897163571364) (lf 140202699612375) (lf 138548666662936)) (node (lf 47830433718279) (lf 106115557073053) (lf 69826438291503) (lf 126458870415456)) (node (lf 88521357598865) (lf 13758931077) (lf 141304224751841) (lf 88521357598865)) (node (lf 8560118005452542083208) (lf 14430134419) (lf 3375433) (lf 8560118005452542083208))) (node (node (lf 918828891648401540) (lf 855785096552530070) (lf 15504023779) (lf 100066161770526)) (node (lf 7895918115861830975622) (lf 69823350956079) (lf 991333) (lf 139654620758136)) (node (lf 55528357437477) (lf 1477237857751449668) (lf 3350935) (lf 55528357437477)) (node (lf 12684992677) (lf 999917328870719638) (lf 3211615) (lf 12684992677)))) (node (node (node (lf 10000343173) (lf 16040583343) (lf 68725987057693) (lf 3539321)) (node (lf 10134659219) (lf 9150449853405433495704) (lf 1071984270166999238) (lf 117659824472116)) (node (lf 981886983952621714) (lf 7084410014100092207262) (lf 139105067180221) (lf 981886983952621714)) (node (lf 10846928735012546469894) (lf 5436465223) (lf 3424553) (lf 10846928735012546469894))) (node (node (lf 13356032135) (lf 864788446912544912) (lf 53332690001951) (lf 1179664)) (node (lf 99516339658901) (lf 35738221912093) (lf 136904835915945) (lf 125357211287616)) (node (lf 105014032031895) (lf 141300197695665) (lf 140204578824415) (lf 105014032031895)) (node (lf 26940786663433) (lf 6510223439) (lf 3506487) (lf 26940786663433))) (node (node (lf 92919001325703) (lf 846777897163456660) (lf 122609976598687) (lf 98966515908636)) (node (lf 47832447049751) (lf 139100905971885) (lf 131407143362735) (lf 139653010145376)) (node (lf 123705863954577) (lf 5839118407) (lf 1157564759124410592) (lf 123705863954577)) (node (lf 1433773) (lf 1810581) (lf 3195211) (lf 1433773))) (node (node (lf 113809185431687) (lf 106115288719541) (lf 130307766132901) (lf 125354929586206)) (node (lf 13745439023113) (lf 106115691405495) (lf 827445) (lf 13745439023113)) (node (lf 95119098552453) (lf 1477237857751433224) (lf 3547567) (lf 95119098552453)) (node (lf 15906349229) (lf 2040033) (lf 3440993) (lf 15906349229)))) (node (node (node (lf 13221601413) (lf 35737416622121) (lf 139103053766813) (lf 3416479)) (node (lf 1220629) (lf 16845873339) (lf 1071983720075411622) (lf 1474612)) (node (lf 6936696433977169445004) (lf 9371810785588483047582) (lf 1153060609606910172) (lf 6936696433977169445004)) (node (lf 96218610196615) (lf 7449862223) (lf 3162411) (lf 96218610196615))) (node (node (lf 22541666164743) (lf 12550856883) (lf 69825364418639) (lf 98966247473176)) (node (lf 12147990677) (lf 106115557187741) (lf 68726792233005) (lf 139650862661696)) (node (lf 8191210140627843104918) (lf 9445602264933595480224) (lf 1153061709118423230) (lf 8191210140627843104918)) (node (lf 101716705222823) (lf 123159329751244) (lf 3408193) (lf 101716705222823))) (node (node (lf 92919001391241) (lf 170427993604118) (lf 8265145767599913156766) (lf 123155772080156)) (node (lf 100615985504407) (lf 9298023808194401632412) (lf 2056419) (lf 138553766936676)) (node (lf 106113677893777) (lf 56630687883271) (lf 3162371) (lf 106113677893777)) (node (lf 1417261) (lf 188022797295686) (lf 3342667) (lf 1417261))) (node (node (lf 113811198828687) (lf 106115288719529) (lf 1062977070778040484) (lf 139648580960286)) (node (lf 153933305790472) (lf 106115691372703) (lf 17249018041) (lf 153933305790472)) (node (lf 125905424130181) (lf 1794255) (lf 3375385) (lf 125905424130181)) (node (lf 3288719399) (lf 1794139) (lf 3359079) (lf 3288719399))))) (node (node (node (node (lf 1106053) (lf 11879702695) (lf 16846119067) (lf 3342703)) (node (lf 7674566190327676371080) (lf 106115288703145) (lf 1612349146718330950) (lf 125355600674856)) (node (lf 87421711769747) (lf 105015911309471) (lf 16980598971) (lf 87421711769747)) (node (lf 1026919682631049348) (lf 6241755205) (lf 3522841) (lf 1026919682631049348))) (node (node (lf 2617319431) (lf 106114751783081) (lf 139103053652125) (lf 3539327)) (node (lf 29138736029701) (lf 16845856923) (lf 66527500754985) (lf 126456051843126)) (node (lf 8117414157133615890572) (lf 106115691421873) (lf 2089087) (lf 8117414157133615890572)) (node (lf 127005875364007) (lf 14966972615) (lf 3178801) (lf 127005875364007))) (node (node (lf 2751537157) (lf 1387141674136010772) (lf 140202833862863) (lf 125354526933016)) (node (lf 30238650343447) (lf 106115557138605) (lf 138554371571884) (lf 138552827412566)) (node (lf 88521357631633) (lf 6778560517) (lf 141304359002305) (lf 88521357631633)) (node (lf 6789194545579406164104) (lf 1794259) (lf 3178821) (lf 6789194545579406164104))) (node (node (lf 95118293082253) (lf 101717107859607) (lf 17248821471) (lf 139648446742556)) (node (lf 100615985488007) (lf 35738356211759) (lf 1728691) (lf 2064508)) (node (lf 1351717) (lf 117661570228358) (lf 3260675) (lf 1351717)) (node (lf 11879686309) (lf 14967038151) (lf 3490135) (lf 11879686309)))) (node (node (node (lf 1409359877) (lf 11745419407) (lf 53332555816989) (lf 3424633)) (node (lf 7674638256168252833928) (lf 136901614280873) (lf 128108608413863) (lf 139649252048936)) (node (lf 120407194820755) (lf 140200551833775) (lf 2072701) (lf 120407194820755)) (node (lf 56627600613383) (lf 15906611405) (lf 3211559) (lf 56627600613383))) (node (node (lf 13355786375) (lf 97318390276241) (lf 69825498701915) (lf 98965710602256)) (node (lf 99516339626131) (lf 35738222026781) (lf 8121032745) (lf 139650191573046)) (node (lf 105014166282395) (lf 106115557105825) (lf 1720444884026638398) (lf 105014166282395)) (node (lf 1035923583082487942) (lf 16040714383) (lf 3359031) (lf 1035923583082487942))) (node (node (lf 2751668233) (lf 846777897163571348) (lf 122610245099679) (lf 139648178307096)) (node (lf 47832447000599) (lf 139101174472877) (lf 1648378493358686254) (lf 1835104)) (node (lf 106113677910169) (lf 15369543813) (lf 141304224751809) (lf 106113677910169)) (node (lf 8560118009301034123400) (lf 1810643) (lf 3424585) (lf 8560118009301034123400))) (node (node (lf 918828892453707908) (lf 828762948696850582) (lf 15436906723) (lf 105563719991326)) (node (lf 7896026202252887867526) (lf 69823350956063) (lf 991285) (lf 139654889193596)) (node (lf 29139809902597) (lf 1477224662940811272) (lf 3449251) (lf 29139809902597)) (node (lf 11611185293) (lf 1843415) (lf 3318163) (lf 11611185293)))) (node (node (node (lf 11074084997) (lf 16040452239) (lf 12839492372788972978204) (lf 3187075)) (node (lf 14161191059) (lf 1531963) (lf 1071984270166999206) (lf 123157382692916)) (node (lf 1286173) (lf 9371810785588751548590) (lf 141304224653533) (lf 1286173)) (node (lf 10847144907794660253702) (lf 7449747535) (lf 3457321) (lf 10847144907794660253702))) (node (node (lf 7305658333200028598407) (lf 12282405043) (lf 69825498701903) (lf 136349106503696)) (node (lf 10537345173) (lf 68723839311917) (lf 136904835899561) (lf 1572928)) (node (lf 105014031999119) (lf 7121298999747529801888) (lf 140204578824383) (lf 105014031999119)) (node (lf 10920940888539839889416) (lf 6510223437) (lf 3522871) (lf 10920940888539839889416))) (node (node (lf 84122371432581) (lf 1499191) (lf 140202699579551) (lf 100066027552796)) (node (lf 87421443301523) (lf 139100905971869) (lf 140203773255855) (lf 126459138850916)) (node (lf 123708011454623) (lf 6912925767) (lf 1157564759124213952) (lf 123708011454623)) (node (lf 1532077) (lf 1613973) (lf 3244363) (lf 1532077))) (node (node (lf 96217938927759) (lf 101717107974313) (lf 128108474179749) (lf 1294366)) (node (lf 1261021641035644936) (lf 106115691405471) (lf 2039929) (lf 1261021641035644936)) (node (lf 125905692598437) (lf 181425459019852) (lf 3383707) (lf 125905692598437)) (node (lf 15906218125) (lf 1843353) (lf 3490145) (lf 15906218125)))) (node (node (node (lf 11074183301) (lf 35737416605737) (lf 16980386013) (lf 3359103)) (node (lf 15944596496403) (lf 12819325107) (lf 1908841) (lf 139650057355316)) (node (lf 8117288054694580748428) (lf 1581121) (lf 1153060609606910140) (lf 8117288054694580748428)) (node (lf 127005338443943) (lf 14027448519) (lf 3195179) (lf 127005338443943))) (node (node (lf 1677795335) (lf 12282388627) (lf 69825364418591) (lf 100065759117336)) (node (lf 12147925125) (lf 139101174472891) (lf 139104127590605) (lf 123159664394326)) (node (lf 8191210140627843104910) (lf 9445602264933327044768) (lf 1153061708313116862) (lf 8191210140627843104910)) (node (lf 101716168335497) (lf 114912791199888) (lf 3440961) (lf 101716168335497))) (node (node (lf 684626317392527492) (lf 1396149973036613654) (lf 1843297) (lf 125354795368476)) (node (lf 100615582834823) (lf 1564735) (lf 2056403) (lf 139653278580836)) (node (lf 106113677861009) (lf 127008023109831) (lf 3187075) (lf 106113677861009)) (node (lf 3288703013) (lf 188022797295638) (lf 3211601) (lf 3288703013))) (node (node (lf 44533509398537) (lf 106115288719513) (lf 1044961022799544484) (lf 98967321215016)) (node (lf 153933305774088) (lf 140200686117047) (lf 16712016057) (lf 153933305774088)) (node (lf 125906229502117) (lf 14631420108) (lf 3408153) (lf 125906229502117)) (node (lf 4228259887) (lf 6376104027) (lf 3457383) (lf 4228259887))))) (node (node (node (node (lf 1204357) (lf 12819243183) (lf 9224371956933029675162) (lf 3482023)) (node (lf 7674638247921714299016) (lf 106115288703129) (lf 1612349146718330918) (lf 126455112319016)) (node (lf 102815008792731) (lf 140200551866551) (lf 17114816731) (lf 102815008792731)) (node (lf 1368103) (lf 15906513101) (lf 3391773) (lf 1368103))) (node (node (lf 2617368583) (lf 97318524493969) (lf 9298167940976811278492) (lf 83572547584016)) (node (lf 10182836931262867980292) (lf 9224227824150620029082) (lf 7047274537) (lf 1490998)) (node (lf 10551960982613777399830) (lf 141300197744817) (lf 210015244632158) (lf 10551960982613777399830)) (node (lf 127005338427527) (lf 16040714439) (lf 3211569) (lf 127005338427527))) (node (node (lf 22541666230281) (lf 103916265447589) (lf 123710025097375) (lf 126454038577176)) (node (lf 47830836387863) (lf 106115557138589) (lf 1957999) (lf 139652339056726)) (node (lf 106113677910173) (lf 1459221259950268420) (lf 141304358969569) (lf 106113677910173)) (node (lf 8560118009301034123428) (lf 1728659) (lf 3227973) (lf 8560118009301034123428))) (node (node (lf 112710479126669) (lf 105015642742935) (lf 17248821409) (lf 92369580261406)) (node (lf 118208171532423) (lf 35738356211743) (lf 137454121795762) (lf 2080894)) (node (lf 29140078370853) (lf 5436399625) (lf 3293443) (lf 29140078370853)) (node (lf 12685025453) (lf 14430036119) (lf 3539287) (lf 12685025453)))) (node (node (node (lf 4630683653) (lf 16040452263) (lf 68725987057741) (lf 3449251)) (node (lf 1543675923) (lf 106115288604825) (lf 127008828350631) (lf 100067638165556)) (node (lf 981886983952629915) (lf 140200551833759) (lf 1711436585126035516) (lf 981886983952629915)) (node (lf 56628540203047) (lf 15906480269) (lf 3227943) (lf 56628540203047))) (node (node (lf 11208417415) (lf 106114751766673) (lf 53332690001999) (lf 125353990062096)) (node (lf 10537312403) (lf 68723839311931) (lf 136904835916005) (lf 117660629778496)) (node (lf 105014166282391) (lf 141300197728433) (lf 141304358887615) (lf 105014166282391)) (node (lf 1035927981531652230) (lf 8781650092566125265038) (lf 3424567) (lf 1035927981531652230))) (node (node (lf 84122371432583) (lf 828761849185206420) (lf 140202699612319) (lf 86871887822876)) (node (lf 47830836371475) (lf 139101174472861) (lf 140203773452495) (lf 136354475212896)) (node (lf 123705863954585) (lf 125358017388676) (lf 141304224555201) (lf 123705863954585)) (node (lf 8560118009301034107016) (lf 14161584277) (lf 3457353) (lf 8560118009301034107016))) (node (node (lf 9961593105863934074886) (lf 855785096552431766) (lf 1876069) (lf 117658348077086)) (node (lf 7896026205551422750854) (lf 69823216672815) (lf 1024101) (lf 7896026205551422750854)) (node (lf 55528088969221) (lf 1477237857080344584) (lf 3482023) (lf 55528088969221)) (node (lf 15906218149) (lf 2040023) (lf 3375457) (lf 15906218149)))) (node (node (node (lf 13221568645) (lf 8781505959783715618958) (lf 16980353243) (lf 3219847)) (node (lf 10403111059) (lf 12819341499) (lf 1044962122311188646) (lf 125356405981236)) (node (lf 51131384569877) (lf 9371810785588751548574) (lf 141304224653501) (lf 51131384569877)) (node (lf 10847144912193109417990) (lf 6375989319) (lf 3506473) (lf 10847144912193109417990))) (node (node (lf 1122313) (lf 12550840499) (lf 69825498701855) (lf 139647641436176)) (node (lf 12147957909) (lf 68723839311901) (lf 136355080093924) (lf 136352327729216)) (node (lf 7010483411371519295630) (lf 9445602264933595545776) (lf 1153061709118554334) (lf 7010483411371519295630)) (node (lf 10920940892388331929608) (lf 6510223377) (lf 3350935) (lf 10920940892388331929608))) (node (node (lf 92918464454789) (lf 170428463505446) (lf 140202699514015) (lf 105563585773596)) (node (lf 100615582834835) (lf 139100905906333) (lf 131407076245678) (lf 1867876)) (node (lf 88521223381137) (lf 5839052807) (lf 1157564758855778496) (lf 88521223381137)) (node (lf 1532079) (lf 120960373522580) (lf 3260747) (lf 1532079))) (node (node (lf 113810124972175) (lf 101717107974297) (lf 130307497435301) (lf 136350046027806)) (node (lf 153933305790484) (lf 140200686117051) (lf 25233924200) (lf 153933305790484)) (node (lf 99517145063557) (lf 1695949) (lf 3326223) (lf 99517145063557)) (node (lf 8707709976289488437388) (lf 2039961) (lf 3514795) (lf 8707709976289488437388)))) (node (node (node (lf 13221798021) (lf 35737416605713) (lf 16980353229) (lf 3383707)) (node (lf 29138736029715) (lf 12819325083) (lf 66527500755045) (lf 105565330604086)) (node (lf 8117414157133615939732) (lf 175926223028284) (lf 1153060609606779068) (lf 8117414157133615939732)) (node (lf 100616656707719) (lf 14966989007) (lf 3244331) (lf 100616656707719))) (node (node (lf 13745036271621) (lf 12550824083) (lf 105785658223678075989245982) (lf 105563317338136)) (node (lf 1237015) (lf 103916399665309) (lf 139104127590573) (lf 125358687682646)) (node (lf 8191210140627843072142) (lf 9445602263833815416992) (lf 1148555359906676926) (lf 8191210140627843072142)) (node (lf 101716168319113) (lf 123159329751184) (lf 3506497) (lf 101716168319113))) (node (node (lf 756688309476966532) (lf 101717107957927) (lf 193520556818524) (lf 1277980)) (node (lf 100615985488019) (lf 35738356244535) (lf 2056371) (lf 1884262)) (node (lf 123708011454609) (lf 118211393151111) (lf 3195139) (lf 123708011454609)) (node (lf 4094042157) (lf 188022327394326) (lf 3359063) (lf 4094042157))) (node (node (lf 97316510998665) (lf 136902151184567) (lf 1062975421309026468) (lf 100066832859176)) (node (lf 10805780631) (lf 106115691307167) (lf 140754200363192) (lf 10805780631)) (node (lf 125906229436549) (lf 1679437) (lf 3424537) (lf 125906229436549)) (node (lf 7449485359) (lf 14967087323) (lf 3539303) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6a377c2e7063d 0xf1422d46f186aa 0x15fc30785f28de7 0x9aa37bc45f0deb) (w 0x5dc12946f9846a 0xbc429540b98172 0xbdc18081d88df7 0x15d42ef83e085ef)) (q (w 0x10cc37ec0fb0af6 0x1c06143824c8dff 0x1222381c61f0bbd 0x15be2f1856f0bfa) (w 0x15ec382c61f0b59 0x1bea384c2590e0f 0x186c30c470b886e 0x12522f8c5f10c33))) (q (q (w 0x5c4261470d89c6 0xf3c1c4825102f2 0xa64089470f89ca 0x15ea089c11d024a) (w 0x1c4e1ee87118e06 0x1c5e024871581f6 0x17842b686210a55 0x1c6e06982588e33)) (q (w 0x187238ec5010a35 0x150438e471f8c3e 0x15342a586b08e43 0x1b442a886b88e47) (w 0xbfc0ec45518e46 0x186c2c342f585ea 0x14042a2851e85ff 0x19dc0aa86b68b0f)))) (q (q (q (w 0x150435c47238d9e 0x153435d47258a92 0x174a35dc7250dda 0x140428f46ed8c2e) (w 0x1c9e16485868e4b 0x1874394c61f0bdd 0xb4c28f472b88c2 0x1ada396c5430a02)) (q (w 0x1aec37486eb0a8a 0x17f430385e28d77 0x1cc6187826a8e5f 0xf6c394c7290bbd) (w 0x1cd60d084968e67 0x16fc2fac5f70be9 0x188e2b886228e6f 0x14aa39cc5010a39))) (q (q (w 0x150c392473b85d2 0x1cfe38285b88e7b 0x7623a0c143026d 0x8ac0ec474382e2) (w 0x1d1e0a181388e8b 0x1a723a4c0b70d1d 0x2dc34d474b816e 0x16842f685d88e9b)) (q (w 0x9323a7c1d106ea 0x1d4e05887518472 0x147a3aac0b10015 0x15ac2d147578592) (w 0x67c13745a383a2 0x1d6e16a851e8eb3 0x1a3a3aec50503b1 0x19fa3afc67d0502))))) (q (q (q (q (w 0x1d7e3af828b04ee 0x12622d4c61b0b51 0x664137461b8342 0xc1e18381d88ec3) (w 0x13fa3b1c54109fd 0x183c3064765851a 0x187c2fd460d8b7a 0x16862d081d08bf7)) (q (w 0x187e1158171039d 0x1d9e2ba85df07b9 0x104c08c47698bde 0x1dae39f831e8233) (w 0x1db62ba85ad04b5 0xc8a3aac0bd0ea9 0x13bc322476f8432 0x1dce17482568ee3))) (q (q (w 0x16f23bac5b9063d 0x11623bbc5930c1e 0x4dc1d284038806 0xd041b54459827e) (w 0x15c42f283da8ef3 0xba421882570b66 0x1df630785e08ef7 0x177c1ed477f8c42)) (q (w 0x17323c1c5750f03 0x17361b885f30c1e 0x140429b45f388c2 0x188430785ae8f0b) (w 0x1e1e29582570b5f 0x1582313c04b0c4d 0x1e26001859f0c12 0x7623c0c4310f01)))) (q (q (q (w 0x14641eb478b85a6 0x1466127825309ca 0x1e2a2c9c60f0b25 0x1e36126878b8582) (w 0x93a3c7c743049d 0x10c41ed4791846a 0x42420d84068f27 0x1e5e11b81d88f2b)) (q (w 0x11ea3ccc2e90641 0xb5c0ec479b897a 0x15ac2b4479d8586 0x15ae11c80988ad3) (w 0x93418281eb03b1 0x1e7e11a86f9049e 0x17923d0c0ad0015 0x1d423d1c5b30bee))) (q (q (w 0x8ec0ec40ad815a 0x117c39b831e8ea3 0x1cce399845e8e6f 0x14f23d2c72908bd) (w 0x13c434943e587ca 0x82c13081ab051a 0x13fc1b283a50a7a 0x21a3d3c03307de)) (q (w 0xadc316865300ca 0x16e407d831f0092 0x9742d685750af6 0x18b6278868f019a) (w 0x6f431684f10d21 0x7640d5828d0376 0xb7410582610606 0xe9429b853d0a12)))))) (q (q (q (q (q (w 0x61c1b283a9073a 0x13fc3d383d90066 0x1ea60a2808a8c5b 0x18b624684910c59) (w 0x14e41d2850708b5 0xe9437947ab8a7a 0xa8414e853709ce 0x9840d582910626)) (q (w 0x18b427f87ab0416 0xcc22e87a707b2 0x19242478491091a 0x18b628481d8853b) (w 0xf84379c7a304b5 0x1e9e21887a3819a 0xd4413f86e70d4e 0x1dec35a47ab830e))) (q (q (w 0x1ebe1a887ad8d4e 0x31c37f47b1830e 0x197c0a286328dff 0x117c1db84130f67) (w 0xd443c185ef08c2 0x1bfa3c1c45d08b2 0x13c433e8669009a 0x1ed41d487828f6b)) (q (w 0x984132827906ca 0xcc1a884310f62 0x17423c1c6c10f56 0x1e0c37345d18bee) (w 0x1eae3d786e68f07 0x1ebe3bd84f10d1d 0x10c43d787a30d3d 0x18dc3d486648f5f)))) (q (q (q (w 0x3ec07b80490146 0x16b433d85750af6 0x96c21983a9073a 0x1a7406687a306ca) (w 0x6ec0de87af0d5a 0x1e0c0d0828d0522 0xcc0c383510d82 0x6f62b985848377)) (q (w 0xa7432483ef0375 0xcf416582f48377 0x3ea14ec147067e 0x6ec27f4585817e) (w 0x158400141bb891a 0x81419b45618ac6 0x1bdc07e45638416 0x18de083813a8b5b))) (q (q (w 0x1812023c04701f5 0x2fc07b46058b46 0x1d463a8826a8def 0x8d41254783834a) (w 0x16662b985988f5f 0x2a2b9c5730b69 0x93405c85b58472 0x1ec60ce81d88173)) (q (w 0x1e423c4c78903a1 0x167c0e847b584f2 0x1ede026836e8b3f 0xdd23dcc4ab0dad) (w 0xae40ec45d58baa 0xb4415f81d88f77 0x2e614680b9057f 0x94c12681770b69))))) (q (q (q (q (w 0x137c14d878e85a3 0x1e3e02686888b6b 0x1ef637385410dc9 0x141c2278109080d) (w 0x1efe00e824c8213 0x93202fc01500bd 0x181c2e747c183d6 0x1f0e13c87ae8b9f)) (q (w 0x1f1602680490c55 0x11ea3e3c2790df1 0x1c1c07d47c9897e 0x15742ad80028e0f) (w 0x93400e87a08ab7 0x8d413c82bf0f86 0x165630385948abb 0x188e2f286230a4d))) (q (q (w 0x1572379c6f307bd 0x2e40d5455d834a 0x1e8606480fa8173 0x16f42bfc60f0afd) (w 0xc843e5c0f70c1f 0x1f3e173825c8f9b 0x1f4621887a50f25 0x1a9a3e9c5010a71)) (q (w 0xd7436047d5819a 0x1f661f783648faf 0x1f4c3d580330fae 0x12440c3820b034a) (w 0xa640f982d88f57 0xf3428f851b0f3a 0xb8c302429989ce 0x149c2958203099a)))) (q (q (q (w 0x28c1db87b28407 0x15ec2f780fd08c2 0x76c101861d0aea 0x50414c850503b2) (w 0x13437f8675027e 0x1b9c34d86890862 0xd941c883a9074a 0xf64247848106a2)) (q (w 0x1f4c12f826504f2 0xcc3d581ab04c2 0x1924248848d09fe 0xa6602180fc83b7) (w 0x197a0edc1db0d69 0x13cc36b43918146 0x1e1421886e68c0b 0x1a9c1b283a50f46))) (q (q (w 0x68430ec3d906a2 0x1244019818703b6 0xfbc36041db8c92 0x1b020edc1db0f47) (w 0x76c13f83ef0c3a 0x1234019818709fe 0x1b020edc6490922 0x1e0230ec3ef0862)) (q (w 0x1c4407d47818aea 0xc143c180bf0f26 0x4923d5c1a503b2 0x18cc3ce8065028a) (w 0x28c1db84090cbe 0x3f4230845f0136 0x1eac3c0857b0bde 0x1a6c02686ff0cea))))))) (q (q (q (q (q (q (w 0x13ec1f786c10d12 0x19240ed861d06a2 0x1b0230ec1a50342 0x1dee1a886a70ef6) (w 0x1dec34f87a70d5d 0x61c1a8861d07de 0x1ef40ed854d0c92 0xb4230ec1db0a1a)) (q (w 0x1dee0ce828d0f16 0x1eb23c0c50d0f79 0x1e9e0c38351034a 0x1e360d582350f19) (w 0xd7436084fb0f4e 0xcc3aa854d0fb2 0x6c40ed861d0f02 0x76c3bd868883b7))) (q (q (w 0x76e019861d0eaa 0x8e41eb80170015 0x79c12781cf09ca 0x18763aa82d102e2) (w 0x139c0bb83c70015 0x18743cb8755049e 0xddc1bd80b9084e 0xb442da83ef06ca)) (q (w 0x12340d0819d051a 0x2e60198755091e 0xa5c29f87d10d19 0x7ac20981d90536) (w 0x15743da824d0ca2 0xcc1a881ab046a 0x13bc34242d18922 0x139c1e3800b02fe)))) (q (q (q (w 0x199c3d4862a884f 0x16cc07d87cf0092 0x17942ba85710af6 0x1a041ef80cd0bbe) (w 0x109c285854905b6 0x1d541a8824f00be 0x17e33f80cd0d16 0x199c3408331027d)) (q (w 0x15b4310870b0e76 0x1a3421883e10bc2 0x137c11c853f01da 0xea41bd835100be) (w 0x3341b283a5073a 0x117a02fc6830cfe 0x10243d240ed8bde 0x7c21883d707c2))) (q (q (w 0x8e429f800b0d1a 0x93412984df09ca 0x69433f80cd00be 0x74c0eb820b040a) (w 0x1a0c1b283a505a2 0x12440c3835107de 0xcc3aa8649091e 0x117405c868b0376)) (q (w 0x1a2c0dd84fb03b6 0x17e22e81db0172 0xf7a0ddc34d08f9 0x13407d42d18bbe) (w 0x15d4213c57b0663 0xd4436080cd05a2 0x694353805f0c92 0x14fc2aa405f87de))))) (q (q (q (q (w 0x76415c829b052e 0x7ac1f78365074a 0x8d43da84ff049a 0x2e402f81ab04f2) (w 0x1234019845d0eaa 0x14fa02fc1db0922 0x29407e40b9861e 0x123e082811e85a3)) (q (w 0x11822aec04d0df9 0x1b922b6c3e10e52 0x76e0ed857189e2 0x15d634184310d19) (w 0x16d61e3823d09cd 0x177e05781050131 0xfdc02f81db0d35 0x15602a808480bf))) (q (q (w 0x76e15282a309cd 0x10fc1ba86ed0bd5 0xa9603080548547 0x1eea21fc2210645) (w 0xe943ec45e1858a 0x6ac105853d0bcb 0x13c434a45eb8066 0xfcc368461d87e6)) (q (w 0x1876280861d0d07 0xcc30e85e50a6d 0x124402f85eb0eca 0xe941b245e5891a) (w 0x179413083e50a7a 0x123427f84910066 0xf961f986d284c3 0x13fa130c05f04c2)))) (q (q (q (w 0x17c1f2449184f2 0xf942a386cc87cb 0xc8a130c05f04c2 0xbb429543e58f96) (w 0x1d404542ed887a 0x74c0ea83188a8f 0x1c00280ea83ab 0x17960328124800f)) (q (w 0x1f0a2f5c4d103b1 0x2a30ec2350f7e 0xb2c0ec46ed81c6 0xcc13642bb8576) (w 0xe9c26c40338062 0x1dee23584948597 0x17f237dc43d0df5 0x2fc13645fd8c0e))) (q (q (w 0xc424d4607830e 0x1e5e0d282688f03 0x7623d3c7030c15 0x41c15347a985e6) (w 0x1eae20e8522854f 0x125a3d6c3550d81 0x136c29c47b3805a 0x1eee271824a8f6b)) (q (w 0x1b23dfc4e3049d 0x15a400147cb871e 0x1a9c06986748ad3 0x1f6603a813e8faf) (w 0xc1a18cc2970631 0x75c16d4307861a 0x1f760bf824e8fb7 0x14e43efc20f04d1)))))) (q (q (q (q (q (w 0x9b23f0c501061a 0x1f8e11a86f90416 0x93a18cc6f90632 0x88431946f98f82) (w 0x17062e185c08f83 0xf723f2c3550911 0x1dfe21e82ed0efe 0x9343f1879f0631)) (q (w 0x7bc2914319846a 0x8d43f0878a8fcf 0x55417a833c8fd3 0x1fb601782688fd7) (w 0x1fbe16682bd03b1 0x1fc63f782090fa5 0x1cc22c5c5c30b15 0x14ea2e1c23501b6))) (q (q (w 0x1fce31681d90612 0x187a2e1c2770b85 0x9e430e461f850a 0xa960ab82a48c3b) (w 0x1f3a3f2c4a10fc9 0xcbc3f847cf81a6 0x1e7e3f1879e865f 0xa2b3c5670005)) (q (w 0x1594001455f8abe 0x15962cd81d08007 0xdd20e8c59d03a1 0x175c1ba459b8ba6) (w 0x174e2ec83748b3b 0x160a1bac5db06e9 0x17dc2c445838bee 0x159630a85648b13)))) (q (q (q (w 0x7422afc6170abd 0x185c2cd41d18c2e 0x163e304858e8b37 0xa2e3c6090b8d) (w 0x180c2ce40038c06 0x159e2f685668b3b 0x15da2e9c5ed0ba5 0x1e0c13745778b6e)) (q (w 0xc96192832e8b6f 0x93c37c80150305 0x175e173871a865f 0x18942ecc57304b1) (w 0x34c17886fb0bb7 0x1104222837c8bdb 0x180e0f9851e8bef 0x81c11946098986))) (q (q (w 0x1be416d824c8467 0x9aa16dc4df0a12 0x183418f4615860e 0x18961aa86988c2f) (w 0x1e1429d82130625 0x5dc12746fb8a02 0x1826304851a8e37 0x1e0e27484eb0db5)) (q (w 0x1a5e27584ed0d2d 0x1fbc19283010679 0x8a411787a8864b 0xcf23d4c33f0672) (w 0x1ea43f7822905f2 0xc961928338867b 0x130a3f8c01d0495 0x1fde1c687f583de))))) (q (q (q (q (w 0x148c28f81e90eb9 0x6240c687888ebb 0x1fe6280853a8f13 0x93400e81ef0305) (w 0x148c28f84df0496 0x8bc11481d88ff7 0x1ff60608560845f 0x3f23ffc42d0a55)) (q (w 0x8dc15348018142 0x11341e487949007 0x38404c43c98a06 0x30412c40998796) (w 0x1e5617d826a8797 0x1eba402c42d08bd 0x141428f480784e6 0xe00185789013))) (q (q (w 0x1b722bcc40d1009 0x13ac351480589d6 0xe2400f834e9017 0x203e1c6851e901b) (w 0x1fe2408c09d0acd 0x9cc13548138a8a 0x1ff606487fc902b 0x18a60ad81470c51)) (q (w 0x3ea40bc0c504b1 0x1c7c29541b38366 0x1bb607486ec9033 0x206e0fe81ff0a51) (w 0xa4a40ec5450e71 0x207e1298251046a 0x208611a82730499 0x29a411c30f0ff1)))) (q (q (q (w 0x59440f40038006 0xe5c1cd8484814f 0xb241638662872f 0x198e16488208737) (w 0x1752412c1bd0c25 0xb243d748278766 0x137c28f482984e6 0x20b6164882b84a2)) (q (w 0x1ad2417c2e30a55 0x1b94418c6e70a8a 0x209641284f69067 0xf0c1eb483581f6) (w 0x20e60268370906f 0x10d423083950a4d 0x205611a88149077 0x2a047c08f0005))) (q (q (w 0xedc1b9401f803e 0xee01d87a0907b 0x3da3d0c4eb0dad 0x6a4138483f904a) (w 0xf0c05d83d69083 0xc8c30684f69087 0x86c10e85a08c1b 0x206640c85b8908b)) (q (w 0x211e1908777036d 0x118a424c3c307d5 0x206418f45cd8b9a 0x212e417874e9033) (w 0x3f2426c7a10dc5 0x1414290484f8c1e 0x214e382825890a3 0x215616380bb1041)))))))) (q (q (q (q (q (q (q (w 0x6d242bc41f06f9 0x1c1c12e48598316 0x216e26385268e0f 0x21322d7c5af0e15) (w 0x18740c1470b87de 0x96230ec2790f5e 0x10b42e9484d85d2 0x10b42ea485d886a)) (q (w 0x150439c442d886a 0x15fc2c2826c90bf 0xc8442385bd030e 0x2186209845e908f) (w 0x218e05f835107d5 0x1bd607e86f508c1 0x16e233cc4ef0cf1 0x13bc35c486590a6))) (q (q (w 0xba442946b98d66 0x124c10781aa90a7 0x1fc412641ab892e 0x219e10984d68fe3) (w 0x19ca434c80f10bd 0x13bc36246798cf2 0x1fa430e46c58d7e 0xc2c3cb461d84f2)) (q (w 0x2ec15f824c8f2f 0x1c6038808290d7 0x187428e81ef0f85 0x9e42a085010fd2) (w 0x21b61d084d88c3b 0x20f2385c70b0d81 0xb9c12c483d8092 0xe241a7486f818a)))) (q (q (q (w 0xe5e1cb846090e3 0x21ce06282e70251 0xe4e1ca83930909 0x87c1914395872e) (w 0xe5e0cc8268843f 0x149424982610929 0xe941f4836484c3 0x17d430843a58062)) (q (w 0x21d61db846087d3 0x1b243bc47707ad 0x1b6044808b0022 0xc5e18b81d70635) (w 0x1eca18dc2fd0649 0x1da422f43258056 0xc6e2a2831a8ed3 0x19f23d9c5450fa5))) (q (q (w 0x17c24a487989da 0x10cc230405f8926 0x12bc235847890f7 0x1f7e10987de88f3) (w 0x37c43ec0e50015 0x8d43f687c690ff 0x6b601781ac8fdb 0x220616784230b0d)) (q (w 0x9a4049802f0015 0x11ac02f488384d6 0x12bc27f4885895e 0x30c0658568910f) (w 0x222e1ba83dd1113 0x22361f0872f0909 0x223e0ad822f067d 0x5460a8822f0669))))) (q (q (q (q (w 0xcf2448c70307bd 0x10ac3b4415f82be 0x3341ef433d8816 0x225623584e69127) (w 0x94c1268239003d 0xba438c401f87ae 0x17642f348978862 0x224c3d384f68bb3)) (q (w 0x2266280853e8f4f 0x147a222c4450a79 0xa14129489b859e 0x21dc3d5489d82f2) (w 0x108c290489f883a 0x182c38188929143 0x1404166851c9147 0x1c4407b48a5897e))) (q (q (w 0xf8a453c3df0e23 0xa2412647118e22 0x22ae2a087f89153 0xf8a432c865063d) (w 0xbc440b43e3819a 0x205e1c484c285e3 0x49c2c4c5890b65 0x49e062886f05ce)) (q (w 0x9822d9c0e707d5 0x12407d48ad89b6 0x14dc433853a915f 0x14c14781cc8a6f) (w 0xd7e1af83ea851f 0x1312433c2f50669 0x11ac23e48b183ea 0x22d62a787569167)))) (q (q (q (w 0x14b2262c1f30989 0xa2427f472b8e56 0x22e6219845e916f 0x22ee0ac80b3023d) (w 0x1c7245ec1a10395 0x9b245fc41d0a86 0x2dc33148c18342 0x5e4055824e9187)) (q (w 0x231613a824c8157 0x231e13a81790f21 0x200a1eac3d508f9 0x82426c48038612) (w 0x5e411b824a9193 0x1d1611287449197 0x64a466c2d50cad 0x64e24284890402))) (q (q (w 0x93a467c46b0e69 0x234611a82790176 0x21460ec879d10a1 0x234e1e380b10ad5) (w 0x1f4a46ac4a30dbd 0x33412c48d7860e 0x76246dc70511b3 0x146c0f988dd852e)) (q (w 0xe4434d48df8a3e 0x197a470c78b0f3a 0xdf2471c0a30846 0x233a472c4210832) (w 0xeb426b48cf8962 0x10c41ee48e7842a 0x23ae38f82ec91d3 0xd543f2872f07c1)))))) (q (q (q (q (q (w 0x23be0d0826891db 0x1bfa478c3b1010d 0x1c6a37fc04d06aa 0x31c3bf471b817a) (w 0x9d411a871a8eff 0x23ce21483dc8e37 0x149a3bdc1a50ef5 0x17f424348f58862)) (q (w 0x5f43e445b18b62 0x23e6154852091ef 0x219a47dc549116d 0xae44654867829a) (w 0xe9c1b248fd850a 0x8ec13448ff892a 0x240e44b88e89203 0x89c2a34905819a))) (q (q (w 0x241e1c184148a8f 0x1eca153c23b054d 0x134c249490985fa 0xe3c458490b86ba) (w 0x1fb613c87ec9163 0x1222452c5451149 0xb1c45d449f893e 0x2ae14580aa9177)) (q (w 0x21a216dc50105b5 0x153c0af48698a02 0xf041bb83be82bf 0x2ae11c80aa877f) (w 0x20421e0c54110d1 0x137443b48118142 0x21a628f85231056 0x243605d82d50846)))) (q (q (q (w 0x148c26e880d07ad 0x2ec16a875b1056 0x134313475b8846 0x20362a187848c4f) (w 0x1aba415c28309fd 0xf4c126490f87de 0x30c1ef49118ff6 0x7fc243491386aa)) (q (w 0x121e1aa848483ff 0x72a48ac0cd01f1 0xf7a48bc053033e 0x50c088491986aa) (w 0x1ba20a0c13f0282 0x1e0c36c491b8f06 0x246e164891b09de 0x8248ec17704a6))) (q (q (w 0x24741a6847f1162 0x94c3df82c907ee 0xa1c05b805902ee 0x22c61a783d68043) (w 0x10de21b84330d8d 0x10dc33784310cf5 0x19be1fb891a886f 0x712254c4a90dad)) (q (w 0x5e4005802f0e8a 0xa1c080866f0156 0x178233dc2b90042 0x40c19681c50336) (w 0x2ac0bc800b00a6 0x19ec0108287016e 0xde41ff88b0865b 0xcb4337467b88b6))))) (q (q (q (q (w 0x19be2688498865b 0x93411c828f0015 0xa3e1128287016e 0x93411c819b0015) (w 0x14fa363c0b7050e 0x10a421b88b189a2 0x19cc06987689237 0x247627586a30d7e)) (q (w 0x1aa436180d307b9 0x17bc381891d0cee 0xbdc48d46c388be 0x1e0248dc6c3086e) (w 0x40c19a80ef0426 0x19ec458855281df 0xd3c1c483770a42 0xca448d840907ae))) (q (q (w 0x70425b886701de 0x8411286c7051e 0x208444e83f707e2 0x8e427284e309be) (w 0xcb41298171049a 0x8dc0ec8287016e 0xa1c1298171049a 0xcfa010c0b7065a)) (q (w 0x104c37440ef8e8a 0x10243ab87830cc2 0xcdc17b84370d86 0x3bc0ac814d0e8a) (w 0x93411b84df113a 0x2084143825302e2 0xfc41fb80b7065a 0x1ca41f040218042)))) (q (q (q (w 0x53627586c881df 0x34e069843d07b9 0x2dc44e814d0d9d 0x1b420a6c3f70042) (w 0x534164815989d2 0x861fb80210d9e 0x1e120a6c5eb0935 0x8d446241c18a82)) (q (w 0x8440f888dc851f 0x4ec3a3811d023e 0x4ee21c8526823b 0xf5a0f8c5431045) (w 0x31c07d421189c2 0x11841c1845e865b 0xcde0ea8184866b 0x17a225bc3f70c91))) (q (q (w 0x167648385538b3a 0xd5c26685610c01 0xe6637887930732 0x1252266c70d04d9) (w 0x17a623581a10962 0xc7c19182df1089 0x73400a81c68bd7 0x198626f851a8c03)) (q (w 0xb6233dc2770fc5 0x1eba361c1d303ae 0xd8c24b46c784ea 0x10ac2ea46e98346) (w 0xc1c29f4729885e 0x96439f86ee8e8f 0x2f41eb473f85ce 0xb601683648f03))))))) (q (q (q (q (q (q (w 0x16ca3f1c4b108f5 0x6b413545b386c6 0xd3423f41ad84d2 0x10c444b83e09043) (w 0xa0406d826e912f 0x23761aa8890918b 0x1dca483c7030de1 0x1dce30985730316)) (q (w 0x236248dc16d0371 0x176c296476b8ed6 0x247621880cd05d2 0x247e0c985670b21) (w 0x10c444b84830f0d 0x1e1e06682e9123a 0x23d4310877d0de1 0x213c19146218862))) (q (q (w 0xc8c3bb81b88efb 0x213e00780028eef 0xf8a0c0c01d0301 0x132429343e38862) (w 0x10e41ed4527886a 0x8740dc489786aa 0x37c2ef416b82d6 0x127a2efc3c7047a)) (q (w 0x118a0c6c18d06b6 0xd6e1da8373070a 0x10c01e855f0b4d 0xd441ed43738446) (w 0xd0e1a1836a893f 0x23d6066802504b5 0x248617582e30b41 0x13da081c32f0205)))) (q (q (q (w 0x11240f8432f8c2e 0xdd421c882e83e3 0x20be16488cc8c2f 0x6d40dc81fb032d) (w 0x14a4241825c832f 0x1a9c2e1867484bb 0xbcc17c81d88907 0x912466c26b0a53)) (q (w 0xce2491c1670562 0x198c31e42fb85f6 0x7c433949258c76 0x19ce35186c90dba) (w 0x1a9c25f83070ff1 0x19d2364c5010a36 0xbf440949279046 0x24ae17e853a9253))) (q (q (w 0x1a8435888290d29 0x140449546d18da2 0x151434e868f0d22 0x2032496c69d0d22) (w 0x45c18f480d89a2 0x1ac1178866822f 0x94c083801903da 0xa1c1cd88bb024a)) (q (w 0xe6e072826e80d7 0x1d1a45dc2e50b41 0x51c32f47df8fbe 0xc440ec492f8d6a) (w 0x22ce25888b29263 0xaae15582b10b41 0x14f2499c3110ff1 0x14043ef49358622))))) (q (q (q (q (w 0x22c618888b08fbf 0xe5a459c1791165 0xe407d4397860e 0x1d6606e87588073) (w 0x47c032810703b1 0x502083c79d024a 0x50647384d706f6 0x76249bc1790d8d)) (q (w 0x116a49cc30b060a 0x24ee3fc87d30756 0x1e7429880750e81 0x47e0a1811f023a) (w 0x4720f5c1eb0a45 0x2ac005411d820a 0x14c02d80590c5e 0x1d0611e88c08c5f))) (q (q (w 0x192a49ec2351181 0xe6a325c63f124a 0xdc0e2439b833e 0x35606a811c924b) (w 0x1faa08ec22b05e9 0x1fae16682bd0e8a 0x24fe0cd80530389 0x1e2c36381711271)) (q (w 0x233c16585e89283 0x24e431b81d89287 0xbee16782fa8c6f 0x125a4a2c0df0015) (w 0x125247fc4b311fe 0xc3446f49478596 0x1be446683189293 0x150439248cd846a)))) (q (q (q (w 0x252e01681cc8e4b 0x1c3439a82130595 0x9b4271826f0966 0x253e25984fe929b) (w 0x200a4a8c1750f91 0x224a316c1d90c5a 0x33407b456f8ade 0x254e227837c9007)) (q (w 0x7624aac4bf03b1 0x1e2c46587bb0f92 0x232e0e581cf040a 0x24ce12989330f15) (w 0x98625984d104c1 0x1bea029c0530015 0x94c16082c91266 0x232e0bc88ca9267))) (q (q (w 0x1d92243c72f090d 0x8dc3a1472f8a82 0xafc3a1c24d04a6 0x194c167869092af) (w 0x1a4626a853e8ca7 0x254a46ec8dd0af5 0x176448c495388ae 0x25660d088fe8bb3)) (q (w 0x2304137852f0e19 0x121c378495b8342 0xce019800a890f 0x2a4aec4b312b5) (w 0xc9c48040d981b2 0xc2c13843278e8a 0x25861b2849a92bf 0x1f4a45dc2df1175)))))) (q (q (q (q (q (w 0x1d724b1c4d10622 0x12fc39c4965844a 0x10c441186ea92cf 0x24a437549698852) (w 0x19da4b5c429087a 0x3da4b4c43312d2 0x1e7428f496d818e 0x25c60a2808292df)) (q (w 0x17a08ec11d0671 0x47419f485b90b6 0x1bca08ec1550fd6 0x1254249818706a2) (w 0x1bce45282f6867f 0x14e43f5c3ab0ff1 0x24bc17d48a58a02 0x6b217dc6750cbe))) (q (q (w 0x1fca0d6c2690ac6 0x1fe4188878b12ce 0x83e10784d68fe7 0x1162497c3ff06f9) (w 0xbc24b4459842a 0x259e3a281cc805f 0x24ea3d9c4d10f65 0x1bcc2c387f907fe)) (q (w 0x25ce268849487ff 0x25443a287b1038d 0x25d623588fd02f2 0x9a24a3c947092d) (w 0xbdc3d949778a52 0x125a17bc7ef059a 0x97c38681d908b2 0x130c290425f8476)))) (q (q (q (w 0x130e2d8825a88b3 0x25ca2d8c9650675 0x7623d9c1d90f62 0x254c41142a7854e) (w 0x140c20d852092a7 0xc2618489308837 0x235a42dc4db10b5 0x135c3e9493189a2)) (q (w 0x259649c85b689af 0x259449c84e304bd 0x10a4219892684bf 0x25562828954924f) (w 0x148425f8939054d 0x12f4212851a854f 0x25ce2e98920884b 0x148a37ac04d0de9))) (q (q (w 0x25563ce851f12aa 0x257a26bc8a509ad 0x1343be495f834a 0x12fc0f587c88efb) (w 0x25e646d857a83d7 0x25824bdc4d10ef5 0x1e603d8079042a 0x24f210ac2810eb1)) (q (w 0xa0448b475984ea 0x18b615f862c922f 0x1f7a49ec28312b9 0xccc19347df83a6) (w 0xcce2588974864f 0x7fa03cc20d00f1 0x50c035418f831e 0x7fe16a80ac80d7))))) (q (q (q (q (w 0x11dc00f800510e1 0x137c29084e507ae 0x2ec1298423049a 0x24343ad400585aa) (w 0x2a605480d4803f 0xcca06ac54f0239 0x1e74153411d850a 0x1ae059806a854f)) (q (w 0x237a059c61d0dcd 0x2452199c7f9101a 0x129c36f461d809a 0x1e7626f82708eb7) (w 0x18de49c87d90c6d 0x254c39cc80f0e71 0x24c43c547d98a02 0x1a42396c73d0e5a))) (q (q (w 0x40a348c4570622 0x53c13b823501b6 0x15fc47a80fa8207 0x53e2dc85bd0e0a) (w 0x1a22406c78b0e85 0x12b434444a5894a 0x21c6271826a901f 0x131c13882dd0a59)) (q (w 0x2fc24b849909c6 0x1c7c3c983dd06a2 0x21c2486c4310e06 0x7624aec0db0502) (w 0x147a404c78b1012 0x8ec3d9496189b6 0x250e109894292eb 0x25f64b680c70e25)))) (q (q (q (w 0x3da101c71f0405 0x2606061897f8e26 0x1a6a4c1c921063d 0xfcc36649858c0a) (w 0x25ca4c4c6e3130f 0x1bd429683350766 0x15ec38f84310276 0x13407e81bd0bf2)) (q (w 0xa5410d874e8a5b 0xaa40ec840d0efa 0x255428f81eb0cbe 0x117c19a83b30812) (w 0x14044bd89270dea 0x248c29687bd0dce 0x15f40de85a90bf2 0x1434353804d01fa))) (q (q (w 0x221426384af08d6 0x7ae37189851312 0x1a2214ac41710ad 0x7ae324869b03d6) (w 0x1ac2296c2fd1149 0x13fc1f986a104fe 0x1a9a2a8c50d0aa2 0x1bd62a684ff04fe)) (q (w 0x7ac4c284af0d6a 0xbde17b858683d7 0x1d722c3c3d907f1 0x1b8a114c33b0452) (w 0x249c37341eb83d6 0x1d7641280fc8677 0x1c723bec04d095a 0x21e2301c5010c06))))))))) (q (q (q (q (q (q (q (q (w 0x1e4a42bc1eb0efa 0x12b427b479386ce 0x248e276869a90f3 0x18ea493c1a503b1) (w 0x7ac42b863b89da 0x4fc1cf808a83d7 0xd2423f407780ee 0x12cc415408b897a)) (q (w 0xa0c49e894c873f 0xe7c4b448578342 0x25640188734927b 0x7bc0c2494d8966) (w 0x1ad24acc1c70c02 0x3dc2c185bf0642 0x9a416e89590432 0x136c271846b0a42))) (q (q (w 0xa0c42b80bf129a 0x25660d083d90966 0x1f641ed86230dd5 0x17a433b8351098e) (w 0xe7c36c897d119e 0x10c43b44623927a 0x102428a84790dba 0x215c4ac83d1017e)) (q (w 0x25d42ab43d18a82 0x31c33b893904e2 0xd4445381a1017e 0x11ac25888cf12a2) (w 0x13cc31183d10db2 0x23240e443d183d6 0x22c1d3802d12a6 0x11ac25888cf0bd2)))) (q (q (q (w 0x13cc4be86d90cee 0x6841ec893d073e 0x762016c24502ca 0x9a414b808b840e) (w 0x71c4a681e709c6 0x684259828310ae 0x1b6423587e28a2b 0xb428b851509e6)) (q (w 0xf44154824502ca 0x188a016c1eb07b2 0x5142a343d189e6 0x19840f981d905b2) (w 0xb7431a82710476 0xaa4191831f00fa 0x2fc20483b107a2 0x117c2308677006e))) (q (q (w 0x1adc4b680fd01ee 0x1f60d0893d073e 0x1f41fc86f710ad 0x16a42c185f50b76) (w 0x7ac1ec802d0b56 0xb6353869b1312 0x1f6371854b073d 0xb403e83f30d51)) (q (w 0x15341cf402d83d6 0xe7e1ec83f900fb 0x25ac024871301e9 0x57c33b8635018e) (w 0x9ec03e839f01aa 0xa442a6894e80fb 0xb403e86a901eb 0x5ec0dd402d83d6))))) (q (q (q (q (w 0x248c016407d88d6 0x24e40b988bc805b 0x39406f800b04c6 0x7ae4a185e882bf) (w 0x98e15682b30b41 0xcca1cfc70311d1 0xcce28085430892 0x3da016c02d0c91)) (q (w 0xba41e8c8db0af6 0x145620e83328893 0xb2057c0af091d 0xfcc35b448f9006) (w 0x15ec382884d0a2f 0x248c01680cd091e 0x152e0668766891f 0x1c0c42688e90d61))) (q (q (w 0x123c401857b0e0a 0x1baa247c02d019a 0x10741f986770666 0x16aa2ddc96d0b57) (w 0x16ec2bd87050bae 0x248c37145178a2e 0x16ee47988aa8b57 0xe141b646238da6)) (q (w 0xed40ca846306ae 0x10bc2cf874f0b1e 0x774191436d8856 0xf720eec2b1048a) (w 0x163c0ca88f506da 0x12040ee80cd0b3e 0xb9416f80cd04b6 0xb74066862311b2)))) (q (q (q (w 0x16fc2fc85ab11b2 0x16a438287030b9e 0x15ec2c08583037a 0x145c0d888030afa) (w 0x1ad40168923091e 0x776218854a832b 0x59436c84b10391 0xaf412287b109e6)) (q (w 0x253a122c2a9059a 0x43409e42b18522 0x10a4235879b06fa 0x2c1ee86d909a6) (w 0x14402b84f3042e 0x91403a81c3037e 0x107411882290fde 0x4362a782b101aa))) (q (q (w 0x11a424c83a10779 0x10a41a8846b0f36 0x13cc38b83df0db2 0xcac12281c3037e) (w 0x35408686350b62 0xb740c386770e46 0x1c0c46c825b01a6 0x15f42bd85a90e0a)) (q (w 0x117418e80cd1006 0x3562a782b1083a 0x1b3c40181dd0af5 0xb741e840d581aa) (w 0x1bac17b8295114a 0xc7407a80d50d76 0x248c066850d032a 0xb9c3b540d5805a)))))) (q (q (q (q (q (w 0x35606a869a821b 0x262447485bb0dcd 0x1c1438188d905ba 0x334344861d0af6) (w 0x16ac01680d51246 0x108c4b7402d8c92 0x12541d3837c81ab 0xf5c3d88349092e)) (q (w 0x11ac26e85050a06 0x13b436741958962 0x70e24f88ce837f 0xcb210bc34906f9) (w 0x2432118c0c70e26 0x13419642458342 0xf41ab86fc84b7 0xd5e27686e28657))) (q (q (w 0x4ec3ff82eb0731 0x4ee21883b31116 0x224a195c0cb0655 0x214c305436d86a2) (w 0x1954122865a8733 0x9a400b815e848b 0x39447f84e30422 0xa0c0d0867110fe)) (q (w 0x1a84176882b10ae 0x12cc1f983d90aa2 0x84638188e90e3e 0xe8625988571055) (w 0x26c10880bf0d4e 0x22f400383368423 0x11ac01b826902be 0xe844a680fb09c6)))) (q (q (q (w 0x14941ec82830342 0x2fc2d580f50966 0x8442bd86a70742 0x3b2108c5ab005a) (w 0x196c12280ed8862 0xfcc10884090846 0x16ac259802d0146 0x9164c385aa8423)) (q (w 0x17d41ad813b08c1 0x260a09dc4310ba2 0x165c0cb824302ce 0x16342b3813b0b7e) (w 0x59e052809f0abe 0x243442d81a5054d 0x19d40b3849d0f72 0x28c240865f11c6))) (q (q (w 0x31c38f87030862 0x1a2435a80f30196 0x1e3c07d40f3873e 0x90e07981678af6) (w 0x257c4b284fd04bd 0x18cc0a2810703a6 0x10241db865f0cea 0x2fc063845f08c2)) (q (w 0xf6407985ef0486 0x117405185250136 0x16ac01686a70862 0x261a079c2450422) (w 0x9fc17d4211873e 0xc7410880c70d4e 0x1ea2108c0a30a9a 0x18cc13f82cf02b6))))) (q (q (q (q (w 0x153443a86a70cbe 0x261c10885ef0862 0xb42d580f30146 0x33448186b481e7) (w 0x13438a421181ea 0x84421880cd0d12 0x1a6c07985ab048a 0x846171884481e7)) (q (w 0x193a121c323063e 0x258c06a42458666 0x24c406a425f8a02 0xbee28084230c06) (w 0xe42079c0f30dcd 0x70217dc54105f6 0xe420e0c4cf08ae 0x1ac212fc54104be))) (q (q (w 0x43633886a1021a 0xcce1bb837908b5 0x150444284d101a9 0x43419986090a02) (w 0x147c15482c30df6 0x97c32f84231102 0x3cc280854105f6 0xb405183d907e6)) (q (w 0x3ce34d802d86ae 0x3462b080d107b9 0x209a083c145020d 0x43619a84610af2) (w 0x6fa079c0f30c91 0x1d020dfc0f307ea 0x3ca06bc28101ae 0x6fe0df869507ea)))) (q (q (q (w 0x762119c1d50465 0xfdc0df425f92be 0x141412f41bf81e6 0x148c28f84bf09be) (w 0xb0e051897c84bf 0x15ea17dc9070bdd 0x13941344333920e 0xd0e1da8342866f)) (q (w 0x1dc09b8403027d 0x13ac36a407780ea 0x107c452837c826f 0x1a6c3938357882e) (w 0x1c142eb43038606 0xe7e46d84268723 0x49a1dec3c509cd 0x12f41be40918122))) (q (q (w 0x140418888de824f 0x6b629481ac87a3 0x14721efc4231135 0x100e12984df0fea) (w 0x1fec20f83d31152 0xb0a213c2c90512 0x6041eb42c3887a 0x62c3f2418188fe)) (q (w 0x116e05b8700887b 0xe7a234c4eb0d09 0x123e174839f819a 0x17ec1f086070fc9) (w 0x111224fc3550e06 0x62c2b743018602 0xbdc34c8625088b 0x13b4324867d125a))))))) (q (q (q (q (q (q (w 0x203c220831d0a4a 0x1c9c45f83f5024e 0xd542b74127883a 0x22d449144418316) (w 0x602279c41d0a06 0xb3416484db09ba 0x85c25e87ab0a36 0x60620e84f306fa)) (q (w 0x1cf43f784d50601 0x25c0884301883a 0xbd403d813f027a 0xb0c33a8155088e) (w 0xaf43f7865f0d36 0xdec16682cf0592 0x137444f882c80f7 0x126a088c41d0a3e))) (q (q (w 0x4f626981a706c2 0x110435382730359 0x2c4005813d0dbe 0x203c4918111017a) (w 0x12fc26f850503b2 0x1ec3d5851f12c2 0xfd434486490dce 0x137c125407b883a)) (q (w 0xb24142875702f2 0x1f0431381b88223 0xb9c4bc896c82ab 0xaf63ad8688835b) (w 0x15ec24c870306d9 0x33438380fb030e 0xb3625384408587 0x118a1b0c2630bd5)))) (q (q (q (w 0xc821b6c3b50822 0xd8417284118436 0x8d41de893a86c3 0xbac20844478a02) (w 0x5760ae822885d7 0x34e35380d30ce9 0x197a114c2dd1149 0x248a208c69b003e)) (q (w 0x194a24cc6b50592 0x1bcc45244d3905e 0x1ad418183fe89e7 0x13b424c87a107b2) (w 0xedc31943038dce 0x14ac16e815d07ff 0x17d422f84610812 0x57630586110e3e))) (q (q (w 0x5760ae880f09ed 0x3ea1fcc4f507f1 0x26c0de86630faa 0x13dc026877d0c26) (w 0x13b434d8517901e 0x1a24218815d0c92 0x57635a83030932 0x1d3c2f582e10905)) (q (w 0xcd420683b30ba6 0x17042fa845f08c2 0x13dc10e86130c22 0x7e4407860d065e) (w 0x1a6c00f878b0cbe 0x1a24154815d09da 0x1cdc114837c85c3 0x8a62048417083e))))) (q (q (q (q (w 0xc0e28083d10a75 0x1a6c3c584d51269 0x105c20f837d09da 0x10a421986750606) (w 0xc8a170c6e705c2 0x17040de876d0366 0x6ce06686130c16 0x1b7c23584d1067d)) (q (w 0x6cc27b849d094a 0x11c41eb41b3819a 0x24ec1248447078a 0x1a9c18387e912a6) (w 0x12f4491878b0366 0x1a241ec86030e3a 0xaa437382e10c92 0x1b9c11487a102ba))) (q (q (w 0x130a0d9c15d0552 0x1b7c26384a50316 0x1e2c18889630a7a 0x19d435380cd1246) (w 0x6cc21484330676 0x1a2437382e10c92 0x15e441d85d28317 0x184438f85f5066a)) (q (w 0x13dc10e89210c16 0x12b4218860d065e 0x13b434d801f0cbe 0x5740c586890552) (w 0x10a43f989228317 0x17d445c845f0cea 0x147c20484f70c22 0x6ce40786e70a02)))) (q (q (q (w 0x19d406d867b1245 0x1c7c39d86a705da 0xfe421884f70c16 0x147c25f850503b2) (w 0xf6422f84090a46 0x1e840c581b30862 0x57427b86110bea 0x4f41be415d901e)) (q (w 0x20242818755027b 0x62e235851f10d2 0x2dc13b80db1199 0x5760ae86cc8367) (w 0x20ec3c988011115 0x8a62bc833508c2 0x33e1ee80cf01a1 0x8a2068c5530829))) (q (q (w 0x13d42c342298862 0x7bc433424988ba 0x19220f7c22f0a42 0x2002114c8330452) (w 0x104168422f8082 0x6f428682288083 0x182c38f87030c26 0x8a627b86110bea)) (q (w 0x17d4305871f1075 0x120c34d42d18c22 0xacc10e832285c3 0x94c0f780d285db) (w 0xa1c46184df046e 0x1a6c3a682c908b6 0x1c0c1db863309da 0x20cc35a84f70c16)))))) (q (q (q (q (q (w 0x118422f84090a1a 0x7be27b86110bea 0x1434143c4311065 0x1a6a0f7c22903de) (w 0x95427680d300d6 0x197c27b860b0e06 0x1a9c13e85b680d7 0x494033806500d6)) (q (w 0x14942ab815b016a 0x1ae32f84f508ba 0x1ac324851701e5 0x197c31986df059e) (w 0x155c20483b70de2 0x1ffc16e84f50a4a 0xb442ce83dd017e 0x118438f845f1062))) (q (q (w 0x1a240f786110bea 0x1c0c286845d02ba 0x143414384f70c16 0xcd2035c45d02ba) (w 0x17d4035850d050e 0x11740ae84f70c22 0x542035c689095a 0x156c2e240d3846e)) (q (w 0x1d3413b879082a3 0x65c0b2816d0d36 0x33c0008045120e 0x1a242e985d50b22) (w 0xecc21987030d4e 0xe4445c887b081a 0xdb430586130b32 0x627b86110bea)))) (q (q (q (w 0x174c1b084ed05c1 0x184c2e080458d12 0x1ac22f840d06da 0x18442fa84610766) (w 0x57427a855709ee 0x33e035831d08ba 0x184c2e0804500d5 0x13dc30885f506da)) (q (w 0x116067842b085e 0xd8435681b31245 0x1142ba84370ba6 0x33c218842f0856) (w 0x184c2e0806b07b2 0x13dc30885f506da 0xd2000c06b0002 0xdf402780730352))) (q (q (w 0x44c03080670016 0x55c05a87d70b6a 0x69c0054035817e 0x1e4082814d054a) (w 0x41c08f81d303ae 0x1b7c05f846b006a 0xf6c37883dd06a2 0xecc2ce863307f6)) (q (w 0x118419a83b1076e 0x1c0c1ec850d08be 0x140430885f50c16 0xd632f80b50846) (w 0x1d415280d9027d 0xedc31981070622 0x1160a180a90762 0xd5408388b10dbd))))) (q (q (q (q (w 0xe14025836b0c66 0x11423180d106b6 0x10bc21584330cea 0x108c05a80350852) (w 0x143428086890cbe 0x17443d0845d02ba 0x427b86110bea 0x11740ae84f50aae)) (q (w 0x203c124806b063a 0x117401089228003 0x52c2a340218002 0x116145880c806b) (w 0x13b4025c69b0e9a 0x16c33a814b0a8e 0xe4401086b4809f 0x8402786328043))) (q (q (w 0x423083b1076e 0x13dc30885f50c16 0x1bc40e186de8043 0x13dc30587030d4e) (w 0x8601087a10002 0x11633480b70089 0x1de2027c3e909ed 0x24cc36f851906aa)) (q (w 0x12c0bc828b1162 0x1744280869b0e9a 0x13b427b86110cea 0x10cc21482550f42) (w 0xd202dc0010042 0x1a6c02586330c5e 0x1b9a01ac3b1076e 0x13b433a803500b6)))) (q (q (q (w 0x10c400087a108de 0x19b201ac0210866 0x1f7a025c66b1252 0x19ac3348045046a) (w 0x202a022c1b10ebe 0x13b402286970b86 0x842148433006a 0x8421888050002)) (q (w 0x4276804480b7 0xd401084330852 0x82449f800a808b 0xc4428c853f069a) (w 0x5e4055880d1266 0x1d7c280868f0e92 0x8ec0a040618362 0x9ac3b081a10b6a))) (q (q (w 0x36c05c88c512ba 0x13b43af8061061e 0x40d88501008a 0x16c01a80210852) (w 0x1a743a588c6808b 0x16c02286ad09da 0x842188001006a 0xd606689188043)) (q (w 0x116052809f0ad1 0x1ca4230836707c1 0x84124405b86da 0xb4c1cb878a8043) (w 0xe6a030c23504ea 0x12a401040679272 0x235408e86b480d7 0x248c010800100d6)))))))) (q (q (q (q (q (q (q (w 0x1d646a802080e7 0xa2c05580531195 0x1e624e80538c92 0xb0411b870f09cd) (w 0x1b9c054c5010f66 0x23dc23d8079120a 0x1d4459846b00fa 0x1274000806b02f2)) (q (w 0x248c03986a70042 0x259c179890080e7 0x85418381ea8157 0xd94018875901e6) (w 0x233c23583a712a2 0x1cc03a806b0bd2 0xf640008021093a 0x191c21e86448003))) (q (q (w 0xcba010c6390c7a 0xd543db406b85d2 0xd1c110891a80e7 0x17542ee85c70772) (w 0xdbc1b883810b36 0x84203ac43b0872 0x3f419783231022 0x13dc30981bd0b82)) (q (w 0x1d603a86f0816b 0xe4c3c485690c2d 0x6343f2816b068a 0x32c0a840b98702) (w 0x197411780fb068e 0x1cc41c83810172 0x6f41aa804d1226 0x17ec38186130b32)))) (q (q (q (w 0x18442e8860b0e3e 0x436640cf89ee 0x366180812681a3 0x1ee06c807b0301) (w 0x36606886970d6a 0x364089c54f0d69 0x110440540d981a2 0x1fec13980210d12)) (q (w 0x13dc30585fb0592 0x203c068841d07ea 0x8606880d900f6 0x1a9405f85291029) (w 0x12fc04d861d01f2 0x191c026813710d2 0x184c0de80210d0e 0xb243d583f509ee))) (q (q (w 0x364068841d101e 0x8606881130d6a 0x13419684eb0ce5 0x184c0de80cf0882) (w 0x11a41fa864909ee 0x203c0008697003e 0x18ea03dc02101a2 0x1d437340cf87ea)) (q (w 0x1a6c353867503e2 0x134196807586aa 0x11bc00086890882 0x1c0c3098599037a) (w 0x13dc30885d10c16 0x344010807b019e 0xfd432440cf901e 0xd1c44485c881b3))))) (q (q (q (q (w 0x197c08ec22f01f6 0x13403988390702 0x6f42e880d90d12 0xd5427b86130c22) (w 0x1ec067801f08de 0x40a03dc0d1101e 0x2e441c40b7816e 0x1924489804d00e6)) (q (w 0x23ac3538675016e 0x166436b86e7087a 0x174438f87030c26 0x182c2fd86890c22) (w 0x84407835509ee 0x1a5c068807b0a86 0x5540728636816f 0x640b284650016))) (q (q (w 0x2bc092881f03da 0x197c16a80bb0292 0x20e41c08075023a 0x364078804d00e6) (w 0x427a86750d4e 0xd54237831d083a 0x1c0c3098599037a 0x1dcc47586110ba2)) (q (w 0x150c30586890dce 0x1ec05b880f09ee 0x98a010c02101a2 0x8436f40739022) (w 0x1d61e281088043 0x334174825d1145 0x182c38f86130ae6 0x1d84058880c80f7)))) (q (q (q (w 0x1c6c1cd887f0016 0xc2c4a040b784ea 0x3c1b740b7816e 0xd54489891e801f) (w 0x5c4033800a8173 0xaa414786c70162 0x19d413a871b065e 0x342033c6a70d36)) (q (w 0x153c08840cf87ea 0x33e067864881b3 0x15bc48a81871249 0x13dc3098355037a) (w 0x1b443a2889d0136 0x5e447e82c9050a 0x143435884ed0d2a 0xd543d340e58002))) (q (q (w 0x18603089368207 0x1a5403081030d41 0x1a82030c00109da 0x1dfc03d8671016e) (w 0x13b434a80610da6 0x128c00080e509ee 0x1ad406c869a80c3 0x33c2768061083a)) (q (w 0x17da05bc0210f42 0x22fc2a186c9097a 0xd2072c41d0dce 0x204414c40358e06) (w 0x40e2c685910abe 0x182c030803501c9 0xe6c005403589ee 0x1c6c13a88c70162)))))) (q (q (q (q (q (w 0x1a9c33a869b05ba 0xd43bf807b00ce 0x843d084f709da 0x1b7c46a80cf016e) (w 0xd617488da8043 0x18605a80cb01f5 0x19e333887f12bd 0x1a0203dc7e71011)) (q (w 0x1a3205ac63f0efa 0x199205bc6670a2a 0x159c2f540e5848a 0x3dc04e80a10076) (w 0x107437780b701ca 0xaa439e86e6816f 0x6f42e0841d016e 0x2de00284f70c26))) (q (q (w 0x19fc34685430e59 0x19d44af88e081cb 0x1343be80fb017e 0x1e2c03d410984b6) (w 0x204414c856680f7 0x184c0de80608223 0x1df4344406189ee 0x72412381cc823b)) (q (w 0x8400081be823f 0x139443b85208003 0x11dc128412789be 0x1e2c05341378a42) (w 0x32c081895f032e 0x1df407d809d017e 0x6f418e848109ea 0x12b427b86130b32)))) (q (q (q (w 0x20d2053c235009a 0x18fc256804d019a 0x21a416481038d02 0x34400083f5083a) (w 0x49c126413f8f42 0x153c0814127903e 0x40e06883f5027e 0x18fc25688250c39)) (q (w 0x4f4005413f8d02 0x12f425f818a827b 0x4fc2a782c90a46 0xfd420e81030136) (w 0x843d080d10002 0x19b42c2895e8207 0x13dc30981bd065a 0x1a7c256804d046a))) (q (q (w 0x21a4164878b0d02 0x1e841fa864b083a 0x904081850d0042 0x34408980d10002) (w 0x220c17c807a8227 0x19fc11a882904e6 0x4f40ec407b8d02 0x141428184bd097e)) (q (w 0x11ac16488b50a46 0x257c3c5825e827b 0xcb407c866d017e 0x18fc34f804d046a) (w 0x13dc30981bd027a 0x1ee04d807b095a 0x2f403d854f0169 0x1074089809b0162))))) (q (q (q (q (w 0x1e84068800107ea 0x2da03dc1030042 0x18e4066880f00d6 0xfd427a82550526) (w 0x1ec18e80010042 0x18432f40b581a2 0x192402680cd016e 0xa4c002880f016a)) (q (w 0x841fa84f504aa 0x34403d831d0002 0x95414981270552 0x41fa841d09ea) (w 0x1e84068807b063a 0x145403086ac816b 0xaa4010866b0caa 0x422030c00105aa))) (q (q (w 0x13412d8061046a 0x184c0de8689019e 0x2d4010880f09ee 0x186068807b0002) (w 0x19a05bc17f1041 0x39433f877f046a 0x210400540678c72 0x1414182887f0b6a)) (q (w 0x1dfc11a81d90cce 0x18e4072867f00ce 0x107401087a108d6 0x9c4057887c80cf) (w 0x29c49c81530cbe 0x61c3538675046a 0x1924026832d036a 0x6f42cc806702aa)))) (q (q (q (w 0x5f40bf84f70c26 0x18440f880f02ca 0xfd420e84f5016a 0x34403d831d0002) (w 0x33a030c0210f42 0x186030809b023a 0xc9438682090391 0x1ad2033c7b103b2)) (q (w 0x184000841d01b2 0x193203dc7a101a2 0x1e6154807900d6 0x1b9c17480350ee9) (w 0xd635382a900f2 0x8e411b80670015 0x65401a813680cf 0x1ec1fa841d118e))) (q (q (w 0x19c068847b0152 0x254400081791166 0x11ac03084b100fa 0x139a01ac0210f42) (w 0x5e4033847b0a26 0x19e23584b112a2 0x14c06684490dcd 0x24dc353809b0962)) (q (w 0x2a401a83cf00ce 0x11ec459895100fa 0x4258846b02f2 0x1ec01087a100c2) (w 0x862a686b48003 0x17bc38185fb0171 0x17cc230803d0086 0x4371403586aa))))))) (q (q (q (q (q (q (w 0xdd4206873280a7 0x197c07e80a11112 0x127c1d983b50af6 0x1861aa85f30dfa) (w 0x111435384310165 0x18436b406786aa 0x9e411a800500ce 0xd54222804d0d4e)) (q (w 0x1a241fb86490d9a 0x1864c282bd00a6 0x1b7a033c3b31095 0xb8c3a7406180c2) (w 0x1ee218871480f3 0x18603083f300a5 0x17cc2f783530405 0x1f621884ab08c2))) (q (q (w 0xc7a053c2030bdd 0x19a054c2eb04c6 0xdb423085790436 0x164c2fa81b902d6) (w 0x16e42de85bf0e3e 0x248405440678956 0xed405385790ba6 0x1f6218807d0766)) (q (w 0x5bc09d40a785da 0x16fc03387030e3e 0x13421884ab0b72 0x1a8c32a80a700cf) (w 0x29e02680c3019a 0xf0428f841706f9 0x19d40e089630f16 0x15ec1c886e70a02)))) (q (q (q (w 0x1a9c02680cd01f6 0x1a2407986490166 0x14a054c06100a6 0x3ca054c0a907ee) (w 0x2ce00f80af87ee 0x2be03080af00a5 0x192402680a700f5 0x120405ac689014f)) (q (w 0xf4c20140b987ee 0x33e3fd8911083e 0x1343cb82310ce9 0x10c434486490f16) (w 0x33c05c823507ee 0x2d205cc0610166 0x2bc1fb80b904f2 0x14c05980a90902))) (q (q (w 0x1e32054c6cd00c2 0x1fb413481a50eaa 0x2be0798279046a 0x19fa053c0a70dcd) (w 0x12059c68d05d2 0x29c05940b589f6 0x18424082dd015e 0x19fc066807a815f)) (q (w 0x19243c780a70d1a 0x197c033807c814f 0x1ec10e80c30dae 0x1ee4324804d108e) (w 0x8d413c86890f7a 0x3cc05a80af014e 0x150403084810a1a 0x14c05486cd07ee))))) (q (q (q (q (w 0x19c010805280cf 0x3cc21386b48043 0x184029802100ce 0x14c1f9805307ee) (w 0x14e05e87dc8043 0x217c1e084730fe9 0x18624887e90f86 0xdc2033c27f0f29)) (q (w 0x6f42e880fb10c6 0xc5203dc6130c22 0x1740e6407d8426 0x249c24d40a78c02) (w 0x106403a40a988d6 0x133c1ae849280eb 0x3ec00680f6815f 0x87415a8776801b))) (q (q (w 0x21cc2c487ce8167 0x3ec0018023004a 0x6b42bd8091001a 0xe06684330722) (w 0x148c29085010aad 0x5fc3df81ba801b 0x960fd82568047 0x3ea048c4af08f9)) (q (w 0x24c07540b591ba 0x2d605f80b48173 0x3f405f809b0f3d 0x12cc45e40cf81f6) (w 0x16400540d18506 0xa040d081cb122e 0x237407b405981ae 0x17843a140d98146)))) (q (q (q (w 0x150426b40e5850a 0x6441ac848a81f3 0x14f444c85588207 0x44e2ed852a8213) (w 0x103c205842f0e9d 0x139c202837c823b 0x76a093c46b06ba 0xef209bc8d3078e)) (q (w 0x22ec190413b8a0e 0x157a09ec2b5108a 0xb7c08e409f813e 0xc7c231846103fa) (w 0xd4c37e411d8646 0xe8c041413f885e 0xecc2b64141811a 0x13442c4143885e))) (q (q (w 0x52e026807a8293 0x46a017c02f0355 0xd8204bc093012e 0xe4111414d9022) (w 0x7442b385a70196 0xc8c18f81fd0b42 0x24623580908073 0x17a065c44d042d)) (q (w 0xf42b041518f6a 0x13c231403d8086 0x54e2a284f2809f 0x55611e80e304d9) (w 0xc8204cc10b0131 0xe6427b410b83be 0x56e216810c82af 0x20da0aec5070a6d)))))) (q (q (q (q (q (w 0x84c3c2416b869a 0x5b6280853b11be 0x5be04e803d0ba9 0x27a0c0c21309b1) (w 0x137c134409f814a 0xa5c0f3808a814b 0x190405186588117 0x9942b5418b8d26)) (q (w 0x9c20c6c235049a 0x6460d2877b0426 0xe9c0cac0e306c9 0x2424b849504e2) (w 0x8d41e384e70542 0x2c40c6419788d6 0x139c0ed829b032e 0x63611a846b078e))) (q (q (w 0x7cc0cbc0b104a1 0x6940ec817d08f6 0x6960c6823508d6 0x9c427385350301) (w 0xe9c11a8093012a 0x11ac0d28495092e 0x11ec0f98250812b 0x6540c841a782fa)) (q (w 0xe9c04a81a703b2 0x6340d28497092a 0x2611a846b0012 0x2c0bf81bb0015) (w 0x11ac24a81a9012b 0xf3c23e418d8012 0xc1c273817d034e 0x64413882cb0a6a)))) (q (q (q (w 0x2540d484970062 0x634004823508d6 0x12f4183850a8013 0x6361bc82a10982) (w 0x25120c8c4af0dc5 0x5f449c82710062 0x1b920cac23502fe 0x69e00081a589d2)) (q (w 0x2425781ab8dc6 0xe341be41ad8d82 0x6ce0b580b70802 0x11fc2108195021d) (w 0x10141a4818d07ae 0x234c09b8271024e 0x139c0d9800b01c6 0xd8c1ae83c30eaa))) (q (q (w 0x8d4235848d035a 0x115408741278012 0xf5c20f84210a16 0x63620283c30692) (w 0x12fc33184230019 0x2a4285810f05ae 0xdf41d5845108a6 0xfac20283ed031a)) (q (w 0x12bc07188d3026e 0xf0c27381270012 0x1312054c46b046a 0x2dc1288511071a) (w 0x60205bc16b02fe 0x126c13883ab0a66 0x38e07481a907d6 0x2a205bc0bd016d))))) (q (q (w 0x38c05b800b0162 0x8d423583c309ce 0xb4c12840a9824e 0x64400440b782fa) (w 0x2a40d386c08013 0x5f440340098012 0xdf2054c5290bc2 0xc62071c4cf0276)) (q (w 0x43e11a86f90c2a 0x49e1c7838b08f1 0x4de26d85090f65 0x26209dc5450a59) (w 0x2f40114099847e 0x2a617c80a88047 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979533911),(1,240186664156264847666109972505),(2,139100570427549),(3,963857191877664901),(4,127008962437301),(6,76473708738658527365038268),(7,12101532525199028715525),(15,140754468380829),(16,139103523110999),(17,1044961019980849285),(18,1396149973036703791),(22,76473081297118850762317849),(23,70126220951332925597876375),(25,7342632904285098229892),(26,2109625643747786017824909906214937),(28,435607954403384291147500871791284314062852),(29,1261038134985170951),(30,218254735982601),(32,1261037035473543173),(34,1842001386330562566),(35,1261030437330010129),(37,77078356052819889910890526),(39,544992736026787920),(41,1031425481885761669),(42,62870046267194771252543621),(44,8560329682331811217561),(45,980554909204157108499370917897),(47,9187550532977523703905),(48,77380661434361466324443317),(51,9187347844052699832470),(53,4686017987456105152567),(54,515044718053547161499015979150),(56,53198639737299335484866695),(57,19647295278696244109811718),(58,140202430685341),(59,345764107516461582118808967110381446242440),(60,314463973687462303789534789676),(61,933473892937211103989964414984),(62,9372022455321329352886),(69,12819341489),(71,1918587497101152796676),(72,1121523316177797284),(74,8560320698772861632646),(75,6936696433976968110220),(76,968376734893375635),(79,1769943792292634630),(82,1130507972424163494),(83,574459795310133834047684739206),(84,1031430430359216309),(85,70124818809623892112752776),(86,846777897163399315),(87,9408884439714182652111),(89,37782769078483210838769672),(90,680100174420451336),(91,9335083925129450070164),(92,7895918115861831000198),(101,8449613206687204286623),(103,84631596599101415626055688),(104,9187518980837935972488),(105,477902286077393014560904175761),(106,1153060609606402205),(107,1040432130579177619),(108,3800421121490753363990),(113,9408915964911574155442),(114,869294245563146388),(118,1855552871975321687),(119,1589822351347335190),(121,1139537711398584407),(122,1139547610426122409),(124,9408979025202230313134),(129,13208364209916567019527),(131,76472675441731484377055377),(132,77078171657473041341350078),(133,1441187619047710765),(134,14611406643272297988125),(135,7084378487253365866644),(136,14943123723544997019654),(137,572008833883758614),(139,11806335077677747380245),(140,85838345315539249942134796),(142,58492522495123796424867689788820873260),(143,70124671222156655263531144),(147,1121523316177870989),(155,9408970008657193697449),(157,1148557007093506231),(158,1000352270420135218394633265193),(159,3579060206899621445640),(160,7637744768020833730696),(161,436896997912920086),(164,89464348038150891455676441),(165,933473892937211103989964546073),(166,792301272216538625296897843206),(167,11843201538727361036295),(168,633902378322665666335762530401),(169,1148557008570015937),(170,968375087236694163),(171,4686017987456105111574),(172,138553498476640),(173,14611406643272297840669),(174,9445881510103007060174),(175,574474000741979680196294533256),(179,226510669815830),(181,1031445275376517253),(182,1153061709319749852),(183,27203708975694171397595145),(192,139654017433791),(197,7896017197252722999317),(199,13208337187765825708079),(201,886453928013460628651850924038),(203,846776247694688403),(210,2064505),(213,2031703),(221,1044961022799282309),(222,3547417),(234,1144019871287582878),(238,15237582615368918556697),(255,1139511872942481555),(263,131407076245671),(267,125908712800453),(271,1441187618913361937),(279,1261030437598470149),(281,9371810785588147372176),(289,14906410433261427195945),(304,9408961000907847622825),(305,1819489987679600669),(327,846777347407683732),(330,16980353230),(334,9445602261634255151261),(337,38084668604606074516504606),(339,626473226191728011716364329117),(341,1819489987679658030),(344,1153058409308233897),(349,106115557081245),(351,103915996954781),(353,589329584920166268654061821960),(357,139654017376430),(358,463918594066292761),(365,77078282130749907755303060),(373,1441221704109383721),(374,1441187617906696221),(376,1396185707164459033),(378,106115691282591),(379,1148557008704340161),(381,194070715285591),(383,3416349),(387,140200551833772),(388,140200551743647),(395,1144019871287656606),(397,9408978994412817670304),(402,1044962122310688903),(403,9482495749231985631398),(405,51682885181447),(407,544992733879058492),(408,153934379556886),(409,154488296685655),(411,950363987329343654),(414,563003285842878486),(417,12101532542246559785030),(427,1153061709319741630),(429,12987985065750416695304),(431,8191322758109539254407),(432,14906410399175895490589),(438,193520556679197),(441,121332028120386471392262094857),(442,224306412503116),(456,1860034479222349855),(458,13209454081026391023695),(463,391847256133017625),(464,1121523313090568342),(466,14966907031),(479,15034097808),(480,1148557009912176828),(484,1139531116677685405),(485,1396149973036507155),(490,1044961022799282325),(495,1153060609606557853),(497,103367843486942513972305945),(498,2398346971949840908308),(511,9664471121),(520,140754467323932),(525,1139540462795194525),(530,9445872513899338244253),(543,1441187618913329169),(556,76473782489603825087250604),(579,495453140528382039),(583,4685864843627626569753),(596,15301812329),(603,2039832),(610,138554371571901),(614,71939646596753318401589398),(617,1139514613868953628),(619,9445881522747927412910),(659,1720444883556900943),(660,106115691372716),(686,3468379737510635577366),(688,218254266122244),(689,9445602263833815408807),(690,213858904293420),(691,222652312633348),(694,3579091736498750930966),(696,2064437),(697,3547447),(699,3350799),(700,1585336894333083677),(703,3449113),(705,3514649),(706,153941761531912),(707,136354475475031),(709,3547423),(714,3481897),(716,3547433),(718,37480131907819716311875612),(721,224854020571180),(726,3579091739243838603272),(727,1400689309610598431),(729,8523395679382683246727),(730,137454121574547),(736,3547457),(742,3837359667078345834504),(744,3514697),(745,222657145061452),(746,217709342736460),(748,463918594536169494),(751,100615985537171),(752,106115557138606),(754,66497856833787026402869393),(757,14906410399176231149609),(758,69824827285535),(760,3121505),(761,3837359668177857462280),(762,3514721),(765,3383655),(766,3481959),(768,8560118009301034123397),(769,1153061709319733421),(770,1867829),(775,2629913),(778,9408668240540568223894),(780,3416445),(781,8781695141206178586793),(783,8560158544446727987336),(784,572017632728588375),(788,869283249304879120),(790,9408654724793481027741),(817,1139516820879220884),(823,9408884439712303276198),(828,138553767215134),(833,138555176222816),(840,1148555357825917087),(860,138553767493696),(865,864795044384989340),(866,138553767673942),(884,8560329705974398263431),(886,118209782145156),(889,1148557008569901247),(890,1139547610493231158),(892,828761849185280148),(894,3468379737509561810952),(895,3800466176179530096665),(897,3383639),(899,2287643984011888607240),(900,154485544902678),(901,1867862),(902,1071984270166614182),(904,3468379737509561810964),(908,188574767759422),(911,3383679),(912,1148557009912430812),(914,1148557009912299708),(915,1148557007965921461),(917,4685968444013859700798),(919,9408979025202364457129),(920,9408668240540568117398),(921,436900847076171846),(922,8560329705973257527465),(924,9445881522749269713084),(927,292766964819157014),(929,6936804533563708219540),(931,9408965508355497320620),(935,3320765255823988736044),(936,7010591510958058078358),(937,103366442524819),(938,12147925126),(942,544992731194359816),(945,1148557009912398008),(946,1153058409375244457),(948,436900847076171798),(949,3210026236890128506905),(951,175933739245628),(952,125354527137816),(958,66523205148692),(960,990907379897245829),(961,16913301625),(962,1153061709319880926),(963,38387195238940657437827097),(965,139100905971886),(968,828762948898160788),(972,1441221704109449264),(974,1130507972356915350),(976,1867897),(977,2039894),(978,188572754493532),(982,14362140743),(983,846777897297813668),(984,1040433780048076967),(989,1022420481855627428),(990,141303955308668),(991,1022418282630906004),(994,92368640614409),(995,1121500773102297238),(996,9335097462319832473764),(997,1067447680156934276),(998,2398355979149095649300),(1000,572010485164728390),(1001,1153061709319880894),(1005,9298023808193663434908),(1008,77380661434325732129390767),(1013,9445881522748531531966),(1014,1121500773102297223),(1016,846777897163571333),(1019,130307430523045),(1020,1153061709319749822),(1022,1787959290313760772),(1030,9334881263145949929620),(1032,1823973793681547270),(1033,1148557008100139198),(1034,869299193969549462),(1035,130307430326444),(1036,572008834085142588),(1037,210015244132399),(1038,1148557009039663292),(1041,9445881522747390484639),(1045,1153058409375260841),(1051,120960709066900),(1054,12101532540045589946385),(1055,544992731194376212),(1057,990910128676315293),(1060,122060220711062),(1063,2545884884747113611270),(1064,9335115471767049961629),(1066,106115154485405),(1070,1824027674583752780),(1072,1585335794821480477),(1074,292768064666525718),(1077,828761849185288349),(1078,139654017458350),(1079,1396151622303997977),(1080,1022421581367271574),(1082,193520556818449),(1084,25233924137),(1088,140204712665245),(1090,1121527164602982497),(1091,1153058409308528824),(1092,1842020078028251140),(1094,33249297426092078395867158),(1095,77378373745327715944472721),(1096,227054990180374),(1098,1126026915805282482),(1099,1540300898462031959),(1104,1139548160517439645),(1106,1153061709319626942),(1108,9187347846801680384148),(1109,1148557009912316094),(1110,9408970018003512787175),(1111,153933305790481),(1115,1153058409375342773),(1116,1585320401323089951),(1120,8523224525002509721750),(1126,9371774752393350267028),(1128,1121496924677243037),(1130,15436030057),(1131,9445881522748464226476),(1138,14832746653),(1139,16040902799),(1142,3800484194429417340950),(1143,8523251547150365376681),(1144,6493907013966452818001),(1148,1139548160517701693),(1149,1148554809747972277),(1154,4685909891719199383577),(1156,1148557009173881015),(1157,8560329705974398574767),(1159,136902083264576),(1166,38387453493357689371549721),(1168,1819524072808636460),(1173,9445881521098123124919),(1175,122610379243724),(1179,1031427681043259561),(1180,105015642783903),(1187,9371990951566763212966),(1188,77380661434362018496241847),(1189,574468863360720706075104714918),(1190,75264155684703895750516887),(1194,9445872502353861918877),(1195,6789217066326523355284),(1197,636378257774015576790543966358),(1208,53198602834803988945272968),(1211,7121271975400583823526),(1215,423386195406536724),(1216,423386195406520339),(1219,2039904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733671,get4 s2733671 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733671 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x50a030c54100c1 0x129c0a4414386a6 0x5f61c1859c8293 0x23ba012c2ef0049) (w 0x87a0bfc52904f6 0x74c3ed418d856a 0x65613989768323 0x1ec20d3c2e90bb1)) (q (w 0x6a614281cd0c3e 0x6b6283844f0a75 0x20fa0d9c23504d9 0xd842b388110182) (w 0x184c0de822f0b82 0xfc11141b589ee 0x159c40885a50eba 0x1e6401282630aca))) (q (q (w 0x32406085c10ae6 0x55c30982ad0566 0x3240da84f700d6 0x108c421402582ae) (w 0x1ae0d080aa807f 0x2192055c04d0b59 0x3340a740c1855e 0x2ce0b480b2829f)) (q (w 0x3be21980ef1171 0x17ca0abc94d0741 0x1cca0b4c3b306a6 0x1e7429f41b58856) (w 0x6fe1d984608373 0x122426381870371 0x7d43e541b9890a 0x6be01581ae8383)))) (q (q (q (w 0x1a6a0aec37b02b9 0xb2434d41c38bc2 0x72e00087828393 0x17442fa835b02b5) (w 0xcc20e8c4f70c22 0x184c05081bd0ffa 0x1340e888790efa 0x1eec1ea825283a3)) (q (w 0x77e16d869a83b7 0x1b5a0f3c4ef0d65 0x34c45441eb89de 0x572069c0bb058e) (w 0x16bc178415d8896 0x7c6209876883df 0x207439387f704a5 0x215434d41f38592))) (q (q (w 0x7ee00086bc83eb 0x90a0fec0010d7d 0x1a6a101c2eb0556 0x1b02108c0090ae2) (w 0x24108821581e6 0x84635383f707de 0x55a10dc4f10d05 0x55e271873507ce)) (q (w 0xa0c4ad852f04d2 0x876259882b0342 0xa0c134815704dd 0x15520abc4b30342) (w 0x79422c4215842a 0x854406824b07a6 0xc9c04583f30aaa 0xddc41581a10506))))) (q (q (q (q (w 0x1cd427184db0302 0x8740ab82130596 0x7961f784b30422 0x7540f683290111) (w 0x61414b87428113 0x37c049808903b2 0x734014805d0016 0x6840f28601038e)) (q (w 0x6041d6886d1056 0xb2c39a84e31182 0x84410e81570426 0x15202ec2830966) (w 0x73400582330032 0x3fc08080dd00d6 0x17402c80d701b6 0xeb439a84e31182))) (q (q (w 0x84c0c082cb10da 0x12cc0d08283043a 0x214119405582ae 0xcc03581cd0032) (w 0x35c06d80ff0202 0x1f3202ec1a100b2 0x155407986410316 0x55c16e806b87e6)) (q (w 0x12cc41583270432 0xfcc2aa40858342 0x21435780f301af 0x344040807f012e) (w 0x754049828f030a 0x2fc00380eb0466 0x684259882b064e 0x1ad203fc1570116)))) (q (q (q (w 0x4437c811b00d6 0x57c49c80330026 0x1fc06f8133025e 0x68410c83270116) (w 0x17405f82dd1056 0xf9c1b2839d0752 0x12cc14181570062 0x1b40ff80d68023)) (q (w 0x7fc2aa40138506 0x614009846702c6 0x2c06f808902fe 0x4430081c7014e) (w 0x20ac0d0828300ba 0xea41ce837702ae 0xc425983e706ca 0x1b0407786748023))) (q (q (w 0xd3c1eb84090436 0x4e1b2837706a2 0xce003817300b1 0x24c37c80130d35) (w 0x1d8c18780330016 0x138405f80110e8e 0xe9401883e709b6 0x186c24a84cd0e1a)) (q (w 0xa0c0d0815700aa 0xf82008c4b30422 0x67433740138f4a 0xce2a482b08063) (w 0x168a008c0110d4d 0x13bc3724055856a 0x1b5c385802100b3 0x1a2a008c0110422)))))) (q (q (q (q (q (w 0x8e40cb405d89de 0x1b621583dc80d7 0x1fe0ce8225038d 0x2ec4ab87bf04c1) (w 0xd2426281da8103 0x216235847b0122 0xc434882271295 0x5c44ab8137033a)) (q (w 0x22625980810176 0x222048c8ad0a7d 0xb42b84089851a 0x242049c0f10482) (w 0x48a048c4cf08ae 0x10840348125025a 0x16941db822280d3 0x6f42fc8565023a))) (q (q (w 0x16fc18f82df05ca 0x5e404240978b06 0x6c404b8010810b 0x33407b83e5012f) (w 0x138c13040a78022 0xa3405d8957049a 0x29c15482b70cbe 0x464044865e814f)) (q (w 0xf940f086750c66 0x16fc05382b5043e 0x15ec2c182ff0722 0x3341ec80f70afa) (w 0x78c19140a78022 0x160c30c85bf0a1e 0xdb2068c2b50afa 0x175425d850f0be2)))) (q (q (q (w 0x27406880fb007a 0x22ba068c2b50826 0x19d206bc18d0c1e 0x35c00186330112) (w 0xf640a180d10cbe 0x1a6c00880cd067a 0x30616f80c08113 0xd4420784290025)) (q (w 0xc4409b874f0a7e 0x5c40fc84d10062 0xa34259808112ae 0x4e00880cd067a) (w 0x6c419180970071 0xc600880cd0182 0x17d42b0805b01f5 0x16fc0a787030afe))) (q (q (w 0x27401885b90b7a 0x4406682b70142 0x197c00986748063 0x3040a180310006) (w 0x334053809b0112 0x1cbc372869b0022 0x12cc35a80930d36 0x4e37380330dce)) (q (w 0x3ca010c4af0041 0x5b2018c54d116e 0x77407640398a82 0x1afc02682c280b7) (w 0x31407d40818d0a 0x133c22887848113 0x1a6c14480848127 0x2c40d1800a812f))))) (q (q (q (q (w 0x1eec0728947017a 0x6a203fc07f0bc2 0x75c11284e3064a 0x2b407288a90016) (w 0x1fc0bb82c70176 0xce14484b30066 0x1b9427781f10cb9 0x4c04b80330862)) (q (w 0x33434d84b301ea 0x261c25b87a30022 0x199c069862a8067 0x218419882890ca2) (w 0x15ec2f782dd115e 0x10c42f681dd0226 0x23ec01886e70dca 0x3c43d180cd0d36))) (q (q (w 0x4425b8033130e 0x1b9425781ea8063 0xcc3d180310042 0x10c429d86e68043) (w 0x261c26e83dd0852 0xc600884b7019a 0x221c019c1eb0dc9 0x12dc066816680ff)) (q (w 0x85c01940978022 0xc1eb8675035a 0x54426786b511ca 0x45401081dd0dce) (w 0x25c38180310022 0x7c05d807f09fa 0xc634d8987096e 0x17aa019c0210d69)))) (q (q (q (w 0x16fc1bf85d3027a 0x24403a858306fa 0x30434486750662 0x45419e80330006) (w 0x77437380cd0286 0x13e44c384b70022 0x13ec00286e50062 0x3340b3869b0062)) (q (w 0x7a018c4b70022 0x1552019c00509f6 0x12cc3b280130a4a 0x117425b80330042) (w 0xc403fc69b130e 0x246019869a8063 0x1e8a04bc021121d 0x2ec4ab40318062))) (q (q (w 0x29e05d869a8143 0x28203fc07f012d 0x22433c40978426 0xdc2de83110afe) (w 0xb5408f831f0aaa 0x9340ce82070552 0x17c05384e312ae 0x1d9403f8097110a)) (q (w 0x12dc00884b3051a 0x844c3845d0d36 0x17201bc03105ba 0x1c2c04082c3009a) (w 0x1a6c44283ef0066 0xdc01882dd130e 0xdf202ec011096e 0x17e184807500d2))))))) (q (q (q (q (q (q (w 0x133c02f80030cf1 0x1c2c35c891d0dce 0x4544c380bb0066 0x131c0088021096e) (w 0x1a6c0188213057e 0xf3409381228007 0x8dc14f889501c6 0x95405d805f0626)) (q (w 0x84c15f80210022 0x133c001846b0d36 0xce02e80310a6a 0x1f1438380cd0f45) (w 0xbc0c38139028a 0x251c14f83ad0756 0xc5c03e81810596 0x84c001846b0066))) (q (q (w 0xdc01882dd00ba 0x4412a8021096e 0x1c2c1cf86888007 0xc416e8003095e) (w 0xe00884b7006e 0xd841b6806d0ba5 0x16fc2fc86b50cbe 0x15ec2c181bd0e06)) (q (w 0xc0268331027e 0x12dc06689870042 0x10343b4402f8022 0xbc34440318856) (w 0x3da017c3ef0d82 0x16c2dc857b022e 0x1b0417480cd03ba 0x441f786b50cbe)))) (q (q (q (w 0xc0108987096e 0xa3404240038dce 0x1b12008c4b30d36 0x1cbc009801107de) (w 0xbc25980030a4a 0xe4c3869b096e 0x15041e0892f0a3d 0xb436040118a02)) (q (w 0x12dc07880030482 0xa5417b401387de 0xe27880028043 0xe00180130dc9) (w 0x1a6a009c28d0d35 0x102c0da402d8fe2 0xce3e3869a805f 0x1a6a01bc2390d35))) (q (q (w 0x93c34d405b82e2 0x17e126869a80bb 0x1a6a034c2790d35 0xb1434d406d8572) (w 0x1fe129869a80fb 0x1a6a040c0b10d35 0xa1434d4085817a 0x25e0bb869a8113)) (q (w 0x1a6a050c2750d35 0x90416c40ad846a 0x2ee0bc869a8163 0x1a6a05ec2d50d35) (w 0x1ebc34d40c185a6 0x34e15f869a81a3 0x1a6a06bc6f90d35 0x1efc34d40db8f16))))) (q (q (q (q (w 0x38e40a869a81bb 0x1a6a072c6630d35 0x21ac34d40ed8e4e 0x3ce3aa869a81df) (w 0x1a6a07ac7ed0d35 0x234434d40ff8f22 0x7e00f869a8203 0x1b0a089c7810d35)) (q (w 0x233434d41178482 0x46e316869a8233 0x1a6a08ec9370d35 0x33c34d4005800a) (w 0x8e011869a819f 0x1a6a030c0610d35 0x2434d411f8ea6 0x2a6054869a8013))) (q (q (w 0x1a6a087c10f0d35 0x2dc34d4095812a 0x14e029869a816f 0x1a6a091c1950d35) (w 0xfc34d41278366 0x4b60ed869a807f 0x1a6a035c06b0d35 0x179408d413383e6)) (q (w 0x37423e40d381a6 0x15615780548237 0x1c2a04ec09d1301 0xbb403c40098012) (w 0x74203cc31f05d6 0x7ec0ac4137895a 0x4f637988128273 0x252209fc6ed01c5)))) (q (q (q (w 0x1820a7c5010a62 0x42c197406180d2 0x54606680d88217 0x147a0abc0cd034d) (w 0x45e28084d7022e 0x56646b83070fd5 0x80a0afc6e90d11 0x1a22020c0410ace)) (q (w 0x1ff40ad411d823a 0x3f407b836d0086 0x2c2021c5830bea 0x75c008837d084a) (w 0x229445581ad03a6 0x1504280800301f2 0x2c06f80b88023 0x1b02019c0f50066))) (q (q (w 0x73c34440b187e2 0x3b41c6881c8173 0x2ec344415b8392 0x38e05480e28177) (w 0x437284e90dc5 0x1b8a0b1c6e30162 0x4058416787ee 0x58a058c6e502ce)) (q (w 0x140439c416387ee 0x26c14a83d682e3 0x5de0b1864882e7 0x48a07cc00301f1) (w 0x12842434123815a 0x5a6217816882f3 0x34a084c0030211 0x8ac34440d3828a)))))) (q (q (q (q (q (w 0x606116868882ff 0x1a2202dc05b0d11 0x12d43444185844a 0x62e2588688830f) (w 0x1a220c6c2830d11 0x22434441958522 0x15e02b86888113 0x1a22028c0510d11)) (q (w 0x2843444097812e 0x65e0cc86888143 0x1a220ccc19b0d11 0x5d4344419b8342) (w 0x5ee0bd868882eb 0x1a220cec19f0d11 0x71c34440138026 0x6860e28688833f))) (q (q (w 0xa4a0c1c1b10305 0x6c425c41a38362 0x60402b808c834f 0x134408441a980c6) (w 0x81c13741ad8622 0x9c03741b1832e 0x11ac0bd81ba804f 0xbf409f406f8316)) (q (w 0x9bc0cb81d8827f 0x5ee30a83070476 0x4e207fc0bb01fd 0x4e61fb86cf07b2) (w 0x67a038c05100e1 0x48a0d9c2690116 0x1f603e81c3032e 0xac0ec805b0171)))) (q (q (q (w 0x24c010402b8332 0xae015819e8043 0x24e25f817508f5 0x1720ccc05b01a1) (w 0x3a409341b5812e 0x662074c0a1033a 0x1af2060c0a10182 0x65c06d41398272)) (q (w 0xc1c3768269005a 0x2b405080c10c2a 0x99c04581a08333 0x5740b8837c8117) (w 0x54e0e4854502a6 0x5040fb83870775 0x190a046c065011a 0x39c1af41398272))) (q (q (w 0xe2426a837c81cf 0x2f406980751142 0x1d6280803f014e 0x197c1b683950545) (w 0xff4024863300ea 0x1184027807b0812 0x17ec1e183d90a4a 0x13dc30885f50c16)) (q (w 0x13e33a86df11aa 0xd441b385851091 0x131c027848500eb 0x6f428082dd0a7e) (w 0x21bc36f860b0bf6 0x235427b86130ae6 0x2f60248372809f 0x1d741b78073109d))))) (q (q (q (q (w 0x3241f58351017a 0x42c0c78259017e 0x13c1e5832f0642 0x13b41e186490dbe) (w 0x170427a85590d4e 0x182c2fd86130ae6 0xfc427b86110ba2 0x21bc33a404f91aa)) (q (w 0x13c22a80738c92 0x13dc30985730d4e 0x1ad436688d507e2 0x2f61f88648809f) (w 0x14602880570015 0x40c088818f04c5 0x197c1e5832f0642 0x1e1400f82dd098e))) (q (q (w 0x6f42b985c10ff2 0x13dc30585fb0c26 0x1cc22a84ed034a 0x13c05e86df0d4e) (w 0xfc427b86130ae6 0x662027c6b511aa 0x13e02781a509da 0x1ec0478075001d)) (q (w 0x6f41e180fb0eba 0x3e30885d10c26 0x1bb405680a10369 0x13e1f6804e811f) (w 0x2b403e802d027d 0x5b41e98132805b 0xb203ec1530a8a 0x1f40d2402d8112)))) (q (q (q (w 0x13e02784ed0112 0x1a9a010c5450041 0x184c2b980f100e6 0x762039c0bd09ee) (w 0x20404c806b00b6 0x6a4095808680fb 0x18cc41e86cc810f 0xeec0f48407010e)) (q (w 0x5c1a0881706fa 0x1bc089834b0036 0x36c006807d0016 0x13d403981ad0b66) (w 0x1744276804f0786 0x140405e84f70c22 0x360d286b5052a 0x15c03181810105))) (q (q (w 0x3841d7800b077e 0x39c09781350612 0x1cc1ae83eb099e 0x13c00684cf0212) (w 0x692006c6b50786 0x36027800d0042 0x49c0058085011d 0x66c05080e902aa)) (q (w 0xdc0af800a802f 0x11f410b8507112a 0x1bc05d846b015e 0xfb4006849d0952) (w 0xf0c02784ed002e 0x17404b86ec801b 0x28405680f3021e 0x534007401781d2)))))))) (q (q (q (q (q (q (q (w 0x1704256877d0076 0x13443c8613037a 0x2f435386b5001a 0xc1c0dc400f89da) (w 0x26c03a80bf016e 0x1b7c3be814b01f6 0x182c0de85fb0dca 0x13400488790c26)) (q (w 0xf0c1ec86490e16 0x3425680ad07e2 0x1b92004c4ed001e 0x241ec870b027a) (w 0x85c41b400989d2 0xe2447c832e801b 0x26c00688370952 0x314173870901ee))) (q (q (w 0x112c1be841f0a02 0x115433a800908a2 0x1a9c32486b50012 0x112c1be815b07e2) (w 0x13b4372800908a2 0x3c0168016801f 0x32007c4e909da 0x1df422f809b0812)) (q (w 0x2422584510852 0x18442fa83d90e16 0x3c256817709ee 0x2600484430d9a) (w 0x10d41d984c90e55 0x17e42ff8394801b 0x17bc38f8526801f 0x5e1d9843508c2)))) (q (q (q (w 0x11ea00dc0c50e7d 0x61c27f40218316 0xee49c8750805b 0x102027c4530195) (w 0x232020c5c1037a 0x414028800b003a 0x514083812100e2 0x1940c082d703a6)) (q (w 0x24c0cb803a803b 0x29202bc87104de 0x9fc17c851f0ac6 0x18e2a682cf12aa) (w 0x9bc26f820f0a71 0x242c1be406584d6 0x148420d885109b6 0x5fc17a833880df))) (q (q (w 0x6da038c29d028e 0xb2039c1891036 0x1b8a03ac1950a92 0x6bc05c407d87de) (w 0x11ac0104083833e 0xf417d810c8043 0x28c218833301fa 0x2aa043c0d90186)) (q (w 0xed40be8375008a 0x225c02085e6808b 0x1bf42f980c3008a 0x5a41aa84310656) (w 0x11a020c04d094e 0xaea022c43f0c1e 0x11e14e8071030a 0x1b7a038c4130e65))))) (q (q (q (q (w 0x1b9c32480870006 0x1b8c03e86c10cbe 0x21e37183f70d9a 0x1b7c32481510d4d) (w 0x1f437186c10006 0xc3c1ab8116811b 0x10cc411804a811f 0x23c2025c2550852)) (q (w 0x7042b681610052 0x2fc098800701d6 0x239c104823d0e42 0xc6c3f0829500ca) (w 0x4ec484804b01f2 0xc7449582fd04fe 0x14042a086c10006 0x31c04786748097))) (q (q (w 0x19243d6804b01b2 0x1504001808d0dbe 0x1f437186c1010e 0x15c436681670cbe) (w 0x13fa025c6e307e6 0x31c2b64065834e 0x11c447867507fe 0x11e2a682cf032a)) (q (w 0x1a9c13f806300c9 0x1b9c2188047059a 0x15341ef88810a0a 0x12dc37283550846) (w 0xc36f86cd0d6a 0x1f437186c10096 0x131c0bc86d6808f 0x19d416e87d30022)))) (q (q (q (w 0xaa4214801b0ed6 0x1b9c3de87250072 0xc36f831d0f0e 0x16340c9401b8dca) (w 0xda42f1809f0bfa 0x1bf42b683e10656 0x5ca031c4310e22 0x205c0cb897f066e)) (q (w 0x354214814f02b2 0xe43908603005a 0x18c37387bd0a02 0x1a9c0c680030dbe) (w 0xb637284230036 0x5d43e484db054d 0x61c02b89390616 0x6c403b4057831a))) (q (q (w 0x51400e803b1272 0x10c401a83ff00a2 0x180c0bd401d8a4a 0x128400e86e70f7a) (w 0x19d42ef80570dae 0x1eb401680bf018e 0x1a9c00186df031a 0x1b9402584230036)) (q (w 0x1f436080470d9a 0x454020401d8dc6 0x1572016c0030dbe 0x1b9c01c84290f5a) (w 0x108c00186df005a 0x1b8c360804b0dca 0x74366804700fa 0xc3c00886048073)))))) (q (q (q (q (q (w 0x31c33a802d0dce 0x6c353801d0072 0x108c3668047063a 0x1f437186c10dca) (w 0xfcc37184b70096 0xed42e640118dc6 0x13c4008401b881e 0x761f986ca8023)) (q (w 0x4e2016c2dd0e31 0x10a403d403987e6 0x65c134403b90ea 0x1241db803a8083) (w 0x43201dc6110bea 0x6fc2e9403d807a 0x11e1b6857910ba 0x12636080090dcd))) (q (q (w 0x5ac02780e70015 0x42025c3c3042e 0x98c03c401189da 0x4360404f808e) (w 0x2c432440518dca 0x3a407980fe80af 0x144c44a40638142 0x1042032c03700d6)) (q (w 0x13d422e80778aae 0x196a03cc011063a 0xfb40088557003e 0x2427a802500f2) (w 0x44032401f863a 0x940af8094804b 0x127446a846b0042 0x8600883c30176)))) (q (q (q (w 0x8400f80010091 0x197a00fc0570dca 0x1403f809b0086 0x2ec35a81c90112) (w 0x4401084f70c22 0x961f686cc8043 0x7c02b86e50042 0x7e37280010092)) (q (w 0x7c353801100c5 0x12c01f401f80a2 0x1ac1e48423014e 0x4dc32b40218022) (w 0x95427a81a3000a 0x248419740438022 0x17d402382ed04c6 0x184c2e082eb0c22))) (q (q (w 0x1da023c4ad09ee 0x12e008845d063a 0x197c010c0210ce9 0x7bc2cc814902ca) (w 0x24309804b09a6 0x12b427b813709ea 0x11dc03740518022 0x841a4847503da)) (q (w 0x29c314803f024a 0xec32f80110846 0x10c26980510dbe 0x13d40f781370096) (w 0x12b427b80090786 0x11c03b40218022 0x117400484f5063a 0x39435340098022))))) (q (q (q (q (w 0x2435a877d0136 0x2c402480110042 0x7c02b86e50002 0x1b9400086c1004a) (w 0x13a004c07d0003 0x3c039857906da 0x1c7c2ca85bf0bf2 0x15ec2c08583037a)) (q (w 0x4371400f894e 0x6cc0ce80f28003 0x2ec056811d01fe 0x7e00881870026) (w 0xcc06d820b0365 0x2ec056811d01fe 0x8600881870026 0x1c0c37e85ef0079))) (q (q (w 0xd5435383e3019a 0x197c36f8431013a 0x1ac40e4812c804b 0x9436586a102ae) (w 0x61c00280230042 0xc05880bb0026 0xfcc00486c100ae 0x8600886e50002)) (q (w 0x2fc00780670d69 0x1432f86fd019e 0x1a9c33a80ad00d2 0x1341aa82cd0dfe) (w 0xc36f80110862 0x15c01086cd001f 0x41f980090d82 0x1d8c37340218dca)))) (q (q (q (w 0x441668013030e 0x1b9c03086a68067 0x1b9402b80210066 0x4400080090d82) (w 0x600080030dbe 0x20402e400989d2 0x1b8a010c011006e 0xd543e840098012)) (q (w 0xfbc00440338826 0xd24262847a806f 0x4286811b01ba 0x614015403b8022) (w 0x1b02015c06d0386 0x12dc0044037806e 0x20c2df876e807b 0x29c07b81910b06))) (q (q (w 0x1434066803b0136 0xaa401b80030002 0xc7405d812d007a 0x440048013030e) (w 0xb3401e403f8d4e 0x1b7c01b803f0087 0x248201fc0090006 0x222402a88190166)) (q (w 0x1bf426585d306ea 0x188400b802f0036 0x129c1aa804d0862 0x6e01f86a6802f) (w 0x9435a80750dcd 0xdc01e801b0006 0x4c096803b014e 0x4400480bb030e))))))) (q (q (q (q (q (q (w 0xbc0218036805f 0xbe00480030dbe 0xe61ec80390011 0xfcc005802b0d61) (w 0x61c010812d0046 0x4400480bb0026 0xdc16680388043 0x7400d802f0042)) (q (w 0x1a9c0048003005e 0x7600f80088037 0x1cc406f80f50015 0x4403480ad061e) (w 0x1b7c37f8674803f 0x5c00f86e68043 0xf400186df0042 0x7405680530002))) (q (q (w 0x2400d8069006e 0x37c01040018022 0x2a407180f50016 0xdc000803d0d6a) (w 0x1a405680530006 0x4400d801d0012 0x172000c009130e 0x4402f40098022)) (q (w 0x76008807e8037 0x21200fc011014d 0x4405640238022 0xbe00880d08057) (w 0x36a01bc01101ad 0x440ef40398022 0xf600880ec8077 0x40201fc01101dd)))) (q (q (q (w 0x4408c40438022 0x12e00880ce808f 0x47a027c0110121 0x4409140518022) (w 0x15600880f280a7 0x1202bc01103e9 0x4403440058022 0x4e008801280bb)) (q (w 0x25a02fc0110265 0x4405040618022 0x16e008805a80c7 0x1c2a008c0110181) (w 0x18400440658002 0x40f340098046 0x2c030801c8047 0x19200ec05100aa))) (q (q (w 0xe400e40518356 0x760318197033a 0x5dc36f87870d69 0xe6028800300ca) (w 0x162c2bb80270251 0xed410085e706ea 0x22341f08031076e 0xd4006867511da)) (q (w 0x128416e8939017e 0x197c3d6826904da 0x13c015801d0022 0x1b5c36f86e50d4e) (w 0x12dc00980030862 0x19402883d90072 0xfdc3b8400d8002 0x340288001004f))))) (q (q (q (q (w 0xd448281e6806b 0xd6000800d00ca 0x65c1f0802d04d1 0x11c1aa803f017e) (w 0x149436a86a30056 0x10c42778001003e 0x1c2016c0130006 0x436a865d06aa)) (q (w 0x10c4016803989de 0x3402880650006 0x123c032400d806a 0x19d4199804a805b) (w 0x1aac37f805d009a 0x3c00184310dc2 0x340328177005a 0x142007c6b500a2))) (q (q (w 0x9e000800f004e 0xb648280170d49 0x18c201ac4310071 0x8141068971002e) (w 0x5402282dd04d2 0x2fc40c80070032 0xdc02382a90306 0x7c021803f0036)) (q (w 0xb4015805d006a 0xf64292802701e2 0xc00680650862 0x8c000800f00a2) (w 0x58c2c34007801e 0x13c012400d80ca 0x12dc12a80030dca 0x7aa007c00d00ca)))) (q (q (q (w 0x3e00780158002 0x1a9c00e801100a5 0x69c37a40118dca 0x400180110dca) (w 0x460078007001a 0x1a8c02b80330cb9 0xc27780010daa 0x1c006800f0022)) (q (w 0x7f436d400780ca 0x1b32006c0010db2 0x1afc1f68007800e 0xfcc006400f8002) (w 0x13a4003800f07b2 0x1b641f98006801b 0x1b8c2758001001a 0x16d2003c00707e6))) (q (q (w 0x102005c00b0076 0x36031802b061a 0xba005c0550015 0xa4183805b0116) (w 0x2c0ce826d04d2 0x18c0158009007e 0x43d04009801a 0x3600386e68017)) (q (w 0x3dc07d834302dd 0x50c018857b0b96 0x1b043d680cd1122 0x141f786cd0cbe) (w 0x1b7c37284a107e6 0x400186d70d4e 0x54028801302ee 0x3e00086d6800b)))))) (q (q (q (w 0x11b418e80090019 0x400280510006 0xf4c02f40058d6a 0x140288013007a) (w 0x3400780590002 0x14166870a800b 0xc0d540098002 0x5dc38580090dbe)) (q (w 0x2d439840098002 0xc02e86df0042 0x1b9c385800b0dc6 0x5dc02686a70056) (w 0x1400386cd0012 0x72c02440038002 0x1c00183f30dc6 0x2))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h36 h44 h56 h58 h59 h64 h81 h106 h108 h120 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2733671 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1142 21),(R u101 Z2310 101),Z3821⟩,⟨Z396,Z1428,Z2594,Z4019⟩,⟨(R u108 Z600 108),Z1588,(R u121 Z3132 121),(R u108 Z600 108)⟩,⟨(R Z930 u81 81),(R u37 Z1906 37),Z3436,(R Z930 u81 81)⟩⟩,⟨⟨Z87,Z1199,(R u106 Z2373 106),Z3883⟩,⟨Z470,(R u85 Z1488 85),(R u36 Z2650 36),Z4056⟩,⟨Z721,(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z3209 u122 122),Z721⟩,⟨Z971,(R u101 Z1987 101),Z3524,Z971⟩⟩,⟨⟨Z155,Z1288,Z2411,Z3930⟩,⟨Z515,Z1533,Z2798,(R (R Z4129 u56 56) u120 120)⟩,⟨Z776,Z1712,Z3291,Z776⟩,⟨Z1031,(R (R Z2063 u100 100) u120 120),Z3619,Z1031⟩⟩,⟨⟨Z284,Z1372,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3958⟩,⟨Z551,Z1556,(R u121 Z2942 121),Z4152⟩,⟨Z825,Z1810,Z3321,Z825⟩,⟨(R u21 Z1079 21),(R (R Z2195 u44 44) u59 59),Z3719,(R u21 Z1079 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1159 85),Z2329,Z3854⟩,⟨Z403,Z1433,(R (R Z2618 u49 49) u59 59),(R (R Z4030 u56 56) u120 120)⟩,⟨Z648,Z1595,(R u121 Z3144 121),Z648⟩,⟨Z943,(R u101 Z1937 101),Z3465,Z943⟩⟩,⟨⟨(R u65 Z116 65),Z1216,Z2382,Z3897⟩,⟨Z486,Z1500,(R u36 Z2661 36),Z4062⟩,⟨(R Z749 u16 16),Z1642,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z749 u16 16)⟩,⟨Z982,(R u101 Z1997 101),Z3564,Z982⟩⟩,⟨⟨(R u36 Z159 36),Z1326,Z2418,(R (R Z3936 u56 56) u120 120)⟩,⟨Z520,Z1539,Z2823,Z4133⟩,⟨Z807,(R u106 Z1755 106),Z3297,Z807⟩,⟨Z1038,(R u121 Z2102 121),Z3641,Z1038⟩⟩,⟨⟨Z293,(R Z1389 u123 123),Z2485,Z3964⟩,⟨Z558,Z1560,(R u58 (R u57 Z2947 57) 58),Z4165⟩,⟨Z895,(R u36 Z1837 36),Z3327,Z895⟩,⟨(R u85 Z1106 85),Z2214,Z3746,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1169 85),Z2344,Z3863⟩,⟨(R u1 Z411 1),Z1438,Z2639,Z4035⟩,⟨(R Z669 u69 69),Z1599,Z3192,(R Z669 u69 69)⟩,⟨Z956,Z1958,Z3505,Z956⟩⟩,⟨⟨(R u65 Z129 65),Z1225,Z2388,Z3911⟩,⟨(R u106 Z495 106),Z1511,Z2677,Z4070⟩,⟨Z757,Z1648,Z3247,Z757⟩,⟨Z989,Z2011,Z3577,Z989⟩⟩,⟨⟨Z173,(R Z1339 u122 122),Z2425,Z3943⟩,⟨Z530,Z1543,Z2850,Z4139⟩,⟨Z811,Z1765,Z3309,Z811⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u108 (R u106 Z2154 106) 108),Z3658,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z331,(R Z1393 u123 123),Z2573,Z3972⟩,⟨Z565,Z1572,(R u58 (R u57 Z2953 57) 58),Z565⟩,⟨Z920,(R (R u36 Z1843 36) u44 44),Z3337,Z920⟩,⟨(R u85 Z1110 85),(R u108 (R u106 Z2253 106) 108),Z3759,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1182,(R u106 Z2362 106),Z3874⟩,⟨Z455,(R u85 Z1481 85),(R Z2645 u123 123),Z4043⟩,⟨(R Z697 u16 16),Z1603,Z3200,(R Z697 u16 16)⟩,⟨Z967,(R u37 Z1970 37),Z3515,Z967⟩⟩,⟨⟨Z146,(R u121 Z1271 121),Z2394,Z3922⟩,⟨Z502,Z1527,(R (R Z2696 u100 100) u120 120),Z4077⟩,⟨Z772,Z1655,(R Z3259 u123 123),Z772⟩,⟨(R Z1015 u28 28),(R Z2035 u56 56),Z3614,(R Z1015 u28 28)⟩⟩,⟨⟨Z181,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2429,Z3951⟩,⟨Z543,Z1547,(R (R Z2856 u117 117) u120 120),Z4145⟩,⟨Z815,(R u36 Z1775 36),(R Z3316 u120 120),Z815⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2170,Z3668,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z343,Z1424,(R Z2588 u122 122),Z3979⟩,⟨(R (R Z589 u28 28) u44 44),Z1584,(R u108 Z3095 108),(R (R Z589 u28 28) u44 44)⟩,⟨Z924,(R u101 Z1891 101),Z3417,Z924⟩,⟨Z1129,(R u108 (R Z2274 u100 100) 108),Z3764,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1144 21),(R u101 Z2317 101),Z3823⟩,⟨Z400,Z1429,Z2613,Z4024⟩,⟨Z612,Z1589,(R u121 Z3137 121),Z612⟩,⟨(R Z932 u81 81),(R u37 Z1907 37),Z3437,(R Z932 u81 81)⟩⟩,⟨⟨(R u1 Z89 1),(R Z1205 u56 56),(R u106 Z2374 106),Z3885⟩,⟨Z471,(R u85 Z1490 85),(R u36 Z2655 36),Z4057⟩,⟨Z722,(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z3210 u122 122),Z722⟩,⟨Z972,(R u101 Z1988 101),Z3525,Z972⟩⟩,⟨⟨(R u36 Z156 36),Z1305,Z2414,Z3931⟩,⟨Z516,Z1536,(R (R Z2802 u117 117) u120 120),Z4130⟩,⟨Z804,(R u36 Z1724 36),Z3293,Z804⟩,⟨Z1035,(R u121 (R u106 Z2093 106) 121),Z3620,Z1035⟩⟩,⟨⟨Z285,Z1373,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3959⟩,⟨Z554,Z1557,(R u121 Z2943 121),(R (R Z4162 u56 56) u120 120)⟩,⟨Z826,Z1811,Z3322,Z826⟩,⟨(R u21 Z1080 21),(R (R Z2196 u41 41) u59 59),Z3721,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1166 85),Z2332,Z3858⟩,⟨Z404,Z1434,(R Z2619 u59 59),Z4032⟩,⟨Z656,Z1596,(R Z3155 u117 117),Z656⟩,⟨Z945,(R u101 Z1938 101),Z3467,Z945⟩⟩,⟨⟨(R u65 Z117 65),Z1219,Z2383,Z3900⟩,⟨Z488,Z1501,(R u36 Z2663 36),Z4063⟩,⟨Z752,Z1643,(R (R (R Z3234 u59 59) u61 61) u64 64),Z752⟩,⟨(R Z983 u81 81),(R u101 Z1998 101),Z3569,(R Z983 u81 81)⟩⟩,⟨⟨(R u36 Z160 36),(R Z1336 u122 122),Z2420,Z3938⟩,⟨Z521,Z1540,Z2824,Z4134⟩,⟨Z808,(R u106 Z1756 106),Z3302,Z808⟩,⟨Z1039,(R u121 Z2106 121),Z3652,Z1039⟩⟩,⟨⟨(R Z296 u69 69),(R Z1390 u123 123),(R u121 Z2516 121),Z3965⟩,⟨Z560,Z1562,(R u58 (R u57 Z2948 57) 58),Z4166⟩,⟨Z896,(R (R u36 Z1839 36) u44 44),Z3328,Z896⟩,⟨(R u85 Z1107 85),(R Z2222 u123 123),Z3752,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1170 85),Z2345,Z3864⟩,⟨(R u65 Z434 65),Z1445,(R Z2641 u123 123),Z4040⟩,⟨(R Z670 u69 69),Z1600,Z3193,(R Z670 u69 69)⟩,⟨(R Z957 u17 17),(R u37 Z1959 37),Z3510,(R Z957 u17 17)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1232 u120 120),Z2389,(R (R Z3914 u56 56) u120 120)⟩,⟨Z497,Z1514,Z2682,Z4071⟩,⟨Z762,Z1650,Z3251,Z762⟩,⟨Z995,(R u36 Z2016 36),Z3578,Z995⟩⟩,⟨⟨Z175,(R Z1340 u122 122),Z2426,Z3944⟩,⟨Z531,Z1544,Z2851,Z4140⟩,⟨Z812,(R u36 Z1770 36),(R Z3311 u120 120),Z812⟩,⟨(R u85 Z1060 85),(R u108 (R u106 Z2156 106) 108),Z3663,(R u85 Z1060 85)⟩⟩,⟨⟨Z333,Z1421,Z2580,Z3973⟩,⟨Z567,Z1580,(R u58 (R u57 Z2955 57) 58),Z567⟩,⟨Z921,(R (R u36 Z1844 36) u44 44),Z3339,Z921⟩,⟨(R u85 Z1111 85),(R u108 (R u106 Z2261 106) 108),Z3760,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1187,Z2365,Z3875⟩,⟨Z459,(R u85 Z1482 85),(R Z2646 u123 123),(R (R Z4046 u56 56) u120 120)⟩,⟨Z718,Z1604,(R Z3205 u122 122),Z718⟩,⟨Z968,(R u37 Z1972 37),Z3517,Z968⟩⟩,⟨⟨Z149,(R u121 Z1274 121),Z2399,Z3923⟩,⟨(R u106 Z504 106),Z1529,Z2773,Z4078⟩,⟨Z773,Z1656,(R Z3260 u123 123),Z773⟩,⟨Z1020,(R (R Z2058 u100 100) u120 120),Z3615,Z1020⟩⟩,⟨⟨Z184,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2430,Z3952⟩,⟨Z544,Z1550,(R u121 Z2939 121),Z4146⟩,⟨Z817,Z1785,Z3317,Z817⟩,⟨Z1076,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3670,Z1076⟩⟩,⟨⟨Z346,Z1425,(R Z2589 u122 122),Z3980⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1585,(R u108 Z3097 108),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z925,(R u101 Z1895 101),Z3432,Z925⟩,⟨(R u21 Z1130 21),Z2276,Z3784,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1156 85),(R u101 Z2322 101),Z3825⟩,⟨Z401,Z1431,(R (R Z2615 u49 49) u59 59),Z4026⟩,⟨Z645,Z1591,(R u121 Z3138 121),Z645⟩,⟨(R Z934 u81 81),(R u37 Z1910 37),Z3439,(R Z934 u81 81)⟩⟩,⟨⟨(R u1 Z91 1),Z1213,Z2375,Z3886⟩,⟨Z473,(R u85 Z1493 85),Z2656,Z4058⟩,⟨Z723,Z1634,Z3211,Z723⟩,⟨Z980,(R u101 Z1995 101),Z3545,Z980⟩⟩,⟨⟨(R u36 Z157 36),(R (R Z1309 u25 25) u28 28),Z2416,Z3932⟩,⟨Z518,Z1537,(R (R Z2803 u117 117) u120 120),Z4131⟩,⟨Z805,(R u36 Z1728 36),Z3294,Z805⟩,⟨Z1036,(R u121 (R u106 Z2096 106) 121),Z3632,Z1036⟩⟩,⟨⟨Z287,Z1375,(R u108 Z2467 108),Z3960⟩,⟨Z555,Z1558,(R u121 Z2944 121),(R (R Z4163 u56 56) u120 120)⟩,⟨Z883,(R (R Z1813 u97 97) u100 100),Z3323,Z883⟩,⟨(R u85 Z1103 85),(R u108 Z2201 108),Z3722,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1167 85),Z2333,Z3860⟩,⟨Z405,Z1435,Z2630,Z4033⟩,⟨Z657,Z1597,Z3158,Z657⟩,⟨Z946,(R u101 Z1939 101),Z3500,Z946⟩⟩,⟨⟨(R u65 Z118 65),Z1220,Z2385,Z3901⟩,⟨Z491,Z1503,(R u36 Z2667 36),Z4064⟩,⟨Z753,Z1646,(R (R Z3236 u59 59) u64 64),Z753⟩,⟨(R Z985 u81 81),(R u101 Z2000 101),Z3572,(R Z985 u81 81)⟩⟩,⟨⟨(R u36 Z161 36),(R Z1337 u122 122),Z2421,Z3939⟩,⟨Z522,Z1541,(R (R Z2829 u53 53) u56 56),(R (R Z4137 u56 56) u120 120)⟩,⟨Z809,(R u106 Z1758 106),Z3303,Z809⟩,⟨Z1040,(R u108 (R u106 Z2144 106) 108),Z3654,Z1040⟩⟩,⟨⟨(R Z298 u69 69),(R Z1391 u123 123),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3966⟩,⟨Z562,Z1563,(R u58 (R u57 Z2950 57) 58),Z4167⟩,⟨Z897,(R (R u36 Z1840 36) u44 44),Z3333,Z897⟩,⟨(R u85 Z1108 85),(R u108 (R u106 Z2250 106) 108),Z3756,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1171 85),(R Z2354 u42 42),Z3866⟩,⟨(R u65 Z441 65),Z1447,(R Z2642 u123 123),Z4041⟩,⟨Z671,Z1601,Z3198,Z671⟩,⟨(R Z959 u17 17),(R u37 Z1961 37),Z3512,(R Z959 u17 17)⟩⟩,⟨⟨Z139,(R u121 Z1265 121),Z2390,Z3915⟩,⟨(R u106 Z498 106),Z1515,Z2688,(R (R Z4075 u56 56) u120 120)⟩,⟨Z767,Z1653,Z3252,Z767⟩,⟨(R Z1013 u28 28),(R u36 Z2022 36),Z3579,(R Z1013 u28 28)⟩⟩,⟨⟨Z178,Z1341,Z2427,Z3945⟩,⟨Z539,Z1545,Z2852,Z4141⟩,⟨Z813,(R u36 Z1773 36),(R Z3314 u120 120),Z813⟩,⟨(R u85 Z1062 85),(R u108 (R u106 Z2158 106) 108),Z3665,(R u85 Z1062 85)⟩⟩,⟨⟨Z334,Z1422,Z2583,(R (R Z3977 u56 56) u120 120)⟩,⟨(R (R Z587 u16 16) u44 44),Z1582,Z3052,(R (R Z587 u16 16) u44 44)⟩,⟨Z922,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3341,Z922⟩,⟨(R u85 Z1112 85),(R u108 (R u106 Z2262 106) 108),Z3762,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1193,(R u106 Z2367 106),Z3880⟩,⟨Z460,(R u85 Z1484 85),Z2647,Z4049⟩,⟨Z719,Z1606,(R Z3206 u122 122),Z719⟩,⟨Z969,(R u101 Z1985 101),Z3519,Z969⟩⟩,⟨⟨(R u36 Z150 36),(R u121 Z1277 121),Z2401,Z3924⟩,⟨(R u106 Z505 106),Z1530,Z2796,Z4124⟩,⟨Z774,Z1657,(R Z3262 u123 123),Z774⟩,⟨Z1023,(R (R Z2060 u100 100) u120 120),Z3616,Z1023⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z1366 u28 28) u59 59),Z2435,Z3953⟩,⟨Z546,Z1553,(R u121 Z2940 121),Z4147⟩,⟨Z820,Z1808,Z3318,Z820⟩,⟨(R u21 Z1077 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3690,(R u21 Z1077 21)⟩⟩,⟨⟨Z372,Z1426,(R Z2591 u122 122),Z4017⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1586,(R u108 Z3098 108),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z927,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3433,Z927⟩,⟨(R u21 Z1131 21),(R u37 Z2278 37),Z3789,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1157 85),Z2325,Z3830⟩,⟨Z402,Z1432,(R (R Z2616 u49 49) u59 59),Z4027⟩,⟨Z647,Z1592,(R u121 Z3143 121),Z647⟩,⟨Z936,(R u101 Z1934 101),Z3452,Z936⟩⟩,⟨⟨(R u1 Z100 1),Z1214,Z2379,Z3895⟩,⟨(R Z484 u42 42),Z1496,(R u36 Z2657 36),(R (R Z4061 u56 56) u120 120)⟩,⟨(R Z747 u16 16),Z1641,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z747 u16 16)⟩,⟨Z981,(R u101 Z1996 101),Z3546,Z981⟩⟩,⟨⟨Z158,Z1325,Z2417,Z3933⟩,⟨Z519,Z1538,Z2806,Z4132⟩,⟨Z806,(R (R Z1737 u33 33) u42 42),Z3296,Z806⟩,⟨Z1037,(R u121 (R u106 Z2100 106) 121),Z3635,Z1037⟩⟩,⟨⟨Z288,Z1384,(R u108 Z2480 108),Z3963⟩,⟨Z556,Z1559,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z4164 u56 56) u120 120)⟩,⟨Z894,(R u36 Z1825 36),Z3325,Z894⟩,⟨(R u85 Z1104 85),(R u108 Z2205 108),Z3724,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1168 85),Z2343,Z3861⟩,⟨(R u1 Z408 1),Z1437,Z2636,Z4034⟩,⟨(R Z668 u69 69),Z1598,(R (R Z3182 u61 61) u64 64),(R Z668 u69 69)⟩,⟨Z954,(R u101 Z1941 101),Z3501,Z954⟩⟩,⟨⟨(R u65 Z128 65),Z1222,Z2387,Z3910⟩,⟨(R u106 Z492 106),Z1504,Z2675,Z4069⟩,⟨Z756,Z1647,Z3246,Z756⟩,⟨(R Z988 u81 81),Z2009,Z3575,(R Z988 u81 81)⟩⟩,⟨⟨Z172,(R Z1338 u122 122),Z2424,Z3940⟩,⟨Z525,Z1542,Z2849,Z4138⟩,⟨Z810,(R (R Z1761 u97 97) u100 100),Z3306,Z810⟩,⟨Z1041,(R u106 Z2152 106),Z3656,Z1041⟩⟩,⟨⟨(R Z323 u5 5),(R Z1392 u123 123),Z2541,Z3971⟩,⟨Z564,Z1571,(R u58 (R u57 Z2951 57) 58),Z564⟩,⟨Z899,(R (R u36 Z1842 36) u44 44),Z3335,Z899⟩,⟨(R u85 Z1109 85),(R u108 (R u106 Z2252 106) 108),Z3758,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1180,(R u106 Z2361 106),Z3868⟩,⟨(R u65 Z443 65),(R u85 Z1475 85),(R Z2644 u123 123),Z4042⟩,⟨Z690,Z1602,Z3199,Z690⟩,⟨(R Z962 u17 17),(R u37 Z1969 37),Z3514,(R Z962 u17 17)⟩⟩,⟨⟨Z141,(R u121 Z1268 121),Z2392,Z3917⟩,⟨(R u106 Z501 106),Z1516,(R (R Z2694 u100 100) u120 120),Z4076⟩,⟨Z771,Z1654,(R Z3258 u123 123),Z771⟩,⟨(R Z1014 u28 28),(R u36 Z2029 36),Z3613,(R Z1014 u28 28)⟩⟩,⟨⟨Z179,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2428,Z3946⟩,⟨Z541,Z1546,(R (R Z2855 u117 117) u120 120),(R (R Z4144 u56 56) u120 120)⟩,⟨Z814,(R u36 Z1774 36),(R Z3315 u120 120),Z814⟩,⟨(R u85 Z1066 85),(R (R u106 Z2168 106) u122 122),Z3666,(R u85 Z1066 85)⟩⟩,⟨⟨Z335,Z1423,Z2586,Z3978⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1583,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z923,(R u101 Z1889 101),Z3390,Z923⟩,⟨Z1128,(R u108 (R u106 Z2265 106) 108),Z3763,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1196,(R u106 Z2372 106),Z3881⟩,⟨Z462,(R u85 Z1487 85),Z2649,Z4050⟩,⟨Z720,(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z3207 u122 122),Z720⟩,⟨Z970,(R u101 Z1986 101),Z3521,Z970⟩⟩,⟨⟨Z152,(R u121 Z1280 121),Z2408,Z3925⟩,⟨Z512,Z1532,Z2797,Z4125⟩,⟨Z775,Z1658,(R Z3263 u123 123),Z775⟩,⟨Z1029,(R (R Z2062 u100 100) u120 120),Z3618,Z1029⟩⟩,⟨⟨(R Z191 u100 100),Z1369,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z3957 u56 56) u120 120)⟩,⟨Z550,Z1554,(R u121 Z2941 121),(R (R Z4150 u56 56) u120 120)⟩,⟨Z823,Z1809,Z3319,Z823⟩,⟨(R u21 Z1078 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3716,(R u21 Z1078 21)⟩⟩,⟨⟨Z391,Z1427,(R Z2592 u122 122),Z4018⟩,⟨(R u108 Z598 108),Z1587,(R (R Z3100 u122 122) u123 123),(R u108 Z598 108)⟩,⟨Z929,Z1905,Z3434,Z929⟩,⟨(R u21 Z1133 21),(R u101 Z2304 101),Z3792,(R u21 Z1133 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
